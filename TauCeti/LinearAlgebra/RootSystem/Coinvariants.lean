/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
public import TauCeti.LinearAlgebra.RootSystem.Basic
public import TauCeti.RepresentationTheory.Coinvariants.Quotient
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# The coroot lattice in cocharacter coinvariants

Let `N` be the cocharacter lattice, `Q` the coroot lattice and `Γ` a group acting on `N`
and permuting the coroots. The group

`H = ker(N_Γ → (N/Q)_Γ)`

is the target of the weight map in elliptic averaging. For a maximal torus the quotient
`N/Q` is the algebraic fundamental group. Ellipticity says that every fixed cocharacter
is central, i.e. pairs to zero with every root.

The coroot lattice surjects onto `H` by
`Subrepresentation.toCoinvariantsKer_surjective` applied to `P.corootSubrepresentation ρ hρ`.
Under ellipticity each coroot orbit sums to zero, so its size kills the corresponding
class. Thus `H` is finite, with exponent dividing the factorial of the number of roots,
uniformly even as the action varies. This argument works for infinite `Γ` and keeps
torsion in both coinvariant groups.

## References

* C. Fu, *Stability of elliptic Fargues–Scholze L-packets*, arXiv:2501.00652, §3.2,
  for the finite quotient of the dual root lattice.
* D. Hansen, *Excursion operators and the stable Bernstein center*, Forum Math. Pi 14
  (2026), proof of Lemma 2.6.
-/

public section

namespace RootPairing

open Representation

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N]
  (P : RootPairing ι ℤ M N)

section Monoid

variable [Monoid Γ] (ρ : Representation ℤ Γ N)
  (hρ : ∀ g, Set.MapsTo (ρ g) (Set.range P.coroot) (Set.range P.coroot))

/-- The integral coroot lattice as a subrepresentation of a cocharacter action
preserving the coroot set. Its quotient carries the induced action on the fundamental group. -/
abbrev corootSubrepresentation : Subrepresentation ρ where
  toSubmodule := P.corootSpan ℤ
  apply_mem_toSubmodule g := by
    refine le_iff_mem_imp_mem.mp (Submodule.span_le.mpr ?_ :
      P.corootSpan ℤ ≤ (P.corootSpan ℤ).comap (ρ g))
    exact fun _ hx ↦ Submodule.subset_span (hρ g hx)

/-- The underlying submodule is the integral coroot lattice. -/
@[simp]
theorem toSubmodule_corootSubrepresentation :
    (P.corootSubrepresentation ρ hρ).toSubmodule = P.corootSpan ℤ :=
  (rfl)

/-- Membership in the coroot subrepresentation is integral span membership. -/
@[simp]
theorem mem_corootSubrepresentation {x : N} :
    x ∈ P.corootSubrepresentation ρ hρ ↔ x ∈ P.corootSpan ℤ :=
  Iff.rfl

end Monoid

variable [Group Γ] (ρ : Representation ℤ Γ N)
  (hρ : ∀ g, Set.MapsTo (ρ g) (Set.range P.coroot) (Set.range P.coroot)) [Finite ι]

/-- If every invariant cocharacter is central, the coroot lattice has no nonzero
invariant vectors. -/
theorem disjoint_corootSpan_invariants (hell : ρ.invariants ≤ P.flip.corootKer) :
    Disjoint (P.corootSpan ℤ) ρ.invariants :=
  Submodule.disjoint_def.mpr fun _ hx hi ↦
    P.flip.eq_zero_of_mem_rootSpan_of_forall_coroot'_eq_zero hx (mem_corootKer.mp (hell hi))

include hρ in
/-- For an elliptic action the factorial of the number of roots annihilates the image
of the entire coroot lattice in cocharacter coinvariants. -/
theorem factorial_smul_mk_eq_zero_of_mem_corootSpan
    (hell : ρ.invariants ≤ P.flip.corootKer) {x : N} (hx : x ∈ P.corootSpan ℤ) :
    (Nat.card ι).factorial • Coinvariants.mk ρ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    have hsub : (Set.range fun g ↦ ρ g y) ⊆ Set.range P.coroot := by
      rintro _ ⟨g, rfl⟩
      exact hρ g hy
    have hfin := (Set.finite_range P.coroot).subset hsub
    have hle := (Set.ncard_le_ncard hsub).trans_eq
      (Set.ncard_range_of_injective P.coroot.injective)
    have hpos := (Set.ncard_pos hfin).mpr (Set.range_nonempty _)
    obtain ⟨d, hd⟩ := Nat.dvd_factorial hpos hle
    have horbit := ρ.ncard_smul_mk_eq_zero_of_disjoint (U := P.corootSubrepresentation ρ hρ)
      (P.disjoint_corootSpan_invariants ρ hell) (Submodule.subset_span hy)
    rw [hd, mul_comm, mul_smul, horbit, smul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, smul_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, smul_comm, hx, smul_zero]

/-- A uniform exponent bound for the kernel of the map from cocharacter coinvariants
to fundamental group coinvariants for elliptic actions. -/
theorem factorial_smul_ker_coinvariantsMap_mkQ_eq_zero
    (hell : ρ.invariants ≤ P.flip.corootKer)
    (a : LinearMap.ker (Coinvariants.map ρ _ (P.corootSubrepresentation ρ hρ).mkQ)) :
    (Nat.card ι).factorial • a = 0 := by
  obtain ⟨x, rfl⟩ := (P.corootSubrepresentation ρ hρ).toCoinvariantsKer_surjective a
  rw [← map_nsmul]
  apply Subtype.ext
  rw [Subrepresentation.coe_toCoinvariantsKer_apply, Submodule.coe_zero]
  rw [← Submodule.subtype_apply, map_nsmul, map_nsmul, Submodule.subtype_apply]
  exact P.factorial_smul_mk_eq_zero_of_mem_corootSpan ρ hρ hell x.property

/-- For an elliptic action the kernel of `N_Γ → (N/Q)_Γ` is a finite quotient of
the coroot lattice `Q`, even if the full cocharacter coinvariants are infinite. -/
theorem finite_ker_coinvariantsMap_mkQ (hell : ρ.invariants ≤ P.flip.corootKer) :
    Finite (LinearMap.ker (Coinvariants.map ρ _ (P.corootSubrepresentation ρ hρ).mkQ)) := by
  have : Module.Finite ℤ (P.corootSubrepresentation ρ hρ).toSubmodule :=
    inferInstanceAs (Module.Finite ℤ (P.corootSpan ℤ))
  have hfg := Module.Finite.of_surjective (P.corootSubrepresentation ρ hρ).toCoinvariantsKer
    (P.corootSubrepresentation ρ hρ).toCoinvariantsKer_surjective
  have := Module.Finite.iff_addGroup_fg.mp hfg
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro a
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨_, Nat.factorial_pos _, P.factorial_smul_ker_coinvariantsMap_mkQ_eq_zero ρ hρ hell a⟩

end RootPairing
