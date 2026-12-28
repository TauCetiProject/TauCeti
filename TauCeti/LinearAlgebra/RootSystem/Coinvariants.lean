/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
public import TauCeti.LinearAlgebra.RootSystem.Basic
public import TauCeti.RepresentationTheory.Coinvariants.Orbit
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

section Monoid

variable {R : Type*} [CommRing R] [Module R M] [Module R N] (P : RootPairing ι R M N)
  [Monoid Γ] (ρ : Representation R Γ N)
  (hρ : ∀ g, Set.MapsTo (ρ g) (Set.range P.coroot) (Set.range P.coroot))

/-- The span of the coroots, for an integral root datum the coroot lattice, as a subrepresentation
of a cocharacter action preserving the coroot set. Its quotient carries the induced action on the
fundamental group. -/
abbrev corootSubrepresentation : Subrepresentation ρ where
  toSubmodule := P.corootSpan R
  apply_mem_toSubmodule g := Submodule.mapsTo_span (f := ρ g) (hρ g)

/-- The underlying submodule is the span of the coroots. -/
@[simp]
theorem toSubmodule_corootSubrepresentation :
    (P.corootSubrepresentation ρ hρ).toSubmodule = P.corootSpan R :=
  (rfl)

/-- Membership in the coroot subrepresentation is membership in the span of the coroots. -/
@[simp]
theorem mem_corootSubrepresentation {x : N} :
    x ∈ P.corootSubrepresentation ρ hρ ↔ x ∈ P.corootSpan R :=
  Iff.rfl

end Monoid

variable (P : RootPairing ι ℤ M N) [Group Γ] (ρ : Representation ℤ Γ N)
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
  refine LinearMap.eqOn_span (f := (Nat.card ι).factorial • Coinvariants.mk ρ) (g := 0) ?_ hx
  intro y hy
  -- Natural multiples act pointwise. LinearMap.smul_apply would require an unavailable
  -- SMulCommClass ℤ ℕ instance on the coinvariants.
  change (Nat.card ι).factorial • Coinvariants.mk ρ y = 0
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

/-- A uniform exponent bound for the kernel of the map from cocharacter coinvariants
to fundamental group coinvariants for elliptic actions. -/
theorem factorial_smul_ker_coinvariantsMap_mkQ_eq_zero
    (hell : ρ.invariants ≤ P.flip.corootKer)
    (a : LinearMap.ker (Coinvariants.map ρ _ (P.corootSubrepresentation ρ hρ).mkQ)) :
    (Nat.card ι).factorial • a = 0 := by
  obtain ⟨x, rfl⟩ := (P.corootSubrepresentation ρ hρ).toCoinvariantsKer_surjective a
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_nsmul, Subrepresentation.coe_toCoinvariantsKer_apply,
    Submodule.coe_zero]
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
