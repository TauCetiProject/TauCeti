/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Procyclic.Basic
public import TauCeti.NumberTheory.Padics.Cohomology.Basic
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

/-!
# First continuous cohomology through a split coefficient projection

For the additive p-adic integers and trivial coefficients on the retained summand, suppose every
element of the projection kernel lies in the image of the generator minus the identity. Then first
cohomology is that summand by evaluating the projected cocycle at one. This specializes
`TauCeti.ContCohomology.H1.equivOfSplitProjectionOfDenseZpowers`.
This is the split-coefficient calculation used with normalized trace projections in the
cyclotomic Banach cohomology calculation.

## References

* J. Tate, *p-divisible groups* (1967), §3.3.
* O. Brinon and B. Conrad, *CMI notes on p-adic Hodge theory*, Proposition 14.3.3 and
  Theorem 14.3.4, pp. 253–254.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, §4.3.5,
  Proposition 4.46, pp. 105–106.
-/

public section

namespace TauCeti

open ContCohomology

section PadicInt

variable {p : ℕ} [Fact p.Prime] {M N : Type*}
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
  [DistribMulAction (Multiplicative ℤ_[p]) M] [ContinuousSMul (Multiplicative ℤ_[p]) M]
  [AddCommGroup N] [Module ℤ_[p] N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [T2Space N] [ContinuousSMul ℤ_[p] N]
  [DistribMulAction (Multiplicative ℤ_[p]) N] [ContinuousSMul (Multiplicative ℤ_[p]) N]

local notation "gen" => Multiplicative.ofAdd (1 : ℤ_[p])

/-- For a `ℤ_p`-action with a split projection onto trivial coefficients, the first
cohomology is the retained coefficient module when the image of the generator minus the
identity contains the kernel of the projection. -/
noncomputable def padicIntH1EquivOfSplitProjection
    (f : M →+[Multiplicative ℤ_[p]] N) (s : N →+[Multiplicative ℤ_[p]] M)
    (hf : Continuous f) (hs : Continuous s) (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, gen • m - m = x)
    (htriv : ∀ (a : Multiplicative ℤ_[p]) (n : N), a • n = n) :
    H1 (Multiplicative ℤ_[p]) M ≃+ N :=
  (H1.equivOfSplitProjectionOfDenseZpowers (g := gen)
    (by rw [Subgroup.zpowers_eq_closure, Subgroup.dense_iff_topologicalClosure_eq_top,
      TauCeti.topologicallyGenerates_ofAdd_one_padicInt])
    f s hf hs hfs hker).trans (TauCeti.padicIntH1Equiv htriv)

/-- The isomorphism evaluates the projected cocycle at the additive generator one. -/
@[simp]
theorem padicIntH1EquivOfSplitProjection_apply_mk
    (f : M →+[Multiplicative ℤ_[p]] N) (s : N →+[Multiplicative ℤ_[p]] M)
    (hf : Continuous f) (hs : Continuous s) (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, gen • m - m = x)
    (htriv : ∀ (a : Multiplicative ℤ_[p]) (n : N), a • n = n)
    (c : Z1 (Multiplicative ℤ_[p]) M) :
    padicIntH1EquivOfSplitProjection f s hf hs hfs hker htriv
      (c : H1 (Multiplicative ℤ_[p]) M) = f (c.val gen) := by
  rw [padicIntH1EquivOfSplitProjection, AddEquiv.trans_apply,
    H1.equivOfSplitProjectionOfDenseZpowers_apply, explicitCoeff1_mk,
    TauCeti.padicIntH1Equiv_apply_mk]
  exact cocyclesMap1_apply (Multiplicative ℤ_[p]) M (Multiplicative ℤ_[p]) N
    (ContinuousMonoidHom.id _) f hf (fun a x ↦ f.map_smul a x) c gen

/-- The inverse isomorphism lifts the class with the given generator value along the section. -/
@[simp]
theorem padicIntH1EquivOfSplitProjection_symm_apply
    (f : M →+[Multiplicative ℤ_[p]] N) (s : N →+[Multiplicative ℤ_[p]] M)
    (hf : Continuous f) (hs : Continuous s) (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, gen • m - m = x)
    (htriv : ∀ (a : Multiplicative ℤ_[p]) (n : N), a • n = n) (n : N) :
    (padicIntH1EquivOfSplitProjection f s hf hs hfs hker htriv).symm n =
      explicitCoeff1 (Multiplicative ℤ_[p]) N s hs ((padicIntH1Equiv htriv).symm n) := by
  rw [padicIntH1EquivOfSplitProjection, AddEquiv.symm_trans_apply,
    H1.equivOfSplitProjectionOfDenseZpowers_symm_apply]

section Linear

variable {R : Type*} [Semiring R] [Module R M] [Module R N]
  [SMulCommClass (Multiplicative ℤ_[p]) R M] [ContinuousConstSMul R M]

/-- The split-coefficient additive equivalence commutes with the scalar action
when the coefficient projection does. -/
theorem padicIntH1EquivOfSplitProjection_map_smul
    (f : M →+[Multiplicative ℤ_[p]] N) (s : N →+[Multiplicative ℤ_[p]] M)
    (hf : Continuous f) (hs : Continuous s) (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, gen • m - m = x)
    (htriv : ∀ (a : Multiplicative ℤ_[p]) (n : N), a • n = n)
    (hlin : ∀ (r : R) (m : M), f (r • m) = r • f m)
    (r : R) (c : H1 (Multiplicative ℤ_[p]) M) :
    padicIntH1EquivOfSplitProjection f s hf hs hfs hker htriv (r • c) =
      r • padicIntH1EquivOfSplitProjection f s hf hs hfs hker htriv c := by
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    rw [H1.smul_mk, padicIntH1EquivOfSplitProjection_apply_mk,
      padicIntH1EquivOfSplitProjection_apply_mk]
    exact hlin r (z.val gen)

/-- The split-coefficient cohomology isomorphism is linear over any ring of continuous
scalars commuting with the action when the coefficient projection is linear. -/
noncomputable def padicIntH1LinearEquivOfSplitProjection
    (f : M →+[Multiplicative ℤ_[p]] N) (s : N →+[Multiplicative ℤ_[p]] M)
    (hf : Continuous f) (hs : Continuous s) (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, gen • m - m = x)
    (htriv : ∀ (a : Multiplicative ℤ_[p]) (n : N), a • n = n)
    (hlin : ∀ (r : R) (m : M), f (r • m) = r • f m) :
    H1 (Multiplicative ℤ_[p]) M ≃ₗ[R] N :=
  (padicIntH1EquivOfSplitProjection f s hf hs hfs hker htriv).toLinearEquiv
    (padicIntH1EquivOfSplitProjection_map_smul f s hf hs hfs hker htriv hlin)

/-- The linear equivalence has the same underlying map as the additive equivalence. -/
@[simp]
theorem padicIntH1LinearEquivOfSplitProjection_apply
    (f : M →+[Multiplicative ℤ_[p]] N) (s : N →+[Multiplicative ℤ_[p]] M)
    (hf : Continuous f) (hs : Continuous s) (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, gen • m - m = x)
    (htriv : ∀ (a : Multiplicative ℤ_[p]) (n : N), a • n = n)
    (hlin : ∀ (r : R) (m : M), f (r • m) = r • f m)
    (c : H1 (Multiplicative ℤ_[p]) M) :
    padicIntH1LinearEquivOfSplitProjection f s hf hs hfs hker htriv hlin c =
      padicIntH1EquivOfSplitProjection f s hf hs hfs hker htriv c := (rfl)

/-- The linear equivalence has the same inverse as the additive equivalence. -/
@[simp]
theorem padicIntH1LinearEquivOfSplitProjection_symm_apply
    (f : M →+[Multiplicative ℤ_[p]] N) (s : N →+[Multiplicative ℤ_[p]] M)
    (hf : Continuous f) (hs : Continuous s) (hfs : ∀ n : N, f (s n) = n)
    (hker : ∀ x : M, f x = 0 → ∃ m : M, gen • m - m = x)
    (htriv : ∀ (a : Multiplicative ℤ_[p]) (n : N), a • n = n)
    (hlin : ∀ (r : R) (m : M), f (r • m) = r • f m) (n : N) :
    (padicIntH1LinearEquivOfSplitProjection f s hf hs hfs hker htriv hlin).symm n =
      (padicIntH1EquivOfSplitProjection f s hf hs hfs hker htriv).symm n := (rfl)

end Linear

end PadicInt

end TauCeti
