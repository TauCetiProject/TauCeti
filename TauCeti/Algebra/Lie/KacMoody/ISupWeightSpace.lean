/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.HighestWeight

import TauCeti.Algebra.DirectSum.Internal

/-!
# The sum of the weight spaces of a Kac–Moody module

The sum `⨁ μ, M_μ` of the weight spaces of a module `M` over a Kac–Moody algebra
is a Lie submodule and itself a weight module. Module homomorphisms restrict to it.
Restricted duals of Kac–Moody modules are sums of weight spaces of full algebraic
duals, so this is the common carrier of the restricted dual constructions.

## Main definitions

* `TauCeti.KacMoody.iSupWeightSpace`: the sum of the weight spaces, as a Lie submodule.
* `TauCeti.KacMoody.directSumEquivISupWeightSpace`: its identification with `⨁ μ, M_μ`.
* `TauCeti.KacMoody.weightSpaceISupWeightSpaceEquiv`: its `μ`-weight space is `M_μ`.
* `LieModuleHom.kacMoodyISupWeightSpaceMap`: the restriction of a module homomorphism.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §9.4.
-/

public section

open scoped DirectSum

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
  [LieModule K (PresentedLieAlgebra R) M]
  {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule (PresentedLieAlgebra R) N]
  [LieModule K (PresentedLieAlgebra R) N]

variable (R M)

/-- The sum of all weight spaces of `M`, as a Lie submodule. -/
noncomputable def iSupWeightSpace : LieSubmodule K (PresentedLieAlgebra R) M where
  toSubmodule := ⨆ μ, weightSpace R M μ
  lie_mem := fun {_ _} hm => lie_mem_iSup_weightSpace _ hm

@[simp]
theorem iSupWeightSpace_toSubmodule :
    (iSupWeightSpace R M).toSubmodule = ⨆ μ, weightSpace R M μ := (rfl)

variable {R M} in
theorem mem_iSupWeightSpace_iff {m : M} :
    m ∈ iSupWeightSpace R M ↔ m ∈ ⨆ μ, weightSpace R M μ := (Iff.rfl)

theorem weightSpace_le_iSupWeightSpace (μ : Module.Dual K H) :
    weightSpace R M μ ≤ (iSupWeightSpace R M).toSubmodule :=
  le_iSup (weightSpace R M) μ

/-- The sum of weight spaces is the direct sum of the weight spaces. -/
noncomputable def directSumEquivISupWeightSpace :
    (⨁ μ, weightSpace R M μ) ≃ₗ[K] iSupWeightSpace R M := by
  classical
  exact (LinearEquiv.ofInjective (DirectSum.coeLinearMap (weightSpace R M))
    (iSupIndep_weightSpace R M).dfinsupp_lsum_injective).trans
      (LinearEquiv.ofEq _ _ DirectSum.range_coeLinearMap)

/-- The direct-sum equivalence is induced by summing the included weight vectors. -/
@[simp]
theorem coe_directSumEquivISupWeightSpace [DecidableEq (Module.Dual K H)]
    (f : ⨁ μ, weightSpace R M μ) :
    (directSumEquivISupWeightSpace R M f : M) = DirectSum.coeLinearMap (weightSpace R M) f := by
  -- Decidable equality is unique; align instances so the equivalence computes.
  -- Its trans/ofInjective/ofEq wrappers preserve the underlying sum by defeq.
  obtain rfl : ‹DecidableEq (Module.Dual K H)› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

/-- The weight spaces of the sum of weight spaces are those of `M`. -/
theorem weightSpace_iSupWeightSpace (μ : Module.Dual K H) :
    weightSpace R (iSupWeightSpace R M) μ =
      (weightSpace R M μ).comap (iSupWeightSpace R M).toSubmodule.subtype := by
  ext m
  exact (LieSubmodule.coe_mem_kacMoodyWeightSpace_iff _).symm

/-- The `μ`-weight space of the sum of weight spaces is identified with the `μ`-weight space
of `M`. -/
noncomputable def weightSpaceISupWeightSpaceEquiv (μ : Module.Dual K H) :
    weightSpace R (iSupWeightSpace R M) μ ≃ₗ[K] weightSpace R M μ :=
  (LinearEquiv.ofEq _ _ (weightSpace_iSupWeightSpace R M μ)).trans
    (Submodule.comapSubtypeEquivOfLe (weightSpace_le_iSupWeightSpace R M μ))

@[simp]
theorem coe_weightSpaceISupWeightSpaceEquiv (μ : Module.Dual K H)
    (m : weightSpace R (iSupWeightSpace R M) μ) :
    (weightSpaceISupWeightSpaceEquiv R M μ m : M) = ((m : iSupWeightSpace R M) : M) := (rfl)

/-- The inverse weight-space equivalence preserves the underlying module vector. -/
@[simp]
theorem coe_weightSpaceISupWeightSpaceEquiv_symm (μ : Module.Dual K H)
    (m : weightSpace R M μ) :
    (((weightSpaceISupWeightSpaceEquiv R M μ).symm m : iSupWeightSpace R M) : M) = m := (rfl)

/-- The sum of weight spaces is a weight module, even if `M` is not. -/
theorem iSup_weightSpace_iSupWeightSpace_eq_top :
    ⨆ μ, weightSpace R (iSupWeightSpace R M) μ = ⊤ := by
  classical
  simpa only [weightSpace_iSupWeightSpace] using
    (DirectSum.isInternal_submodule_comap_subtype (iSupIndep_weightSpace R M)
      (iSupWeightSpace_toSubmodule R M).symm).submodule_iSup_eq_top

variable {R M}

/-- A module homomorphism maps sums of weight spaces into sums of weight spaces. -/
theorem _root_.LieModuleHom.apply_mem_kacMoodyISupWeightSpace
    (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) {m : M}
    (hm : m ∈ iSupWeightSpace R M) : f m ∈ iSupWeightSpace R N := by
  rw [mem_iSupWeightSpace_iff] at hm ⊢
  have h := Submodule.mem_map_of_mem (f := (f : M →ₗ[K] N)) hm
  rw [Submodule.map_iSup] at h
  exact iSup_mono (fun μ => Submodule.map_le_iff_le_comap.mpr fun _ hm =>
    f.apply_mem_kacMoodyWeightSpace hm) h

/-- The restriction of a module homomorphism to the sums of weight spaces. -/
noncomputable def _root_.LieModuleHom.kacMoodyISupWeightSpaceMap
    (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) :
    iSupWeightSpace R M →ₗ⁅K,PresentedLieAlgebra R⁆ iSupWeightSpace R N :=
  (f.comp (iSupWeightSpace R M).incl).codRestrict (iSupWeightSpace R N)
    (fun m => LieModuleHom.apply_mem_kacMoodyISupWeightSpace f m.property)

@[simp]
theorem _root_.LieModuleHom.coe_kacMoodyISupWeightSpaceMap (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N)
    (m : iSupWeightSpace R M) : (LieModuleHom.kacMoodyISupWeightSpaceMap f m : N) = f m := (rfl)

@[simp]
theorem _root_.LieModuleHom.kacMoodyISupWeightSpaceMap_id :
    LieModuleHom.kacMoodyISupWeightSpaceMap (LieModuleHom.id : M →ₗ⁅K,PresentedLieAlgebra R⁆ M) =
      LieModuleHom.id := by
  ext m
  simp

@[simp]
theorem _root_.LieModuleHom.kacMoodyISupWeightSpaceMap_comp
    {P : Type*} [AddCommGroup P] [Module K P]
    [LieRingModule (PresentedLieAlgebra R) P] [LieModule K (PresentedLieAlgebra R) P]
    (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) (g : N →ₗ⁅K,PresentedLieAlgebra R⁆ P) :
    LieModuleHom.kacMoodyISupWeightSpaceMap (g.comp f) =
      (LieModuleHom.kacMoodyISupWeightSpaceMap g).comp
        (LieModuleHom.kacMoodyISupWeightSpaceMap f) := by
  ext m
  simp

end TauCeti.KacMoody
