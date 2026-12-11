/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.HighestWeight

/-!
# The weight submodule of a Kac–Moody module

The *weight submodule* of a module `M` over a Kac–Moody algebra is the sum `⨁ μ, M_μ` of its
weight spaces. It is a Lie submodule, it is itself a weight module, and module homomorphisms
restrict to it. Restricted duals of Kac–Moody modules are weight submodules of full algebraic
duals, so this is the common carrier of the restricted dual constructions.

## Main definitions

* `TauCeti.KacMoody.weightSubmodule`: the sum of the weight spaces, as a Lie submodule.
* `TauCeti.KacMoody.weightSubmoduleEquiv`: its identification with `⨁ μ, M_μ`.
* `TauCeti.KacMoody.weightSpaceWeightSubmoduleEquiv`: its `μ`-weight space is `M_μ`.
* `TauCeti.KacMoody.weightSubmoduleMap`: the restriction of a module homomorphism.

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

/-- An injective homomorphism of `𝔤`-modules reflects membership in weight spaces. -/
theorem _root_.LieModuleHom.apply_mem_kacMoodyWeightSpace_iff
    (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) (hf : Function.Injective f) {μ : Module.Dual K H}
    {m : M} : f m ∈ weightSpace R N μ ↔ m ∈ weightSpace R M μ := by
  refine ⟨fun hm => mem_weightSpace_iff.mpr fun x => hf ?_, f.apply_mem_kacMoodyWeightSpace⟩
  rw [LieModuleHom.map_lie, mem_weightSpace_iff.mp hm, map_smul]

/-- The weight spaces of a Lie submodule are the traces of the ambient weight spaces. -/
@[simp]
theorem _root_.LieSubmodule.coe_mem_kacMoodyWeightSpace_iff
    (P : LieSubmodule K (PresentedLieAlgebra R) M) {μ : Module.Dual K H} {m : P} :
    (m : M) ∈ weightSpace R M μ ↔ m ∈ weightSpace R P μ :=
  P.incl.apply_mem_kacMoodyWeightSpace_iff Subtype.val_injective

variable (R M)

/-- The **weight submodule**: the sum of the weight spaces of `M`, as a Lie submodule. -/
noncomputable def weightSubmodule : LieSubmodule K (PresentedLieAlgebra R) M where
  toSubmodule := ⨆ μ, weightSpace R M μ
  lie_mem := fun {_ _} hm => lie_mem_iSup_weightSpace _ hm

@[simp]
theorem weightSubmodule_toSubmodule :
    (weightSubmodule R M).toSubmodule = ⨆ μ, weightSpace R M μ := (rfl)

variable {R M} in
theorem mem_weightSubmodule_iff {m : M} :
    m ∈ weightSubmodule R M ↔ m ∈ ⨆ μ, weightSpace R M μ := (Iff.rfl)

theorem weightSpace_le_weightSubmodule (μ : Module.Dual K H) :
    weightSpace R M μ ≤ (weightSubmodule R M).toSubmodule :=
  le_iSup (weightSpace R M) μ

/-- The weight submodule is the direct sum of the weight spaces. -/
noncomputable def weightSubmoduleEquiv :
    (⨁ μ, weightSpace R M μ) ≃ₗ[K] weightSubmodule R M := by
  classical
  exact (LinearEquiv.ofInjective (DirectSum.coeLinearMap (weightSpace R M))
    (iSupIndep_weightSpace R M).dfinsupp_lsum_injective).trans
      (LinearEquiv.ofEq _ _ DirectSum.range_coeLinearMap)

/-- The direct-sum equivalence is induced by summing the included weight vectors. -/
@[simp]
theorem coe_weightSubmoduleEquiv [DecidableEq (Module.Dual K H)]
    (f : ⨁ μ, weightSpace R M μ) :
    (weightSubmoduleEquiv R M f : M) = DirectSum.coeLinearMap (weightSpace R M) f := by
  -- Decidable equality is unique; align instances so the equivalence computes.
  -- Its trans/ofInjective/ofEq wrappers preserve the underlying sum by defeq.
  obtain rfl : ‹DecidableEq (Module.Dual K H)› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

/-- The weight spaces of the weight submodule are those of `M`. -/
theorem weightSpace_weightSubmodule (μ : Module.Dual K H) :
    weightSpace R (weightSubmodule R M) μ =
      (weightSpace R M μ).comap (weightSubmodule R M).toSubmodule.subtype := by
  ext m
  exact (LieSubmodule.coe_mem_kacMoodyWeightSpace_iff _).symm

/-- The `μ`-weight space of the weight submodule is identified with the `μ`-weight space
of `M`. -/
noncomputable def weightSpaceWeightSubmoduleEquiv (μ : Module.Dual K H) :
    weightSpace R (weightSubmodule R M) μ ≃ₗ[K] weightSpace R M μ :=
  (LinearEquiv.ofEq _ _ (weightSpace_weightSubmodule R M μ)).trans
    (Submodule.comapSubtypeEquivOfLe (weightSpace_le_weightSubmodule R M μ))

@[simp]
theorem coe_weightSpaceWeightSubmoduleEquiv (μ : Module.Dual K H)
    (m : weightSpace R (weightSubmodule R M) μ) :
    (weightSpaceWeightSubmoduleEquiv R M μ m : M) = ((m : weightSubmodule R M) : M) := (rfl)

/-- The inverse weight-space equivalence preserves the underlying module vector. -/
@[simp]
theorem coe_weightSpaceWeightSubmoduleEquiv_symm (μ : Module.Dual K H)
    (m : weightSpace R M μ) :
    (((weightSpaceWeightSubmoduleEquiv R M μ).symm m : weightSubmodule R M) : M) = m := (rfl)

/-- The weight submodule is a weight module, even if `M` is not. -/
theorem iSup_weightSpace_weightSubmodule_eq_top :
    ⨆ μ, weightSpace R (weightSubmodule R M) μ = ⊤ := by
  have key (S : Submodule K M) (hS : S = ⨆ μ ∈ Set.univ, weightSpace R M μ) :
      ⨆ μ, (weightSpace R M μ).comap S.subtype = ⊤ := by
    subst hS
    simpa using Submodule.biSup_comap_subtype_eq_top Set.univ (weightSpace R M)
  simpa only [weightSpace_weightSubmodule] using key _ (by simp)

variable {R M}

/-- A module homomorphism maps weight submodules into weight submodules. -/
theorem apply_mem_weightSubmodule (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) {m : M}
    (hm : m ∈ weightSubmodule R M) : f m ∈ weightSubmodule R N := by
  rw [mem_weightSubmodule_iff] at hm ⊢
  have h := Submodule.mem_map_of_mem (f := (f : M →ₗ[K] N)) hm
  rw [Submodule.map_iSup] at h
  exact iSup_mono (fun μ => Submodule.map_le_iff_le_comap.mpr fun _ hm =>
    f.apply_mem_kacMoodyWeightSpace hm) h

/-- The restriction of a module homomorphism to the weight submodules. -/
noncomputable def weightSubmoduleMap (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) :
    weightSubmodule R M →ₗ⁅K,PresentedLieAlgebra R⁆ weightSubmodule R N :=
  (f.comp (weightSubmodule R M).incl).codRestrict (weightSubmodule R N)
    (fun m => apply_mem_weightSubmodule f m.property)

@[simp]
theorem coe_weightSubmoduleMap (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N)
    (m : weightSubmodule R M) : (weightSubmoduleMap f m : N) = f m := (rfl)

@[simp]
theorem weightSubmoduleMap_id :
    weightSubmoduleMap (LieModuleHom.id : M →ₗ⁅K,PresentedLieAlgebra R⁆ M) =
      LieModuleHom.id := by
  ext m
  simp

@[simp]
theorem weightSubmoduleMap_comp {P : Type*} [AddCommGroup P] [Module K P]
    [LieRingModule (PresentedLieAlgebra R) P] [LieModule K (PresentedLieAlgebra R) P]
    (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) (g : N →ₗ⁅K,PresentedLieAlgebra R⁆ P) :
    weightSubmoduleMap (g.comp f) = (weightSubmoduleMap g).comp (weightSubmoduleMap f) := by
  ext m
  simp

end TauCeti.KacMoody
