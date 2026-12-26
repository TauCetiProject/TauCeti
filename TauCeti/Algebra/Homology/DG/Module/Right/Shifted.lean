/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.DG.Module.Right.Cohomology
public import TauCeti.Algebra.Homology.DG.Module.Right.Hom.Cohomology

/-!
# Shifted complexes of differential graded right modules

The degree-`n` term of `TauCeti.shiftedModuleComplex hM p` is the homogeneous component
of degree `n + p`. Its cohomology identifies with the corresponding piece of the intrinsic
cohomology of the module, naturally in morphisms of DG right modules.

## Main definitions

* `TauCeti.shiftedModuleComplex hM p`: the complex `ℳ`, reindexed so that its degree-`n` term is
  `ℳ (n + p)`.
* `TauCeti.shiftedModuleComplexHomologyEquiv`: the cohomology of `shiftedModuleComplex hM p` in
  degree `n` is `H^{n + p}(ℳ)`.
* `TauCeti.shiftedModuleComplexMap`: the morphism of shifted module complexes induced by a
  morphism of DG right modules.
* `TauCeti.shiftedModuleComplexHomologySubEquiv`: the identification in degree `k - p`
  with `H^k(ℳ)`.

## Main results

* `TauCeti.shiftedModuleComplexHomologyEquiv_homologyπ`: the identification sends the class of a
  cycle to its class in `H(ℳ)`, and `TauCeti.shiftedModuleComplexHomologyEquiv_symm_mk`: its
  inverse sends the class of a homogeneous cycle of `ℳ` to the class of the corresponding cycle.
* `TauCeti.isZero_shiftedModuleComplex_homology_iff`: the cohomology of the shifted complex
  vanishes in degree `n` exactly when `H^{n + p}(ℳ)` does.
* `TauCeti.shiftedModuleComplexHomologyEquiv_homologyMap_shiftedModuleComplexMap`: on
  cohomology, `shiftedModuleComplexMap` is the map induced by the morphism of DG right modules.
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe uR uA uM uP

section Complex

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] {dM : M →ₗ[R] M}
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  (hM : IsDGRightModule h ℳ dM)

/-- The complex of a differential graded right module, reindexed so that its degree-`n` term is
`ℳ (n + p)`, and lifted to a universe containing `uP`. -/
noncomputable def shiftedModuleComplex (p : ℤ) : CochainComplex (ModuleCat.{max uM uP} R) ℤ :=
  gradedCochainComplexLift.{uR, uM, uP} (fun n ↦ ℳ (n + p)) dM
    (hM.isHomogeneous.reindex p) fun _ x ↦ hM.sq_zero x

/-- The degree-`n` term of `shiftedModuleComplex hM p` is `ℳ (n + p)`. -/
noncomputable def shiftedModuleComplexXEquiv (p n : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n ≃ₗ[R] ℳ (n + p) :=
  (eqToIso (gradedCochainComplexLift_X n)).toLinearEquiv.trans ULift.moduleEquiv

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- The differential of `shiftedModuleComplex hM p` is `dM`. -/
theorem shiftedModuleComplexXEquiv_d (p n : ℤ)
    (x : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (shiftedModuleComplexXEquiv hM p (n + 1)
        (((shiftedModuleComplex.{uR, uA, uM, uP} hM p).d n (n + 1)).hom x) : M) =
      dM (shiftedModuleComplexXEquiv hM p n x) := by
  have key := gradedCochainComplexLift_d_apply.{uR, uM, uP} (ℳ := fun n ↦ ℳ (n + p))
    (hdeg := hM.isHomogeneous.reindex p) (hsq := fun _ x ↦ hM.sq_zero x) n
    (shiftedModuleComplexXEquiv hM p n x)
  -- `shiftedModuleComplexXEquiv` is the `eqToHom` of `gradedCochainComplexLift_X` followed by
  -- `ULift.down`, which the inverse transport in `key` cancels.
  rw [show (eqToHom (gradedCochainComplexLift_X n).symm)
      (ULift.up (shiftedModuleComplexXEquiv hM p n x)) = x from
    (eqToIso (gradedCochainComplexLift_X.{uR, uM, uP} (hdeg := hM.isHomogeneous.reindex p)
      (hsq := fun _ x ↦ hM.sq_zero x) n)).hom_inv_id_apply x] at key
  exact key

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- The value of an element of degree `n` of `shiftedModuleComplex hM p` lies in `ℳ j` for every
`j = n + p`. -/
theorem shiftedModuleComplexXEquiv_mem {p n j : ℤ} (hj : j = n + p)
    (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (shiftedModuleComplexXEquiv hM p n α : M) ∈ ℳ j :=
  hj ▸ (shiftedModuleComplexXEquiv hM p n α).property

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- Transport along an equality of degrees does not change the underlying element of `ℳ`. -/
theorem shiftedModuleComplexXEquiv_XIsoOfEq_hom (p i j : ℤ) (hij : i = j)
    (z : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X i) :
    (shiftedModuleComplexXEquiv hM p j
        (((shiftedModuleComplex.{uR, uA, uM, uP} hM p).XIsoOfEq hij).hom.hom z) : M) =
      shiftedModuleComplexXEquiv hM p i z := by
  subst hij
  rfl

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- A cycle of `shiftedModuleComplex hM p` is a cycle of `ℳ`. -/
theorem shiftedModuleComplexXEquiv_d_eq_zero_iff (p n : ℤ)
    (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).d n (n + 1)).hom α = 0 ↔
      dM (shiftedModuleComplexXEquiv hM p n α) = 0 := by
  rw [← shiftedModuleComplexXEquiv_d, ← ZeroMemClass.coe_zero (ℳ (n + 1 + p)),
    ← map_zero (shiftedModuleComplexXEquiv hM p (n + 1)), Subtype.coe_inj,
    (shiftedModuleComplexXEquiv hM p (n + 1)).injective.eq_iff]

omit [SMulCommClass R Aᵐᵒᵖ M] in
/-- The class of an element of `shiftedModuleComplex hM p` whose value is `dM` of a value of the
previous degree vanishes. -/
theorem shiftedModuleComplex_homologyπ_eq_zero (p n : ℤ)
    (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n)
    (hα : ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).d n (n + 1)).hom α = 0)
    (b : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X (n - 1))
    (hb : (shiftedModuleComplexXEquiv hM p n α : M) = dM (shiftedModuleComplexXEquiv hM p _ b)) :
    ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).homologyπ n).hom
      ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCatCyclesMk α (n + 1) (by simp) hα) =
      0 := by
  refine ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCat_homologyπ_eq_zero_iff (n := n)
    (m := n - 1) (by simp) _).2 ⟨b, ?_⟩
  refine (shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCat_iCycles_injective n ?_
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  refine (shiftedModuleComplexXEquiv hM p n).injective (Subtype.ext ?_)
  have hd := shiftedModuleComplexXEquiv_d hM p (n - 1) b
  rw [sub_add_cancel] at hd
  rw [hd, hb]

end Complex

section Cohomology

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] {dM : M →ₗ[R] M}
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  (hM : IsDGRightModule h ℳ dM)

/-- The value in `ℳ` of a cycle of `shiftedModuleComplex hM p` is a cycle of `ℳ`. -/
private theorem dM_shiftedModuleComplexXEquiv_iCycles (p n : ℤ)
    (z : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).cycles n) :
    dM (shiftedModuleComplexXEquiv hM p n
      ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).iCycles n z)) = 0 :=
  (shiftedModuleComplexXEquiv_d_eq_zero_iff hM p n _).1
    ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCat_d_iCycles_apply n (n + 1) z)

/-- The class in `H^{n + p}(ℳ)` of the value in `ℳ` of a cycle of `shiftedModuleComplex hM p` of
degree `n`. -/
private noncomputable def cyclesToCohomologyGrading (p n : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).cycles n →ₗ[R] hM.cohomologyGrading (n + p) where
  toFun z := ⟨Submodule.Quotient.mk ⟨shiftedModuleComplexXEquiv hM p n
      ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).iCycles n z),
        hM.mem_cycles.mpr (dM_shiftedModuleComplexXEquiv_iCycles hM p n z)⟩,
    hM.quotientMk_mem_cohomologyGrading (shiftedModuleComplexXEquiv hM p n _).property⟩
  map_add' z w := by
    apply Subtype.ext
    rw [Submodule.coe_add, ← Submodule.Quotient.mk_add]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    simp only [map_add, Submodule.coe_add]
  map_smul' r z := by
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    simp only [map_smul, Submodule.coe_smul_of_tower]

private theorem cyclesToCohomologyGrading_apply (p n : ℤ)
    (z : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).cycles n) :
    (cyclesToCohomologyGrading.{uR, uA, uM, uP} hM p n z : hM.Cohomology) =
      Submodule.Quotient.mk ⟨shiftedModuleComplexXEquiv hM p n
        ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).iCycles n z),
          hM.mem_cycles.mpr (dM_shiftedModuleComplexXEquiv_iCycles hM p n z)⟩ :=
  (rfl)

private theorem cyclesToCohomologyGrading_surjective (p n : ℤ) :
    Function.Surjective (cyclesToCohomologyGrading.{uR, uA, uM, uP} hM p n) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, hz, rfl⟩ := hM.mem_cohomologyGrading.mp hx
  set α := (shiftedModuleComplexXEquiv hM p n).symm ⟨z, hz⟩
  have hα : ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).d n (n + 1)).hom α = 0 := by
    rw [shiftedModuleComplexXEquiv_d_eq_zero_iff, LinearEquiv.apply_symm_apply]
    exact hM.mem_cycles.mp z.property
  refine ⟨(shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCatCyclesMk α (n + 1) (by simp) hα,
    Subtype.ext ?_⟩
  rw [cyclesToCohomologyGrading_apply]
  congr 1
  ext
  simp [α]

/-- A cycle of `shiftedModuleComplex hM p` has zero class exactly when its value in `ℳ` is a
boundary: a homogeneous boundary is the differential of an element one degree lower. -/
private theorem ker_homologyπ_shiftedModuleComplex (p n : ℤ) :
    LinearMap.ker ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).homologyπ n).hom =
      LinearMap.ker (cyclesToCohomologyGrading.{uR, uA, uM, uP} hM p n) := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker,
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCat_homologyπ_eq_zero_iff
      (m := n - 1) (by simp),
    ← Subtype.coe_inj, cyclesToCohomologyGrading_apply, Submodule.coe_zero,
    hM.quotientMk_eq_zero_iff, hM.mem_boundaries]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨shiftedModuleComplexXEquiv hM p (n - 1) y, ?_⟩
    have hd := shiftedModuleComplexXEquiv_d hM p (n - 1) y
    rw [sub_add_cancel] at hd
    rw [← hd]
    simp
  · rintro ⟨x, hx⟩
    have hmem : (DirectSum.decompose ℳ x (n - 1 + p) : M) ∈ ℳ (n - 1 + p) :=
      Submodule.coe_mem _
    refine ⟨(shiftedModuleComplexXEquiv hM p (n - 1)).symm ⟨_, hmem⟩, ?_⟩
    apply (shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCat_iCycles_injective n
    apply (shiftedModuleComplexXEquiv hM p n).injective
    ext
    have hd := shiftedModuleComplexXEquiv_d hM p (n - 1)
      ((shiftedModuleComplexXEquiv hM p (n - 1)).symm ⟨_, hmem⟩)
    rw [sub_add_cancel] at hd
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply, hd, LinearEquiv.apply_symm_apply,
      hM.map_decompose, hx]
    have hdeg : n - 1 + p + 1 = n + p := by ring
    rw [hdeg]
    exact DirectSum.decompose_of_mem_same ℳ (shiftedModuleComplexXEquiv hM p n _).property

/-- **The cohomology of the shifted complex of a DG module is its intrinsic cohomology**: the
cohomology of `shiftedModuleComplex hM p` in degree `n` is the piece `H^{n + p}(ℳ)` of the
cohomology `H(ℳ)`, the class of a cycle going to its class in `H(ℳ)`
(`shiftedModuleComplexHomologyEquiv_homologyπ`). -/
noncomputable def shiftedModuleComplexHomologyEquiv (p n : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology n ≃ₗ[R]
      hM.cohomologyGrading (n + p) :=
  (LinearMap.quotKerEquivOfSurjective _
      ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCat_homologyπ_surjective n)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_homologyπ_shiftedModuleComplex hM p n) ≪≫ₗ
    (cyclesToCohomologyGrading.{uR, uA, uM, uP} hM p n).quotKerEquivOfSurjective
      (cyclesToCohomologyGrading_surjective hM p n)

private theorem shiftedModuleComplexHomologyEquiv_homologyπ_apply (p n : ℤ)
    (z : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).cycles n) :
    shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p n
        (((shiftedModuleComplex.{uR, uA, uM, uP} hM p).homologyπ n).hom z) =
      cyclesToCohomologyGrading.{uR, uA, uM, uP} hM p n z := by
  rw [shiftedModuleComplexHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ z).symm,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The identification of `shiftedModuleComplexHomologyEquiv` sends the class of a cycle `α` of
`shiftedModuleComplex hM p` to the class in `H(ℳ)` of its value in `ℳ`. -/
@[simp]
theorem shiftedModuleComplexHomologyEquiv_homologyπ (p n m : ℤ)
    (hm : (ComplexShape.up ℤ).next n = m) (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n)
    (hα : ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).d n m).hom α = 0) :
    (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p n
        (((shiftedModuleComplex.{uR, uA, uM, uP} hM p).homologyπ n).hom
          ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCatCyclesMk α m hm hα)) :
        hM.Cohomology) =
      Submodule.Quotient.mk (⟨shiftedModuleComplexXEquiv hM p n α,
        hM.mem_cycles.mpr ((shiftedModuleComplexXEquiv_d_eq_zero_iff hM p n α).1
          (by rwa [← hm, CochainComplex.next] at hα))⟩ : hM.cycles) := by
  rw [shiftedModuleComplexHomologyEquiv_homologyπ_apply, cyclesToCohomologyGrading_apply]
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk]

/-- The inverse of the identification of `shiftedModuleComplexHomologyEquiv` sends the class in
`H^{n + p}(ℳ)` of a cycle `z` of `ℳ` of degree `n + p` to the class of the corresponding cycle of
`shiftedModuleComplex hM p`. -/
@[simp]
theorem shiftedModuleComplexHomologyEquiv_symm_mk (p n : ℤ) (z : hM.cycles)
    (hz : (z : M) ∈ ℳ (n + p)) :
    (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p n).symm
        ⟨Submodule.Quotient.mk z, hM.quotientMk_mem_cohomologyGrading hz⟩ =
      ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).homologyπ n).hom
        ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).moduleCatCyclesMk
          ((shiftedModuleComplexXEquiv hM p n).symm ⟨z, hz⟩) (n + 1) (by simp) (by
            rw [shiftedModuleComplexXEquiv_d_eq_zero_iff, LinearEquiv.apply_symm_apply]
            exact hM.mem_cycles.mp z.property)) := by
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [shiftedModuleComplexHomologyEquiv_homologyπ]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

/-- The cohomology of `shiftedModuleComplex hM p` vanishes in degree `n` exactly when the piece
`H^{n + p}(ℳ)` of the cohomology of `ℳ` does. -/
theorem isZero_shiftedModuleComplex_homology_iff (p n : ℤ) :
    IsZero ((shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology n) ↔
      hM.cohomologyGrading (n + p) = ⊥ := by
  rw [ModuleCat.isZero_iff_subsingleton, ← Submodule.subsingleton_iff_eq_bot]
  exact (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p n).toEquiv.subsingleton_congr

/-- `shiftedModuleComplexHomologyEquiv` in degree `k - p`: the cohomology of
`shiftedModuleComplex hM p` in degree `k - p` is the piece `H^k(ℳ)` of the cohomology of `ℳ`.
This is the form in which the terms of the classical complex of a twisting cocycle are read. -/
noncomputable def shiftedModuleComplexHomologySubEquiv (p k : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology (k - p) ≃ₗ[R] hM.cohomologyGrading k :=
  shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p (k - p) ≪≫ₗ
    LinearEquiv.ofEq _ _ (by rw [sub_add_cancel])

@[simp]
theorem coe_shiftedModuleComplexHomologySubEquiv_apply (p k : ℤ)
    (z : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology (k - p)) :
    (shiftedModuleComplexHomologySubEquiv.{uR, uA, uM, uP} hM p k z : hM.Cohomology) =
      shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p (k - p) z := by
  rw [shiftedModuleComplexHomologySubEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]

end Cohomology

section Map

variable {R : Type uR} {A : Type uA} {M N K : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup K] [Module R K] [Module Aᵐᵒᵖ K] [IsScalarTower R Aᵐᵒᵖ K]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩]
  {𝒦 : ℤ → Submodule R K} [DirectSum.Decomposition 𝒦]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒦]
  {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dK : K →ₗ[R] K}
  (hM : IsDGRightModule h ℳ dM) (hN : IsDGRightModule h 𝒩 dN) (hK : IsDGRightModule h 𝒦 dK)

/-- The restriction `ℳ (n + p) → 𝒩 (n + p)` of a morphism of DG right modules, on the degree-`n`
terms of the shifted module complexes. -/
private noncomputable def shiftedModuleComplexMapX (f : DGRightModuleHom hM hN) (p n : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n →ₗ[R]
      (shiftedModuleComplex.{uR, uA, uM, uP} hN p).X n :=
  (shiftedModuleComplexXEquiv hN p n).symm.toLinearMap ∘ₗ
    ((f.toLinearMap.restrictScalars R ∘ₗ (ℳ (n + p)).subtype).codRestrict _ fun x ↦
      GradedFunLike.map_mem f x.property) ∘ₗ (shiftedModuleComplexXEquiv hM p n).toLinearMap

private theorem shiftedModuleComplexXEquiv_shiftedModuleComplexMapX (f : DGRightModuleHom hM hN)
    (p n : ℤ) (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (shiftedModuleComplexXEquiv hN p n (shiftedModuleComplexMapX hM hN f p n α) : N) =
      f (shiftedModuleComplexXEquiv hM p n α : M) := by
  simp only [shiftedModuleComplexMapX, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  rw [LinearMap.codRestrict_apply (h := fun x ↦ GradedFunLike.map_mem f x.property),
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
    DGRightModuleHom.coe_toLinearMap]

/-- **The morphism of shifted module complexes of a morphism of DG coefficients**: a morphism
`f : ℳ → 𝒩` of DG right modules, restricted to the pieces `ℳ (n + p) → 𝒩 (n + p)`, as a morphism
from `shiftedModuleComplex hM p` to `shiftedModuleComplex hN p`. On the summands of the first page
of the index spectral sequence it induces the morphism of index spectral sequences of `f`
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_hom_two_f_comp`). -/
noncomputable def shiftedModuleComplexMap (f : DGRightModuleHom hM hN) (p : ℤ) :
    shiftedModuleComplex.{uR, uA, uM, uP} hM p ⟶ shiftedModuleComplex.{uR, uA, uM, uP} hN p where
  f n := ModuleCat.ofHom (shiftedModuleComplexMapX hM hN f p n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun α ↦
      (shiftedModuleComplexXEquiv hN p (i + 1)).injective (Subtype.ext ?_))
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rw [shiftedModuleComplexXEquiv_shiftedModuleComplexMapX, shiftedModuleComplexXEquiv_d,
      shiftedModuleComplexXEquiv_d, shiftedModuleComplexXEquiv_shiftedModuleComplexMapX]
    exact f.map_d' _

/-- `shiftedModuleComplexMap` applies `f` to the underlying elements of `ℳ`. -/
@[simp]
theorem shiftedModuleComplexXEquiv_shiftedModuleComplexMap_f (f : DGRightModuleHom hM hN)
    (p n : ℤ) (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (shiftedModuleComplexXEquiv hN p n (((shiftedModuleComplexMap hM hN f p).f n).hom α) : N) =
      f (shiftedModuleComplexXEquiv hM p n α : M) :=
  shiftedModuleComplexXEquiv_shiftedModuleComplexMapX hM hN f p n α

/-- The identity of a DG right module induces the identity of the shifted module complexes. -/
@[simp]
theorem shiftedModuleComplexMap_id (p : ℤ) :
    shiftedModuleComplexMap.{uR, uA, uM, uP} hM hM (DGRightModuleHom.id hM) p = 𝟙 _ := by
  ext n α : 3
  exact (shiftedModuleComplexXEquiv hM p n).injective (Subtype.ext (by simp))

/-- A composite of morphisms of DG right modules induces the composite of the morphisms of
shifted module complexes. -/
@[simp]
theorem shiftedModuleComplexMap_comp (f : DGRightModuleHom hM hN) (g : DGRightModuleHom hN hK)
    (p : ℤ) :
    shiftedModuleComplexMap.{uR, uA, uM, uP} hM hK (g.comp f) p =
      shiftedModuleComplexMap hM hN f p ≫ shiftedModuleComplexMap hN hK g p := by
  ext n α : 3
  exact (shiftedModuleComplexXEquiv hK p n).injective
    (Subtype.ext (by simp [DGRightModuleHom.comp_apply]))

/-- **The coefficient map on the cohomology of the shifted complexes is the map on cohomology**:
under the identifications `shiftedModuleComplexHomologyEquiv` of the cohomology of the shifted
complexes with `H^{n + p}(ℳ)` and `H^{n + p}(𝒩)`, the map induced by `shiftedModuleComplexMap` is
the map `f.cohomologyGradingMap (n + p)` induced by `f` on cohomology. -/
@[simp]
theorem shiftedModuleComplexHomologyEquiv_homologyMap_shiftedModuleComplexMap
    (f : DGRightModuleHom hM hN) (p n : ℤ)
    (c : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology n) :
    shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hN p n
        ((HomologicalComplex.homologyMap (shiftedModuleComplexMap hM hN f p) n).hom c) =
      f.cohomologyGradingMap (n + p)
        (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p n c) := by
  obtain ⟨α, hα, rfl⟩ := (shiftedModuleComplex.{uR, uA, uM, uP} hM
    p).exists_homologyπ_moduleCatCyclesMk_eq (n + 1) (by simp) c
  refine Subtype.ext ?_
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
    shiftedModuleComplexHomologyEquiv_homologyπ, DGRightModuleHom.coe_cohomologyGradingMap_apply,
    shiftedModuleComplexHomologyEquiv_homologyπ, DGRightModuleHom.cohomologyMap_mk]
  congr 1
  ext
  rw [shiftedModuleComplexXEquiv_shiftedModuleComplexMap_f, DGRightModuleHom.cyclesMap_apply_coe]

/-- `shiftedModuleComplexHomologyEquiv_homologyMap_shiftedModuleComplexMap` in degree `k - p`, for
the identifications `shiftedModuleComplexHomologySubEquiv` with `H^k(ℳ)` and `H^k(𝒩)`. -/
@[simp]
theorem shiftedModuleComplexHomologySubEquiv_homologyMap_shiftedModuleComplexMap
    (f : DGRightModuleHom hM hN) (p k : ℤ)
    (c : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology (k - p)) :
    shiftedModuleComplexHomologySubEquiv.{uR, uA, uM, uP} hN p k
        ((HomologicalComplex.homologyMap (shiftedModuleComplexMap hM hN f p) (k - p)).hom c) =
      f.cohomologyGradingMap k (shiftedModuleComplexHomologySubEquiv.{uR, uA, uM, uP} hM p k c) :=
  Subtype.ext <| by simp

end Map

end TauCeti
