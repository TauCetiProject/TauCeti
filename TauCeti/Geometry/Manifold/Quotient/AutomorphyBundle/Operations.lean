/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.GroupAction.AutomorphyFactor
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Geometry.Manifold.Quotient.AutomorphyBundle.Picard
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Dual
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.ExteriorPower
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Tensor
import TauCeti.Geometry.Manifold.ContMDiff.Kronecker
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Operations for automorphy bundles

For a `C^n` quotient covering `p : E → X` with deck group `G`, this file develops:

* factor operations `tensor`, `dual`, and `det` on
  `AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ` and their preservation of `C^n` regularity;
* canonical `C^n` bundle isomorphisms identifying the tensor product, dual, and determinant of
  automorphy bundles with the automorphy bundles of those factors.
-/

public section

open Bundle CategoryTheory Set Topology
open TauCeti (ContMDiffFiniteRankBundleCore FiniteRankBundleCore)
open TauCeti.AutomorphicBundles (AutomorphyFactor)
open scoped Manifold ContDiff MonoidalCategory

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

variable {G E 𝕜 : Type*} [Monoid G] [MulAction G E] [NontriviallyNormedField 𝕜]

/-- Kronecker product of two matrix automorphy factors. -/
noncomputable def tensor {r s : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ) :
    AutomorphyFactor G E ((Fin (r * s) → 𝕜) →L[𝕜] Fin (r * s) → 𝕜)ˣ where
  toFun g y :=
    { val := (J g y).val.kronecker (K g y).val
      inv := (J g y)⁻¹.val.kronecker (K g y)⁻¹.val
      val_inv := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.kronecker_comp_kronecker,
          ← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def,
          ← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_kronecker_id,
          ContinuousLinearMap.one_def]
      inv_val := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.kronecker_comp_kronecker,
          ← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def,
          ← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_kronecker_id,
          ContinuousLinearMap.one_def] }
  map_one' y := Units.ext (by
    simp [ContinuousLinearMap.one_def, ContinuousLinearMap.id_kronecker_id])
  map_mul' g h y := Units.ext (by
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.kronecker_comp_kronecker])

@[simp] theorem tensor_val {r s : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ) (g : G) (y : E) :
    (J.tensor K g y).val = (J g y).val.kronecker (K g y).val := (rfl)

/-- Contragredient (inverse-transpose) of a matrix automorphy factor. -/
noncomputable def dual [CompleteSpace 𝕜] {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ) :
    AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ where
  toFun g y :=
    { val := (J g y)⁻¹.val.piTranspose
      inv := (J g y).val.piTranspose
      val_inv := by
        rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.piTranspose_comp,
          ← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def,
          ContinuousLinearMap.piTranspose_id]
      inv_val := by
        rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.piTranspose_comp,
          ← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def,
          ContinuousLinearMap.piTranspose_id] }
  map_one' y := Units.ext <| by simp [ContinuousLinearMap.one_def]
  map_mul' g h y := Units.ext <| by
    simp only [AutomorphyFactor.map_mul, mul_inv_rev, Units.val_mul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.piTranspose_comp]

@[simp] theorem dual_val [CompleteSpace 𝕜] {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ) (g : G) (y : E) :
    (J.dual g y).val = (J g y)⁻¹.val.piTranspose := (rfl)

private noncomputable def detHom {r : ℕ} :
    ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) →* ((Fin 1 → 𝕜) →L[𝕜] Fin 1 → 𝕜) where
  toFun f := LinearMap.det (f : (Fin r → 𝕜) →ₗ[𝕜] Fin r → 𝕜) •
    ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜)
  map_one' := by simp [ContinuousLinearMap.one_def]
  map_mul' f g := by simp [ContinuousLinearMap.mul_def, LinearMap.det_comp, smul_smul, mul_comm]

/-- Determinant (rank-one) automorphy factor of a matrix automorphy factor. -/
noncomputable def det {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ) :
    AutomorphyFactor G E ((Fin 1 → 𝕜) →L[𝕜] Fin 1 → 𝕜)ˣ where
  toFun g y :=
    { val := detHom (J g y).val
      inv := detHom (J g y)⁻¹.val
      val_inv := by rw [← map_mul, Units.mul_inv, map_one]
      inv_val := by rw [← map_mul, Units.inv_mul, map_one] }
  map_one' y := Units.ext <| by simp
  map_mul' g h y := Units.ext <| by simp [map_mul]

@[simp] theorem det_val {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ) (g : G) (y : E) :
    (J.det g y).val = LinearMap.det ((J g y).val : (Fin r → 𝕜) →ₗ[𝕜] Fin r → 𝕜) •
      ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) := (rfl)

section Regularity

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE} [TopologicalSpace E] [ChartedSpace HE E] {n : ℕ∞ω}

/-- Taking tensor products preserves componentwise `C^n` regularity. -/
theorem contMDiff_tensor {r s : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (Fin (r * s) → 𝕜) →L[𝕜] Fin (r * s) → 𝕜) n
      fun y ↦ (J.tensor K g y).val :=
  fun g ↦ (hJ g).clm_kronecker (hK g)

/-- Taking duals preserves componentwise `C^n` regularity. -/
theorem contMDiff_dual [CompleteSpace 𝕜] {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J.dual g y).val := fun g ↦
  ((ContinuousLinearMap.piTransposeL 𝕜 (Fin r) (Fin r)).contMDiff.comp (hJ g).units_inv_pi).congr
    fun _ ↦ by simp only [Function.comp_apply, ContinuousLinearMap.piTransposeL_apply, dual_val]

/-- Taking determinants preserves componentwise `C^n` regularity. -/
theorem contMDiff_det [CompleteSpace 𝕜] {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (Fin 1 → 𝕜) →L[𝕜] Fin 1 → 𝕜) n fun y ↦ (J.det g y).val :=
  fun g ↦ (ContinuousLinearMap.contDiff_det.contMDiff.comp (hJ g)).smul
    (contMDiff_const (c := ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜)))

end Regularity

end TauCeti.AutomorphicBundles.AutomorphyFactor

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G) {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Operations

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HE E] [ChartedSpace HB X] {n : ℕ∞ω}
  (hp_diff : IsLocalDiffeomorph IE IB n p)

/-- The tensor product of two `C^n` automorphy bundles is canonically isomorphic to the automorphy
bundle of the Kronecker product factor. -/
noncomputable def automorphyContMDiffCoreTensorIso {r s : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val) :
    (hp.automorphyContMDiffCore IB n J hp_diff hJ) ⊗
        (hp.automorphyContMDiffCore IB n K hp_diff hK) ≅
      hp.automorphyContMDiffCore IB n (J.tensor K) hp_diff (J.contMDiff_tensor K hJ hK) :=
  let hC1 := fun g ↦ (hJ g).continuous; let hC2 := fun g ↦ (hK g).continuous
  letI := hp.isContMDiff_automorphyFiniteRankCore J hp_diff hJ
  letI := hp.isContMDiff_automorphyFiniteRankCore K hp_diff hK
  let A : ContMDiffFiniteRankBundleCore IB n X :=
    ⟨(hp.automorphyFiniteRankCore J hC1) ⊗ (hp.automorphyFiniteRankCore K hC2), inferInstance⟩
  eqToIso (ContMDiffFiniteRankBundleCore.ext
      (ContMDiffFiniteRankBundleCore.tensorObj_toCore _ _)) ≪≫
    ContMDiffFiniteRankBundleCore.constIso (A := A)
      (fun i ↦ by
        rw [VectorBundleCore.baseSet_at, FiniteRankBundleCore.localTriv_baseSet_tensorObj]
        simp only [toCore_automorphyContMDiffCore, hp.automorphyFiniteRankCore_baseSet, inter_self])
      (FiniteRankBundleCore.rankCongr 𝕜 (by simp [A, toCore_automorphyContMDiffCore]))
      fun i j x _ _ ↦
        FiniteRankBundleCore.rankCongr_comp_eq_comp_rankCongr_of_heq _ _ _ (by
        simp only [A, toCore_automorphyContMDiffCore, FiniteRankBundleCore.coordChange_tensorObj,
          hp.automorphyFiniteRankCore_coordChange, AutomorphyFactor.tensor_val]; rfl)

/-- The dual of a `C^n` automorphy bundle is canonically isomorphic to the automorphy bundle of the
contragredient factor. -/
noncomputable def automorphyContMDiffCoreDualIso [CompleteSpace 𝕜] {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    (hp.automorphyContMDiffCore IB n J hp_diff hJ).dual ≅
      hp.automorphyContMDiffCore IB n J.dual hp_diff (J.contMDiff_dual hJ) :=
  let hC := fun g ↦ (hJ g).continuous
  letI := hp.isContMDiff_automorphyFiniteRankCore J hp_diff hJ
  let A : ContMDiffFiniteRankBundleCore IB n X :=
    ⟨(hp.automorphyFiniteRankCore J hC).dual, inferInstance⟩
  eqToIso (ContMDiffFiniteRankBundleCore.ext (ContMDiffFiniteRankBundleCore.toCore_dual _)) ≪≫
    ContMDiffFiniteRankBundleCore.constIso (A := A)
      (fun i ↦ by
        rw [VectorBundleCore.baseSet_at, FiniteRankBundleCore.localTriv_baseSet_dual]
        simp only [toCore_automorphyContMDiffCore, hp.automorphyFiniteRankCore_baseSet])
      (FiniteRankBundleCore.rankCongr 𝕜 (by simp [A, toCore_automorphyContMDiffCore]))
      fun i j x hi hj ↦
        FiniteRankBundleCore.rankCongr_comp_eq_comp_rankCongr_of_heq _ _ _ (by
        let e := Function.surjInv hp.surjective
        rw [VectorBundleCore.baseSet_at, FiniteRankBundleCore.localTriv_baseSet_dual,
          hp.automorphyFiniteRankCore_baseSet] at hi hj
        simp only [A, toCore_automorphyContMDiffCore, FiniteRankBundleCore.coordChange_dual,
          hp.automorphyFiniteRankCore_coordChange, AutomorphyFactor.dual_val]
        rw [hp.deckChange_symm (e i) (e j) x, ← hp.deckChange_smul_localInverseAt ⟨hi, hj⟩,
          J.map_inv_smul]; rfl)

/-- The determinant line of a `C^n` automorphy bundle is canonically isomorphic to the automorphy
bundle of the determinant factor. -/
noncomputable def automorphyContMDiffCoreDetIso [CompleteSpace 𝕜] {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    (⟨(hp.automorphyContMDiffCore IB n J hp_diff hJ).toCore.det, inferInstance⟩ :
        ContMDiffFiniteRankBundleCore IB n X) ≅
      hp.automorphyContMDiffCore IB n J.det hp_diff (J.contMDiff_det hJ) :=
  ContMDiffFiniteRankBundleCore.constIso
    (fun i ↦ by
      rw [VectorBundleCore.baseSet_at, FiniteRankBundleCore.localTriv_baseSet_det]
      simp only [toCore_automorphyContMDiffCore, hp.automorphyFiniteRankCore_baseSet])
    (FiniteRankBundleCore.rankCongr 𝕜 (by simp [toCore_automorphyContMDiffCore]))
    fun i j x _ _ ↦ ContinuousLinearMap.ext fun v ↦ by
      ext k
      simp [FiniteRankBundleCore.coordChange_det, toCore_automorphyContMDiffCore,
        AutomorphyFactor.det_val, FiniteRankBundleCore.rankCongr_apply]

end Operations

end IsQuotientCoveringMap
