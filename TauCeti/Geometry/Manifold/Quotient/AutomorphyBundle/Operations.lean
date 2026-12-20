/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.AutomorphyFactor
public import TauCeti.Geometry.Manifold.Quotient.AutomorphyBundle.Picard
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Dual
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.ExteriorPower
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Tensor

/-!
# Operations for automorphy bundles

For a `C^n` quotient covering `p : E → X` with deck group `G`, this file constructs
canonical `C^n` bundle isomorphisms identifying the tensor product, dual, and determinant of
automorphy bundles with the bundles of the corresponding factors.
-/

public section

open Bundle CategoryTheory Set Topology
open TauCeti (ContMDiffFiniteRankBundleCore FiniteRankBundleCore)
open TauCeti.AutomorphicBundles (AutomorphyFactor)
open scoped Manifold ContDiff MonoidalCategory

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
          hp.automorphyFiniteRankCore_coordChange, AutomorphyFactor.tensor_val]
        -- The two ranks reduce to the same product inside the heterogeneous equality.
        rfl)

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
          J.map_inv_smul]
        -- The dual and the original core have definitionally equal rank.
        rfl)

/-- The determinant line of a `C^n` automorphy bundle is canonically isomorphic to the automorphy
bundle of the determinant factor. -/
noncomputable def automorphyContMDiffCoreDetIso {r : ℕ}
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

/-- The forward fibre map of the tensor comparison transports the coordinate index. -/
@[simp] theorem automorphyContMDiffCoreTensorIso_hom_fiberMap {r s : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val)
    (x : X) :
    (hp.automorphyContMDiffCoreTensorIso hp_diff J K hJ hK).hom.toHom.fiberMap x =
      ContinuousLinearEquiv.toContinuousLinearMap
        (FiniteRankBundleCore.rankCongr 𝕜 (by simp [toCore_automorphyContMDiffCore])) := by
  ext v i
  simp only [automorphyContMDiffCoreTensorIso, Iso.trans_hom, eqToIso.hom,
    ContMDiffFiniteRankBundleCore.comp_toHom, ContMDiffFiniteRankBundleCore.eqToHom_toHom,
    FiniteRankBundleCore.fiberMap_comp, ContinuousLinearMap.comp_apply,
    FiniteRankBundleCore.fiberMap_eqToHom_apply, Fin.cast_cast,
    ContMDiffFiniteRankBundleCore.constIso_hom_toHom,
    FiniteRankBundleCore.fiberMap_constIso_hom, ContinuousLinearEquiv.coe_coe,
    FiniteRankBundleCore.rankCongr_apply]

/-- The inverse fibre map of the tensor comparison transports the coordinate index. -/
@[simp] theorem automorphyContMDiffCoreTensorIso_inv_fiberMap {r s : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val)
    (x : X) :
    (hp.automorphyContMDiffCoreTensorIso hp_diff J K hJ hK).inv.toHom.fiberMap x =
      ContinuousLinearEquiv.toContinuousLinearMap
        (FiniteRankBundleCore.rankCongr 𝕜 (by simp [toCore_automorphyContMDiffCore])) := by
  ext v i
  simp only [automorphyContMDiffCoreTensorIso, Iso.trans_inv, eqToIso.inv,
    ContMDiffFiniteRankBundleCore.comp_toHom, ContMDiffFiniteRankBundleCore.eqToHom_toHom,
    FiniteRankBundleCore.fiberMap_comp, ContinuousLinearMap.comp_apply,
    FiniteRankBundleCore.fiberMap_eqToHom_apply, Fin.cast_cast,
    ContMDiffFiniteRankBundleCore.constIso_inv_toHom,
    FiniteRankBundleCore.fiberMap_constIso_inv, ContinuousLinearEquiv.coe_coe,
    FiniteRankBundleCore.rankCongr_symm, FiniteRankBundleCore.rankCongr_apply]

/-- The forward fibre map of the dual comparison transports the coordinate index. -/
@[simp] theorem automorphyContMDiffCoreDualIso_hom_fiberMap [CompleteSpace 𝕜] {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (x : X) :
    (hp.automorphyContMDiffCoreDualIso hp_diff J hJ).hom.toHom.fiberMap x =
      ContinuousLinearEquiv.toContinuousLinearMap
        (FiniteRankBundleCore.rankCongr 𝕜 (by simp [toCore_automorphyContMDiffCore])) := by
  ext v i
  simp only [automorphyContMDiffCoreDualIso, Iso.trans_hom, eqToIso.hom,
    ContMDiffFiniteRankBundleCore.comp_toHom, ContMDiffFiniteRankBundleCore.eqToHom_toHom,
    FiniteRankBundleCore.fiberMap_comp, ContinuousLinearMap.comp_apply,
    FiniteRankBundleCore.fiberMap_eqToHom_apply, Fin.cast_cast,
    ContMDiffFiniteRankBundleCore.constIso_hom_toHom,
    FiniteRankBundleCore.fiberMap_constIso_hom, ContinuousLinearEquiv.coe_coe,
    FiniteRankBundleCore.rankCongr_apply]

/-- The inverse fibre map of the dual comparison transports the coordinate index. -/
@[simp] theorem automorphyContMDiffCoreDualIso_inv_fiberMap [CompleteSpace 𝕜] {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (x : X) :
    (hp.automorphyContMDiffCoreDualIso hp_diff J hJ).inv.toHom.fiberMap x =
      ContinuousLinearEquiv.toContinuousLinearMap
        (FiniteRankBundleCore.rankCongr 𝕜 (by simp [toCore_automorphyContMDiffCore])) := by
  ext v i
  simp only [automorphyContMDiffCoreDualIso, Iso.trans_inv, eqToIso.inv,
    ContMDiffFiniteRankBundleCore.comp_toHom, ContMDiffFiniteRankBundleCore.eqToHom_toHom,
    FiniteRankBundleCore.fiberMap_comp, ContinuousLinearMap.comp_apply,
    FiniteRankBundleCore.fiberMap_eqToHom_apply, Fin.cast_cast,
    ContMDiffFiniteRankBundleCore.constIso_inv_toHom,
    FiniteRankBundleCore.fiberMap_constIso_inv, ContinuousLinearEquiv.coe_coe,
    FiniteRankBundleCore.rankCongr_symm, FiniteRankBundleCore.rankCongr_apply]

/-- The forward fibre map of the determinant comparison transports the coordinate index. -/
@[simp] theorem automorphyContMDiffCoreDetIso_hom_fiberMap {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (x : X) :
    (hp.automorphyContMDiffCoreDetIso hp_diff J hJ).hom.toHom.fiberMap x =
      ContinuousLinearEquiv.toContinuousLinearMap
        (FiniteRankBundleCore.rankCongr 𝕜 (by simp [toCore_automorphyContMDiffCore])) := by
  ext v i
  simp only [automorphyContMDiffCoreDetIso, ContMDiffFiniteRankBundleCore.constIso_hom_toHom,
    FiniteRankBundleCore.fiberMap_constIso_hom, ContinuousLinearEquiv.coe_coe,
    FiniteRankBundleCore.rankCongr_apply]

/-- The inverse fibre map of the determinant comparison transports the coordinate index. -/
@[simp] theorem automorphyContMDiffCoreDetIso_inv_fiberMap {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (x : X) :
    (hp.automorphyContMDiffCoreDetIso hp_diff J hJ).inv.toHom.fiberMap x =
      ContinuousLinearEquiv.toContinuousLinearMap
        (FiniteRankBundleCore.rankCongr 𝕜 (by simp [toCore_automorphyContMDiffCore])) := by
  ext v i
  simp only [automorphyContMDiffCoreDetIso, ContMDiffFiniteRankBundleCore.constIso_inv_toHom,
    FiniteRankBundleCore.fiberMap_constIso_inv, ContinuousLinearEquiv.coe_coe,
    FiniteRankBundleCore.rankCongr_symm, FiniteRankBundleCore.rankCongr_apply]

end Operations

end IsQuotientCoveringMap
