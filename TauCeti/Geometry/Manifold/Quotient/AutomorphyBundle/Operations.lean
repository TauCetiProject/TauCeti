/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Geometry.Manifold.Quotient.AutomorphyBundle.Picard
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Dual
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.ExteriorPower
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Tensor
import TauCeti.Geometry.Manifold.ContMDiff.Kronecker
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Operations and exactness for automorphy bundles

For a `C^n` quotient covering `p : E → X` with deck group `G`, this file develops:

* factor operations `tensor`, `dual`, and `det` on
  `AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ` and their preservation of `C^n` regularity;
* canonical `C^n` bundle isomorphisms identifying the tensor product, dual, and determinant of
  automorphy bundles with the automorphy bundles of those factors;
* fibrewise exactness descent: injectivity, surjectivity, and exactness (`range = ker`) of bundle
  morphisms match the corresponding pointwise conditions on equivariant operator families upstairs.
-/

public section

open Bundle CategoryTheory Set Topology
open TauCeti (ContMDiffFiniteRankBundleCore FiniteRankBundleCore)
open TauCeti.AutomorphicBundles (AutomorphyFactor)
open scoped Manifold ContDiff MonoidalCategory

private theorem clm_unit_mul_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    (u : ((Fin m → 𝕜) →L[𝕜] Fin m → 𝕜)ˣ) :
    u.val.comp u⁻¹.val = ContinuousLinearMap.id 𝕜 (Fin m → 𝕜) := Units.mul_inv u

private theorem clm_unit_inv_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    (u : ((Fin m → 𝕜) →L[𝕜] Fin m → 𝕜)ˣ) :
    u⁻¹.val.comp u.val = ContinuousLinearMap.id 𝕜 (Fin m → 𝕜) := Units.inv_mul u

private theorem rankCongr_eq_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m n : ℕ}
    (h : m = n) (f : (Fin m → 𝕜) →L[𝕜] Fin m → 𝕜) (g : (Fin n → 𝕜) →L[𝕜] Fin n → 𝕜)
    (hfg : HEq f g) :
    (FiniteRankBundleCore.rankCongr 𝕜 h : (Fin m → 𝕜) →L[𝕜] Fin n → 𝕜).comp f =
      g.comp (FiniteRankBundleCore.rankCongr 𝕜 h : (Fin m → 𝕜) →L[𝕜] Fin n → 𝕜) := by
  subst h; cases hfg
  have hv : ∀ v : Fin m → 𝕜, FiniteRankBundleCore.rankCongr 𝕜 (rfl : m = m) v = v :=
    fun v ↦ funext fun i ↦ by simp [FiniteRankBundleCore.rankCongr_apply]
  ext v k; simp [hv]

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
          clm_unit_mul_inv, clm_unit_mul_inv, ContinuousLinearMap.id_kronecker_id,
          ContinuousLinearMap.one_def]
      inv_val := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.kronecker_comp_kronecker,
          clm_unit_inv_mul, clm_unit_inv_mul, ContinuousLinearMap.id_kronecker_id,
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
          clm_unit_mul_inv, ContinuousLinearMap.piTranspose_id, ContinuousLinearMap.one_def]
      inv_val := by
        rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.piTranspose_comp,
          clm_unit_inv_mul, ContinuousLinearMap.piTranspose_id, ContinuousLinearMap.one_def] }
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

theorem contMDiff_tensor {r s : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (Fin (r * s) → 𝕜) →L[𝕜] Fin (r * s) → 𝕜) n
      fun y ↦ (J.tensor K g y).val :=
  fun g ↦ (hJ g).clm_kronecker (hK g)

theorem contMDiff_dual [CompleteSpace 𝕜] {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J.dual g y).val := fun g ↦
  ((ContinuousLinearMap.piTransposeL 𝕜 (Fin r) (Fin r)).contMDiff.comp (hJ g).units_inv_pi).congr
    fun _ ↦ by simp only [Function.comp_apply, ContinuousLinearMap.piTransposeL_apply, dual_val]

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
      fun i j x _ _ ↦ rankCongr_eq_comp _ _ _ (by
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
      fun i j x hi hj ↦ rankCongr_eq_comp _ _ _ (by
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

section Exactness

variable {r s t : ℕ}
  (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
  (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
  (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
  (hK : ∀ g, Continuous fun y ↦ (K g y).val)
  (L : AutomorphyFactor G E ((Fin t → 𝕜) →L[𝕜] Fin t → 𝕜)ˣ)
  (hL : ∀ g, Continuous fun y ↦ (L g y).val)

private theorem unit_bijective {m : ℕ} (u : ((Fin m → 𝕜) →L[𝕜] Fin m → 𝕜)ˣ) :
    Function.Bijective u.val :=
  ⟨Function.LeftInverse.injective (g := u⁻¹.val) fun v ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        DFunLike.congr_fun (clm_unit_inv_mul u) v,
   Function.RightInverse.surjective (g := u⁻¹.val) fun v ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        DFunLike.congr_fun (clm_unit_mul_inv u) v⟩

private theorem deckChange_unit_inv (y : E) :
    K (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y =
      (K (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y)))⁻¹ := by
  have h := K.map_inv_smul (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y
  rw [hp.deckChange_surjInv_right_smul_self y, ← hp.deckChange_symm] at h
  rw [h, inv_inv]

/-- A morphism of automorphy bundles is fibrewise injective iff its equivariant operator family is
pointwise injective. -/
theorem injective_fiberMap_iff_automorphyHomEquiv
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) :
    (∀ x, Function.Injective (a.fiberMap x)) ↔
      ∀ y, Function.Injective ((hp.automorphyHomEquiv J hJ K hK a).val y) :=
  ⟨fun h y ↦ by
      rw [hp.automorphyHomEquiv_apply]
      exact (unit_bijective (K _ _)).1.comp ((h (p y)).comp (unit_bijective (J _ _)).1),
   fun h x ↦ hp.automorphyHomEquiv_apply_fiberMap J hJ K hK a x ▸ h _⟩

/-- A morphism of automorphy bundles is fibrewise surjective iff its equivariant operator family is
pointwise surjective. -/
theorem surjective_fiberMap_iff_automorphyHomEquiv
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) :
    (∀ x, Function.Surjective (a.fiberMap x)) ↔
      ∀ y, Function.Surjective ((hp.automorphyHomEquiv J hJ K hK a).val y) :=
  ⟨fun h y ↦ by
      rw [hp.automorphyHomEquiv_apply]
      exact (unit_bijective (K _ _)).2.comp ((h (p y)).comp (unit_bijective (J _ _)).2),
   fun h x ↦ hp.automorphyHomEquiv_apply_fiberMap J hJ K hK a x ▸ h _⟩

/-- Exactness `range = ker` of a composable pair of automorphy bundle morphisms is equivalent to
pointwise exactness of their equivariant operator families. -/
theorem range_fiberMap_eq_ker_iff_automorphyHomEquiv
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK)
    (b : hp.automorphyFiniteRankCore K hK ⟶ hp.automorphyFiniteRankCore L hL) :
    (∀ x, LinearMap.range (a.fiberMap x).toLinearMap =
        LinearMap.ker (b.fiberMap x).toLinearMap) ↔
      ∀ y, LinearMap.range ((hp.automorphyHomEquiv J hJ K hK a).val y).toLinearMap =
        LinearMap.ker ((hp.automorphyHomEquiv K hK L hL b).val y).toLinearMap := by
  refine ⟨fun h y ↦ ?_, fun h x ↦ by
    rw [← hp.automorphyHomEquiv_apply_fiberMap J hJ K hK a x,
      ← hp.automorphyHomEquiv_apply_fiberMap K hK L hL b x]
    exact h _⟩
  let uJ := J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y
  let uK := K (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
    (Function.surjInv hp.surjective (p y))
  let uL := L (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
    (Function.surjInv hp.surjective (p y))
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    hp.automorphyHomEquiv_apply, ContinuousLinearMap.comp_apply, hp.deckChange_unit_inv K y]
  constructor
  · rintro ⟨w, hw⟩
    have hm : b.fiberMap (p y) (a.fiberMap (p y) (uJ.val w)) = 0 := by
      have hmem : a.fiberMap (p y) (uJ.val w) ∈ LinearMap.range (a.fiberMap (p y)).toLinearMap :=
        ⟨uJ.val w, rfl⟩
      rw [h (p y)] at hmem; exact hmem
    have hK1 : uK⁻¹.val (uK.val (a.fiberMap (p y) (uJ.val w))) = a.fiberMap (p y) (uJ.val w) :=
      DFunLike.congr_fun (clm_unit_inv_mul uK) (a.fiberMap (p y) (uJ.val w))
    rw [← hw, hK1, hm, map_zero]
  · intro hv
    obtain ⟨w, hw⟩ : uK⁻¹.val v ∈ LinearMap.range (a.fiberMap (p y)).toLinearMap :=
      (h (p y)).symm ▸ (unit_bijective uL).1 (by simpa using hv)
    refine ⟨uJ⁻¹.val w, ?_⟩
    have hJ1 : uJ.val (uJ⁻¹.val w) = w := DFunLike.congr_fun (clm_unit_mul_inv uJ) w
    have hK1 : uK.val (uK⁻¹.val v) = v := DFunLike.congr_fun (clm_unit_mul_inv uK) v
    rw [hJ1, show a.fiberMap (p y) w = uK⁻¹.val v from hw, hK1]

end Exactness

end IsQuotientCoveringMap
