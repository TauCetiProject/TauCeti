/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Dual
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.FiniteRank
public import TauCeti.Geometry.Manifold.VectorBundle.Determinant
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Determinant
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.VectorBundle.Dual

/-!
# Determinant of the cotangent core and comparison with the canonical line bundle

Develops `(cotangentCore I b M).det` on a `C¹` manifold `M` modelled on `I : ModelWithCorners 𝕜 E H`
over a complete field `𝕜`:
* rank-generic cotangent determinant (`coordChange_cotangentCore_det`,
  `isContMDiff_cotangentCore_det`, `tangentDualDetCotangentDetIso`, `cotangentDetChangeBasisIso`,
  `cotangentDetChangeBasisDiffeomorph`);
* comparison with `CanonicalBundle I M` (`canonicalCore`, `cotangentDetCanonicalCoreIso`,
  `cotangentDetCanonicalFiberEquiv`, `cotangentDetCanonicalDiffeomorph`);
* basis-independent comparison (`cotangentDetBundleCanonicalEquiv`,
  `cotangentDetBundleCanonicalDiffeomorph`).

## References
* D. Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, §2.2.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Ch. 1, §1.
-/

public section

open Bundle CategoryTheory Module Set VectorBundleCore
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]

/-! ### Rank-generic determinant of the cotangent core -/
section CotangentDeterminant
variable {r : ℕ} {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- On a `C^(k+1)` manifold, `(cotangentCore I b M).det` is a `C^k` line core. -/
theorem isContMDiff_cotangentCore_det (b : Basis (Fin r) 𝕜 E) {k : ℕ∞ω} [IsManifold I (k + 1) M] :
    haveI : IsManifold I 1 M := .of_le (n := k + 1) le_add_self
    (cotangentCore I b M).det.core.IsContMDiff I k := by
  have : IsManifold I 1 M := .of_le (n := k + 1) le_add_self
  have := isContMDiff_cotangentCore (I := I) (M := M) (k := k) b
  infer_instance

variable [IsManifold I 1 M]

/-- On a chart overlap, `(cotangentCore I b M).det` scales by `LinearMap.det (tangentCoordChange
I x₁ x₀ x)`. -/
theorem coordChange_cotangentCore_det (b : Basis (Fin r) 𝕜 E) {x₀ x₁ x : M}
    (hx₀ : x ∈ (chartAt H x₀).source) (hx₁ : x ∈ (chartAt H x₁).source) :
    (cotangentCore I b M).det.core.coordChange x₀ x₁ x =
      LinearMap.det (tangentCoordChange I x₁ x₀ x : E →ₗ[𝕜] E) •
        ContinuousLinearMap.id 𝕜 (Fin (cotangentCore I b M).det.rank → 𝕜) := by
  rw [FiniteRankBundleCore.coordChange_det, coordChange_cotangentCore b hx₀ hx₁]
  exact congrArg (· • ContinuousLinearMap.id 𝕜 _)
    ((ContinuousLinearMap.det_piTranspose _).trans (ContinuousLinearMap.det_conj _ b.equivFunL))

/-- Isomorphism `(tangentCore I b M).dual.det ≅ (cotangentCore I b M).det`. -/
noncomputable def tangentDualDetCotangentDetIso (I : ModelWithCorners 𝕜 E H)
    (b : Basis (Fin r) 𝕜 E) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] : (tangentCore I b M).dual.det ≅ (cotangentCore I b M).det :=
  FiniteRankBundleCore.detIso r (tangentDualCotangentIso I b M)
    ((FiniteRankBundleCore.rank_dual _).trans (rank_tangentCore b)) (rank_cotangentCore b)

/-- `(tangentDualDetCotangentDetIso I b M).hom` preserves determinant scalar coordinates. -/
theorem detScalarEquiv_fiberMap_tangentDualDetCotangentDetIso_hom (b : Basis (Fin r) 𝕜 E)
    (x : M) (u : Fin (tangentCore I b M).dual.det.rank → 𝕜) :
    FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M)
        ((tangentDualDetCotangentDetIso I b M).hom.fiberMap x u) =
      FiniteRankBundleCore.detScalarEquiv (tangentCore I b M).dual u := by
  rw [tangentDualDetCotangentDetIso, FiniteRankBundleCore.detIso_hom,
    FiniteRankBundleCore.detScalarEquiv_fiberMap_detMap]
  have hnorm := FiniteRankBundleCore.normalizedFiberMap_eq_of_heq
    (tangentDualCotangentIso I b M).hom
    ((FiniteRankBundleCore.rank_dual _).trans (rank_tangentCore b))
    (rank_cotangentCore b) x _ (heq_of_eq (fiberMap_tangentDualCotangentIso_hom b x))
  rw [hnorm, ContinuousLinearMap.det_id, one_mul]

/-- `(tangentDualDetCotangentDetIso I b M).inv` preserves determinant scalar coordinates. -/
theorem detScalarEquiv_fiberMap_tangentDualDetCotangentDetIso_inv (b : Basis (Fin r) 𝕜 E)
    (x : M) (u : Fin (cotangentCore I b M).det.rank → 𝕜) :
    FiniteRankBundleCore.detScalarEquiv (tangentCore I b M).dual
        ((tangentDualDetCotangentDetIso I b M).inv.fiberMap x u) =
      FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M) u := by
  rw [← detScalarEquiv_fiberMap_tangentDualDetCotangentDetIso_hom b x _,
    Iso.fiberMap_inv_hom_id_apply]

/-- Change-of-basis isomorphism `(cotangentCore I b₁ M).det ≅ (cotangentCore I b₂ M).det`. -/
noncomputable def cotangentDetChangeBasisIso (I : ModelWithCorners 𝕜 E H)
    (b₁ b₂ : Basis (Fin r) 𝕜 E) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] : (cotangentCore I b₁ M).det ≅ (cotangentCore I b₂ M).det :=
  FiniteRankBundleCore.detIso r (FiniteRankBundleCore.ofLinearEquivChangeIso
    b₁.equivFunL.dualCoords b₂.equivFunL.dualCoords (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜))
    (rank_cotangentCore b₁) (rank_cotangentCore b₂)

/-- Changing from a model basis to itself is the identity on `(cotangentCore I b M).det`. -/
@[simp] theorem cotangentDetChangeBasisIso_self (b : Basis (Fin r) 𝕜 E) :
    cotangentDetChangeBasisIso I b b M = Iso.refl (cotangentCore I b M).det :=
  (congrArg (fun e : cotangentCore I b M ≅ _ ↦ FiniteRankBundleCore.detIso r e _ _)
    (FiniteRankBundleCore.ofLinearEquivChangeIso_self b.equivFunL.dualCoords _)).trans
    (FiniteRankBundleCore.detIso_refl r _ (rank_cotangentCore b))
/-- Inverting `cotangentDetChangeBasisIso` reverses the two bases. -/
@[simp] theorem cotangentDetChangeBasisIso_symm (b₁ b₂ : Basis (Fin r) 𝕜 E) :
    (cotangentDetChangeBasisIso I b₁ b₂ M).symm = cotangentDetChangeBasisIso I b₂ b₁ M :=
  (FiniteRankBundleCore.detIso_symm r _ (rank_cotangentCore b₁) (rank_cotangentCore b₂)).trans
    (congrArg (fun e : cotangentCore I b₂ M ≅ _ ↦ FiniteRankBundleCore.detIso r e _ _)
      (FiniteRankBundleCore.ofLinearEquivChangeIso_symm
        b₁.equivFunL.dualCoords b₂.equivFunL.dualCoords _))
/-- Composing two `cotangentDetChangeBasisIso` yields the direct isomorphism. -/
@[simp] theorem cotangentDetChangeBasisIso_trans (b₁ b₂ b₃ : Basis (Fin r) 𝕜 E) :
    (cotangentDetChangeBasisIso I b₁ b₂ M).trans (cotangentDetChangeBasisIso I b₂ b₃ M) =
      cotangentDetChangeBasisIso I b₁ b₃ M :=
  (FiniteRankBundleCore.detIso_trans r _ _ _ _ _).trans
    (congrArg (fun e : cotangentCore I b₁ M ≅ _ ↦ FiniteRankBundleCore.detIso r e _ _)
      (FiniteRankBundleCore.ofLinearEquivChangeIso_trans b₁.equivFunL.dualCoords
        b₂.equivFunL.dualCoords b₃.equivFunL.dualCoords _))
/-- Composing the `.hom` morphisms of successive `cotangentDetChangeBasisIso` yields the direct
morphism. -/
@[simp] theorem cotangentDetChangeBasisIso_hom_comp (b₁ b₂ b₃ : Basis (Fin r) 𝕜 E) :
    (cotangentDetChangeBasisIso I b₁ b₂ M).hom ≫ (cotangentDetChangeBasisIso I b₂ b₃ M).hom =
      (cotangentDetChangeBasisIso I b₁ b₃ M).hom :=
  congrArg Iso.hom (cotangentDetChangeBasisIso_trans b₁ b₂ b₃)
/-- Composing the `.inv` morphisms of successive `cotangentDetChangeBasisIso` yields the direct
inverse morphism. -/
@[simp] theorem cotangentDetChangeBasisIso_inv_comp (b₁ b₂ b₃ : Basis (Fin r) 𝕜 E) :
    (cotangentDetChangeBasisIso I b₂ b₃ M).inv ≫ (cotangentDetChangeBasisIso I b₁ b₂ M).inv =
      (cotangentDetChangeBasisIso I b₁ b₃ M).inv := by
  simpa only [← Iso.symm_hom, cotangentDetChangeBasisIso_symm] using
    cotangentDetChangeBasisIso_hom_comp b₃ b₂ b₁
/-- Changing basis from `b₁` to `b₂` scales `(cotangentCore I · M).det` coordinates by
`b₁.det b₂`. -/
theorem detScalarEquiv_fiberMap_cotangentDetChangeBasisIso_hom (b₁ b₂ : Basis (Fin r) 𝕜 E)
    (x : M) (u : Fin (cotangentCore I b₁ M).det.rank → 𝕜) :
    FiniteRankBundleCore.detScalarEquiv (cotangentCore I b₂ M)
        ((cotangentDetChangeBasisIso I b₁ b₂ M).hom.fiberMap x u) =
      b₁.det b₂ * FiniteRankBundleCore.detScalarEquiv (cotangentCore I b₁ M) u :=
  (FiniteRankBundleCore.detScalarEquiv_fiberMap_ofLinearEquivChangeIso_hom
    b₁.equivFunL.dualCoords b₂.equivFunL.dualCoords _ x u).trans
    (congrArg (· * _) (b₁.det_dualCoords_equivFunL_symm_trans b₂))
/-- Inverse change-of-basis from `b₂` to `b₁` scales `(cotangentCore I · M).det` coordinates by
`b₂.det b₁`. -/
theorem detScalarEquiv_fiberMap_cotangentDetChangeBasisIso_inv (b₁ b₂ : Basis (Fin r) 𝕜 E)
    (x : M) (u : Fin (cotangentCore I b₂ M).det.rank → 𝕜) :
    FiniteRankBundleCore.detScalarEquiv (cotangentCore I b₁ M)
        ((cotangentDetChangeBasisIso I b₁ b₂ M).inv.fiberMap x u) =
      b₂.det b₁ * FiniteRankBundleCore.detScalarEquiv (cotangentCore I b₂ M) u :=
  (FiniteRankBundleCore.detScalarEquiv_fiberMap_ofLinearEquivChangeIso_inv
    b₁.equivFunL.dualCoords b₂.equivFunL.dualCoords _ x u).trans
    (congrArg (· * _) (b₂.det_dualCoords_equivFunL_symm_trans b₁))

private theorem contMDiff_totalSpaceMap_cotangentDetChangeBasisIso_hom
    (b₁ b₂ : Basis (Fin r) 𝕜 E) (k : ℕ∞ω) :
    ContMDiff (I.prod 𝓘(𝕜, Fin (cotangentCore I b₁ M).det.rank → 𝕜))
      (I.prod 𝓘(𝕜, Fin (cotangentCore I b₂ M).det.rank → 𝕜)) k
      (cotangentDetChangeBasisIso I b₁ b₂ M).hom.totalSpaceMap := by
  let T := b₁.det b₂ • ((FiniteRankBundleCore.detScalarEquiv
    (cotangentCore I b₂ M)).symm.toContinuousLinearMap.comp
      (FiniteRankBundleCore.detScalarEquiv (cotangentCore I b₁ M)).toContinuousLinearMap)
  refine FiniteRankBundleCore.contMDiff_totalSpaceMap_of_fiberMap_eq
    (cotangentDetChangeBasisIso I b₁ b₂ M).hom T (fun x ↦ by
      ext u : 1; apply (FiniteRankBundleCore.detScalarEquiv (cotangentCore I b₂ M)).injective
      rw [detScalarEquiv_fiberMap_cotangentDetChangeBasisIso_hom]; simp [T]) fun i j x hi hj ↦ ?_
  rw [VectorBundleCore.baseSet_at, FiniteRankBundleCore.localTriv_baseSet_det,
    baseSet_cotangentCore] at hi hj
  rw [coordChange_cotangentCore_det b₁ hi hj, coordChange_cotangentCore_det b₂ hi hj]
  simp [ContinuousLinearMap.smul_comp]

/-- `C^k` diffeomorphism of total spaces upgrading `cotangentDetChangeBasisIso I b₁ b₂ M`. -/
noncomputable def cotangentDetChangeBasisDiffeomorph (I : ModelWithCorners 𝕜 E H)
    (b₁ b₂ : Basis (Fin r) 𝕜 E) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (k : ℕ∞ω) :
    (cotangentCore I b₁ M).det.core.TotalSpace ≃ₘ^k⟮
      I.prod 𝓘(𝕜, Fin (cotangentCore I b₁ M).det.rank → 𝕜),
      I.prod 𝓘(𝕜, Fin (cotangentCore I b₂ M).det.rank → 𝕜)⟯
        (cotangentCore I b₂ M).det.core.TotalSpace :=
  FiniteRankBundleCore.isoToDiffeomorph (cotangentDetChangeBasisIso I b₁ b₂ M)
    (contMDiff_totalSpaceMap_cotangentDetChangeBasisIso_hom b₁ b₂ k)
    (by rw [← Iso.symm_hom, cotangentDetChangeBasisIso_symm]
        exact contMDiff_totalSpaceMap_cotangentDetChangeBasisIso_hom b₂ b₁ k)

@[simp] theorem coe_cotangentDetChangeBasisDiffeomorph (b₁ b₂ : Basis (Fin r) 𝕜 E) (k : ℕ∞ω) :
    ⇑(cotangentDetChangeBasisDiffeomorph I b₁ b₂ M k) =
      (cotangentDetChangeBasisIso I b₁ b₂ M).hom.totalSpaceMap :=
  FiniteRankBundleCore.coe_isoToDiffeomorph _ _ _
theorem coe_cotangentDetChangeBasisDiffeomorph_symm (b₁ b₂ : Basis (Fin r) 𝕜 E) (k : ℕ∞ω) :
    ⇑(cotangentDetChangeBasisDiffeomorph I b₁ b₂ M k).symm =
      (cotangentDetChangeBasisIso I b₁ b₂ M).inv.totalSpaceMap :=
  FiniteRankBundleCore.coe_isoToDiffeomorph_symm _ _ _
/-- Changing from a model basis to itself is the identity diffeomorphism. -/
@[simp] theorem cotangentDetChangeBasisDiffeomorph_self (b : Basis (Fin r) 𝕜 E) (k : ℕ∞ω) :
    cotangentDetChangeBasisDiffeomorph I b b M k =
      Diffeomorph.refl (I.prod 𝓘(𝕜, Fin (cotangentCore I b M).det.rank → 𝕜))
        (cotangentCore I b M).det.core.TotalSpace k :=
  (FiniteRankBundleCore.isoToDiffeomorph_congr (cotangentDetChangeBasisIso_self b) _ _
    (by rw [Iso.refl_hom]; exact CoordinateHom.contMDiff_totalSpaceMap_id _)
    (by rw [Iso.refl_inv]; exact CoordinateHom.contMDiff_totalSpaceMap_id _)).trans
    (FiniteRankBundleCore.isoToDiffeomorph_refl (cotangentCore I b M).det _ _)
/-- Inverting the `C^k` change-of-basis diffeomorphism reverses the two bases. -/
@[simp] theorem cotangentDetChangeBasisDiffeomorph_symm (b₁ b₂ : Basis (Fin r) 𝕜 E) (k : ℕ∞ω) :
    (cotangentDetChangeBasisDiffeomorph I b₁ b₂ M k).symm =
      cotangentDetChangeBasisDiffeomorph I b₂ b₁ M k :=
  (FiniteRankBundleCore.isoToDiffeomorph_symm _ _ _).trans
    (FiniteRankBundleCore.isoToDiffeomorph_congr (cotangentDetChangeBasisIso_symm b₁ b₂) _ _ _ _)
/-- Composing two `C^k` change-of-basis diffeomorphisms yields the direct diffeomorphism. -/
@[simp] theorem cotangentDetChangeBasisDiffeomorph_trans (b₁ b₂ b₃ : Basis (Fin r) 𝕜 E)
    (k : ℕ∞ω) :
    (cotangentDetChangeBasisDiffeomorph I b₁ b₂ M k).trans
        (cotangentDetChangeBasisDiffeomorph I b₂ b₃ M k) =
      cotangentDetChangeBasisDiffeomorph I b₁ b₃ M k :=
  (FiniteRankBundleCore.isoToDiffeomorph_trans _ _ _ _ _ _
    (by rw [cotangentDetChangeBasisIso_trans]
        exact contMDiff_totalSpaceMap_cotangentDetChangeBasisIso_hom b₁ b₃ k)
    (by rw [cotangentDetChangeBasisIso_trans, ← Iso.symm_hom, cotangentDetChangeBasisIso_symm]
        exact contMDiff_totalSpaceMap_cotangentDetChangeBasisIso_hom b₃ b₁ k)).trans
    (FiniteRankBundleCore.isoToDiffeomorph_congr
      (cotangentDetChangeBasisIso_trans b₁ b₂ b₃) _ _ _ _)
end CotangentDeterminant

/-! ### Comparison of `(cotangentCore I b M).det` with `CanonicalBundle I M` -/
section CanonicalComparison
variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The finite-rank line core presenting `CanonicalBundle I M` in `b.canonicalModelCoords`. -/
noncomputable def canonicalCore (I : ModelWithCorners 𝕜 E H) (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :
    FiniteRankBundleCore 𝕜 M :=
  FiniteRankBundleCore.ofLinearEquiv b.canonicalModelCoords (CanonicalBundle I M)
/-- The canonical line core has rank one. -/
@[simp] theorem rank_canonicalCore (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) :
    (canonicalCore I b M).rank = 1 := (rfl)
/-- The chart domain of `canonicalCore I b M` at `x₀` is `(chartAt H x₀).source`. -/
theorem baseSet_canonicalCore (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) (x₀ : M) :
    (canonicalCore I b M).core.baseSet x₀ = (chartAt H x₀).source := by
  rw [canonicalCore, FiniteRankBundleCore.baseSet_ofLinearEquiv]; simp
/-- The base set of `(canonicalCore I b M).core.localTriv x₀` is `(chartAt H x₀).source`. -/
@[simp] theorem localTriv_baseSet_canonicalCore (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) (x₀ : M) :
    ((canonicalCore I b M).core.localTriv x₀).baseSet = (chartAt H x₀).source :=
  baseSet_canonicalCore b x₀
/-- On a chart overlap, `canonicalCore I b M` scales by
`LinearMap.det (tangentCoordChange I x₁ x₀ x)`. -/
theorem coordChange_canonicalCore (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) {x₀ x₁ x : M}
    (hx₀ : x ∈ (chartAt H x₀).source) (hx₁ : x ∈ (chartAt H x₁).source) :
    (canonicalCore I b M).core.coordChange x₀ x₁ x =
      LinearMap.det (tangentCoordChange I x₁ x₀ x : E →ₗ[𝕜] E) •
        ContinuousLinearMap.id 𝕜 (Fin (canonicalCore I b M).rank → 𝕜) := by
  refine (FiniteRankBundleCore.coordChange_ofLinearEquiv b.canonicalModelCoords
    (CanonicalBundle I M) x₀ x₁ x).trans ?_
  ext (u : Fin 1 → 𝕜) (i : Fin 1)
  have hb₀ : x ∈ (trivializationAt (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜)
      (CanonicalBundle I M) x₀).baseSet := by simpa using hx₀
  rw [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.coe_coe,
    Basis.canonicalModelCoords_apply,
    Trivialization.coordChangeL_apply _ _ ⟨hb₀, by simpa using hx₁⟩,
    CanonicalBundle.trivializationAt_apply_snd_basis_eq_det_mul hx₀ hx₁ _ b,
    Trivialization.apply_mk_symm _ hb₀, Basis.canonicalModelCoords_symm_apply]
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, b.continuousDet_apply, b.det_self,
    mul_one]; rfl

private theorem baseSet_cotangentCore_det_eq_canonicalCore
    (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) (x₀ : M) :
    (cotangentCore I b M).det.core.baseSet x₀ = (canonicalCore I b M).core.baseSet x₀ := by
  rw [VectorBundleCore.baseSet_at, FiniteRankBundleCore.localTriv_baseSet_det,
    baseSet_cotangentCore, baseSet_canonicalCore]
private noncomputable def cotangentDetCanonicalCoords (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) :
    (Fin (cotangentCore I b M).det.rank → 𝕜) ≃L[𝕜] (Fin (canonicalCore I b M).rank → 𝕜) :=
  (FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M)).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) 𝕜 𝕜).symm
@[simp] private theorem cotangentDetCanonicalCoords_apply (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    (u : Fin (cotangentCore I b M).det.rank → 𝕜) (i : Fin (canonicalCore I b M).rank) :
    cotangentDetCanonicalCoords (I := I) (M := M) b u i =
      FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M) u := rfl
private theorem coordChange_comp_cotangentDetCanonicalCore
    (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) {x₀ x₁ x : M}
    (hx₀ : x ∈ (cotangentCore I b M).det.core.baseSet x₀)
    (hx₁ : x ∈ (cotangentCore I b M).det.core.baseSet x₁) :
    ((cotangentDetCanonicalCoords (I := I) (M := M) b).toContinuousLinearMap.comp
        ((cotangentCore I b M).det.core.coordChange x₀ x₁ x)) =
      ((canonicalCore I b M).core.coordChange x₀ x₁ x).comp
        (cotangentDetCanonicalCoords (I := I) (M := M) b).toContinuousLinearMap := by
  rw [VectorBundleCore.baseSet_at, FiniteRankBundleCore.localTriv_baseSet_det,
    baseSet_cotangentCore] at hx₀ hx₁
  let e := cotangentDetCanonicalCoords (I := I) (M := M) b; ext u : 1
  exact (congrArg e (DFunLike.congr_fun (coordChange_cotangentCore_det b hx₀ hx₁) u)).trans <|
    (e.map_smul _ u).trans (DFunLike.congr_fun (coordChange_canonicalCore b hx₀ hx₁) (e u)).symm

omit [IsManifold I 1 M] in
/-- On a `C^(k+1)` manifold, `canonicalCore I b M` is a `C^k` line core. -/
theorem isContMDiff_canonicalCore (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) {k : ℕ∞ω}
    [IsManifold I (k + 1) M] :
    haveI : IsManifold I 1 M := .of_le (n := k + 1) le_add_self
    (canonicalCore I b M).core.IsContMDiff I k := by
  have : IsManifold I 1 M := .of_le (n := k + 1) le_add_self
  have := isContMDiff_cotangentCore_det (I := I) (M := M) (k := k) b
  exact FiniteRankBundleCore.isContMDiff_of_constIntertwine
    (baseSet_cotangentCore_det_eq_canonicalCore b)
    (cotangentDetCanonicalCoords (I := I) (M := M) b)
    fun _ _ _ hx₀ hx₁ ↦ coordChange_comp_cotangentDetCanonicalCore b hx₀ hx₁

/-- `C^k` diffeomorphism from `(canonicalCore I b M).core.TotalSpace` to `CanonicalBundle I M`. -/
noncomputable def canonicalCoreTotalSpaceDiffeomorph (I : ModelWithCorners 𝕜 E H)
    (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (k : ℕ∞ω) :
    (canonicalCore I b M).core.TotalSpace ≃ₘ^k⟮
      I.prod 𝓘(𝕜, Fin (canonicalCore I b M).rank → 𝕜),
      I.prod 𝓘(𝕜, E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜)⟯
        TotalSpace (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜) (CanonicalBundle I M) :=
  FiniteRankBundleCore.ofLinearEquivTotalSpaceDiffeomorph b.canonicalModelCoords
    (CanonicalBundle I M) I k
/-- `canonicalCoreTotalSpaceDiffeomorph` scales `coordForm I p.proj b p.proj` by `p.snd 0`. -/
@[simp] theorem canonicalCoreTotalSpaceDiffeomorph_apply (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    (k : ℕ∞ω) (p : (canonicalCore I b M).core.TotalSpace) :
    canonicalCoreTotalSpaceDiffeomorph I b M k p =
      ⟨p.proj, p.snd ⟨0, (rank_canonicalCore (I := I) (M := M) b) ▸ Nat.zero_lt_one⟩ •
        CanonicalBundle.coordForm I p.proj b p.proj⟩ := by
  let F := E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜
  refine (FiniteRankBundleCore.ofLinearEquivTotalSpaceDiffeomorph_apply b.canonicalModelCoords
    (CanonicalBundle I M) (I := I) (n := k) p).trans <|
    congrArg (TotalSpace.mk' F p.proj) <|
      (FiniteRankBundleCore.ofLinearEquivFiberEquiv_apply b.canonicalModelCoords
        (CanonicalBundle I M) p.proj p.snd).trans <|
      (congrArg (VectorBundle.continuousLinearEquivAt 𝕜 F (CanonicalBundle I M) p.proj).symm
        (Basis.canonicalModelCoords_symm_apply b p.snd)).trans ?_
  rw [map_smul, CanonicalBundle.continuousLinearEquivAt_symm_continuousDet]
  exact congrArg (· • CanonicalBundle.coordForm I p.proj b p.proj)
    (congrArg p.snd (Subsingleton.elim (0 : Fin 1) _))
/-- `(canonicalCoreTotalSpaceDiffeomorph I b M k).symm` evaluates `p.snd` on
`(trivializationAt E (TangentSpace I) p.proj).symmL 𝕜 p.proj (b i)`. -/
@[simp] theorem canonicalCoreTotalSpaceDiffeomorph_symm_apply (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    (k : ℕ∞ω) (p : TotalSpace (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜) (CanonicalBundle I M)) :
    (canonicalCoreTotalSpaceDiffeomorph I b M k).symm p =
      ⟨p.proj, fun _ ↦ p.snd fun i ↦
        (trivializationAt E (TangentSpace I) p.proj).symmL 𝕜 p.proj (b i)⟩ := by
  rcases p with ⟨x, η⟩
  refine (FiniteRankBundleCore.ofLinearEquivTotalSpaceDiffeomorph_symm_apply b.canonicalModelCoords
    (CanonicalBundle I M) (I := I) (n := k) ⟨x, η⟩).trans <|
    congrArg (TotalSpace.mk' _ x) <|
      (FiniteRankBundleCore.ofLinearEquivFiberEquiv_symm_apply b.canonicalModelCoords
        (CanonicalBundle I M) x η).trans (funext fun i ↦ ?_)
  exact (Basis.canonicalModelCoords_apply b _ i).trans
    (CanonicalBundle.trivializationAt_apply_snd_basis x η b)

/-- Isomorphism `(cotangentCore I b M).det ≅ canonicalCore I b M` preserving scalar coordinates. -/
noncomputable def cotangentDetCanonicalCoreIso (I : ModelWithCorners 𝕜 E H)
    (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] : (cotangentCore I b M).det ≅ canonicalCore I b M :=
  FiniteRankBundleCore.constIso (fun i ↦ (baseSet_cotangentCore_det_eq_canonicalCore b i).le)
    (cotangentDetCanonicalCoords (I := I) (M := M) b)
    fun _ _ _ hx₀ hx₁ ↦ coordChange_comp_cotangentDetCanonicalCore b hx₀ hx₁
/-- `C^k` diffeomorphism upgrading `cotangentDetCanonicalCoreIso I b M`. -/
noncomputable def cotangentDetCanonicalCoreDiffeomorph (I : ModelWithCorners 𝕜 E H)
    (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (k : ℕ∞ω) :
    (cotangentCore I b M).det.core.TotalSpace ≃ₘ^k⟮
      I.prod 𝓘(𝕜, Fin (cotangentCore I b M).det.rank → 𝕜),
      I.prod 𝓘(𝕜, Fin (canonicalCore I b M).rank → 𝕜)⟯ (canonicalCore I b M).core.TotalSpace :=
  FiniteRankBundleCore.constIsoDiffeomorph (baseSet_cotangentCore_det_eq_canonicalCore b)
    (cotangentDetCanonicalCoords (I := I) (M := M) b)
    fun _ _ _ hx₀ hx₁ ↦ coordChange_comp_cotangentDetCanonicalCore b hx₀ hx₁
@[simp] theorem coe_cotangentDetCanonicalCoreDiffeomorph (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    (k : ℕ∞ω) :
    ⇑(cotangentDetCanonicalCoreDiffeomorph I b M k) =
      (cotangentDetCanonicalCoreIso I b M).hom.totalSpaceMap :=
  FiniteRankBundleCore.coe_constIsoDiffeomorph _ _ _
@[simp] theorem coe_cotangentDetCanonicalCoreDiffeomorph_symm (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    (k : ℕ∞ω) :
    ⇑(cotangentDetCanonicalCoreDiffeomorph I b M k).symm =
      (cotangentDetCanonicalCoreIso I b M).inv.totalSpaceMap :=
  FiniteRankBundleCore.coe_constIsoDiffeomorph_symm _ _ _
/-- Every entry of `(cotangentDetCanonicalCoreIso I b M).hom.fiberMap x u` is `detScalarEquiv u`. -/
@[simp] theorem fiberMap_cotangentDetCanonicalCoreIso_hom_apply
    (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) (x : M)
    (u : Fin (cotangentCore I b M).det.rank → 𝕜) (i : Fin (canonicalCore I b M).rank) :
    (cotangentDetCanonicalCoreIso I b M).hom.fiberMap x u i =
      FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M) u := by
  rw [cotangentDetCanonicalCoreIso, FiniteRankBundleCore.fiberMap_constIso_hom,
    ContinuousLinearEquiv.coe_coe]
  exact cotangentDetCanonicalCoords_apply b u i
/-- Every entry of `(cotangentDetCanonicalCoreIso I b M).inv.fiberMap x w` is `w 0`. -/
@[simp] theorem fiberMap_cotangentDetCanonicalCoreIso_inv_apply
    (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) (x : M)
    (w : Fin (canonicalCore I b M).rank → 𝕜) (i : Fin (cotangentCore I b M).det.rank) :
    (cotangentDetCanonicalCoreIso I b M).inv.fiberMap x w i =
      w ⟨0, (rank_canonicalCore (I := I) (M := M) b) ▸ Nat.zero_lt_one⟩ := by
  rw [cotangentDetCanonicalCoreIso, FiniteRankBundleCore.fiberMap_constIso_inv,
    ContinuousLinearEquiv.coe_coe]
  have hi : i = ⟨0, (cotangentCore I b M).rank_det ▸ Nat.zero_lt_one⟩ :=
    Fin.ext (Nat.lt_one_iff.mp (i.isLt.trans_eq (cotangentCore I b M).rank_det))
  rw [hi, ← FiniteRankBundleCore.detScalarEquiv_apply (cotangentCore I b M)
      ((cotangentDetCanonicalCoords (I := I) (M := M) b).symm w),
    ← cotangentDetCanonicalCoords_apply (I := I) (M := M) b _
      ⟨0, (rank_canonicalCore (I := I) (M := M) b) ▸ Nat.zero_lt_one⟩,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Fibrewise equivalence `(cotangentCore I b M).det.core.Fiber x ≃L[𝕜] CanonicalBundle I M x`.
-/
noncomputable def cotangentDetCanonicalFiberEquiv (I : ModelWithCorners 𝕜 E H)
    (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (x : M) :
    (cotangentCore I b M).det.core.Fiber x ≃L[𝕜] CanonicalBundle I M x :=
  ((FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M)).trans b.topFormEquiv.symm).trans
    (VectorBundle.continuousLinearEquivAt 𝕜 (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜)
      (CanonicalBundle I M) x).symm
/-- `cotangentDetCanonicalFiberEquiv` sends `u` to `detScalarEquiv u • coordForm I x b x`. -/
@[simp] theorem cotangentDetCanonicalFiberEquiv_apply (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    (x : M) (u : Fin (cotangentCore I b M).det.rank → 𝕜) :
    cotangentDetCanonicalFiberEquiv I b M x u =
      FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M) u •
        CanonicalBundle.coordForm I x b x := by
  refine (ContinuousLinearEquiv.trans_apply
    ((FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M)).trans b.topFormEquiv.symm)
    _ u).trans ?_
  rw [ContinuousLinearEquiv.trans_apply, b.topFormEquiv_symm_eq_smul, map_smul,
    CanonicalBundle.continuousLinearEquivAt_symm_continuousDet]
/-- `(cotangentDetCanonicalFiberEquiv I b M x).symm` evaluates `η` on the chart frame `b`. -/
@[simp] theorem cotangentDetCanonicalFiberEquiv_symm_apply (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    (x : M) (η : CanonicalBundle I M x) :
    (cotangentDetCanonicalFiberEquiv I b M x).symm η =
      (FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M)).symm
        (η fun i ↦ (trivializationAt E (TangentSpace I) x).symmL 𝕜 x (b i)) := by
  apply (cotangentDetCanonicalFiberEquiv I b M x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, cotangentDetCanonicalFiberEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply, ← CanonicalBundle.trivializationAt_apply_snd_basis]
  exact CanonicalBundle.eq_smul_coordForm (b := b) (mem_chart_source H x) η

/-- `C^k` diffeomorphism `(cotangentCore I b M).det.core.TotalSpace ≃ₘ^k CanonicalBundle I M`. -/
noncomputable def cotangentDetCanonicalDiffeomorph (I : ModelWithCorners 𝕜 E H)
    (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (k : ℕ∞ω) :
    (cotangentCore I b M).det.core.TotalSpace ≃ₘ^k⟮
      I.prod 𝓘(𝕜, Fin (cotangentCore I b M).det.rank → 𝕜),
      I.prod 𝓘(𝕜, E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜)⟯
        TotalSpace (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜) (CanonicalBundle I M) :=
  (cotangentDetCanonicalCoreDiffeomorph I b M k).trans (canonicalCoreTotalSpaceDiffeomorph I b M k)
/-- On total spaces, `cotangentDetCanonicalDiffeomorph` acts via
`cotangentDetCanonicalFiberEquiv`. -/
@[simp] theorem cotangentDetCanonicalDiffeomorph_apply (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    (k : ℕ∞ω) (p : (cotangentCore I b M).det.core.TotalSpace) :
    cotangentDetCanonicalDiffeomorph I b M k p =
      ⟨p.proj, cotangentDetCanonicalFiberEquiv I b M p.proj p.snd⟩ := by
  rcases p with ⟨x, u⟩
  rw [cotangentDetCanonicalDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    coe_cotangentDetCanonicalCoreDiffeomorph, CoordinateHom.totalSpaceMap_mk,
    canonicalCoreTotalSpaceDiffeomorph_apply]
  exact (congrArg (fun c ↦ TotalSpace.mk' _ x (c • CanonicalBundle.coordForm I x b x))
    (fiberMap_cotangentDetCanonicalCoreIso_hom_apply b x u _)).trans
    (congrArg (TotalSpace.mk' _ x) (cotangentDetCanonicalFiberEquiv_apply b x u).symm)
/-- On total spaces, `(cotangentDetCanonicalDiffeomorph I b M k).symm` acts via
`(cotangentDetCanonicalFiberEquiv I b M p.proj).symm`. -/
@[simp] theorem cotangentDetCanonicalDiffeomorph_symm_apply (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    (k : ℕ∞ω) (p : TotalSpace (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜) (CanonicalBundle I M)) :
    (cotangentDetCanonicalDiffeomorph I b M k).symm p =
      ⟨p.proj, (cotangentDetCanonicalFiberEquiv I b M p.proj).symm p.snd⟩ := by
  rw [cotangentDetCanonicalDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans,
    Function.comp_apply, coe_cotangentDetCanonicalCoreDiffeomorph_symm,
    CoordinateHom.totalSpaceMap_def, canonicalCoreTotalSpaceDiffeomorph_symm_apply,
    cotangentDetCanonicalFiberEquiv_symm_apply]
  exact congrArg (TotalSpace.mk' _ p.proj) <| funext fun i ↦
    (fiberMap_cotangentDetCanonicalCoreIso_inv_apply b p.proj _ i).trans
      (FiniteRankBundleCore.detScalarEquiv_symm_apply (cotangentCore I b M) _ i).symm
/-- Over `x₀`'s chart, `cotangentDetCanonicalFiberEquiv` on `(localTriv x₀).symm x u` equals
`detScalarEquiv u • CanonicalBundle.coordForm I x₀ b x`. -/
theorem cotangentDetCanonicalFiberEquiv_localTriv_symm (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    {x₀ x : M} (hx₀ : x ∈ (chartAt H x₀).source) (u : Fin (cotangentCore I b M).det.rank → 𝕜) :
    cotangentDetCanonicalFiberEquiv I b M x
        (((cotangentCore I b M).det.core.localTriv x₀).symm x u) =
      FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M) u •
        CanonicalBundle.coordForm I x₀ b x := by
  have hb₀ : x ∈ ((cotangentCore I b M).det.core.localTriv x₀).baseSet := by
    rwa [FiniteRankBundleCore.localTriv_baseSet_det, baseSet_cotangentCore]
  rw [((cotangentCore I b M).det.core).localTriv_symm_apply (i := x₀) hb₀,
    (cotangentCore I b M).det.indexAt_eq, cotangentDetCanonicalFiberEquiv_apply,
    coordChange_cotangentCore_det b hx₀ (mem_chart_source H x),
    smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, mul_comm, mul_smul]
  exact congrArg (_ • ·)
    (CanonicalBundle.coordForm_eq_det_smul_coordForm hx₀ (mem_chart_source H x)).symm
/-- Over `x₀`'s chart, the unit scalar `1` in `(localTriv x₀).symm x` maps to
`coordForm I x₀ b x`. -/
theorem cotangentDetCanonicalFiberEquiv_localTriv_symm_one (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    {x₀ x : M} (hx₀ : x ∈ (chartAt H x₀).source) :
    cotangentDetCanonicalFiberEquiv I b M x
        (((cotangentCore I b M).det.core.localTriv x₀).symm x
          ((FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M)).symm 1)) =
      CanonicalBundle.coordForm I x₀ b x := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply, one_smul] using
    cotangentDetCanonicalFiberEquiv_localTriv_symm b hx₀
      ((FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M)).symm 1)
/-- `cotangentDetCanonicalFiberEquiv` commutes with changes of model basis. -/
theorem cotangentDetCanonicalFiberEquiv_changeBasis (b₁ b₂ : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    (x : M) (u : Fin (cotangentCore I b₁ M).det.rank → 𝕜) :
    cotangentDetCanonicalFiberEquiv I b₂ M x
        ((cotangentDetChangeBasisIso I b₁ b₂ M).hom.fiberMap x u) =
      cotangentDetCanonicalFiberEquiv I b₁ M x u := by
  rw [cotangentDetCanonicalFiberEquiv_apply, cotangentDetCanonicalFiberEquiv_apply,
    detScalarEquiv_fiberMap_cotangentDetChangeBasisIso_hom,
    CanonicalBundle.coordForm_eq_basis_det_smul_coordForm x b₁ b₂ x, smul_smul, mul_comm]
/-- On total spaces, `cotangentDetCanonicalDiffeomorph` commutes with change of basis. -/
theorem cotangentDetCanonicalDiffeomorph_changeBasis (b₁ b₂ : Basis (Fin (finrank 𝕜 E)) 𝕜 E)
    (k : ℕ∞ω) (p : (cotangentCore I b₁ M).det.core.TotalSpace) :
    cotangentDetCanonicalDiffeomorph I b₂ M k
        (cotangentDetChangeBasisDiffeomorph I b₁ b₂ M k p) =
      cotangentDetCanonicalDiffeomorph I b₁ M k p := by
  rcases p with ⟨x, u⟩
  rw [coe_cotangentDetChangeBasisDiffeomorph, CoordinateHom.totalSpaceMap_mk,
    cotangentDetCanonicalDiffeomorph_apply, cotangentDetCanonicalDiffeomorph_apply]
  exact congrArg (TotalSpace.mk' _ x) (cotangentDetCanonicalFiberEquiv_changeBasis b₁ b₂ x _)
/-- `cotangentDetCanonicalDiffeomorph` factors through `cotangentDetChangeBasisDiffeomorph`. -/
@[simp] theorem cotangentDetChangeBasisDiffeomorph_trans_canonical
    (b₁ b₂ : Basis (Fin (finrank 𝕜 E)) 𝕜 E) (k : ℕ∞ω) :
    (cotangentDetChangeBasisDiffeomorph I b₁ b₂ M k).trans
        (cotangentDetCanonicalDiffeomorph I b₂ M k) =
      cotangentDetCanonicalDiffeomorph I b₁ M k :=
  Diffeomorph.ext fun p ↦ cotangentDetCanonicalDiffeomorph_changeBasis b₁ b₂ k p
end CanonicalComparison

/-! ### Basis-independent comparison from `DetBundle` to `CanonicalBundle` -/
section BasisIndependent
variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

private noncomputable def cotangentDetBundleCanonicalLinearEquiv (x : M) :
    DetBundle 𝕜 (E →L[𝕜] 𝕜) (fun y : M ↦ TangentSpace I y →L[𝕜] 𝕜) x ≃ₗ[𝕜]
      CanonicalBundle I M x :=
  let eT : TangentSpace I x ≃L[𝕜] E :=
    (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt
      𝕜 x (mem_baseSet_trivializationAt E (TangentSpace I) x)
  let eK := VectorBundle.continuousLinearEquivAt 𝕜 (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜)
    (CanonicalBundle I M) x
  DetBundle.linearEquiv 𝕜 (E →L[𝕜] 𝕜) (fun y : M ↦ TangentSpace I y →L[𝕜] 𝕜) x ≪≫ₗ
    LinearEquiv.ofEq _ _ (congrArg (⋀[𝕜]^· (TangentSpace I x →L[𝕜] 𝕜))
      ContinuousLinearMap.dual_finrank_eq) ≪≫ₗ
    ((eT.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)).toLinearEquiv.trans
      (LinearMap.toContinuousLinearMap (E := E) (F' := 𝕜)).symm).exteriorPower (finrank 𝕜 E) ≪≫ₗ
    exteriorPower.pairingDualEquiv 𝕜 E (finrank 𝕜 E) ≪≫ₗ
    (exteriorPower.continuousAlternatingMapLinearEquiv 𝕜 E (finrank 𝕜 E) 𝕜).symm ≪≫ₗ
    eK.symm.toLinearEquiv

/-- Basis-independent equivalence from the cotangent determinant fibre to `CanonicalBundle I M x`.
-/
noncomputable def cotangentDetBundleCanonicalEquiv (x : M) :
    DetBundle 𝕜 (E →L[𝕜] 𝕜) (fun y : M ↦ TangentSpace I y →L[𝕜] 𝕜) x ≃L[𝕜]
      CanonicalBundle I M x :=
  let eD := VectorBundle.continuousLinearEquivAt 𝕜 𝕜
    (DetBundle 𝕜 (E →L[𝕜] 𝕜) (fun y : M ↦ TangentSpace I y →L[𝕜] 𝕜)) x
  let eK := VectorBundle.continuousLinearEquivAt 𝕜 (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜)
    (CanonicalBundle I M) x
  haveI : FiniteDimensional 𝕜 (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜) := Module.finite_of_finrank_pos
    (by rw [(Module.finBasis 𝕜 E).finrank_continuousAlternatingMap_eq_one]; exact Nat.one_pos)
  { cotangentDetBundleCanonicalLinearEquiv I M x with
    continuous_toFun := (eK.symm.continuous.comp ((LinearMap.continuous_of_finiteDimensional
      ((eD.symm.toLinearEquiv.trans (cotangentDetBundleCanonicalLinearEquiv I M x)).trans
        eK.toLinearEquiv).toLinearMap).comp eD.continuous)).congr fun _ ↦ by simp
    continuous_invFun := (eD.symm.continuous.comp ((LinearMap.continuous_of_finiteDimensional
      ((eK.symm.toLinearEquiv.trans (cotangentDetBundleCanonicalLinearEquiv I M x).symm).trans
        eD.toLinearEquiv).toLinearMap).comp eK.continuous)).congr fun _ ↦ by simp }

variable {I M}

/-- On `p₁ ∧ ⋯ ∧ pₙ`, `cotangentDetBundleCanonicalEquiv` evaluates on `v` as `det (pᵢ(vⱼ))`. -/
theorem cotangentDetBundleCanonicalEquiv_ιMulti (x : M)
    (p : Fin (finrank 𝕜 (E →L[𝕜] 𝕜)) → (TangentSpace I x →L[𝕜] 𝕜))
    (v : Fin (finrank 𝕜 E) → TangentSpace I x) :
    cotangentDetBundleCanonicalEquiv I M x
        ((DetBundle.linearEquiv 𝕜 (E →L[𝕜] 𝕜)
          (fun y : M ↦ TangentSpace I y →L[𝕜] 𝕜) x).symm (exteriorPower.ιMulti 𝕜 _ p)) v =
      (Matrix.of fun i j ↦ p (Fin.cast ContinuousLinearMap.dual_finrank_eq.symm i) (v j)).det := by
  let eT : TangentSpace I x ≃L[𝕜] E :=
    (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt
      𝕜 x (mem_baseSet_trivializationAt E (TangentSpace I) x)
  let eK := VectorBundle.continuousLinearEquivAt 𝕜 (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜)
    (CanonicalBundle I M) x
  have heK : ∀ (η : E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜) (w : Fin (finrank 𝕜 E) → TangentSpace I x),
      eK.symm η w = η (fun j ↦ eT (w j)) := fun η w ↦ by
    have htriv := (CanonicalBundle.trivializationAt_apply_snd_basis x (eK.symm η)
      (fun j ↦ eT (w j))).symm
    have hsymm : (fun j ↦ (trivializationAt E (TangentSpace I) x).symmL 𝕜 x (eT (w j))) = w := by
      ext j; rw [Trivialization.symmL_apply _ (mem_baseSet_trivializationAt E (TangentSpace I) x)]
      exact eT.symm_apply_apply (w j)
    rw [hsymm] at htriv; exact htriv.trans (congrArg (· (fun j ↦ eT (w j))) (eK.apply_symm_apply η))
  change cotangentDetBundleCanonicalLinearEquiv I M x _ v = _
  rw [cotangentDetBundleCanonicalLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, exteriorPower.ofEq_ιMulti ContinuousLinearMap.dual_finrank_eq,
    LinearEquiv.exteriorPower_apply_ιMulti]
  change eK.symm _ v = _
  rw [heK, exteriorPower.continuousAlternatingMapLinearEquiv_symm_apply,
    exteriorPower.pairingDualEquiv_ιMulti_ιMulti, ← Matrix.det_transpose]
  congr 1; ext i j
  dsimp only [Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply]
  rw [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearMap.coe_toContinuousLinearMap_symm]
  exact congrArg (p _) (eT.symm_apply_apply (v j))

/-- Compatibility between `cotangentDetBundleCanonicalEquiv` and `cotangentDetCanonicalFiberEquiv`.
-/
theorem cotangentDetBundleCanonicalEquiv_ofLinearEquivDetFiberEquiv
    (b : Basis (Fin (finrank 𝕜 E)) 𝕜 E) (x : M)
    (u : (FiniteRankBundleCore.ofLinearEquiv b.equivFunL.dualCoords
      (fun y : M ↦ TangentSpace I y →L[𝕜] 𝕜)).det.core.Fiber x) :
    cotangentDetBundleCanonicalEquiv I M x
        (DetBundle.ofLinearEquivDetFiberEquiv (fun y : M ↦ TangentSpace I y →L[𝕜] 𝕜)
          b.equivFunL.dualCoords x u) =
      cotangentDetCanonicalFiberEquiv I b M x u := by
  let V : M → Type _ := fun y ↦ TangentSpace I y →L[𝕜] 𝕜
  have heval :
      (cotangentDetBundleCanonicalEquiv I M x
          (DetBundle.ofLinearEquivDetFiberEquiv V b.equivFunL.dualCoords x u))
          (fun k ↦ (trivializationAt E (TangentSpace I) x).symmL 𝕜 x (b k)) =
        FiniteRankBundleCore.detScalarEquiv (cotangentCore I b M) u := by
    rw [DetBundle.ofLinearEquivDetFiberEquiv_apply, map_smul, ContinuousAlternatingMap.smul_apply,
      cotangentDetBundleCanonicalEquiv_ιMulti, smul_eq_mul]
    have hmat :
        (Matrix.of fun i k ↦
          FiniteRankBundleCore.ofLinearEquivFiberEquiv b.equivFunL.dualCoords V x
            (Pi.single (Fin.cast (b.equivFunL.dualCoords.toLinearEquiv.finrank_eq.trans
              (Module.finrank_fin_fun 𝕜))
              (Fin.cast ContinuousLinearMap.dual_finrank_eq.symm i)) 1)
            ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x (b k))) = 1 := by
      ext i k
      refine (congrArg (· ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x (b k)))
        (FiniteRankBundleCore.ofLinearEquivFiberEquiv_apply b.equivFunL.dualCoords V x _)).trans
        ?_
      rw [trivializationAt_dual_symm_eq (TangentSpace I : M → Type _)
          (mem_baseSet_trivializationAt E (TangentSpace I) x),
        ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_symmL _
          (mem_baseSet_trivializationAt E (TangentSpace I) x),
          Basis.dualCoords_equivFunL_symm_apply]
      simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hmat, Matrix.det_one, mul_one]; rfl
  refine (CanonicalBundle.eq_smul_coordForm (b := b) (mem_chart_source H x) _).trans ?_
  rw [CanonicalBundle.trivializationAt_apply_snd_basis, heval,
    ← cotangentDetCanonicalFiberEquiv_apply b x u]

variable (I M) in
/-- **Holomorphic / smooth comparison between the cotangent determinant line bundle and the
canonical line bundle.** Basis-independent `C^k` diffeomorphism from cotangent `DetBundle` to
`CanonicalBundle I M`. -/
noncomputable def cotangentDetBundleCanonicalDiffeomorph (k : ℕ∞ω) :
    TotalSpace 𝕜 (DetBundle 𝕜 (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜)) ≃ₘ^k⟮
      I.prod 𝓘(𝕜, 𝕜), I.prod 𝓘(𝕜, E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜)⟯
        TotalSpace (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜) (CanonicalBundle I M) where
  toFun p := ⟨p.proj, cotangentDetBundleCanonicalEquiv I M p.proj p.snd⟩
  invFun p := ⟨p.proj, (cotangentDetBundleCanonicalEquiv I M p.proj).symm p.snd⟩
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := by
    let b := Module.finBasis 𝕜 E; let V : M → Type _ := fun x ↦ TangentSpace I x →L[𝕜] 𝕜
    let d := DetBundle.ofLinearEquivDetDiffeomorph V b.equivFunL.dualCoords I k
    let c := cotangentDetCanonicalDiffeomorph I b M k
    refine (d.symm.trans c).contMDiff.congr fun ⟨x, w⟩ ↦ ?_
    have h₁ : c (d.symm ⟨x, w⟩) = ⟨x, cotangentDetCanonicalFiberEquiv I b M x
        ((DetBundle.ofLinearEquivDetFiberEquiv V b.equivFunL.dualCoords x).symm w)⟩ :=
      (congrArg c (DetBundle.ofLinearEquivDetDiffeomorph_symm_apply _ _ ⟨x, w⟩)).trans
        (cotangentDetCanonicalDiffeomorph_apply b k _)
    exact (congrArg (TotalSpace.mk' _ x)
      ((cotangentDetBundleCanonicalEquiv_ofLinearEquivDetFiberEquiv b x _).symm.trans
        (congrArg (cotangentDetBundleCanonicalEquiv I M x)
          ((DetBundle.ofLinearEquivDetFiberEquiv V b.equivFunL.dualCoords x).apply_symm_apply
            w))).symm).trans h₁.symm
  contMDiff_invFun := by
    let b := Module.finBasis 𝕜 E; let V : M → Type _ := fun x ↦ TangentSpace I x →L[𝕜] 𝕜
    let d := DetBundle.ofLinearEquivDetDiffeomorph V b.equivFunL.dualCoords I k
    let c := cotangentDetCanonicalDiffeomorph I b M k
    refine (c.symm.trans d).contMDiff.congr fun ⟨x, η⟩ ↦ ?_
    have h₁ : d (c.symm ⟨x, η⟩) = ⟨x, DetBundle.ofLinearEquivDetFiberEquiv V b.equivFunL.dualCoords
        x ((cotangentDetCanonicalFiberEquiv I b M x).symm η)⟩ :=
      (congrArg d (cotangentDetCanonicalDiffeomorph_symm_apply b k ⟨x, η⟩)).trans
        (DetBundle.ofLinearEquivDetDiffeomorph_apply _ _ _)
    exact (congrArg (TotalSpace.mk' 𝕜 x) ((cotangentDetBundleCanonicalEquiv I M x).symm_apply_eq.mpr
      ((cotangentDetBundleCanonicalEquiv_ofLinearEquivDetFiberEquiv b x _).trans
        ((cotangentDetCanonicalFiberEquiv I b M x).apply_symm_apply η)).symm)).trans h₁.symm

@[simp] theorem cotangentDetBundleCanonicalDiffeomorph_apply (k : ℕ∞ω)
    (p : TotalSpace 𝕜 (DetBundle 𝕜 (E →L[𝕜] 𝕜) (fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜))) :
    cotangentDetBundleCanonicalDiffeomorph I M k p =
      ⟨p.proj, cotangentDetBundleCanonicalEquiv I M p.proj p.snd⟩ := (rfl)
@[simp] theorem cotangentDetBundleCanonicalDiffeomorph_symm_apply (k : ℕ∞ω)
    (p : TotalSpace (E [⋀^Fin (finrank 𝕜 E)]→L[𝕜] 𝕜) (CanonicalBundle I M)) :
    (cotangentDetBundleCanonicalDiffeomorph I M k).symm p =
      ⟨p.proj, (cotangentDetBundleCanonicalEquiv I M p.proj).symm p.snd⟩ := (rfl)
end BasisIndependent
end TauCeti
