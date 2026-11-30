/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Determinant
public import TauCeti.Topology.VectorBundle.Determinant
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Smooth and holomorphic structure on the determinant line bundle

When `E → B` is a `C^n` vector bundle with finite-dimensional model fibre `F` over a complete
nontrivially normed field `𝕜`, the determinant line bundle `TauCeti.DetBundle 𝕜 F E` is a `C^n`
vector bundle (`TauCeti.DetBundle.contMDiffVectorBundle`; holomorphic when `𝕜 = ℂ` and `n = ∞`).

Furthermore, for any coordinate equivalence `e : F ≃L[𝕜] (Fin r → 𝕜)`, the topological
comparison `TauCeti.DetBundle.ofLinearEquivDetHomeomorph E e` upgrades to a `C^n` diffeomorphism
`TauCeti.DetBundle.ofLinearEquivDetDiffeomorph` without any smoothness assumptions beyond the
chart topology.
-/

public section

open Bundle Set Module
open scoped Manifold ContDiff

namespace TauCeti.DetBundle

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [TopologicalSpace B] {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  [TopologicalSpace HB] [ChartedSpace HB B] {I : ModelWithCorners 𝕜 EB HB} {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

section ContMDiff

variable [ContMDiffVectorBundle n F E I]

/-- If `E` is a `C^n` vector bundle, then `DetBundle.vectorPrebundle 𝕜 F E` has `C^n` coordinate
changes. -/
instance isContMDiff_vectorPrebundle : (vectorPrebundle 𝕜 F E).IsContMDiff I n where
  exists_contMDiffCoordChange := by
    intro _ h₁ _ h₂
    rcases (mem_pretrivializationAtlas_iff _).1 h₁ with ⟨e, he, rfl⟩
    rcases (mem_pretrivializationAtlas_iff _).1 h₂ with ⟨e', he', rfl⟩
    refine ⟨fun x ↦ (e.coordChangeL 𝕜 e' x : F →L[𝕜] F).det • ContinuousLinearMap.id 𝕜 𝕜, ?_,
      fun x hx c ↦ ?_⟩
    · rw [pretrivialization_baseSet, pretrivialization_baseSet]
      exact ((ContinuousLinearMap.contDiff_det.contMDiff.comp_contMDiffOn
        (contMDiffOn_coordChangeL (IB := I) e e')).smul contMDiffOn_const).congr
        fun x _ ↦ rfl
    · rw [mem_inter_iff, pretrivialization_baseSet, pretrivialization_baseSet] at hx
      obtain ⟨hx, hx'⟩ := hx
      rw [pretrivialization_symm_apply e hx, pretrivialization_apply_mk e' hx',
        chartCoord_chartCoord_symm]
      rfl

/-- If `E` is a `C^n` vector bundle with finite-dimensional model fibre over a complete field `𝕜`,
then `DetBundle 𝕜 F E` is a `C^n` vector bundle (holomorphic when `𝕜 = ℂ` and `n = ∞`). -/
instance contMDiffVectorBundle : ContMDiffVectorBundle n 𝕜 (DetBundle 𝕜 F E) I :=
  (vectorPrebundle 𝕜 F E).contMDiffVectorBundle I

end ContMDiff

section FiniteRank

variable (E) {r : ℕ} (e : F ≃L[𝕜] (Fin r → 𝕜))

/-- The forward map of `ofLinearEquivDetHomeomorph` is `C^n` at every order, without smoothness
hypotheses on `B` or `E`. -/
theorem contMDiff_ofLinearEquivDetHomeomorph :
    ContMDiff (I.prod 𝓘(𝕜, Fin (FiniteRankBundleCore.ofLinearEquiv e E).det.rank → 𝕜))
      (I.prod 𝓘(𝕜, 𝕜)) n (ofLinearEquivDetHomeomorph E e) := by
  let A := FiniteRankBundleCore.ofLinearEquiv e E
  let scale : 𝕜 := (Module.finBasis 𝕜 F).det
    (fun j ↦ e.symm (Pi.single (Fin.cast (e.toLinearEquiv.finrank_eq.trans
      (Module.finrank_fin_fun 𝕜)) j) 1))
  refine FiniteRankBundleCore.contMDiff_of_localTriv_snd A.det _
    (fun p ↦ by rw [ofLinearEquivDetHomeomorph_apply])
    (scale • (FiniteRankBundleCore.detScalarEquiv A).toContinuousLinearMap)
    fun b p hp ↦ ?_
  have hp' : p.proj ∈ (trivializationAt F E b).baseSet := by
    rwa [VectorBundleCore.baseSet_at, FiniteRankBundleCore.localTriv_baseSet_det,
      FiniteRankBundleCore.baseSet_ofLinearEquiv] at hp
  simpa only [smul_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul] using
    trivializationAt_ofLinearEquivDetHomeomorph E e b p hp'

/-- The inverse map of `ofLinearEquivDetHomeomorph` is `C^n` at every order, without smoothness
hypotheses on `B` or `E`. -/
theorem contMDiff_ofLinearEquivDetHomeomorph_symm :
    ContMDiff (I.prod 𝓘(𝕜, 𝕜))
      (I.prod 𝓘(𝕜, Fin (FiniteRankBundleCore.ofLinearEquiv e E).det.rank → 𝕜)) n
      (ofLinearEquivDetHomeomorph E e).symm := by
  let A := FiniteRankBundleCore.ofLinearEquiv e E
  let scaleInv : 𝕜 := ((Module.finBasis 𝕜 F).det
    (fun j ↦ e.symm (Pi.single (Fin.cast (e.toLinearEquiv.finrank_eq.trans
      (Module.finrank_fin_fun 𝕜)) j) 1)))⁻¹
  refine FiniteRankBundleCore.contMDiff_of_trivializationAt_snd A.det _
    (fun p ↦ by rw [ofLinearEquivDetHomeomorph_symm_apply])
    ((FiniteRankBundleCore.detScalarEquiv A).symm.toContinuousLinearMap.comp
      (scaleInv • ContinuousLinearMap.id 𝕜 𝕜))
    fun b q hq ↦ ?_
  rw [trivializationAt_eq, trivialization_baseSet] at hq
  simpa only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul] using
    localTriv_ofLinearEquivDetHomeomorph_symm E e b q hq

/-- **Smooth comparison with the determinant of finite-rank cores.** Upgrades
`ofLinearEquivDetHomeomorph E e` to a `C^n` diffeomorphism of total spaces at every regularity `n`
(biholomorphic when `I = 𝓘(ℂ, EB)` and `n = ∞`). -/
noncomputable def ofLinearEquivDetDiffeomorph (I : ModelWithCorners 𝕜 EB HB) (n : ℕ∞ω) :
    (FiniteRankBundleCore.ofLinearEquiv e E).det.core.TotalSpace ≃ₘ^n⟮
      I.prod 𝓘(𝕜, Fin (FiniteRankBundleCore.ofLinearEquiv e E).det.rank → 𝕜),
      I.prod 𝓘(𝕜, 𝕜)⟯ TotalSpace 𝕜 (DetBundle 𝕜 F E) where
  toEquiv := (ofLinearEquivDetHomeomorph E e).toEquiv
  contMDiff_toFun := contMDiff_ofLinearEquivDetHomeomorph E e
  contMDiff_invFun := contMDiff_ofLinearEquivDetHomeomorph_symm E e

@[simp] theorem ofLinearEquivDetDiffeomorph_toHomeomorph :
    (ofLinearEquivDetDiffeomorph E e I n).toHomeomorph = ofLinearEquivDetHomeomorph E e :=
  Homeomorph.ext fun _ ↦ rfl

@[simp] theorem ofLinearEquivDetDiffeomorph_apply
    (p : (FiniteRankBundleCore.ofLinearEquiv e E).det.core.TotalSpace) :
    ofLinearEquivDetDiffeomorph E e I n p =
      ⟨p.proj, ofLinearEquivDetFiberEquiv E e p.proj p.snd⟩ :=
  ofLinearEquivDetHomeomorph_apply E e p

@[simp] theorem ofLinearEquivDetDiffeomorph_symm_apply (p : TotalSpace 𝕜 (DetBundle 𝕜 F E)) :
    (ofLinearEquivDetDiffeomorph E e I n).symm p =
      ⟨p.proj, (ofLinearEquivDetFiberEquiv E e p.proj).symm p.snd⟩ :=
  ofLinearEquivDetHomeomorph_symm_apply E e p

/-- Total-space commutation of `ofLinearEquivDetDiffeomorph` with a change of model coordinates
`ofLinearEquivChangeIso e₁ e₂ E`. -/
theorem ofLinearEquivDetDiffeomorph_changeIso_hom {e₁ e₂ : F ≃L[𝕜] (Fin r → 𝕜)}
    (p : (FiniteRankBundleCore.ofLinearEquiv e₁ E).det.core.TotalSpace) :
    ofLinearEquivDetDiffeomorph E e₂ I n
        ((FiniteRankBundleCore.detIso r
          (FiniteRankBundleCore.ofLinearEquivChangeIso e₁ e₂ E)
          (FiniteRankBundleCore.rank_ofLinearEquiv e₁ E)
          (FiniteRankBundleCore.rank_ofLinearEquiv e₂ E)).hom.totalSpaceMap p) =
      ofLinearEquivDetDiffeomorph E e₁ I n p :=
  ofLinearEquivDetHomeomorph_changeIso_hom E p

end FiniteRank

end TauCeti.DetBundle
