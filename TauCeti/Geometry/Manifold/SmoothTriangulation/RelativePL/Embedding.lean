/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Immersion
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Analysis.Convex.StdSimplex.Faces
import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Lipschitz

/-!
# Original-coordinate metric bounds for smooth embeddings
-/

section

public section

open Set Function AbstractSimplicialComplex
open scoped ContDiff Manifold

namespace TauCeti

variable {ι E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M]
  {K : AbstractSimplicialComplex ι}

/-- The parametrized segment of a closed simplex immersion has a right manifold derivative. -/
private theorem mdifferentiableWithinAt_segment {σ : Finset ι} {f : StandardSimplex σ → M}
    (hf : IsSimplexImmersion 𝓘(ℝ, E) ∞ f) (b x : StandardSimplex σ) :
    MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ, E)
      (IccExtend zero_le_one (f ∘ StandardSimplex.lineMap b x)) (Icc 0 1) 0 := by
  obtain ⟨F, hFf, hF, _⟩ := isSimplexImmersion_iff.mp hf
  let S := range fun t : Convexity.StdSimplex ℝ σ => ⇑t.weights
  let cb : σ → ℝ := fun a => b.val a
  let cx : σ → ℝ := fun a => x.val a
  let l := AffineMap.lineMap (k := ℝ) cb cx
  have hb : cb ∈ S := Finset.standardSimplex_coordinates_mem_range_weights b
  have hx : cx ∈ S := Finset.standardSimplex_coordinates_mem_range_weights x
  have hl : MapsTo l (Icc 0 1) S :=
    fun _ ht => (Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ σ).lineMap_mem hb hx ht
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hline : HasDerivWithinAt l (cx - cb) (Icc 0 1) 0 :=
    AffineMap.hasDerivWithinAt_lineMap
  have hd : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ, E) (F ∘ l) (Icc 0 1) 0 :=
    ((hF _ (hl hzero)).mdifferentiableWithinAt (by simp)).comp 0
      hline.hasFDerivWithinAt.hasMFDerivWithinAt.mdifferentiableWithinAt
      hl
  have heq : EqOn (IccExtend zero_le_one (f ∘ StandardSimplex.lineMap b x)) (F ∘ l) (Icc 0 1) := by
    intro t ht
    rw [IccExtend_of_mem _ _ ht, comp_apply, comp_apply, ← hFf]
    congr 1
    funext a
    simp [l, cb, cx, StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
  exact hd.congr heq (heq hzero)

private theorem segment_extend_comp {X Y : Type*} (a : X → Y) (c : Icc (0 : ℝ) 1 → X) :
    IccExtend zero_le_one (a ∘ c) = a ∘ IccExtend zero_le_one c :=
  funext fun t => by simp only [IccExtend_apply, comp_apply]

/-- Composition with a smooth Euclidean embedding preserves the star condition on the whole
complex, including directions from distinct simplices at a shared point. -/
theorem IsStarMImmersion.isStarImmersion_comp_smoothEmbedding
    {f : Realization K → M} (hf : IsStarMImmersion 𝓘(ℝ, E) ∞ f)
    {e : M → V} (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) :
    IsStarImmersion ∞ (e ∘ f) := by
  have hInj : ∀ m : M, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e m) :=
    he.isImmersion.mfderiv_injective (by simp)
  refine isStarImmersion_iff.mpr ⟨fun σ => ?_, fun σ τ b x b' y u hb hx hy => ?_⟩
  · rw [comp_assoc]
    exact (hf.isSimplexImmersion σ).comp he.isImmersion.contMDiff hInj
  · let γ := IccExtend zero_le_one ((f ∘ faceInclusion K σ) ∘ StandardSimplex.lineMap b x)
    let γ' := IccExtend zero_le_one ((f ∘ faceInclusion K τ) ∘ StandardSimplex.lineMap b' y)
    have hd := Manifold.hasMFDerivWithinAt_curveVelocityWithin
      (mdifferentiableWithinAt_segment (hf.isSimplexImmersion σ) b x)
    have hd' := Manifold.hasMFDerivWithinAt_curveVelocityWithin
      (mdifferentiableWithinAt_segment (hf.isSimplexImmersion τ) b' y)
    have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have hγ : γ 0 = f (faceInclusion K σ b) := by
      simp [γ]
    have hγ' : γ' 0 = γ 0 := by
      have hγ₀' : γ' 0 = f (faceInclusion K τ b') := by simp [γ']
      rw [hγ, hγ₀']
      exact congrArg f (Subtype.ext (by rw [faceInclusion_val, faceInclusion_val, hb]))
    have hDx := Manifold.hasDerivWithinAt_comp_curve
      (he.isImmersion.contMDiff.mdifferentiableAt (by simp) (x := γ 0)) hd
    have hDy := Manifold.hasDerivWithinAt_comp_curve
      (he.isImmersion.contMDiff.mdifferentiableAt (by simp) (x := γ' 0)) hd'
    have hU := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) 0 hzero
    simp only [comp_assoc] at hx hy
    rw [segment_extend_comp e (f ∘ faceInclusion K σ ∘ StandardSimplex.lineMap b x)] at hx
    rw [segment_extend_comp e (f ∘ faceInclusion K τ ∘ StandardSimplex.lineMap b' y)] at hy
    have hsame := (hDx.derivWithin hU).symm.trans
      ((hx.derivWithin hU).trans ((hy.derivWithin hU).symm.trans (hDy.derivWithin hU)))
    rw [mvfderiv, hγ'] at hsame
    have hw := hInj (γ 0) hsame
    have hdX := Manifold.hasDerivWithinAt_extChartAt_comp_curve hd
    have hdY := Manifold.hasDerivWithinAt_extChartAt_comp_curve hd'
    change HasDerivWithinAt (extChartAt 𝓘(ℝ, E) (γ 0) ∘ γ) _ (Icc 0 1) 0 at hdX
    change HasDerivWithinAt (extChartAt 𝓘(ℝ, E) (γ' 0) ∘ γ') _ (Icc 0 1) 0 at hdY
    rw [hγ] at hdX
    rw [hγ', hγ, ← hw] at hdY
    refine (isStarMImmersion_iff.mp hf).2 σ τ b x b' y
      (Manifold.curveVelocityWithin 𝓘(ℝ, E) γ (Icc 0 1) 0) hb ?_ ?_
    · rw [segment_extend_comp (extChartAt 𝓘(ℝ, E) (f (faceInclusion K σ b)))
        (f ∘ faceInclusion K σ ∘ StandardSimplex.lineMap b x)]
      exact hdX
    · rw [segment_extend_comp (extChartAt 𝓘(ℝ, E) (f (faceInclusion K σ b)))
        (f ∘ faceInclusion K τ ∘ StandardSimplex.lineMap b' y)]
      exact hdY

end TauCeti

end

end

section

public section

open Set Function AbstractSimplicialComplex
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {ι E M V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M]
  {K : AbstractSimplicialComplex ι}

/-- Reading an embedded finite star immersion in barycentric coordinates gives a Lipschitz
bound and a positive inverse Lipschitz bound. -/
theorem IsStarMImmersion.exists_lipschitzWith_antilipschitzWith_smoothEmbedding
    {f : Realization K → M} (hf : IsStarMImmersion 𝓘(ℝ, E) ∞ f) (hfi : Injective f)
    {e : M → V} (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) :
    let g := (e ∘ f) ∘ (K.realizationHomeomorphRange (toFinite K.faces)).symm
    ∃ L C : ℝ≥0, 0 < C ∧ LipschitzWith L g ∧ AntilipschitzWith C g := by
  have h := hf.isStarImmersion_comp_smoothEmbedding he
  obtain ⟨C, hpos, hC⟩ := h.exists_antilipschitzWith (by simp) (he.isEmbedding.injective.comp hfi)
  obtain ⟨L, hL⟩ := exists_norm_sub_le_mul_norm_sub_of_contDiffOn (f := e ∘ f) fun σ => by
    have hs := h.isSimplexImmersion σ
    obtain ⟨F, hF, hs, _⟩ := isSimplexImmersion_iff.mp hs
    exact ⟨F, hF, contMDiffOn_iff_contDiffOn.mp (hs.of_le (by simp))⟩
  refine ⟨L.toNNReal, C, hpos, LipschitzWith.of_dist_le_mul fun x y => ?_, hC⟩
  rw [dist_eq_norm, K.dist_eq_norm_realizationHomeomorphRange_symm (toFinite K.faces)]
  exact (hL _ _).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))

end TauCeti

end

end
