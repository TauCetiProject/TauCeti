/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.Globalization
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.Embedding
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.Refinement
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Manifold.SmoothTriangulation.Differential

/-!
# Relative PL comparison of finite smooth triangulations

The comparison uses a finite geometric refinement and is a smooth triangulation on the
refined simplices. Its descended map agrees with the original on the supplied subcomplex.
Uniform and Lipschitz errors use the original barycentric coordinates. In those same
coordinates the descended map has a Lipschitz inverse on its embedded image. Together
with smoothness on the geometric refinement, this gives the variable-triangulation PD
witness and nondegeneracy in Hirsch–Mazur.

The paired chart proof uses the constant pseudo-affine projection in Hirsch–Mazur,
Theorem 13.4. Its single fibre is the entire manifold. In chart coordinates the constant
affine map is preserved by the common secant and cutoff interpolation, so the relative
condition comes from simultaneous interpolation on a common refinement of the old match.
-/

section

public section

noncomputable section

open Set Function _root_.AbstractSimplicialComplex
open scoped ContDiff Manifold NNReal

namespace TauCeti

open TauCeti.AbstractSimplicialComplex RelativeComparisonState

variable {ι κ E M V : Type*} [Fintype ι] [Finite κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K₀ : _root_.AbstractSimplicialComplex ι} {L₀ : _root_.AbstractSimplicialComplex κ}

/-- Approximate the transition by a bi-PL homeomorphism in the original coordinates, with an
exact relative equation and arbitrarily small displacement after returning to the original target
triangulation. -/
theorem exists_approximate_relative_comparison
    {f₀ : Realization K₀ ≃ₜ M} {g₀ : Realization L₀ ≃ₜ M}
    (hf : IsStarMImmersion 𝓘(ℝ, E) ∞ f₀) (hg : IsStarMImmersion 𝓘(ℝ, E) ∞ g₀)
    {A : Set (Realization K₀)} (hpl : IsPLOnCoords (f₀.trans g₀.symm) A)
    {P : Geometry.SimplicialComplex ℝ (ι → ℝ)} (hP : P.faces.Finite)
    (hspace : P.space = (fun x : Realization K₀ => (x.val : ι → ℝ)) '' A)
    {e : M → V} (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ p : Realization K₀ ≃ₜ Realization L₀,
      let u := fun x => e (g₀ (p x)) - e (f₀ x)
      IsPLHomeomorph p ∧ EqOn p (f₀.trans g₀.symm) A ∧ (∀ x, ‖u x‖ < ε) ∧
      (∃ δ : ℝ≥0, δ < ε ∧ ∀ x y, ‖u x - u y‖ ≤ δ * ‖(x.val : ι → ℝ) - y.val‖) ∧
      ∃ D > (0 : ℝ), ∀ x y,
        ‖(x.val : ι → ℝ) - y.val‖ ≤ D * ‖e (g₀ (p x)) - e (g₀ (p y))‖ := by
  let : Fintype κ := Fintype.ofFinite κ
  let E₀ := K₀.realizationHomeomorphRange (toFinite K₀.faces)
  let E₁ := L₀.realizationHomeomorphRange (toFinite L₀.faces)
  let aF := (e ∘ f₀) ∘ E₀.symm
  let aG := (e ∘ g₀) ∘ E₁.symm
  obtain ⟨L, C₀, hC₀, hL, hanti⟩ :=
    hf.exists_lipschitzWith_antilipschitzWith_smoothEmbedding f₀.injective he
  obtain ⟨_, C, _, _, hC⟩ :=
    hg.exists_lipschitzWith_antilipschitzWith_smoothEmbedding g₀.injective he
  obtain ⟨η, hη, hbudget⟩ := exists_undo_comparison_tolerance
    (show LipschitzWith L aF from hL) (show AntilipschitzWith C aG from hC)
    (lt_min hε (inv_pos.2 hC₀))
  let : CompactSpace M := f₀.compactSpace
  let : T2Space M := f₀.symm.isEmbedding.t2Space
  obtain ⟨s, hS, hF, hG⟩ := exists_global_relative_comparison_state
    he.isImmersion.contMDiff he.isEmbedding.injective hf hg hpl hP hspace hη
  let := s.sourceFinite
  let := s.targetFinite
  let p := (s.q.symm.trans (s.f.trans s.g.symm)).trans s.r
  have hlocal : IsPLOnCoords (s.f.trans s.g.symm) univ := hS ▸ s.comparePL
  have hplp : IsPLHomeomorph p := (s.qPL.symm.trans hlocal.isPLHomeomorph).trans s.rPL
  have hfix : EqOn p (f₀.trans g₀.symm) A := s.compare_eq
  let p' := E₁ ∘ p ∘ E₀.symm
  let bF := e ∘ s.sourceMap
  let bG := e ∘ s.targetMap
  have hrel : ∀ z, bG (p' z) = bF z := by
    intro z
    simp only [bG, bF, sourceMap, targetMap, p', comp_apply, E₀, E₁, Homeomorph.symm_apply_apply,
      p, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  have hG' := hG.symm
  obtain ⟨hnorm, δ, hδε, hlip⟩ :=
    hbudget hrel hF.norm_sub_le hG'.norm_sub_le hF.lipschitz_sub hG'.lipschitz_sub
  have hval (x : Realization K₀) : aG (p' (E₀ x)) = e (g₀ (p x)) := by
    change e (g₀ (E₁.symm (E₁ (p (E₀.symm (E₀ x)))))) = e (g₀ (p x))
    rw [E₁.symm_apply_apply, E₀.symm_apply_apply]
  have harg (x : Realization K₀) : aG (p' (E₀ x)) - aF (E₀ x) = e (g₀ (p x)) - e (f₀ x) := by
    change aG (p' (E₀ x)) - e (f₀ (E₀.symm (E₀ x))) = _
    rw [hval, E₀.symm_apply_apply]
  have hmargin : δ < C₀⁻¹ := hδε.trans_le (min_le_right _ _)
  let aP := aG ∘ p'
  have hlip' : LipschitzWith δ (aP - aF) := hlip
  have haF : AntilipschitzWith C₀ aF := hanti
  have hrestored := haF.add_sub_lipschitzWith hlip' hmargin
  refine ⟨p, hplp, hfix, fun x => ?_, ⟨δ, hδε.trans_le (min_le_left _ _), fun x y => ?_⟩,
    (↑((C₀⁻¹ - δ)⁻¹) : ℝ), NNReal.coe_pos.2 (inv_pos.2 (tsub_pos_of_lt hmargin)), fun x y => ?_⟩
  · dsimp only
    rw [← harg x]
    exact (hnorm (E₀ x)).trans_le (by exact_mod_cast min_le_left ε C₀⁻¹)
  · dsimp only
    rw [← harg x, ← harg y]
    have hxy := hlip.dist_le_mul (E₀ x) (E₀ y)
    rw [K₀.dist_eq_norm_realizationHomeomorphRange_symm (toFinite K₀.faces)] at hxy
    simpa only [E₀, Homeomorph.symm_apply_apply, dist_eq_norm] using hxy
  · have hxy := hrestored.le_mul_dist (E₀ x) (E₀ y)
    rw [K₀.dist_eq_norm_realizationHomeomorphRange_symm (toFinite K₀.faces)] at hxy
    simpa only [aP, Function.comp_apply, hval, E₀, Homeomorph.symm_apply_apply, dist_eq_norm]
      using hxy

end TauCeti

end

end

end

section

public section

noncomputable section

open Set Function _root_.AbstractSimplicialComplex
open scoped ContDiff Manifold NNReal

namespace TauCeti

open TauCeti.AbstractSimplicialComplex

attribute [local instance] Classical.decEq

variable {ι κ E M V : Type*} [Fintype ι] [Finite κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}

/-- Two finite smooth triangulations of a boundaryless Euclidean manifold admit a relative
PL comparison after changing the source triangulation. The output is a genuine smooth
triangulation on a finite geometric subdivision of the original source. The subcomplex
where the comparison was already PL is fixed in the original coordinates. -/
theorem exists_relative_smooth_PL_comparison
    {f : Realization K ≃ₜ M} {g : Realization L ≃ₜ M}
    (hf : IsSmoothTriangulation 𝓘(ℝ, E) ∞ f) (hg : IsSmoothTriangulation 𝓘(ℝ, E) ∞ g)
    (A : PreAbstractSimplicialComplex ι) (hA : A ≤ K.toPreAbstractSimplicialComplex)
    (hpl : IsPLOnCoords (f.trans g.symm) {x | x.val.support ∈ A})
    {e : M → V} (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite) (h : Realization J.vertexScheme ≃ₜ M)
      (A' : PreAbstractSimplicialComplex J.vertices),
      let q := hJ.coordinateRealizationHomeomorph hJf
      let S := {x : Realization K | x.val.support ∈ A}
      let T := {x : Realization J.vertexScheme | x.val.support ∈ A'}
      let u := fun x => e (h (q.symm x)) - e (f x)
      IsSmoothTriangulation 𝓘(ℝ, E) ∞ h ∧ IsPLHomeomorph q ∧
      IsPLHomeomorph (h.trans g.symm) ∧ EqOn (h ∘ q.symm) f S ∧
      A' ≤ J.vertexScheme.toPreAbstractSimplicialComplex ∧ q ⁻¹' S = T ∧ IsClosed T ∧
      (∀ x, ‖u x‖ < ε) ∧
      (∃ δ, 0 ≤ δ ∧ δ < ε ∧ ∀ x y, ‖u x - u y‖ ≤ δ * ‖(x.val : ι → ℝ) - y.val‖) ∧
      (∃ D > (0 : ℝ), ∀ x y, ‖(x.val : ι → ℝ) - y.val‖ ≤
        D * ‖e (h (q.symm x)) - e (h (q.symm y))‖) ∧
      PreAbstractSimplicialComplex.PLHomeomorphic K.toPreAbstractSimplicialComplex
        L.toPreAbstractSimplicialComplex := by
  let : T2Space M := f.symm.isEmbedding.t2Space
  let : CompactSpace M := f.compactSpace
  obtain ⟨P, hPf, hP⟩ := exists_finite_polyhedron_setOf_support_mem A hA
  obtain ⟨p, hp, hfix, hnorm, ⟨δ, hδε, hlip⟩, D, hD, hanti⟩ :=
    exists_approximate_relative_comparison hf.isStarMImmersion hg.isStarMImmersion hpl hPf hP he
      (ε := ε.toNNReal) (Real.toNNReal_pos.mpr hε)
  have hε' : (ε.toNNReal : ℝ) = ε := Real.coe_toNNReal ε hε.le
  have hδε' : (δ : ℝ) < ε := by rw [← hε']; exact_mod_cast hδε
  obtain ⟨J, hJ, hJf, h, A', hs, hq, hcomp, hfix', hA', hpre, hdesc, hhomeo⟩ :=
    exists_smooth_relative_refinement_of_comparison hg A ((isPLHomeomorph_iff.mp hp).1) hfix
  refine ⟨J, hJ, hJf, h, A', hs, hq, hcomp, hfix', hA', hpre,
    J.vertexScheme.isClosed_setOf_support_mem A', ?_,
      ⟨δ, δ.coe_nonneg, hδε', ?_⟩, ⟨D, hD, ?_⟩, hhomeo⟩
  · intro x
    change ‖e (h ((hJ.coordinateRealizationHomeomorph hJf).symm x)) - e (f x)‖ < ε
    rw [hdesc]
    exact hε' ▸ hnorm x
  · intro x y
    dsimp only
    rw [hdesc x, hdesc y]
    exact hlip x y
  · intro x y
    rw [hdesc x, hdesc y]
    exact hanti x y

omit [Fintype ι] in
/-- Finite smooth triangulations of the same boundaryless Euclidean manifold are PL
homeomorphic. A smooth Euclidean embedding is supplied by the compact Whitney theorem. -/
theorem IsSmoothTriangulation.plHomeomorphic [Finite ι]
    {f : Realization K ≃ₜ M} {g : Realization L ≃ₜ M}
    (hf : IsSmoothTriangulation 𝓘(ℝ, E) ∞ f) (hg : IsSmoothTriangulation 𝓘(ℝ, E) ∞ g) :
    PreAbstractSimplicialComplex.PLHomeomorphic K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex := by
  let : Fintype ι := Fintype.ofFinite ι
  let : T2Space M := f.symm.isEmbedding.t2Space
  let : CompactSpace M := f.compactSpace
  obtain ⟨n, ⟨e⟩⟩ := SmoothEmbedding.exists_nonempty_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := M)
  have hA : (⊥ : PreAbstractSimplicialComplex ι) ≤ K.toPreAbstractSimplicialComplex := bot_le
  have hpl : IsPLOnCoords (f.trans g.symm)
      {x | x.val.support ∈ (⊥ : PreAbstractSimplicialComplex ι)} := by
    simpa using isPLOnCoords_empty (f.trans g.symm)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp⟩ :=
    exists_relative_smooth_PL_comparison hf hg ⊥ hA hpl e.isSmoothEmbedding (ε := 1) zero_lt_one
  exact hp

end TauCeti

end

end

end
