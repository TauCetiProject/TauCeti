/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

import TauCeti.Geometry.Manifold.SmoothTriangulation.Comparison

/-!
# Finite relative smooth-triangulation comparisons in dimension three
-/

open Set Function _root_.AbstractSimplicialComplex TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace RelativeComparisonConsumer

open TauCeti.AbstractSimplicialComplex

attribute [local instance] Classical.decEq

variable {ι κ M : Type*} [Fintype ι] [Finite κ]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}
  {f : Realization K ≃ₜ M} {g : Realization L ≃ₜ M}

/- A downstream dimension-three application sees the genuine geometric refinement and the
original shared-subcomplex equation through an ordinary module import. -/
example
    (hf : IsSmoothTriangulation (𝓡 3) ∞ f) (hg : IsSmoothTriangulation (𝓡 3) ∞ g)
    (A : PreAbstractSimplicialComplex ι) (hA : A ≤ K.toPreAbstractSimplicialComplex)
    (hpl : IsPLOnCoords (f.trans g.symm) {x | x.val.support ∈ A})
    {n : ℕ} {e : M → EuclideanSpace ℝ (Fin n)}
    (he : Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 n) ∞ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite) (h : Realization J.vertexScheme ≃ₜ M)
      (A' : PreAbstractSimplicialComplex J.vertices),
      let q := hJ.coordinateRealizationHomeomorph hJf
      let S := {x : Realization K | x.val.support ∈ A}
      let T := {x : Realization J.vertexScheme | x.val.support ∈ A'}
      let u := fun x => e (h (q.symm x)) - e (f x)
      IsSmoothTriangulation (𝓡 3) ∞ h ∧
      IsPLHomeomorph q ∧ IsPLHomeomorph (h.trans g.symm) ∧
      (∀ x ∈ S, h (q.symm x) = f x) ∧
      A' ≤ J.vertexScheme.toPreAbstractSimplicialComplex ∧ q ⁻¹' S = T ∧ IsClosed T ∧
      (∀ x, ‖u x‖ < ε) ∧
      (∃ δ, 0 ≤ δ ∧ δ < ε ∧ ∀ x y, ‖u x - u y‖ ≤ δ * ‖(x.val : ι → ℝ) - y.val‖) ∧
      (∃ D > (0 : ℝ), ∀ x y, ‖(x.val : ι → ℝ) - y.val‖ ≤
        D * ‖e (h (q.symm x)) - e (h (q.symm y))‖) ∧
      PreAbstractSimplicialComplex.PLHomeomorphic K.toPreAbstractSimplicialComplex
        L.toPreAbstractSimplicialComplex :=
  exists_relative_smooth_PL_comparison hf hg A hA hpl he hε

omit [Fintype ι] in
/- Dimension-three uniqueness supplies its own compact smooth embedding. -/
example [Finite ι]
    (hf : IsSmoothTriangulation (𝓡 3) ∞ f) (hg : IsSmoothTriangulation (𝓡 3) ∞ g) :
    PreAbstractSimplicialComplex.PLHomeomorphic K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex :=
  hf.plHomeomorphic hg

omit [Fintype ι] in
/- With the whole source shared and the comparison already PL, the descended output equals
the original map everywhere. -/
example [Finite ι]
    (hf : IsSmoothTriangulation (𝓡 3) ∞ f) (hg : IsSmoothTriangulation (𝓡 3) ∞ g)
    (hpl : IsPLHomeomorph (f.trans g.symm))
    {n : ℕ} {e : M → EuclideanSpace ℝ (Fin n)}
    (he : Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 n) ∞ e) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite) (h : Realization J.vertexScheme ≃ₜ M),
      IsSmoothTriangulation (𝓡 3) ∞ h ∧
      IsPLHomeomorph (h.trans g.symm) ∧
      h ∘ (hJ.coordinateRealizationHomeomorph hJf).symm = f := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨J, hJ, hJf, h, _, hs, _, hp, hfix, _⟩ :=
    exists_relative_smooth_PL_comparison hf hg K.toPreAbstractSimplicialComplex le_rfl
      ((isPLHomeomorph_iff.mp hpl).1.mono (subset_univ _)) he (ε := 1) zero_lt_one
  refine ⟨J, hJ, hJf, h, hs, hp, funext fun x => ?_⟩
  exact hfix (mem_toPreAbstractSimplicialComplex.mpr (support_mem K x))

omit [Fintype ι] in
/- The empty relative subcomplex still produces the geometric refinement and native smooth map. -/
example [Finite ι]
    (hf : IsSmoothTriangulation (𝓡 3) ∞ f) (hg : IsSmoothTriangulation (𝓡 3) ∞ g)
    {n : ℕ} {e : M → EuclideanSpace ℝ (Fin n)}
    (he : Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 n) ∞ e) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite) (h : Realization J.vertexScheme ≃ₜ M),
      IsSmoothTriangulation (𝓡 3) ∞ h ∧
      IsPLHomeomorph (hJ.coordinateRealizationHomeomorph hJf) ∧
        IsPLHomeomorph (h.trans g.symm) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hpl : IsPLOnCoords (f.trans g.symm)
      {x | x.val.support ∈ (⊥ : PreAbstractSimplicialComplex ι)} := by
    simpa using isPLOnCoords_empty (f.trans g.symm)
  obtain ⟨J, hJ, hJf, h, _, hs, hq, hp, _⟩ :=
    exists_relative_smooth_PL_comparison hf hg ⊥ bot_le hpl he (ε := 1) zero_lt_one
  exact ⟨J, hJ, hJf, h, hs, hq, hp⟩

end RelativeComparisonConsumer
