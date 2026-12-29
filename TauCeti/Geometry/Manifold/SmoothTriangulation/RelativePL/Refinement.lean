/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Refinement
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.GeometricMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PL.Refinement

/-!
# Pulling back the target triangulation along a PL comparison
-/

section

public section

noncomputable section

open Set _root_.AbstractSimplicialComplex
open scoped ContDiff

namespace TauCeti

attribute [local instance] Classical.decEq

variable {ι κ : Type*} [Finite ι] [Finite κ]
  {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞}

/-- A PL pullback becomes a smooth triangulation after a finite geometric refinement of its
source. The refinement map is the canonical map in the original source barycentric coordinates. -/
theorem IsSmoothTriangulation.exists_coordinateSubdivision_of_isPLOnCoords
    {p : Realization K ≃ₜ Realization L} (hp : AbstractSimplicialComplex.IsPLOnCoords p univ)
    {k : Realization L ≃ₜ M} (hk : IsSmoothTriangulation I n k) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite),
      IsSmoothTriangulation I n (((hJ.coordinateRealizationHomeomorph hJf).trans p).trans k) := by
  classical
  obtain ⟨f, J, hJ, hJf, hi, ha, hJ', hf⟩ := hp.exists_coordinate_subdivision_map
  have hJ'f : (J.map f hi ha).faces.Finite := Geometry.SimplicialComplex.finite_faces_map_iff.2 hJf
  let _ : DecidableEq J.vertices := Classical.decEq J.vertices
  let _ : DecidableEq (J.map f hi ha).vertices := Classical.decEq (J.map f hi ha).vertices
  obtain ⟨g, g', hgg', hg'g, hv⟩ := J.exists_simplicial_realizationHomeomorph_map hi ha
  let e := g.realizationHomeomorph g' hgg' hg'g
  let q := hJ.coordinateRealizationHomeomorph hJf
  let q' := hJ'.coordinateRealizationHomeomorph hJ'f
  have heq : e.trans (q'.trans k) = (q.trans p).trans k := by
    apply Homeomorph.ext
    intro x
    simp only [Homeomorph.trans_apply]
    apply congrArg k
    apply injective_realization_coe L
    change ((q' (e x)).val : κ → ℝ) = (p (q x)).val
    rw [hJ'.coe_coordinateRealizationHomeomorph_apply hJ'f (e x),
      hv, ← hJ.coe_coordinateRealizationHomeomorph_apply hJf x, hf]
  have hs := hJ'.isSmoothTriangulation_coordinateRealizationHomeomorph_trans hJ'f hk
  exact ⟨J, hJ, hJf, heq ▸ hs.realizationHomeomorph_trans g g' hgg' hg'g⟩

end TauCeti

end

end

end

section

public section

open Set Function _root_.AbstractSimplicialComplex
open scoped ContDiff

namespace TauCeti

attribute [local instance] Classical.decEq

variable {ι κ E H M : Type*} [Finite ι] [Finite κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}

/-- A global PL comparison agreeing with the given comparison on a subcomplex yields an
actual finite smooth refinement fixing that subcomplex. The descended homeomorphism is
the specified target triangulation after the comparison. -/
theorem exists_smooth_relative_refinement_of_comparison
    {κ₀ : Realization K ≃ₜ M} {κ₁ : Realization L ≃ₜ M} (hκ₁ : IsSmoothTriangulation I ∞ κ₁)
    (A : PreAbstractSimplicialComplex ι) {p : Realization K ≃ₜ Realization L}
    (hp : AbstractSimplicialComplex.IsPLOnCoords p univ)
    (hfix : EqOn p (κ₀.trans κ₁.symm) {x | x.val.support ∈ A}) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
        (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
        (hJf : J.faces.Finite) (h : Realization J.vertexScheme ≃ₜ M)
        (A' : PreAbstractSimplicialComplex J.vertices),
      let q := hJ.coordinateRealizationHomeomorph hJf
      let S := {x : Realization K | x.val.support ∈ A}
      IsSmoothTriangulation I ∞ h ∧ AbstractSimplicialComplex.IsPLHomeomorph q ∧
      AbstractSimplicialComplex.IsPLHomeomorph (h.trans κ₁.symm) ∧ EqOn (h ∘ q.symm) κ₀ S ∧
      A' ≤ J.vertexScheme.toPreAbstractSimplicialComplex ∧
      q ⁻¹' S = {x : Realization J.vertexScheme | x.val.support ∈ A'} ∧
      (∀ x, h (q.symm x) = κ₁ (p x)) ∧
      PreAbstractSimplicialComplex.PLHomeomorphic K.toPreAbstractSimplicialComplex
        L.toPreAbstractSimplicialComplex := by
  obtain ⟨J, hJ, hJf, hs⟩ := hκ₁.exists_coordinateSubdivision_of_isPLOnCoords hp
  obtain ⟨A', hsub, hpre⟩ := hJ.exists_subcomplex_coordinateRealizationHomeomorph_preimage hJf A
  let q := hJ.coordinateRealizationHomeomorph hJf
  let h := (q.trans p).trans κ₁
  have hqp := hJ.isPLHomeomorph_coordinateRealizationHomeomorph hJf
  have hpl := hqp.trans hp.isPLHomeomorph
  have htrans : h.trans κ₁.symm = q.trans p := by
    ext x
    simp [h]
  have hdesc (x) : h (q.symm x) = κ₁ (p x) := by simp [h]
  refine ⟨J, hJ, hJf, h, A', hs, hqp, htrans.symm ▸ hpl, ?_, hsub, hpre, hdesc, ?_⟩
  · intro x hx
    rw [comp_apply, hdesc, hfix hx, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  · exact (hqp.symm.trans (htrans.symm ▸ hpl)).plHomeomorphic

end TauCeti

end

end
