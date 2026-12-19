/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Refinement
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Basic

/-!
# Smooth triangulations under geometric refinement

A finite geometric subdivision of the coordinate complex of a smooth triangulation is again
a smooth triangulation, with the same differentiability exponent. Each new simplex lies in
an old one; its barycentric map is linear and injective on the directions of the new simplex.
This permits subdivisions chosen to agree with prescribed triangulations on overlaps in the
construction of smooth triangulations.

References: Munkres, *Elementary Differential Topology*, Chapter II, Sections 8 and 10;
Rourke–Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2.
-/

public section

noncomputable section

open Set Function AbstractSimplicialComplex TauCeti.SetLike
open scoped ContDiff

namespace Geometry.SimplicialComplex.IsSubdivision

attribute [local instance] Classical.decEq

variable {ι : Type*} {K : AbstractSimplicialComplex ι}
  {J : Geometry.SimplicialComplex ℝ (ι → ℝ)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞}

/-- A geometric refinement preserves simplexwise immersions, even for maps which are not
globally injective. -/
theorem isSimplexImmersion_comp_coordinateRealizationHomeomorph
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) {f : Realization K → M}
    (hf : ∀ σ : Face K, TauCeti.IsSimplexImmersion I n (f ∘ faceInclusion K σ))
    (ρ : Face J.vertexScheme) :
    TauCeti.IsSimplexImmersion I n
      (f ∘ h.coordinateRealizationHomeomorph hJ ∘ faceInclusion J.vertexScheme ρ) := by
  classical
  obtain ⟨σ, hs⟩ := h.exists_face_support_subset_coordinateRealizationHomeomorph hJ ρ
  let e := h.coordinateRealizationHomeomorph hJ
  let φ : StandardSimplex ρ.val → StandardSimplex σ.val := fun x =>
    ⟨(e (faceInclusion J.vertexScheme ρ x)).val,
      Realization.mem_convexHull_of_support_subset K _ (hs x)⟩
  let p : ρ.val → ι → ℝ := fun a => a.val.val
  let L : (ρ.val → ℝ) →ₗ[ℝ] (σ.val → ℝ) :=
    Fintype.linearCombination ℝ fun a b => p a b
  have hpzero (a : ρ.val) (i : ι) (hi : i ∉ σ.val) : p a i = 0 := by
    have hv : vertex J.vertexScheme a.val ∈ range (faceInclusion J.vertexScheme ρ) := by
      rw [mem_range_faceInclusion_iff]
      simpa only [vertex_val, Finsupp.support_single _ one_ne_zero,
        Finset.singleton_subset_iff] using a.property
    obtain ⟨x, hx⟩ := hv
    have hsx := hs x
    rw [hx] at hsx
    have hzero := Finsupp.notMem_support_iff.mp (fun hm => hi (hsx hm))
    have he := congrFun (h.coe_coordinateRealizationHomeomorph_apply hJ
      (vertex J.vertexScheme a.val)) i
    simpa only [realizationToAmbient_vertex, p] using he.symm.trans hzero
  have hfactor : f ∘ e ∘ faceInclusion J.vertexScheme ρ =
      (f ∘ faceInclusion K σ) ∘ φ := by
    funext x
    simp only [comp_apply, φ, faceInclusion_mk_val]
  rw [hfactor]
  refine (hf σ).comp_linear L (fun x => funext fun b => ?_) (fun v hv hv0 => ?_)
  · have he := congrFun (h.coe_coordinateRealizationHomeomorph_apply hJ
      (faceInclusion J.vertexScheme ρ x)) b
    rw [realizationToAmbient_faceInclusion] at he
    simpa only [φ, L, p, Fintype.linearCombination_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using he
  · have hsum : ∑ a, v a • p a = 0 := by
      ext i
      by_cases hi : i ∈ σ.val
      · have hz := congrFun hv0 ⟨i, hi⟩
        simpa only [L, Fintype.linearCombination_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hz
      · simp only [Finset.sum_apply, Pi.smul_apply, hpzero _ _ hi, smul_zero,
          Finset.sum_const_zero, Pi.zero_apply]
    exact funext fun a => (affineIndependent_vertexScheme_face ρ).eq_zero_of_sum_eq_zero
      (s := Finset.univ) hv hsum a (Finset.mem_univ a)

/-- Every finite geometric subdivision of the coordinate complex of a smooth triangulation
is a smooth triangulation of the same differentiability class. -/
theorem isSmoothTriangulation_coordinateRealizationHomeomorph_trans
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) {f : Realization K ≃ₜ M} (hf : TauCeti.IsSmoothTriangulation I n f) :
    TauCeti.IsSmoothTriangulation I n ((h.coordinateRealizationHomeomorph hJ).trans f) :=
  TauCeti.isSmoothTriangulation_iff.mpr fun ρ =>
    h.isSimplexImmersion_comp_coordinateRealizationHomeomorph hJ
      (TauCeti.isSmoothTriangulation_iff.mp hf) ρ

end Geometry.SimplicialComplex.IsSubdivision
