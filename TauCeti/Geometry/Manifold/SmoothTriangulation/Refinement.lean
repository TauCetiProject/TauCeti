/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Refinement
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Basic
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Immersion

/-!
# Smooth triangulations under geometric refinement

A finite geometric subdivision of the coordinate complex of a smooth triangulation is again
a smooth triangulation, with the same differentiability exponent. Each new simplex lies in
an old one; its barycentric map is linear and injective on the directions of the new simplex.
This permits subdivisions chosen to agree with prescribed triangulations on overlaps in the
construction of smooth triangulations.

The same holds for star immersions into a manifold, and in particular into a normed space:
composing a star immersion of `K` with the refinement homeomorphism gives a star immersion of the
subdivision, since each closed simplex of the subdivision maps affinely into a closed simplex of
`K`, carrying segments to segments (`exists_faceInclusion_eq_and_isSimplexImmersion_comp`).

## Main results

In the namespace `Geometry.SimplicialComplex.IsSubdivision`:

* `isSmoothTriangulation_coordinateRealizationHomeomorph_trans`: a finite geometric refinement of
  a smooth triangulation is a smooth triangulation.
* `isStarMImmersion_comp_coordinateRealizationHomeomorph`: a finite geometric refinement of a star
  immersion into a manifold is a star immersion.
* `isStarImmersion_comp_coordinateRealizationHomeomorph`: the same for star immersions into a
  normed space.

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

/-- On a closed simplex `ρ` of a finite geometric refinement, the refinement homeomorphism is the
inclusion of a closed simplex `σ` of `K` read through a map `φ` of barycentric coordinates, which
carries segments to segments and `Cⁿ` immersions of the closed simplex on `σ` to `Cⁿ` immersions
of the closed simplex on `ρ`. -/
theorem exists_faceInclusion_eq_and_isSimplexImmersion_comp
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) (ρ : Face J.vertexScheme) :
    ∃ (σ : Face K) (φ : StandardSimplex ρ.val → StandardSimplex σ.val),
      (∀ z, faceInclusion K σ (φ z) =
        h.coordinateRealizationHomeomorph hJ (faceInclusion J.vertexScheme ρ z)) ∧
      (∀ b x t, φ (StandardSimplex.lineMap b x t) = StandardSimplex.lineMap (φ b) (φ x) t) ∧
      ∀ g : StandardSimplex σ.val → M, TauCeti.IsSimplexImmersion I n g →
        TauCeti.IsSimplexImmersion I n (g ∘ φ) := by
  classical
  obtain ⟨σ, φ, hφ, hline⟩ := h.exists_coordinateRealizationHomeomorph_comp_lineMap_eq hJ ρ
  let e := h.coordinateRealizationHomeomorph hJ
  refine ⟨σ, φ, hφ, fun b x t => faceInclusion_injective K σ ?_, fun g hg => ?_⟩
  · rw [hφ]
    exact congrFun (hline b x) t
  have hφv (x : StandardSimplex ρ.val) :
      (φ x : ι →₀ ℝ) = (e (faceInclusion J.vertexScheme ρ x)).val := by
    rw [← faceInclusion_val K σ, hφ]
  have hs (x : StandardSimplex ρ.val) :
      (e (faceInclusion J.vertexScheme ρ x)).val.support ⊆ σ.val :=
    hφv x ▸ (φ x).support_subset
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
  refine hg.comp_linear L (fun x => funext fun b => ?_) (fun v hv hv0 => ?_)
  · have he := congrFun (h.coe_coordinateRealizationHomeomorph_apply hJ
      (faceInclusion J.vertexScheme ρ x)) b
    rw [realizationToAmbient_faceInclusion, ← hφv] at he
    simpa only [L, p, Fintype.linearCombination_apply, Finset.sum_apply,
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

/-- A geometric refinement preserves simplexwise immersions, even for maps which are not
globally injective. -/
theorem isSimplexImmersion_comp_coordinateRealizationHomeomorph
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) {f : Realization K → M}
    (hf : ∀ σ : Face K, TauCeti.IsSimplexImmersion I n (f ∘ faceInclusion K σ))
    (ρ : Face J.vertexScheme) :
    TauCeti.IsSimplexImmersion I n
      (f ∘ h.coordinateRealizationHomeomorph hJ ∘ faceInclusion J.vertexScheme ρ) := by
  obtain ⟨σ, φ, hφ, -, himm⟩ :=
    h.exists_faceInclusion_eq_and_isSimplexImmersion_comp (I := I) (M := M) (n := n) hJ ρ
  have hfactor : f ∘ h.coordinateRealizationHomeomorph hJ ∘ faceInclusion J.vertexScheme ρ =
      (f ∘ faceInclusion K σ) ∘ φ :=
    funext fun x => by simp only [comp_apply, hφ]
  rw [hfactor]
  exact himm _ (hf σ)

/-- Every finite geometric subdivision of the coordinate complex of a smooth triangulation
is a smooth triangulation of the same differentiability class. -/
theorem isSmoothTriangulation_coordinateRealizationHomeomorph_trans
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) {f : Realization K ≃ₜ M} (hf : TauCeti.IsSmoothTriangulation I n f) :
    TauCeti.IsSmoothTriangulation I n ((h.coordinateRealizationHomeomorph hJ).trans f) :=
  TauCeti.isSmoothTriangulation_iff.mpr fun ρ =>
    h.isSimplexImmersion_comp_coordinateRealizationHomeomorph hJ
      (TauCeti.isSmoothTriangulation_iff.mp hf) ρ

/-- A finite geometric refinement preserves star immersions into a manifold: composing a `Cⁿ`
star immersion of `K` into `M` with the refinement homeomorphism gives a `Cⁿ` star immersion of
the subdivision. -/
theorem isStarMImmersion_comp_coordinateRealizationHomeomorph
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) {f : Realization K → M} (hf : TauCeti.IsStarMImmersion I n f) :
    TauCeti.IsStarMImmersion I n (f ∘ h.coordinateRealizationHomeomorph hJ) := by
  choose σ φ hφ hseg himm using h.exists_faceInclusion_eq_and_isSimplexImmersion_comp (I := I)
    (M := M) (n := n) hJ
  exact hf.comp_of_forall_faceInclusion (h.coordinateRealizationHomeomorph hJ).injective σ φ
    (fun ρ z => (hφ ρ z).symm) hseg himm

/-- A finite geometric refinement preserves star immersions: composing a `Cⁿ` star immersion of
`K` with the refinement homeomorphism gives a `Cⁿ` star immersion of the subdivision. -/
theorem isStarImmersion_comp_coordinateRealizationHomeomorph {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) {f : Realization K → F} (hf : TauCeti.IsStarImmersion n f) :
    TauCeti.IsStarImmersion n (f ∘ h.coordinateRealizationHomeomorph hJ) :=
  TauCeti.isStarMImmersion_modelWithCornersSelf_iff.mp
    (h.isStarMImmersion_comp_coordinateRealizationHomeomorph hJ
      (TauCeti.isStarMImmersion_modelWithCornersSelf_iff.mpr hf))

end Geometry.SimplicialComplex.IsSubdivision
