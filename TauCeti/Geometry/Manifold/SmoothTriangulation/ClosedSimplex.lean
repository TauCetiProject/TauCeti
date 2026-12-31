/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
import Mathlib.Geometry.Manifold.MFDeriv.UniqueDifferential
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
import TauCeti.Analysis.Convex.StdSimplex.Directions
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.Geometry.Manifold.ContMDiff.InverseOnImage
import TauCeti.Geometry.Manifold.ContMDiff.Submodule
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Closed top simplices of smooth triangulations

Let `κ : |K| ≃ₜ M` be a `Cⁿ` triangulation, `n ≤ ∞`, of a manifold modelled on a
finite-dimensional real space `E`, and let `σ` be a top simplex, one with `dim E + 1` vertices. This
file shows that `κ⁻¹` is regular on the whole closed simplex `κ(σ)`, boundary points included: the
set `κ(σ)` has unique derivatives, the barycentric coordinates of `κ⁻¹` on the vertices of `σ` are
`Cⁿ` within it, and at each of its points their derivative within `κ(σ)` maps the tangent space
isomorphically onto the directions of `σ`, the vectors with coordinate sum zero. On the open
simplex, whose image is open, the regularity is
`TauCeti.IsSmoothTriangulation.contMDiffOn_coordinates_symm` of
`TauCeti.Geometry.Manifold.SmoothTriangulation.TopSimplex`; the inverse function theorem used there
does not apply at the boundary.

Instead, `κ` is read on the plane of `σ` through its barycenter, parametrized by the directions of
the simplex. The points of the closed simplex correspond to a convex set with nonempty interior,
which has unique derivatives, and the immersion condition makes the derivative of the parametrized
map invertible at each of its points, since the space of directions has dimension `dim E`. A
continuous inverse of such a map is as regular as the map (`Set.LeftInvOn.contMDiffOn_image`).

The statements are proved for a single immersion of a simplex into `M` with an inverse on its image,
and then read on the closed simplices of a smooth triangulation.

## Main results

* `TauCeti.IsSimplexImmersion.uniqueMDiffOn_range`,
  `TauCeti.IsSmoothTriangulation.uniqueMDiffOn_image_range_faceInclusion`: the image of a closed top
  simplex has unique derivatives.
* `TauCeti.IsSimplexImmersion.contMDiffOn_coordinates`,
  `TauCeti.IsSmoothTriangulation.contMDiffOn_coordinates_symm_image_range_faceInclusion`: the
  barycentric coordinates of the inverse are `Cⁿ` on it.
* `TauCeti.IsSmoothTriangulation.contMDiffOn_image_range_faceInclusion_iff`: a map is `Cⁿ` on `κ(σ)`
  exactly when its composite with `κ` is `Cⁿ` within `σ` in barycentric coordinates.
* `TauCeti.IsSimplexImmersion.range_mfderivWithin_coordinates`,
  `TauCeti.IsSmoothTriangulation.range_mfderivWithin_coordinates_symm`: the range of their
  derivative is the space of directions of the simplex.

## References

* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Definitions 8.1–8.3.
-/

public section

open Set Function Module AbstractSimplicialComplex TauCeti.SetLike
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {ι : Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace IsSimplexImmersion

/-- **A top simplex immersion parametrized by the directions of the simplex.** A `Cⁿ` immersion `g`
of the closed simplex on `σ`, `|σ| = dim E + 1`, into a manifold modelled on `E` can be read as a
map `Φ` of a set `D` with unique derivatives in the space of vectors with coordinate sum zero, the
direction `v ∈ D` corresponding to the point with barycentric coordinates `w₀ + v`. The map `Φ` is
`Cⁿ` on `D`, with invertible derivative within `D` at every point, also for `n = 0`. -/
private theorem exists_parametrization {n : WithTop ℕ∞} {σ : Finset ι} {g : StandardSimplex σ → M}
    (h : IsSimplexImmersion I n g) (hcard : σ.card = finrank ℝ E + 1) :
    ∃ (w₀ : σ → ℝ) (D : Set (singleParityCheckCode ℝ σ)) (Φ : singleParityCheckCode ℝ σ → M),
      UniqueDiffOn ℝ D ∧ ContMDiffOn 𝓘(ℝ, singleParityCheckCode ℝ σ) I n Φ D ∧
      (∀ v ∈ D, ∃ A : singleParityCheckCode ℝ σ ≃L[ℝ] TangentSpace I (Φ v),
        HasMFDerivWithinAt 𝓘(ℝ, singleParityCheckCode ℝ σ) I Φ D v
          (A : singleParityCheckCode ℝ σ →L[ℝ] TangentSpace I (Φ v))) ∧
      (∀ v ∈ D, ∃ x : StandardSimplex σ, (fun a : σ ↦ x.val a) = w₀ + (v : σ → ℝ) ∧ Φ v = g x) ∧
      Φ '' D = range g := by
  obtain ⟨F, hFg, hF, hF'⟩ := isSimplexImmersion_iff.mp h
  set V := singleParityCheckCode ℝ σ
  have hσ : (0 : ℝ) < σ.card := by
    rw [hcard]
    positivity
  -- The barycenter, and the affine map `v ↦ w₀ + v` onto the plane of the simplex.
  let w₀ : σ → ℝ := fun _ ↦ (σ.card : ℝ)⁻¹
  have hw₀ : ∑ a, w₀ a = 1 := by simp [w₀, hσ.ne']
  set Δ := range fun t : Convexity.StdSimplex ℝ σ ↦ ⇑t.weights
  let D : Set V := {v | ∀ a, 0 ≤ (w₀ + (v : σ → ℝ)) a}
  have hmaps : MapsTo (fun v : V ↦ w₀ + (v : σ → ℝ)) D Δ :=
    fun _ hv ↦ (add_singleParityCheckCode_mem_range_weights_iff hw₀).2 hv
  have hD : UniqueDiffOn ℝ D :=
    uniqueDiffOn_setOf_add_singleParityCheckCode_nonneg fun _ ↦ inv_pos.2 hσ
  -- Every point of the simplex is the coordinate vector of a point of the closed simplex.
  have hsurj (v : V) (hv : w₀ + (v : σ → ℝ) ∈ Δ) : ∃ x : StandardSimplex σ,
      (fun a : σ ↦ x.val a) = w₀ + (v : σ → ℝ) ∧ F (w₀ + (v : σ → ℝ)) = g x := by
    simp only [Δ, ← Finset.range_standardSimplex_coordinates] at hv
    obtain ⟨x, hx⟩ := hv
    exact ⟨x, hx, by rw [← hFg x, ← hx]⟩
  refine ⟨w₀, D, fun v ↦ F (w₀ + (v : σ → ℝ)), hD,
    hF.comp ((singleParityCheckCode ℝ σ).contMDiff_const_add w₀).contMDiffOn hmaps, fun v hv ↦ ?_,
    fun v hv ↦ hsurj v (hmaps hv), Subset.antisymm ?_ ?_⟩
  · obtain ⟨t, ht : ⇑t.weights = w₀ + (v : σ → ℝ)⟩ := hmaps hv
    obtain ⟨F', hF'd, hF'inj⟩ := hF' t
    have hdim : finrank ℝ V = finrank ℝ E := by
      rw [finrank_singleParityCheckCode, Fintype.card_coe]
      omega
    obtain ⟨A, hA⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim).2
      (injective_comp_subtypeL_singleParityCheckCode hF'inj)
    exact ⟨A, hA ▸ (ht ▸ hF'd).comp_const_add_subtypeL hmaps⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, -, hx⟩ := hsurj v (hmaps hv)
    exact ⟨x, hx.symm⟩
  · rintro _ ⟨x, rfl⟩
    have hx := Finset.standardSimplex_coordinates_mem_range_weights x
    rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff] at hx
    have hxV : (fun a : σ ↦ x.val a) - w₀ ∈ V := by
      rw [mem_singleParityCheckCode]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hw₀, hx.2, sub_self]
    have heq : w₀ + ((⟨_, hxV⟩ : V) : σ → ℝ) = fun a : σ ↦ x.val a := add_sub_cancel _ _
    exact ⟨⟨_, hxV⟩, fun a ↦ (hx.1 a).trans_eq (congrFun heq a).symm,
      (congrArg F heq).trans (hFg x)⟩

variable {n : WithTop ℕ∞} {σ : Finset ι} {g : StandardSimplex σ → M}

/-- The image of an immersion of a closed simplex with `dim E + 1` vertices into a manifold modelled
on `E` has unique derivatives, also at the images of boundary points. -/
theorem uniqueMDiffOn_range (h : IsSimplexImmersion I n g)
    (hcard : σ.card = finrank ℝ E + 1) : UniqueMDiffOn I (range g) := by
  obtain ⟨w₀, D, Φ, hD, -, hΦ', -, himg⟩ := h.exists_parametrization hcard
  rw [← himg]
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨A, hA⟩ := hΦ' v hv
  exact (hD v hv).uniqueMDiffWithinAt.image_denseRange hA A.surjective.denseRange

/-- The regularity of the coordinates of the inverse of a top simplex immersion, and their
derivative. -/
private theorem coordinates_aux (h : IsSimplexImmersion I n g) (hcard : σ.card = finrank ℝ E + 1)
    {G : M → σ → ℝ} (hG : ∀ x, G (g x) = fun a : σ ↦ x.val a) (hGc : ContinuousOn G (range g)) :
    (∀ m : ℕ∞, n = m → IsManifold I n M → ContMDiffOn I 𝓘(ℝ, σ → ℝ) n G (range g)) ∧ ∀ y ∈ range g,
      ∃ G' : TangentSpace I y →L[ℝ] (σ → ℝ), HasMFDerivWithinAt I 𝓘(ℝ, σ → ℝ) G (range g) y G' ∧
        G'.range = singleParityCheckCode ℝ σ := by
  obtain ⟨w₀, D, Φ, hD, hΦ, hΦ', hΦg, himg⟩ := h.exists_parametrization hcard
  let V := singleParityCheckCode ℝ σ
  -- A linear projection `P` onto the directions turns `G` into a left inverse of `Φ`.
  obtain ⟨P₀, hP₀⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let P : (σ → ℝ) →L[ℝ] V := P₀.toContinuousLinearMap
  have hP (v : V) : P v = v := LinearMap.congr_fun hP₀ v
  let G₀ : M → V := fun y ↦ P (G y - w₀)
  have hGΦ (v : V) (hv : v ∈ D) : G (Φ v) = w₀ + (v : σ → ℝ) := by
    obtain ⟨x, hx, hxΦ⟩ := hΦg v hv
    rw [hxΦ, hG, hx]
  have hG₀ : LeftInvOn G₀ Φ D := fun v hv ↦ by
    simp only [G₀, hGΦ v hv, add_sub_cancel_left, hP]
  rw [← himg] at hGc ⊢
  have hG₀c : ContinuousOn G₀ (Φ '' D) :=
    P.continuous.comp_continuousOn (hGc.sub continuousOn_const)
  have hGG₀ : EqOn G (fun y ↦ w₀ + (G₀ y : σ → ℝ)) (Φ '' D) := by
    rintro _ ⟨v, hv, rfl⟩
    simp only [hGΦ v hv, hG₀ hv]
  refine ⟨?_, ?_⟩
  · rintro m rfl _
    refine (((singleParityCheckCode ℝ σ).contMDiff_const_add w₀).comp_contMDiffOn
      (hG₀.contMDiffOn_image hD hΦ (fun v hv ↦ ?_) hG₀c)).congr hGG₀
    obtain ⟨A, hA⟩ := hΦ' v hv
    rw [hA.mfderivWithin (hD v hv).uniqueMDiffWithinAt]
    exact ContinuousLinearMap.isInvertible_equiv
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨A, hA⟩ := hΦ' v hv
  have hmem := mem_image_of_mem Φ hv
  refine ⟨V.subtypeL ∘L (A.symm : TangentSpace I (Φ v) →L[ℝ] V),
    (((V.subtypeL.hasFDerivAt.const_add w₀).hasMFDerivAt (x := G₀ (Φ v))).comp_hasMFDerivWithinAt
      (Φ v) (hG₀.hasMFDerivWithinAt_image hv (hG₀c _ hmem) hA)).congr_mono hGG₀ (hGG₀ hmem)
        subset_rfl, ?_⟩
  have hA' : (A.symm : TangentSpace I (Φ v) →L[ℝ] V).range = ⊤ :=
    LinearMap.range_eq_top.2 A.symm.surjective
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp_of_range_eq_top _ hA',
    V.toLinearMap_subtypeL, V.range_subtype]

/-- **The inverse of a top simplex immersion is regular up to the boundary.** Let `g` be a `Cⁿ`
immersion, `n ≤ ∞`, of the closed simplex on `σ` into a manifold modelled on `E`, with
`|σ| = dim E + 1`, and let `G` recover the barycentric coordinates of `x` from `g x`, continuously
on the image. Then `G` is `Cⁿ` on the image of `g`, also at the images of boundary points. -/
theorem contMDiffOn_coordinates {n : ℕ∞} [IsManifold I n M] (h : IsSimplexImmersion I n g)
    (hcard : σ.card = finrank ℝ E + 1) {G : M → σ → ℝ} (hG : ∀ x, G (g x) = fun a : σ ↦ x.val a)
    (hGc : ContinuousOn G (range g)) : ContMDiffOn I 𝓘(ℝ, σ → ℝ) n G (range g) :=
  (h.coordinates_aux hcard hG hGc).1 n rfl inferInstance

/-- In the situation of `TauCeti.IsSimplexImmersion.contMDiffOn_coordinates`, the coordinates `G`
are differentiable within the image of `g`, also for `n = 0`. -/
theorem mdifferentiableOn_coordinates (h : IsSimplexImmersion I n g)
    (hcard : σ.card = finrank ℝ E + 1) {G : M → σ → ℝ} (hG : ∀ x, G (g x) = fun a : σ ↦ x.val a)
    (hGc : ContinuousOn G (range g)) : MDifferentiableOn I 𝓘(ℝ, σ → ℝ) G (range g) := fun y hy ↦
  let ⟨_, hG', _⟩ := (h.coordinates_aux hcard hG hGc).2 y hy
  hG'.mdifferentiableWithinAt

/-- In the situation of `TauCeti.IsSimplexImmersion.contMDiffOn_coordinates`, the derivative of the
coordinates `G` within the image of `g`, at each of its points, maps the tangent space onto the
directions of the simplex, the vectors with coordinate sum zero. As both have dimension `dim E`,
it is an isomorphism onto them. -/
theorem range_mfderivWithin_coordinates (h : IsSimplexImmersion I n g)
    (hcard : σ.card = finrank ℝ E + 1) {G : M → σ → ℝ}
    (hG : ∀ x, G (g x) = fun a : σ ↦ x.val a) (hGc : ContinuousOn G (range g)) {y : M}
    (hy : y ∈ range g) :
    (mfderivWithin I 𝓘(ℝ, σ → ℝ) G (range g) y).range = singleParityCheckCode ℝ σ := by
  obtain ⟨G', hG', hrange⟩ := (h.coordinates_aux hcard hG hGc).2 y hy
  rw [hG'.mfderivWithin (h.uniqueMDiffOn_range hcard y hy)]
  exact hrange

end IsSimplexImmersion

namespace IsSmoothTriangulation

variable {n : WithTop ℕ∞} {K : AbstractSimplicialComplex ι} {κ : Realization K ≃ₜ M}

/-- The barycentric coordinates of `κ⁻¹` are continuous. -/
private theorem continuous_coordinates_symm (σ : Finset ι) :
    Continuous fun y : M ↦ fun a : σ ↦ (κ.symm y).val a :=
  continuous_pi fun a ↦
    (continuous_apply a.val).comp ((continuous_realization_coe K).comp κ.symm.continuous)

/-- The barycentric coordinates of `κ⁻¹` recover those of a point of a closed simplex. -/
private theorem coordinates_symm_comp_faceInclusion (σ : Face K) (x : StandardSimplex σ.val) :
    (fun a : σ.val ↦ (κ.symm ((κ ∘ faceInclusion K σ) x)).val a) = fun a : σ.val ↦ x.val a := by
  simp only [comp_apply, Homeomorph.symm_apply_apply, faceInclusion_val]

/-- In a smooth triangulation of a manifold modelled on `E`, the image of a closed simplex with
`dim E + 1` vertices has unique derivatives, also at its boundary points. -/
theorem uniqueMDiffOn_image_range_faceInclusion (h : IsSmoothTriangulation I n κ) (σ : Face K)
    (hcard : σ.val.card = finrank ℝ E + 1) :
    UniqueMDiffOn I (κ '' range (faceInclusion K σ)) := by
  rw [← range_comp]
  exact (isSmoothTriangulation_iff.mp h σ).uniqueMDiffOn_range hcard

/-- **The barycentric coordinates of `κ⁻¹` are `Cⁿ` on a closed top simplex.** In a `Cⁿ`
triangulation `κ`, `n ≤ ∞`, of a manifold modelled on a finite-dimensional space `E`, let `σ` be a
face with `dim E + 1` vertices. The barycentric coordinates of `κ⁻¹` on the vertices of `σ` are
`Cⁿ` on the image of the closed simplex of `σ`, boundary points included. -/
theorem contMDiffOn_coordinates_symm_image_range_faceInclusion {n : ℕ∞} [IsManifold I n M]
    (h : IsSmoothTriangulation I n κ) (σ : Face K) (hcard : σ.val.card = finrank ℝ E + 1) :
    ContMDiffOn I 𝓘(ℝ, σ.val → ℝ) n (fun y : M ↦ fun a : σ.val ↦ (κ.symm y).val a)
      (κ '' range (faceInclusion K σ)) := by
  rw [← range_comp]
  exact (isSmoothTriangulation_iff.mp h σ).contMDiffOn_coordinates hcard
    (coordinates_symm_comp_faceInclusion σ) (continuous_coordinates_symm σ.val).continuousOn

/-- **Regularity on a closed top simplex in barycentric coordinates.** Let `κ` be a `Cⁿ`
triangulation, `n ≤ ∞`, of a manifold modelled on a finite-dimensional space `E`, and `σ` a face
with `dim E + 1` vertices. A map `p` is `Cⁿ` on `κ(σ)`, boundary points included, exactly when
`p ∘ κ` is, in barycentric coordinates on `σ`, the restriction of a map which is `Cⁿ` within the
standard simplex. -/
theorem contMDiffOn_image_range_faceInclusion_iff {n : ℕ∞} [IsManifold I n M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {p : M → N}
    (h : IsSmoothTriangulation I n κ) (σ : Face K) (hcard : σ.val.card = finrank ℝ E + 1) :
    ContMDiffOn I J n p (κ '' range (faceInclusion K σ)) ↔
      ∃ P : (σ.val → ℝ) → N,
        (∀ x : StandardSimplex σ.val, P (fun a ↦ x.val a) = p (κ (faceInclusion K σ x))) ∧
          ContMDiffOn 𝓘(ℝ, σ.val → ℝ) J n P
            (range fun t : Convexity.StdSimplex ℝ σ.val ↦ ⇑t.weights) := by
  constructor
  · intro hp
    obtain ⟨Φ, hΦg, hΦ, -⟩ := isSimplexImmersion_iff.mp (isSmoothTriangulation_iff.mp h σ)
    refine ⟨p ∘ Φ, fun x ↦ congrArg p (hΦg x), hp.comp hΦ ?_⟩
    rw [← Finset.range_standardSimplex_coordinates]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, mem_range_self x, (hΦg x).symm⟩
  · rintro ⟨P, hPg, hP⟩
    have hco (x : StandardSimplex σ.val) :
        (fun a : σ.val ↦ (κ.symm (κ (faceInclusion K σ x))).val a) = fun a : σ.val ↦ x.val a := by
      simp only [Homeomorph.symm_apply_apply, faceInclusion_val]
    refine (hP.comp (h.contMDiffOn_coordinates_symm_image_range_faceInclusion σ hcard)
      ?_).congr ?_
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [mem_preimage, hco]
      exact Finset.standardSimplex_coordinates_mem_range_weights x
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [comp_apply, hco, hPg]

/-- The barycentric coordinates of `κ⁻¹` on the vertices of a top simplex `σ` are differentiable
within the closed simplex `κ(σ)`, whatever the class of the triangulation. -/
theorem mdifferentiableOn_coordinates_symm_image_range_faceInclusion
    (h : IsSmoothTriangulation I n κ) (σ : Face K) (hcard : σ.val.card = finrank ℝ E + 1) :
    MDifferentiableOn I 𝓘(ℝ, σ.val → ℝ) (fun y : M ↦ fun a : σ.val ↦ (κ.symm y).val a)
      (κ '' range (faceInclusion K σ)) := by
  rw [← range_comp]
  exact (isSmoothTriangulation_iff.mp h σ).mdifferentiableOn_coordinates hcard
    (coordinates_symm_comp_faceInclusion σ) (continuous_coordinates_symm σ.val).continuousOn

/-- In the situation of
`TauCeti.IsSmoothTriangulation.contMDiffOn_coordinates_symm_image_range_faceInclusion`, at every
point `y` of the closed simplex `κ(σ)` the derivative of the barycentric coordinates of `κ⁻¹` within
`κ(σ)` maps the tangent space at `y` onto the directions of `σ`, the vectors with coordinate sum
zero. -/
theorem range_mfderivWithin_coordinates_symm (h : IsSmoothTriangulation I n κ) (σ : Face K)
    (hcard : σ.val.card = finrank ℝ E + 1) {y : M} (hy : y ∈ κ '' range (faceInclusion K σ)) :
    (mfderivWithin I 𝓘(ℝ, σ.val → ℝ) (fun y : M ↦ fun a : σ.val ↦ (κ.symm y).val a)
      (κ '' range (faceInclusion K σ)) y).range = singleParityCheckCode ℝ σ.val := by
  rw [← range_comp] at hy ⊢
  exact (isSmoothTriangulation_iff.mp h σ).range_mfderivWithin_coordinates hcard
    (coordinates_symm_comp_faceInclusion σ) (continuous_coordinates_symm σ.val).continuousOn hy

end IsSmoothTriangulation

end TauCeti
