/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Chart
public import TauCeti.Geometry.Manifold.SmoothTriangulation.StarImmersion
import TauCeti.Geometry.Manifold.MFDeriv.Chart.CoordChange

/-!
# Star immersions of complexes into manifolds

Munkres defines a map `f : |K| → M` of a complex into a manifold to be an *immersion* if it is
`Cⁿ` with injective differential on every closed simplex and, at every point `b`, its differential
is injective on the closed star of `b`, the differential being read in a coordinate chart at
`f b` (Munkres, Definitions 8.1–8.3). We call these maps star immersions into `M`
(`TauCeti.IsStarMImmersion`), extending the Euclidean notion `TauCeti.IsStarImmersion`: for a
normed space with its trivial model they are the same maps
(`TauCeti.isStarMImmersion_modelWithCornersSelf_iff`).

Smooth triangulations are star immersions, by Munkres' Theorem 8.4
(`TauCeti.IsSmoothTriangulation.isStarMImmersion`, in
`TauCeti.Geometry.Manifold.SmoothTriangulation.Differential`). The construction of a smooth
triangulation of a manifold needs the more general notion: the complexes built along the way are
embedded in `M` without covering it, and are enlarged one coordinate chart at a time. Such a step
reads the embedded complex in a chart, where the Euclidean secant approximation, fitting and
gluing theorems apply, and carries the result back to `M`. The two transfers are
`TauCeti.IsStarMImmersion.isStarImmersion_extChartAt_comp_realizationMap`, which reads a star
immersion into `M` on a subcomplex mapped into the source of an extended chart, and
`TauCeti.IsStarImmersion.isStarMImmersion_extChartAt_symm_comp`, which carries a Euclidean star
immersion with image in the target of an extended chart back to `M`.

The star condition is stated in the preferred chart at the image of the point. On a `C¹`
manifold it holds in every extended chart whose source contains that image
(`TauCeti.IsStarMImmersion.eq_of_hasDerivWithinAt_extChartAt`): along a segment leaving the point,
derivatives read in two charts differ by the tangent coordinate change, which is injective.

## Main definitions

* `TauCeti.IsStarMImmersion I n f`: `f` is a `Cⁿ` immersion on every closed simplex, and its
  differential at every point, read in the chart at the image of that point, is injective on the
  closed star of the point.

## Main results

* `TauCeti.IsStarMImmersion.eq_of_hasDerivWithinAt_extChartAt`: on a `C¹` manifold, the star
  condition holds in every extended chart whose source contains the image of the point.
* `TauCeti.isStarMImmersion_modelWithCornersSelf_iff`: into a normed space with its trivial model,
  star immersions into the manifold are the Euclidean star immersions.
* `TauCeti.IsStarMImmersion.comp_realizationMap`: a star immersion restricts to a star immersion
  of every subcomplex.
* `TauCeti.isStarImmersion_extChartAt_comp_iff`: a map into the source of an extended chart is a
  star immersion into `M` exactly when its chart expression is a Euclidean star immersion.
* `TauCeti.IsStarMImmersion.isStarImmersion_extChartAt_comp_realizationMap`: on a subcomplex
  mapped into the source of an extended chart, a star immersion reads as a Euclidean star
  immersion.
* `TauCeti.IsStarImmersion.isStarMImmersion_extChartAt_symm_comp`: a Euclidean star immersion
  with image in the target of an extended chart is carried by the inverse chart to a star
  immersion into `M`.
* `TauCeti.IsStarMImmersion.comp_edgewiseSubdivisionRealizationMap`: a star immersion read on an
  edgewise subdivision is a star immersion of the subdivision.
* `TauCeti.IsStarMImmersion.comp_realizationMap_of_injective`: a star immersion read through an
  injective simplicial map is a star immersion.


## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Definitions 8.1–8.3, Theorem 8.4, and Section 10.
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

open Set Function AbstractSimplicialComplex TauCeti.SetLike
open scoped Manifold ContDiff

namespace TauCeti

variable {ι : Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m n : WithTop ℕ∞}
  {K : AbstractSimplicialComplex ι}

variable (I n) in
/-- A map `f` from the realization of a complex into a manifold is a `Cⁿ` *star immersion*
(Munkres' immersion of a complex into a manifold) if it is a `Cⁿ` immersion on every closed
simplex, and at every point `b` its differential, read in the extended chart at `f b`, is injective
on the closed star of `b`. The differential at `b` sends a point `x` of a closed simplex containing
`b` to the derivative at `0`, from the right, of the chart expression of
`t ↦ f (b + t • (x - b))`. Injectivity on the closed star asks that two points `x` and `y` of
closed simplices containing `b` with the same image are equal, also when they lie in different
simplices.

On a `C¹` manifold the condition does not depend on the chart at `f b`
(`TauCeti.IsStarMImmersion.eq_of_hasDerivWithinAt_extChartAt`), and for maps into a normed space
it is `TauCeti.IsStarImmersion` (`TauCeti.isStarMImmersion_modelWithCornersSelf_iff`). -/
def IsStarMImmersion (f : Realization K → M) : Prop :=
  (∀ σ : Face K, IsSimplexImmersion I n (f ∘ faceInclusion K σ)) ∧
    ∀ (σ τ : Face K) (b x : StandardSimplex σ.val) (b' y : StandardSimplex τ.val) (u : E),
      (b : ι →₀ ℝ) = b' →
      HasDerivWithinAt (IccExtend zero_le_one
        (extChartAt I (f (faceInclusion K σ b)) ∘ f ∘ faceInclusion K σ ∘
          StandardSimplex.lineMap b x)) u (Icc 0 1) 0 →
      HasDerivWithinAt (IccExtend zero_le_one
        (extChartAt I (f (faceInclusion K σ b)) ∘ f ∘ faceInclusion K τ ∘
          StandardSimplex.lineMap b' y)) u (Icc 0 1) 0 →
      (x : ι →₀ ℝ) = y

/-- Unfold `TauCeti.IsStarMImmersion`. -/
theorem isStarMImmersion_iff {f : Realization K → M} :
    IsStarMImmersion I n f ↔
      (∀ σ : Face K, IsSimplexImmersion I n (f ∘ faceInclusion K σ)) ∧
        ∀ (σ τ : Face K) (b x : StandardSimplex σ.val) (b' y : StandardSimplex τ.val) (u : E),
          (b : ι →₀ ℝ) = b' →
          HasDerivWithinAt (IccExtend zero_le_one
            (extChartAt I (f (faceInclusion K σ b)) ∘ f ∘ faceInclusion K σ ∘
              StandardSimplex.lineMap b x)) u (Icc 0 1) 0 →
          HasDerivWithinAt (IccExtend zero_le_one
            (extChartAt I (f (faceInclusion K σ b)) ∘ f ∘ faceInclusion K τ ∘
              StandardSimplex.lineMap b' y)) u (Icc 0 1) 0 →
          (x : ι →₀ ℝ) = y :=
  Iff.rfl

/-- For maps into a normed space with its trivial model, star immersions into the manifold are the
Euclidean star immersions: every extended chart of the model space is the identity. -/
@[simp]
theorem isStarMImmersion_modelWithCornersSelf_iff {f : Realization K → E} :
    IsStarMImmersion 𝓘(ℝ, E) n f ↔ IsStarImmersion n f := by
  simp only [isStarMImmersion_iff, isStarImmersion_iff, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_comp]

/-- The segment curve from `b` towards `x` in a closed simplex, followed by a map `g`, extended to
`ℝ` by `IccExtend`, is continuous when `g` is, and starts at `g b`. -/
private theorem continuous_IccExtend_lineMap {σ : Finset ι} {X : Type*} [TopologicalSpace X]
    {g : StandardSimplex σ → X} (hg : Continuous g) (b x : StandardSimplex σ) :
    Continuous (IccExtend zero_le_one (g ∘ StandardSimplex.lineMap b x)) ∧
      IccExtend zero_le_one (g ∘ StandardSimplex.lineMap b x) 0 = g b := by
  refine ⟨continuous_IccExtend_iff.2 (hg.comp (StandardSimplex.continuous_lineMap b x)), ?_⟩
  rw [IccExtend_left, comp_apply]
  exact congrArg g (StandardSimplex.lineMap_zero b x)

/-- Read along a segment of a closed simplex leaving `b`, a map which is continuous on the closed
simplex changes its derivative at `0` between two extended charts whose sources contain the image
of `b` by the tangent coordinate change. -/
private theorem hasDerivWithinAt_IccExtend_extChartAt [IsManifold I 1 M] {σ : Finset ι}
    {g : StandardSimplex σ → M} (hg : Continuous g) {b x : StandardSimplex σ} {x₀ x₁ : M} {u : E}
    (hb : g b ∈ (extChartAt I x₀).source ∩ (extChartAt I x₁).source)
    (hd : HasDerivWithinAt (IccExtend zero_le_one
      (extChartAt I x₀ ∘ g ∘ StandardSimplex.lineMap b x)) u (Icc 0 1) 0) :
    HasDerivWithinAt (IccExtend zero_le_one (extChartAt I x₁ ∘ g ∘ StandardSimplex.lineMap b x))
      (tangentCoordChange I x₀ x₁ (g b) u) (Icc 0 1) 0 := by
  obtain ⟨hc, h0⟩ := continuous_IccExtend_lineMap hg b x
  -- `IccExtend` of a composite is the composite with `IccExtend`, by definition of `IccExtend`.
  have hcomp (φ : M → E) : IccExtend zero_le_one (φ ∘ g ∘ StandardSimplex.lineMap b x) =
      φ ∘ IccExtend zero_le_one (g ∘ StandardSimplex.lineMap b x) :=
    funext fun t => by simp only [IccExtend_apply, comp_apply]
  rw [hcomp] at hd ⊢
  rw [← h0] at hb ⊢
  exact hd.extChartAt_comp_tangentCoordChange hc.continuousWithinAt hb

/-- Read along segments of two closed simplices leaving a common point `b`, a map `F` of the
realization which is continuous on both closed simplices changes both derivatives at `0` between
two extended charts whose sources contain `F b` by the same tangent coordinate change. -/
private theorem hasDerivWithinAt_IccExtend_extChartAt_of_star [IsManifold I 1 M]
    {F : Realization K → M} {σ τ : Face K} (hσ : Continuous (F ∘ faceInclusion K σ))
    (hτ : Continuous (F ∘ faceInclusion K τ)) {b x : StandardSimplex σ.val}
    {b' y : StandardSimplex τ.val} (hb : (b : ι →₀ ℝ) = b') {x₀ x₁ : M} {u : E}
    (hp : F (faceInclusion K σ b) ∈ (extChartAt I x₀).source ∩ (extChartAt I x₁).source)
    (hx : HasDerivWithinAt (IccExtend zero_le_one
      (extChartAt I x₀ ∘ F ∘ faceInclusion K σ ∘ StandardSimplex.lineMap b x)) u (Icc 0 1) 0)
    (hy : HasDerivWithinAt (IccExtend zero_le_one
      (extChartAt I x₀ ∘ F ∘ faceInclusion K τ ∘ StandardSimplex.lineMap b' y)) u (Icc 0 1) 0) :
    HasDerivWithinAt (IccExtend zero_le_one
        (extChartAt I x₁ ∘ F ∘ faceInclusion K σ ∘ StandardSimplex.lineMap b x))
        (tangentCoordChange I x₀ x₁ (F (faceInclusion K σ b)) u) (Icc 0 1) 0 ∧
      HasDerivWithinAt (IccExtend zero_le_one
        (extChartAt I x₁ ∘ F ∘ faceInclusion K τ ∘ StandardSimplex.lineMap b' y))
        (tangentCoordChange I x₀ x₁ (F (faceInclusion K σ b)) u) (Icc 0 1) 0 := by
  have hbp : (F ∘ faceInclusion K τ) b' = F (faceInclusion K σ b) := by
    rw [comp_apply]
    exact congrArg F (Subtype.ext (by rw [faceInclusion_val, faceInclusion_val, hb]))
  refine ⟨hasDerivWithinAt_IccExtend_extChartAt hσ hp hx, ?_⟩
  rw [← hbp]
  exact hasDerivWithinAt_IccExtend_extChartAt hτ (by rwa [hbp]) hy

namespace IsStarMImmersion

variable {f : Realization K → M}

/-- A star immersion is an immersion on every closed simplex. -/
theorem isSimplexImmersion (h : IsStarMImmersion I n f) (σ : Face K) :
    IsSimplexImmersion I n (f ∘ faceInclusion K σ) :=
  h.1 σ

/-- A `Cⁿ` star immersion is a `Cᵐ` star immersion for every `m ≤ n`. -/
theorem of_le (h : IsStarMImmersion I n f) (hmn : m ≤ n) : IsStarMImmersion I m f :=
  ⟨fun σ => (h.1 σ).of_le hmn, h.2⟩

/-- A star immersion is continuous. -/
theorem continuous (h : IsStarMImmersion I n f) : Continuous f :=
  continuous_iff_faceInclusion.2 fun σ => (h.1 σ).continuous

/-- **The star condition in any chart.** Let `f` be a star immersion into a `C¹` manifold, read in
an extended chart whose source contains the image of a point `b`. If `f` has, in that chart, the
same derivative from the right along the segments from `b` to points `x` and `y` of closed
simplices containing `b`, then `x = y`. The definition asks this only for the chart at `f b`. -/
theorem eq_of_hasDerivWithinAt_extChartAt [IsManifold I 1 M] (h : IsStarMImmersion I n f)
    {x₀ : M} {σ τ : Face K} {b x : StandardSimplex σ.val} {b' y : StandardSimplex τ.val} {u : E}
    (hb : (b : ι →₀ ℝ) = b') (hb₀ : f (faceInclusion K σ b) ∈ (extChartAt I x₀).source)
    (hx : HasDerivWithinAt (IccExtend zero_le_one
      (extChartAt I x₀ ∘ f ∘ faceInclusion K σ ∘ StandardSimplex.lineMap b x)) u (Icc 0 1) 0)
    (hy : HasDerivWithinAt (IccExtend zero_le_one
      (extChartAt I x₀ ∘ f ∘ faceInclusion K τ ∘ StandardSimplex.lineMap b' y)) u (Icc 0 1) 0) :
    (x : ι →₀ ℝ) = y :=
  have hd := hasDerivWithinAt_IccExtend_extChartAt_of_star (h.1 σ).continuous (h.1 τ).continuous
    hb ⟨hb₀, mem_extChartAt_source _⟩ hx hy
  h.2 σ τ b x b' y _ hb hd.1 hd.2

/-- **Restricting a star immersion to a subcomplex.** A star immersion of a complex `K`, read on a
subcomplex `L` through the inclusion of realizations, is a star immersion of `L`. -/
theorem comp_realizationMap (h : IsStarMImmersion I n f) {L : AbstractSimplicialComplex ι}
    (hLK : L ≤ K) : IsStarMImmersion I n (f ∘ realizationMap hLK) := by
  have hR (σ : Face L) (z : StandardSimplex σ.val) :
      realizationMap hLK (faceInclusion L σ z) = faceInclusion K ⟨σ.val, hLK σ.property⟩ z :=
    congrFun (realizationMap_comp_faceInclusion hLK σ) z
  have hseg (σ : Face L) (b x : StandardSimplex σ.val) (φ : M → E) :
      φ ∘ (f ∘ realizationMap hLK) ∘ faceInclusion L σ ∘ StandardSimplex.lineMap b x =
        φ ∘ f ∘ faceInclusion K ⟨σ.val, hLK σ.property⟩ ∘ StandardSimplex.lineMap b x :=
    funext fun t => by simp only [comp_apply, hR]
  refine ⟨fun σ => ?_, fun σ τ b x b' y u hb hx hy => ?_⟩
  · have hcomp : (f ∘ realizationMap hLK) ∘ faceInclusion L σ =
        f ∘ faceInclusion K ⟨σ.val, hLK σ.property⟩ :=
      funext fun z => by simp only [comp_apply, hR]
    rw [hcomp]
    exact h.1 _
  · have hb₀ : (f ∘ realizationMap hLK) (faceInclusion L σ b) =
        f (faceInclusion K ⟨σ.val, hLK σ.property⟩ b) := by
      simp only [comp_apply, hR]
    rw [hseg, hb₀] at hx hy
    exact h.2 ⟨σ.val, hLK σ.property⟩ ⟨τ.val, hLK τ.property⟩ b x b' y u hb hx hy

/-- **A star immersion read in a chart.** A star immersion into a `Cⁿ` and `C¹` manifold whose
image lies in the source of an extended chart is, read in that chart, a Euclidean `Cⁿ` star
immersion. -/
theorem isStarImmersion_extChartAt_comp [IsManifold I n M] [IsManifold I 1 M]
    (h : IsStarMImmersion I n f) {x₀ : M} (hf : range f ⊆ (extChartAt I x₀).source) :
    IsStarImmersion n (extChartAt I x₀ ∘ f) := by
  refine isStarImmersion_iff.mpr ⟨fun σ => ?_, fun σ τ b x b' y u hb hx hy => ?_⟩
  · rw [comp_assoc]
    exact (h.1 σ).extChartAt_comp ((range_comp_subset_range _ _).trans hf)
  · rw [comp_assoc] at hx hy
    exact h.eq_of_hasDerivWithinAt_extChartAt hb (hf (mem_range_self _)) hx hy

/-- **A star immersion read in a chart, on a subcomplex.** Let `f` be a star immersion into a `Cⁿ`
and `C¹` manifold, and `L` a subcomplex whose realization `f` maps into the source of an extended
chart `φ`. Then `φ ∘ f` on `|L|` is a Euclidean `Cⁿ` star immersion. -/
theorem isStarImmersion_extChartAt_comp_realizationMap [IsManifold I n M] [IsManifold I 1 M]
    (h : IsStarMImmersion I n f) {L : AbstractSimplicialComplex ι} (hLK : L ≤ K) {x₀ : M}
    (hL : range (f ∘ realizationMap hLK) ⊆ (extChartAt I x₀).source) :
    IsStarImmersion n (extChartAt I x₀ ∘ f ∘ realizationMap hLK) :=
  (h.comp_realizationMap hLK).isStarImmersion_extChartAt_comp hL

end IsStarMImmersion

/-- **Carrying a Euclidean star immersion into a manifold.** A Euclidean `Cⁿ` star immersion with
image in the target of an extended chart of a `Cⁿ` and `C¹` manifold is carried by the inverse
chart to a `Cⁿ` star immersion into the manifold. -/
theorem IsStarImmersion.isStarMImmersion_extChartAt_symm_comp [IsManifold I n M]
    [IsManifold I 1 M] {g : Realization K → E} (h : IsStarImmersion n g) {x₀ : M}
    (hg : range g ⊆ (extChartAt I x₀).target) :
    IsStarMImmersion I n ((extChartAt I x₀).symm ∘ g) := by
  have hc (σ : Face K) : Continuous (((extChartAt I x₀).symm ∘ g) ∘ faceInclusion K σ) := by
    rw [comp_assoc]
    exact ((h.isSimplexImmersion σ).extChartAt_symm_comp
      ((range_comp_subset_range _ _).trans hg)).continuous
  -- Read in the chart at `x₀` the map is `g` again, since `g` lands in the chart target.
  have hg' (σ : Face K) (b x : StandardSimplex σ.val) :
      IccExtend zero_le_one (extChartAt I x₀ ∘ ((extChartAt I x₀).symm ∘ g) ∘ faceInclusion K σ ∘
        StandardSimplex.lineMap b x) =
        IccExtend zero_le_one (g ∘ faceInclusion K σ ∘ StandardSimplex.lineMap b x) := by
    congr 1
    funext t
    exact (extChartAt I x₀).right_inv (hg (mem_range_self _))
  refine ⟨fun σ => ?_, fun σ τ b x b' y u hb hx hy => ?_⟩
  · rw [comp_assoc]
    exact (h.isSimplexImmersion σ).extChartAt_symm_comp ((range_comp_subset_range _ _).trans hg)
  · obtain ⟨hx', hy'⟩ := hasDerivWithinAt_IccExtend_extChartAt_of_star (x₁ := x₀) (hc σ) (hc τ) hb
      ⟨mem_extChartAt_source _, (extChartAt I x₀).map_target (hg (mem_range_self _))⟩ hx hy
    rw [hg'] at hx' hy'
    exact (isStarImmersion_iff.mp h).2 σ τ b x b' y _ hb hx' hy'

/-- A map into the source of an extended chart of a `Cⁿ` and `C¹` manifold is a `Cⁿ` star
immersion exactly when its chart expression is a Euclidean `Cⁿ` star immersion. -/
theorem isStarImmersion_extChartAt_comp_iff [IsManifold I n M] [IsManifold I 1 M] {x₀ : M}
    {f : Realization K → M} (hf : range f ⊆ (extChartAt I x₀).source) :
    IsStarImmersion n (extChartAt I x₀ ∘ f) ↔ IsStarMImmersion I n f := by
  refine ⟨fun h => ?_, fun h => h.isStarImmersion_extChartAt_comp hf⟩
  have hf' : (extChartAt I x₀).symm ∘ (extChartAt I x₀ ∘ f) = f :=
    funext fun z => (extChartAt I x₀).left_inv (hf (mem_range_self z))
  rw [← hf']
  refine h.isStarMImmersion_extChartAt_symm_comp ?_
  rintro _ ⟨z, rfl⟩
  exact (extChartAt I x₀).map_source (hf (mem_range_self z))

/-! ### Edgewise subdivisions and relabelling -/

section Relabelling

open _root_.PreAbstractSimplicialComplex

/-- **Edgewise subdivisions of star immersions.** A star immersion `f` of a complex on a linearly
ordered vertex type, read on the `k`-th edgewise subdivision through the canonical map onto `|K|`,
is a star immersion of the subdivision. On every simplex of the subdivision the canonical map is
an injective linear map into a closed simplex of `K`, which carries segments to segments. -/
theorem IsStarMImmersion.comp_edgewiseSubdivisionRealizationMap [LinearOrder ι]
    {f : Realization K → M} (h : IsStarMImmersion I n f) (k : ℕ) :
    IsStarMImmersion I n (f ∘ edgewiseSubdivisionRealizationMap K k) := by
  -- The canonical map sends the simplex `ρ` into the face of `K` spanned by its entries.
  have hρσ (ρ : Face (K.edgewiseSubdivision k)) : ∀ u ∈ ρ.val, ∀ l, u.val l ∈
      (⟨_, biUnion_image_mem_of_mem_edgewiseSubdivision ρ.property⟩ : Face K).val :=
    fun u hu l => Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
  have hfactor (ρ : Face (K.edgewiseSubdivision k)) (z : StandardSimplex ρ.val) :
      edgewiseSubdivisionRealizationMap K k (faceInclusion _ ρ z) =
        faceInclusion K _ (edgewiseSubdivisionFaceMap (hρσ ρ) z) :=
    congrFun (edgewiseSubdivisionRealizationMap_comp_faceInclusion ρ _ (hρσ ρ)) z
  have hseg (ρ : Face (K.edgewiseSubdivision k)) (b x : StandardSimplex ρ.val) :
      (f ∘ edgewiseSubdivisionRealizationMap K k) ∘ faceInclusion _ ρ ∘
          StandardSimplex.lineMap b x =
        f ∘ faceInclusion K _ ∘ StandardSimplex.lineMap (edgewiseSubdivisionFaceMap (hρσ ρ) b)
          (edgewiseSubdivisionFaceMap (hρσ ρ) x) :=
    funext fun t => by
      simp only [comp_apply, hfactor, edgewiseSubdivisionFaceMap_lineMap]
  refine ⟨fun ρ => ?_, fun ρ τ b x b' y u hb hx hy => ?_⟩
  · have hcomp : (f ∘ edgewiseSubdivisionRealizationMap K k) ∘ faceInclusion _ ρ =
        (f ∘ faceInclusion K _) ∘ edgewiseSubdivisionFaceMap (hρσ ρ) :=
      funext fun z => congrArg f (hfactor ρ z)
    rw [hcomp]
    exact (h.1 _).comp_edgewiseSubdivisionFaceMap ρ.property (hρσ ρ)
  · -- Read in `K`, both segments leave the same point, and their endpoints are identified.
    have hval (ρ : Face (K.edgewiseSubdivision k)) (z : StandardSimplex ρ.val) :
        (edgewiseSubdivisionFaceMap (hρσ ρ) z : ι →₀ ℝ) =
          edgewiseSubdivisionRealizationMap K k (faceInclusion _ ρ z) := by
      rw [hfactor, faceInclusion_val]
    have hbb : faceInclusion _ ρ b = faceInclusion _ τ b' :=
      Subtype.ext (by rw [faceInclusion_val, faceInclusion_val, hb])
    rw [hseg] at hx hy
    rw [comp_apply, hfactor] at hx hy
    have hxy := h.2 _ _ _ _ _ _ u (by rw [hval, hval, hbb]) hx hy
    rw [hval, hval] at hxy
    have := edgewiseSubdivisionRealizationMap_injective (Subtype.ext hxy)
    rw [← faceInclusion_val, this, faceInclusion_val]

variable {α β : Type*} [DecidableEq β] {K : AbstractSimplicialComplex β}
  {L : AbstractSimplicialComplex α}

/-- **Relabelling a star immersion.** A star immersion `f` of a complex `K`, read on the
realization of a complex `L` through an injective simplicial map `φ`, is a star immersion of
`L`. -/
theorem IsStarMImmersion.comp_realizationMap_of_injective {f : Realization K → M}
    (h : IsStarMImmersion I n f)
    (φ : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hφ : Injective φ) : IsStarMImmersion I n (f ∘ φ.realizationMap) := by
  let e : α ↪ β := ⟨φ, hφ⟩
  have hfactor (ρ : Face L) (z : StandardSimplex ρ.val) :
      φ.realizationMap (faceInclusion L ρ z) =
        faceInclusion K ⟨ρ.val.image φ, φ.map_face ρ.property⟩ (StandardSimplex.map z e) :=
    congrFun (SimplicialMap.realizationMap_comp_faceInclusion φ ρ) z
  have hval (ρ : Face L) (z : StandardSimplex ρ.val) :
      (StandardSimplex.map z e : β →₀ ℝ) = Finsupp.mapDomain φ z.val :=
    StandardSimplex.map_val z e
  refine ⟨fun ρ => ?_, fun ρ τ b x b' y u hb hx hy => ?_⟩
  · have hcomp : (f ∘ φ.realizationMap) ∘ faceInclusion L ρ =
        (f ∘ faceInclusion K ⟨ρ.val.image e, φ.map_face ρ.property⟩) ∘
          fun z => StandardSimplex.map z e :=
      funext fun z => congrArg f (hfactor ρ z)
    rw [hcomp]
    exact (h.1 _).comp_map
  · have hseg (ρ : Face L) (b x : StandardSimplex ρ.val) :
        (f ∘ φ.realizationMap) ∘ faceInclusion L ρ ∘ StandardSimplex.lineMap b x =
          f ∘ faceInclusion K ⟨ρ.val.image φ, φ.map_face ρ.property⟩ ∘
            StandardSimplex.lineMap (StandardSimplex.map b e) (StandardSimplex.map x e) :=
      funext fun t => by simp only [comp_apply, hfactor, StandardSimplex.map_lineMap]
    rw [hseg] at hx hy
    rw [comp_apply, hfactor] at hx hy
    have hxy := h.2 _ _ _ _ _ _ u (by rw [hval, hval, hb]) hx hy
    rw [hval, hval] at hxy
    exact Finsupp.mapDomain_injective hφ hxy

end Relabelling

end TauCeti
