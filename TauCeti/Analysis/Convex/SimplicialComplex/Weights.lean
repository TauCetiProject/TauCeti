/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.Geometry.Convex.Polytope.LowerFace
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.StdSimplex.Combination
import TauCeti.LinearAlgebra.AffineSpace.Independent

/-!
# Barycentric weights on the dilates of a simplicial complex

Let `K` be a geometric simplicial complex, `w i` a finite family of distinct points containing its
vertices, and `0 ≤ c`. A point of the dilate `c • |K|` is `∑ i, x i • w i` for exactly one vector
`x` of nonnegative weights with sum `c` whose support is mapped into a face of `K` by `w`. So
functions on `c • |K|` can be defined by formulas in the weights, with no compatibility to check on
common faces.

This file uses this for height functions, which subdivide the dilate. In the dilate of one face the
lower faces of a set of points correspond to the lower faces of the set of their weights
(`Geometry.SimplicialComplex.isLowerFace_image_inter_smul_convexHull_iff`), so a subdivision of a
dilated simplex constructed in coordinates carries over to every simplex of `K`. Next, take several
faces, no two of which lie in a common face, and on the closed star of each a height correction that
vanishes wherever the weight at some vertex of that face vanishes. Added to common heights, these
corrections combine to one height function
(`Geometry.SimplicialComplex.exists_heights_forall_eq_add`). In this way Haase, Paffenholz, Piechnik
and Santos subdivide a dilated lattice triangulation through several box points at once.

## Main definitions

* `Geometry.SimplicialComplex.barycentricWeights K w c`: the nonnegative weights with sum `c` whose
  support is mapped into a face of `K` by `w`.

## Main statements

* `Geometry.SimplicialComplex.sum_smul_mem_smul_convexHull_iff`: a point with barycentric weights
  lies in the dilate of a face exactly when its weights are supported on the face.
* `Geometry.SimplicialComplex.injOn_sum_smul_barycentricWeights`: a point has at most one vector of
  barycentric weights of sum `c`.
* `Geometry.SimplicialComplex.image_sum_smul_barycentricWeights`: if the `w i` include the vertices
  of `K` and `0 ≤ c`, the points with weights of sum `c` are those of `c • |K|`.
* `Geometry.SimplicialComplex.isLowerFace_image_inter_smul_convexHull_iff`: lower faces in the
  dilate of a face, in terms of weights.
* `Geometry.SimplicialComplex.exists_heights_forall_eq_add`: height corrections on the closed stars
  of several faces, each vanishing where a weight at a vertex of its face vanishes, combine to one
  height function.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Lemma 4.16 and
  Corollary 4.18.
-/

public section

open Finset
open scoped Pointwise

namespace Geometry.SimplicialComplex

section Definition

variable {𝕜 E ι : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype ι]

/-- The barycentric weights of sum `c` for a simplicial complex `K` and a family of points `w`: the
nonnegative vectors `x` with sum `c` whose support is mapped into a face of `K` by `w`. The point
with weights `x` is `∑ i, x i • w i`. Over a linearly ordered field, if the `w i` include the
vertices of `K` and `0 ≤ c`, the points with such weights are exactly the points of the dilate
`c • |K|` (`image_sum_smul_barycentricWeights`). -/
def barycentricWeights (K : SimplicialComplex 𝕜 E) (w : ι → E) (c : 𝕜) : Set (ι → 𝕜) :=
  {x | 0 ≤ x ∧ ∑ i, x i = c ∧ ∃ s ∈ K.faces, ∀ i, x i ≠ 0 → w i ∈ s}

/-- Membership in `barycentricWeights`. -/
@[simp]
theorem mem_barycentricWeights {K : SimplicialComplex 𝕜 E} {w : ι → E} {c : 𝕜} {x : ι → 𝕜} :
    x ∈ K.barycentricWeights w c ↔
      0 ≤ x ∧ ∑ i, x i = c ∧ ∃ s ∈ K.faces, ∀ i, x i ≠ 0 → w i ∈ s :=
  Iff.rfl

end Definition

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [Fintype ι] {K : SimplicialComplex 𝕜 E} {w : ι → E} {c : 𝕜} {s : Finset E}
  {x : ι → 𝕜}

/-- The point with barycentric weights `x` lies in the dilate `c • conv s` of a face `s` exactly
when the weights are supported on `s`. -/
theorem sum_smul_mem_smul_convexHull_iff (hx : x ∈ K.barycentricWeights w c) (hs : s ∈ K.faces) :
    ∑ i, x i • w i ∈ c • convexHull 𝕜 (s : Set E) ↔ ∀ i, x i ≠ 0 → w i ∈ s := by
  classical
  obtain ⟨hx₀, rfl, t, ht, hxt⟩ := hx
  refine ⟨fun h i hi ↦ ?_, fun h ↦
    univ.sum_smul_mem_smul_convexHull (K.nonempty_of_mem_faces hs) (fun i _ ↦ hx₀ i) fun i _ ↦ h i⟩
  have hc : ∑ i, x i ≠ 0 := fun h ↦ hi (congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hx₀).1 h) i)
  -- The rescaled point lies in `conv t` and in `conv s`, so in the extreme subset `conv (t ∩ s)`.
  have hmem := K.inter_subset_convexHull ht hs
    ⟨(Set.mem_smul_set_iff_inv_smul_mem₀ hc _ _).1 (univ.sum_smul_mem_smul_convexHull
      (K.nonempty_of_mem_faces ht) (fun i _ ↦ hx₀ i) fun i _ ↦ hxt i),
      (Set.mem_smul_set_iff_inv_smul_mem₀ hc _ _).1 h⟩
  rw [← centerMass, ← centerMass_filter_ne_zero] at hmem
  have hwi := ((K.indep ht).isExtreme_convexHull_inter (s : Set E)).mem_of_centerMass_mem
    (fun j _ ↦ hx₀ j)
    (convexHull_mono (Set.image_subset_iff.2 fun j hj ↦ hxt j (by simpa using hj)))
    hmem (i := i) (by simpa using hi) ((hx₀ i).lt_of_ne' hi)
  exact (K.vertex_mem_convexHull_iff (mem_vertices_of_mem_faces ht (hxt i hi)) hs).1
    (convexHull_mono Set.inter_subset_right hwi)

/-- A point has at most one vector of barycentric weights with sum `c`. The points `w i` that are
vertices of `K` must be distinct. -/
theorem injOn_sum_smul_barycentricWeights (K : SimplicialComplex 𝕜 E)
    (hw : Set.InjOn w (w ⁻¹' K.vertices)) (c : 𝕜) :
    Set.InjOn (fun x : ι → 𝕜 ↦ ∑ i, x i • w i) (K.barycentricWeights w c) := by
  intro x hx y hy (hxy : ∑ i, x i • w i = ∑ i, y i • w i)
  obtain ⟨t, ht, hyt⟩ := hy.2.2
  have hxt := (sum_smul_mem_smul_convexHull_iff hx ht).1
    (hxy ▸ (sum_smul_mem_smul_convexHull_iff hy ht).2 hyt)
  have hwt : Set.InjOn w (w ⁻¹' (t : Set E)) := hw.mono fun _ ↦ mem_vertices_of_mem_faces ht
  obtain ⟨r, hr⟩ := (K.indep ht).exists_affineMap_apply_sum_smul_eq hwt c
  rw [← hr x hx.2.1 hxt, ← hr y hy.2.1 hyt, hxy]

/-- If the points `w i` include all vertices of `K` and `0 ≤ c`, the points with barycentric weights
of sum `c` are exactly the points of the dilate `c • |K|`. -/
theorem image_sum_smul_barycentricWeights (K : SimplicialComplex 𝕜 E)
    (hK : K.vertices ⊆ Set.range w) (hc : 0 ≤ c) :
    (fun x : ι → 𝕜 ↦ ∑ i, x i • w i) '' K.barycentricWeights w c = c • K.space := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := hx.2.2
    exact Set.smul_set_mono (K.convexHull_subset_space hs)
      ((sum_smul_mem_smul_convexHull_iff hx hs).2 hxs)
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨s, hs, hqs⟩ := mem_space_iff.1 hq
    obtain ⟨x, hx₀, hxc, hxs, hx⟩ := TauCeti.exists_sum_smul_eq_of_mem_smul_convexHull hc
      (fun _ hv ↦ hK (mem_vertices_of_mem_faces hs hv)) (Set.smul_mem_smul_set (a := c) hqs)
    exact ⟨x, ⟨hx₀, hxc, s, hs, hxs⟩, hx⟩

/-- Among the points with weights in `B`, those in the dilate `c • conv s` of a face `s` are the
ones with weights supported on `s`. -/
theorem image_sum_smul_inter_smul_convexHull (hs : s ∈ K.faces) {B : Set (ι → 𝕜)}
    (hB : B ⊆ K.barycentricWeights w c) :
    (fun x : ι → 𝕜 ↦ ∑ i, x i • w i) '' B ∩ c • convexHull 𝕜 (s : Set E) =
      (fun x : ι → 𝕜 ↦ ∑ i, x i • w i) '' {x ∈ B | ∀ i, x i ≠ 0 → w i ∈ s} := by
  rw [← Set.image_inter_preimage]
  exact congrArg _ <| Set.ext fun x ↦ and_congr_right fun hx ↦
    sum_smul_mem_smul_convexHull_iff (hB hx) hs

/-- **Lower faces in barycentric coordinates.** Let `B` be a set of barycentric weights of points
of `c • |K|`, and let `s` be a face of `K`. The lower faces of those of the points that lie in
`c • conv s`, for heights `ω`, correspond to the lower faces of the weights in `B` supported on `s`,
for the heights `x ↦ ω (∑ i, x i • w i)`. The points `w i` in `s` must be distinct. -/
theorem isLowerFace_image_inter_smul_convexHull_iff [DecidableEq E] (K : SimplicialComplex 𝕜 E)
    (hw : Set.InjOn w (w ⁻¹' (s : Set E))) (hs : s ∈ K.faces) {B : Set (ι → 𝕜)}
    (hB : B ⊆ K.barycentricWeights w c) {ω : E → 𝕜} {T : Finset E} :
    ((fun x : ι → 𝕜 ↦ ∑ i, x i • w i) '' B ∩ c • convexHull 𝕜 (s : Set E)).IsLowerFace ω T ↔
      ∃ S : Finset (ι → 𝕜),
        {x ∈ B | ∀ i, x i ≠ 0 → w i ∈ s}.IsLowerFace (fun x ↦ ω (∑ i, x i • w i)) S ∧
          S.image (fun x ↦ ∑ i, x i • w i) = T := by
  rw [image_sum_smul_inter_smul_convexHull hs hB]
  let f : (ι → 𝕜) →ᵃ[𝕜] E := (Fintype.linearCombination 𝕜 w).toAffineMap
  have hf : ⇑f = fun x ↦ ∑ i, x i • w i := funext fun x ↦ Fintype.linearCombination_apply 𝕜 w x
  obtain ⟨r, hr⟩ := (K.indep hs).exists_affineMap_apply_sum_smul_eq hw c
  have hrf : Set.LeftInvOn r f {x ∈ B | ∀ i, x i ≠ 0 → w i ∈ s} := by
    rw [hf]
    exact fun x hx ↦ hr x (hB hx.1).2.1 hx.2
  simpa only [hf, Function.comp_def] using Set.isLowerFace_image_iff _ (ω := ω) (t := T) hrf

/-- **Gluing heights over stars.** Let `F k` be sets of indices such that no face of `K` contains
the points `w i` of two of them. For each `k`, let `Φ k` be heights in terms of barycentric weights
that vanish when some weight at an index in `F k` vanishes; this is required only on the closed star
of `F k`, the weights supported on a face containing the points of `F k`. Let `Ψ` be further
heights. The points `w i` that are vertices of `K` must be distinct. There are heights `ω` with the
following values at every point `∑ i, x i • w i` whose barycentric weights `x` of sum `c` are
supported on a face `s`: `Φ k x + Ψ x` if `s` contains the points of `F k`, and `Ψ x` if `s`
contains the points of no `F k`. If the `w i` include the vertices of `K` and `0 ≤ c`, these are all
points of the dilate `c • conv s`. -/
theorem exists_heights_forall_eq_add {κ : Type*} (K : SimplicialComplex 𝕜 E)
    (hw : Set.InjOn w (w ⁻¹' K.vertices)) {F : κ → Finset ι}
    (hF : ∀ s ∈ K.faces, ∀ k l, (∀ i ∈ F k, w i ∈ s) → (∀ i ∈ F l, w i ∈ s) → k = l)
    {Φ : κ → (ι → 𝕜) → 𝕜}
    (hΦ : ∀ k, ∀ s ∈ K.faces, (∀ i ∈ F k, w i ∈ s) → ∀ x ∈ K.barycentricWeights w c,
      (∀ i, x i ≠ 0 → w i ∈ s) → ∀ i ∈ F k, x i = 0 → Φ k x = 0)
    (Ψ : (ι → 𝕜) → 𝕜) :
    ∃ ω : E → 𝕜, ∀ s ∈ K.faces, ∀ x ∈ K.barycentricWeights w c, (∀ i, x i ≠ 0 → w i ∈ s) →
      (∀ k, (∀ i ∈ F k, w i ∈ s) → ω (∑ i, x i • w i) = Φ k x + Ψ x) ∧
        ((∀ k, ∃ i ∈ F k, w i ∉ s) → ω (∑ i, x i • w i) = Ψ x) := by
  classical
  let h (x : ι → 𝕜) : 𝕜 := (if h : ∃ k, ∀ i ∈ F k, x i ≠ 0 then Φ h.choose x else 0) + Ψ x
  let ω : E → 𝕜 := h ∘ Function.invFunOn (fun x : ι → 𝕜 ↦ ∑ i, x i • w i) (K.barycentricWeights w c)
  have hω (x) (hx : x ∈ K.barycentricWeights w c) : ω (∑ i, x i • w i) = h x :=
    congrArg h ((K.injOn_sum_smul_barycentricWeights hw c).leftInvOn_invFunOn hx)
  refine ⟨ω, fun s hs x hx hxs ↦ ⟨fun k hk ↦ ?_, fun hs' ↦ ?_⟩⟩
  · rw [hω x hx]
    dsimp only [h]
    split_ifs with h
    · rw [hF s hs _ k (fun i hi ↦ hxs i (h.choose_spec i hi)) hk]
    · push Not at h
      obtain ⟨i, hi, hxi⟩ := h k
      rw [hΦ k s hs hk x hx hxs i hi hxi]
  · dsimp only [h] at hω
    rw [hω x hx, dite_eq_right, zero_add]
    rintro ⟨k, hk⟩
    obtain ⟨i, hi, his⟩ := hs' k
    exact his (hxs i (hk i hi))

end Geometry.SimplicialComplex
