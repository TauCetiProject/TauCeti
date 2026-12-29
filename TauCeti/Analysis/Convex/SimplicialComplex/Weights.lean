/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.Geometry.Convex.Polytope.LowerFace
import TauCeti.Analysis.Convex.Combination
import TauCeti.LinearAlgebra.AffineSpace.Independent

/-!
# Barycentric weights on the dilates of a simplicial complex

Let `K` be a geometric simplicial complex and `w i` a finite family of distinct points containing
its vertices. A point of the dilate `c • |K|` is `∑ i, x i • w i` for exactly one vector `x` of
nonnegative weights with sum `c` whose support spans a face of `K`. So functions on `c • |K|` can be
defined by formulas in the weights, with no compatibility to check on common faces.

This file uses this for height functions, which subdivide the dilate. In the dilate of one face the
lower faces of a set of points correspond to the lower faces of the set of their weights
(`Geometry.SimplicialComplex.isLowerFace_image_inter_smul_convexHull_iff`), so a subdivision of a
dilated simplex constructed in coordinates carries over to every simplex of `K`. Heights given on
the stars of several faces, no two of which lie in a common face, combine to one height function
(`Geometry.SimplicialComplex.exists_heights_forall_eq_add`). In this way Haase, Paffenholz, Piechnik
and Santos subdivide a dilated lattice triangulation through several box points at once.

## Main definitions

* `Geometry.SimplicialComplex.barycentricWeights K w c`: the weights of the points of `c • |K|`.

## Main statements

* `Geometry.SimplicialComplex.sum_smul_mem_smul_convexHull_iff`: a point lies in the dilate of a
  face exactly when its weights are supported on the face.
* `Geometry.SimplicialComplex.injOn_sum_smul_barycentricWeights`: the weights are unique.
* `Geometry.SimplicialComplex.image_sum_smul_barycentricWeights`: the points with weights of sum `c`
  are those of `c • |K|`.
* `Geometry.SimplicialComplex.isLowerFace_image_inter_smul_convexHull_iff`: lower faces in the
  dilate of a face, in terms of weights.
* `Geometry.SimplicialComplex.exists_heights_forall_eq_add`: heights on the stars of several faces
  combine to one height function.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Lemma 4.16 and
  Corollary 4.18.
-/

public section

open Finset
open scoped Pointwise

namespace Geometry.SimplicialComplex

/-- A sum over a finite set `t` of points `w i` as a sum over all indices. -/
private theorem sum_ite_mem_eq {ι X M : Type*} [Fintype ι] [DecidableEq X] [AddCommMonoid M]
    {w : ι → X} (hw : w.Injective) {t : Finset X} (ht : (t : Set X) ⊆ Set.range w) (f : X → M) :
    ∑ i, (if w i ∈ t then f (w i) else 0) = ∑ v ∈ t, f v := by
  rw [← sum_preimage w t hw.injOn f fun v hv h ↦ absurd (ht hv) h, ← sum_filter]
  congr 1
  ext i
  simp

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [Fintype ι] {K : SimplicialComplex 𝕜 E} {w : ι → E} {c : 𝕜} {s : Finset E}
  {x : ι → 𝕜}

/-- The barycentric weights of the points of the dilate `c • |K|`, with respect to a family of
points `w`: the nonnegative vectors `x` with sum `c` whose support is mapped into a face of `K` by
`w`. The point with weights `x` is `∑ i, x i • w i`. -/
def barycentricWeights (K : SimplicialComplex 𝕜 E) (w : ι → E) (c : 𝕜) : Set (ι → 𝕜) :=
  {x | 0 ≤ x ∧ ∑ i, x i = c ∧ ∃ s ∈ K.faces, ∀ i, x i ≠ 0 → w i ∈ s}

omit [IsStrictOrderedRing 𝕜] in
/-- Membership in `barycentricWeights`. -/
theorem mem_barycentricWeights : x ∈ K.barycentricWeights w c ↔
    0 ≤ x ∧ ∑ i, x i = c ∧ ∃ s ∈ K.faces, ∀ i, x i ≠ 0 → w i ∈ s :=
  Iff.rfl

/-- A combination with nonnegative weights of sum `c`, supported on a face `s`, lies in
`c • conv s`. -/
private theorem sum_smul_mem_smul_convexHull (hs : s.Nonempty) (hx₀ : 0 ≤ x) (hxc : ∑ i, x i = c)
    (hxs : ∀ i, x i ≠ 0 → w i ∈ s) : ∑ i, x i • w i ∈ c • convexHull 𝕜 (s : Set E) := by
  obtain rfl | hc := eq_or_ne c 0
  · rw [Set.zero_smul_set (convexHull_nonempty_iff.2 hs),
      (Fintype.sum_eq_zero_iff_of_nonneg hx₀).1 hxc]
    simp
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc, smul_sum]
    simp only [smul_smul]
    refine (convex_convexHull 𝕜 _).sum_mem_of_ne_zero (fun i _ ↦ mul_nonneg (inv_nonneg.2 ?_)
      (hx₀ i)) (by rw [← mul_sum, hxc, inv_mul_cancel₀ hc]) fun i _ hi ↦
      subset_convexHull 𝕜 _ (hxs i (right_ne_zero_of_mul hi))
    exact hxc ▸ sum_nonneg fun i _ ↦ hx₀ i

/-- A point of `c • conv t`, where `t` consists of points `w i`, has barycentric weights supported
on `t`. -/
private theorem exists_sum_smul_eq_of_mem_smul_convexHull (hw : w.Injective) (hc : 0 ≤ c)
    {t : Finset E} (ht : (t : Set E) ⊆ Set.range w) {p : E}
    (hp : p ∈ c • convexHull 𝕜 (t : Set E)) :
    ∃ x : ι → 𝕜, 0 ≤ x ∧ ∑ i, x i = c ∧ (∀ i, x i ≠ 0 → w i ∈ t) ∧ ∑ i, x i • w i = p := by
  classical
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨μ, hμ₀, hμ₁, rfl⟩ := Finset.mem_convexHull'.1 hq
  refine ⟨fun i ↦ if w i ∈ t then c * μ (w i) else 0, fun i ↦ ?_, ?_, fun i hi ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    exacts [mul_nonneg hc (hμ₀ _ hi), le_rfl]
  · rw [sum_ite_mem_eq hw ht fun v ↦ c * μ v, ← mul_sum, hμ₁, mul_one]
  · by_contra h
    simp [h] at hi
  · simp only [ite_smul, zero_smul]
    rw [sum_ite_mem_eq hw ht fun v ↦ (c * μ v) • v]
    simp only [mul_smul, smul_sum]

/-- The point with barycentric weights `x` lies in the dilate `c • conv s` of a face `s` exactly
when the weights are supported on `s`. -/
theorem sum_smul_mem_smul_convexHull_iff (hw : w.Injective) (hx : x ∈ K.barycentricWeights w c)
    (hs : s ∈ K.faces) :
    ∑ i, x i • w i ∈ c • convexHull 𝕜 (s : Set E) ↔ ∀ i, x i ≠ 0 → w i ∈ s := by
  classical
  obtain ⟨hx₀, hxc, t, ht, hxt⟩ := hx
  refine ⟨fun h ↦ ?_, sum_smul_mem_smul_convexHull (K.nonempty_of_mem_faces hs) hx₀ hxc⟩
  obtain rfl | hc := eq_or_ne c 0
  · simp [(Fintype.sum_eq_zero_iff_of_nonneg hx₀).1 hxc]
  -- The support of `x` gives a face `u`, and the point lies in `c • conv u` and in `c • conv s`.
  let u : Finset E := ({i | x i ≠ 0} : Finset ι).image w
  have hxu (i : ι) (hi : x i ≠ 0) : w i ∈ u := mem_image_of_mem w (by simpa using hi)
  have hune : u.Nonempty := by
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (hxc ▸ hc)
    exact ⟨_, hxu i hi⟩
  have hu : u ∈ K.faces := K.down_closed ht (by simpa [u, image_subset_iff] using hxt) hune
  have hmem := K.inter_subset_convexHull hu hs
    ⟨(Set.mem_smul_set_iff_inv_smul_mem₀ hc _ _).1 (sum_smul_mem_smul_convexHull hune hx₀ hxc hxu),
      (Set.mem_smul_set_iff_inv_smul_mem₀ hc _ _).1 h⟩
  rw [← coe_inter, ← Set.mem_smul_set_iff_inv_smul_mem₀ hc] at hmem
  obtain ⟨y, -, hyc, hyu, hyx⟩ := exists_sum_smul_eq_of_mem_smul_convexHull hw
    (hxc ▸ sum_nonneg fun i _ ↦ hx₀ i) (t := u ∩ s) (by grind) hmem
  -- Weights supported on `u` are unique.
  obtain ⟨r, hr⟩ := (K.indep hu).exists_affineMap_apply_sum_smul_eq hw hc
  have : x = y := by
    rw [← hr x hxc hxu, ← hr y hyc fun i hi ↦ (mem_inter.1 (hyu i hi)).1, hyx]
  exact fun i hi ↦ (mem_inter.1 (hyu i (this ▸ hi))).2

/-- The points of `c • |K|` have unique barycentric weights. -/
theorem injOn_sum_smul_barycentricWeights (K : SimplicialComplex 𝕜 E) (hw : w.Injective) (c : 𝕜) :
    Set.InjOn (fun x : ι → 𝕜 ↦ ∑ i, x i • w i) (K.barycentricWeights w c) := by
  intro x hx y hy (hxy : ∑ i, x i • w i = ∑ i, y i • w i)
  obtain ⟨t, ht, hyt⟩ := hy.2.2
  have hxt := (sum_smul_mem_smul_convexHull_iff hw hx ht).1
    (hxy ▸ (sum_smul_mem_smul_convexHull_iff hw hy ht).2 hyt)
  obtain rfl | hc := eq_or_ne c 0
  · rw [(Fintype.sum_eq_zero_iff_of_nonneg hx.1).1 hx.2.1,
      (Fintype.sum_eq_zero_iff_of_nonneg hy.1).1 hy.2.1]
  · obtain ⟨r, hr⟩ := (K.indep ht).exists_affineMap_apply_sum_smul_eq hw hc
    rw [← hr x hx.2.1 hxt, ← hr y hy.2.1 hyt, hxy]

/-- If the points `w i` include all vertices of `K`, the points with barycentric weights of sum `c`
are exactly the points of the dilate `c • |K|`. -/
theorem image_sum_smul_barycentricWeights (hw : w.Injective) (hK : K.vertices ⊆ Set.range w)
    (hc : 0 ≤ c) :
    (fun x : ι → 𝕜 ↦ ∑ i, x i • w i) '' K.barycentricWeights w c = c • K.space := by
  ext p
  constructor
  · rintro ⟨x, ⟨hx₀, hxc, s, hs, hxs⟩, rfl⟩
    exact Set.smul_set_mono (K.convexHull_subset_space hs)
      (sum_smul_mem_smul_convexHull (K.nonempty_of_mem_faces hs) hx₀ hxc hxs)
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨s, hs, hqs⟩ := mem_space_iff.1 hq
    obtain ⟨x, hx₀, hxc, hxs, hx⟩ := exists_sum_smul_eq_of_mem_smul_convexHull hw hc
      (fun v hv ↦ hK (K.down_closed hs (singleton_subset_iff.2 hv) (singleton_nonempty v)))
      (Set.smul_mem_smul_set (a := c) hqs)
    exact ⟨x, ⟨hx₀, hxc, s, hs, hxs⟩, hx⟩

/-- Among the points with weights in `B`, those in the dilate `c • conv s` of a face `s` are the
ones with weights supported on `s`. -/
theorem image_sum_smul_inter_smul_convexHull (hw : w.Injective) (hs : s ∈ K.faces)
    {B : Set (ι → 𝕜)} (hB : B ⊆ K.barycentricWeights w c) :
    (fun x : ι → 𝕜 ↦ ∑ i, x i • w i) '' B ∩ c • convexHull 𝕜 (s : Set E) =
      (fun x : ι → 𝕜 ↦ ∑ i, x i • w i) '' {x ∈ B | ∀ i, x i ≠ 0 → w i ∈ s} := by
  ext p
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hp⟩
    exact ⟨x, ⟨hx, (sum_smul_mem_smul_convexHull_iff hw (hB hx) hs).1 hp⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (sum_smul_mem_smul_convexHull_iff hw (hB hx) hs).2 hxs⟩

/-- **Lower faces in barycentric coordinates.** Let `B` be a set of barycentric weights of points
of `c • |K|`, and let `s` be a face of `K`. The lower faces of those of the points that lie in
`c • conv s`, for heights `ω`, correspond to the lower faces of the weights in `B` supported on `s`,
for the heights `x ↦ ω (∑ i, x i • w i)`. -/
theorem isLowerFace_image_inter_smul_convexHull_iff [DecidableEq E] (hw : w.Injective)
    (hs : s ∈ K.faces) {B : Set (ι → 𝕜)} (hB : B ⊆ K.barycentricWeights w c) {ω : E → 𝕜}
    {T : Finset E} :
    ((fun x : ι → 𝕜 ↦ ∑ i, x i • w i) '' B ∩ c • convexHull 𝕜 (s : Set E)).IsLowerFace ω T ↔
      ∃ S : Finset (ι → 𝕜),
        {x ∈ B | ∀ i, x i ≠ 0 → w i ∈ s}.IsLowerFace (fun x ↦ ω (∑ i, x i • w i)) S ∧
          S.image (fun x ↦ ∑ i, x i • w i) = T := by
  rw [image_sum_smul_inter_smul_convexHull hw hs hB]
  let f : (ι → 𝕜) →ᵃ[𝕜] E := (Fintype.linearCombination 𝕜 w).toAffineMap
  have hf : ⇑f = fun x ↦ ∑ i, x i • w i := funext fun x ↦ Fintype.linearCombination_apply 𝕜 w x
  obtain ⟨r, hr⟩ : ∃ r : E →ᵃ[𝕜] (ι → 𝕜),
      Set.LeftInvOn r f {x ∈ B | ∀ i, x i ≠ 0 → w i ∈ s} := by
    rw [hf]
    obtain rfl | hc := eq_or_ne c 0
    · exact ⟨AffineMap.const 𝕜 E 0, fun x hx ↦
        ((Fintype.sum_eq_zero_iff_of_nonneg (hB hx.1).1).1 (hB hx.1).2.1).symm⟩
    · obtain ⟨r, hr⟩ := (K.indep hs).exists_affineMap_apply_sum_smul_eq hw hc
      exact ⟨r, fun x hx ↦ hr x (hB hx.1).2.1 hx.2⟩
  simpa only [hf, Function.comp_def] using Set.isLowerFace_image_iff (ω := ω) (t := T) hr

/-- **Gluing heights over stars.** Let `F k` be sets of indices such that no face of `K` contains
the points `w i` of two of them. For each `k`, let `Φ k` be heights in terms of barycentric weights
that vanish when some weight at an index in `F k` vanishes, and let `Ψ` be further heights. There
are heights `ω` that are `Φ k + Ψ` on the dilate `c • conv s` of every face `s` containing the
points of `F k`, and `Ψ` on the dilates of the faces that contain the points of no `F k`. -/
theorem exists_heights_forall_eq_add {κ : Type*} (hw : w.Injective) {F : κ → Finset ι}
    (hF : ∀ s ∈ K.faces, ∀ k l, (∀ i ∈ F k, w i ∈ s) → (∀ i ∈ F l, w i ∈ s) → k = l)
    {Φ : κ → (ι → 𝕜) → 𝕜}
    (hΦ : ∀ k, ∀ x ∈ K.barycentricWeights w c, ∀ i ∈ F k, x i = 0 → Φ k x = 0)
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
      rw [hΦ k x hx i hi hxi]
  · dsimp only [h] at hω
    rw [hω x hx, dite_eq_right, zero_add]
    rintro ⟨k, hk⟩
    obtain ⟨i, hi, his⟩ := hs' k
    exact his (hxs i (hk i hi))

end Geometry.SimplicialComplex
