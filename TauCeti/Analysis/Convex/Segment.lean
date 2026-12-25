/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Ray
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Order.Interval.Set.Infinite

/-!
# Affine segments and membership criteria

Mathlib describes membership in a segment through the ray predicate `SameRay` by
`mem_segment_iff_sameRay`: `x ∈ [y -[𝕜] z] ↔ SameRay 𝕜 (x - y) (z - x)`. That form is symmetric in
the two endpoints, and the differences `x - y`, `z - x` are exactly what a *metric* consumer does
not want: such a consumer holds a point `m` and an endpoint `w`, and asks whether `m` lies on the
segment `[0, w]` in terms of the two data it can measure — the direction of `m` against `w`, and
the two norms. This file supplies that reading, together with its mirror in which the origin sits
in the *middle* of the segment rather than at an end, and the inner-product form of both.

Each criterion is stated at the generality its proof uses. The origin-at-an-end one compares two
norms, and is stated for a real normed space; the inner-product forms replace `SameRay` by the
equality case of the Cauchy--Schwarz inequality, and are stated for a real inner product space.

The bridge between the ray form and the inner-product forms is Mathlib's pair
`sameRay_iff_norm_smul_eq : SameRay ℝ x y ↔ ‖x‖ • y = ‖y‖ • x` and
`inner_eq_norm_mul_iff_real : ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ ↔ ‖y‖ • x = ‖x‖ • y`, used directly: together
they say that two vectors lie on a common ray exactly when Cauchy--Schwarz is an equality for them.
No strict convexity is involved: the alternative route through `sameRay_iff_norm_add` would need a
`StrictConvexSpace ℝ E` instance, whereas `sameRay_iff_norm_smul_eq` and
`inner_eq_norm_mul_iff_real` hold in any normed, respectively inner product, space.

The clamped affine segment `Set.convexSegment` joins two points of any convex set, with no
topology or norm required. It agrees with the affine line map on `[0, 1]` and is constant outside
that interval. Its smoothness in convex open subsets is developed in
`TauCeti/Geometry/Manifold/ContMDiff/Subtype.lean`, and its Riemannian length in
`TauCeti/Geometry/Manifold/Riemannian/Convex.lean`. With the same clamped parameter, the point
`x + projIcc 0 1 t • (y - x)` lies on the segment between `x` and `y` for every `t`; this keeps the
members of a segment of maps, reparametrized over all of `ℝ`, on the pointwise segments.

The affine map `t ↦ (b - a) * t + a` sends `[0, 1]` into the unordered interval `[[a, b]]`, in
any lattice-ordered ring; this explicit affine form is how the oriented time reparametrization of
the cylinder homotopy operator over `[[a, b]]` is written in
`TauCeti/Analysis/Distribution/TestFunction/CylinderHomotopy.lean`. In a linear ordered field,
Mathlib identifies the segment between `a` and `b` with `[[a, b]]` (`segment_eq_uIcc`), so the
affine line map reparametrizes `[[a, b]]` by `[0, 1]`.

The norm bounds along segments, and the criterion that a segment avoids the origin, use only the
triangle inequality, the homogeneity of the norm and the convexity of balls, so they are stated for
a real seminormed space.

A convex set with at least two points contains a segment, so it is infinite
(`Convex.infinite_of_nontrivial`).

The affine half-open segment result is also recorded here: in an additive commutative group with a
module structure over a linear ordered field, it identifies the image of a scalar interval under
an affine parametrization with a segment whose terminal endpoint is removed.

## Main results

* `Set.convexSegment` — an affine segment in a convex set, clamped to `[0, 1]`.
* `Set.add_projIcc_smul_sub_mem_segment` — `x + projIcc 0 1 t • (y - x)` lies on the segment
  between `x` and `y`.
* `Set.sub_mul_add_mem_uIcc` — `(b - a) * t + a ∈ [[a, b]]` for `t ∈ [0, 1]`, in a
  lattice-ordered ring.
* `Set.image_comp_lineMap_uIcc_zero_one` — reparametrizing a function on `[a, b]` by `lineMap a b`
  from `[0, 1]` does not change its image, in a linear ordered field.
* `TauCeti.lineMap_div_mem_segment` and `TauCeti.lineMap_div_mem_uIcc` — for `0 ≤ x ≤ y`, the
  affine point `AffineMap.lineMap a b (x / y)` lies in `segment 𝕜 a b` and `uIcc a b`.
* `Convex.image_homothety_subset` — a homothety of ratio in `[0, 1]` about a point in a
  convex set maps the set into itself.
* `TauCeti.segment_zero_left_eq_image`: `[0 -[𝕜] y]` is the image of `[0, 1]` under
  `t ↦ t • y`.
* `TauCeti.mem_add_smul_segment_zero_left_iff`: for `s ≥ 0`, `x ∈ K + s • [0, v]` exactly when
  `x - α • v ∈ K` for some `α ∈ [0, s]`.
* `TauCeti.add_smul_segment_zero_left_union_vadd`, `Convex.add_smul_segment_zero_left_inter_vadd`:
  `K + (s + t) • [0, v]` is the union of `K + s • [0, v]` and `s • v + (K + t • [0, v])`, and for
  convex `K` their intersection is `s • v + K`.
* `TauCeti.mem_segment_zero_left_iff_sameRay_and_norm_le` —
  `m ∈ [0 -[ℝ] w] ↔ SameRay ℝ m w ∧ ‖m‖ ≤ ‖w‖`. Both conjuncts are needed.
* `TauCeti.zero_notMem_segment_of_norm_sub_smul_lt` — the segment from `c` to a point of the open
  ball of radius `μ ‖c‖` about `μ • c` avoids the origin.
* `TauCeti.eq_of_mem_segment_zero_left_of_norm_eq` — the norm separates the points of `[0, w]`.
* `TauCeti.norm_mem_Icc_of_mem_segment` — a chord of length at most `r` between two vectors of
  norm `r` stays in the annulus `r / 2 ≤ ‖z‖ ≤ r`.
* `TauCeti.norm_lineMap_le_of_norm_le` — the segment between two points of the closed ball of
  radius `r` about the origin stays in that ball.
* `TauCeti.mem_segment_zero_left_iff_real_inner_eq_norm_mul_and_norm_le` and
  `TauCeti.zero_mem_segment_iff_real_inner_eq_neg_norm_mul` — the two criteria in a real inner
  product space.
* `TauCeti.norm_sub_inner_smul_pos_of_notMem_segment` — a point `x` off `[0, y]` with
  `⟪x, y⟫ ∈ [0, 1]` differs from `⟪x, y⟫ • y`; for unit `y`, it lies off the line through `y`.
* `TauCeti.add_smul_mem_segment` — a point `p + t • v` with `t` between `t₀` and `t₁` lies on
  the segment from `p + t₀ • v` to `p + t₁ • v`.
* `TauCeti.image_add_smul_Ico` — the affine image of `Ico 0 D` is a segment with its terminal
  endpoint removed.
* `TauCeti.image_eq_segment_sdiff_of_forall_eq_add_smul` — a map equal to `c + d x • u` on a set
  where `d` takes exactly the values in `Ico 0 D` has the half-open segment as its image.
* `TauCeti.ne_neg_of_zero_notMem_segment_smul` — if the segment from `x` to `c • y` with `c > 0`
  misses the origin, then `x ≠ -y`.
* `TauCeti.zero_notMem_segment_smul` — the segment from a nonzero vector `v` to a positive
  multiple `c • v` misses the origin.
* `TauCeti.mem_segment_lineMap_of_one_le` — a point `x` lies on the segment from `a` to any point
  `lineMap a x T` with `1 ≤ T`, at or beyond `x` on the ray from `a` through `x`.
* `TauCeti.exists_lineMap_endpoint` — the overlap of `[0, 1]` with its image under an affine map
  `lineMap a b` of `𝕜`, when nondegenerate, has two ends each given by a point `u ∈ [0, 1]` with
  `u` or `lineMap a b u` an end of `[0, 1]`.

The overlap of `[0, 1]` with an affine image of itself, in a linear ordered field, is a closed
interval whose ends come from ends of the two copies of `[0, 1]`. This is what an argument
comparing two segments through their parameters needs.

The origin-at-an-end and origin-in-the-middle criteria are consumed by
`TauCeti/Analysis/Complex/Conformal/Poincare/Betweenness.lean`, which identifies the hyperbolic
segments of the Poincaré disc issuing from, or straddling, the origin with the Euclidean ones; `ℂ`
is a real inner product space with `⟪w, z⟫_ℝ = (z * conj w).re`
(`Complex.inner`), so the two inner-product criteria translate the ray and norm conditions into
complex-number formulas.
The affine half-open segment result is consumed by
`TauCeti/Analysis/Complex/Conformal/SchwarzChristoffel/UnboundedEdge.lean`.
The overlap result is consumed by `TauCeti/Geometry/Polygon/DoublePoint.lean`, which shows that
two distinct edges of a simple polygon contain at most one pair of points with the same image
under an affine regular projection.
-/

public section

namespace Set

section ClampedSegment

variable {𝕜 E : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] (s : Set E)

/-- The affine segment between two points of a convex set, parametrized on `[0, 1]` and
extended constantly outside that interval. No topology is needed for this construction. -/
def convexSegment (hs : Convex 𝕜 s) (x y : s) : 𝕜 → s :=
  IccExtend zero_le_one fun t ↦
    ⟨AffineMap.lineMap (k := 𝕜) (x : E) (y : E) t,
      hs.lineMap_mem x.property y.property t.property⟩

/-- The ambient value of the clamped segment is the affine line map at the clamped parameter. -/
@[simp]
theorem coe_convexSegment_apply (hs : Convex 𝕜 s) (x y : s) (t : 𝕜) :
    (convexSegment s hs x y t : E) =
      AffineMap.lineMap (k := 𝕜) (x : E) (y : E) (projIcc 0 1 zero_le_one t) := (rfl)

/-- On `[0, 1]`, the clamped segment agrees with the ambient affine line map. -/
theorem convexSegment_val_eqOn (hs : Convex 𝕜 s) (x y : s) :
    EqOn (Subtype.val ∘ convexSegment s hs x y)
      (AffineMap.lineMap (k := 𝕜) (x : E) (y : E)) (Icc 0 1) := by
  intro t ht
  simp [projIcc_of_mem zero_le_one ht]

/-- The clamped segment starts at its first endpoint. -/
@[simp]
theorem convexSegment_zero (hs : Convex 𝕜 s) (x y : s) :
    convexSegment s hs x y 0 = x := by
  apply Subtype.ext
  simp

/-- The clamped segment ends at its second endpoint. -/
@[simp]
theorem convexSegment_one (hs : Convex 𝕜 s) (x y : s) :
    convexSegment s hs x y 1 = y := by
  apply Subtype.ext
  simp

/-- The point `x + c(t) (y - x)`, with the parameter clamped to `[0, 1]` by `c = projIcc 0 1`,
lies on the segment between `x` and `y`. -/
theorem add_projIcc_smul_sub_mem_segment (x y : E) (t : 𝕜) :
    x + (projIcc 0 1 zero_le_one t : 𝕜) • (y - x) ∈ segment 𝕜 x y :=
  (convex_segment x y).add_smul_sub_mem (left_mem_segment 𝕜 x y) (right_mem_segment 𝕜 x y)
    (projIcc 0 1 zero_le_one t).prop

end ClampedSegment

section UIcc

/-- The affine map `t ↦ (b - a) * t + a` sends `[0, 1]` into the unordered interval `[[a, b]]`,
whichever of `a` and `b` is larger, in any lattice-ordered ring. -/
theorem sub_mul_add_mem_uIcc {𝕜 : Type*} [Ring 𝕜] [Lattice 𝕜] [IsOrderedRing 𝕜] {a b t : 𝕜}
    (ht : t ∈ Icc (0 : 𝕜) 1) : (b - a) * t + a ∈ uIcc a b := by
  -- `(b - a) * t` lies between the negative and the positive part of `b - a`, and adding `a` to
  -- those gives `a ⊓ b` and `a ⊔ b`.
  have hlo : (b - a) ⊓ 0 ≤ (b - a) * t := calc
    (b - a) ⊓ 0 = ((b - a) ⊓ 0) * 1 := (mul_one _).symm
    _ ≤ ((b - a) ⊓ 0) * t := mul_le_mul_of_nonpos_left ht.2 inf_le_right
    _ ≤ (b - a) * t := mul_le_mul_of_nonneg_right inf_le_left ht.1
  have hhi : (b - a) * t ≤ (b - a) ⊔ 0 := calc
    (b - a) * t ≤ ((b - a) ⊔ 0) * t := mul_le_mul_of_nonneg_right le_sup_left ht.1
    _ ≤ (b - a) ⊔ 0 := mul_le_of_le_one_right le_sup_right ht.2
  rw [uIcc, mem_Icc]
  constructor
  · calc a ⊓ b = (b - a) ⊓ 0 + a := by rw [inf_add, sub_add_cancel, zero_add, inf_comm]
      _ ≤ (b - a) * t + a := add_le_add_left hlo a
  · calc (b - a) * t + a ≤ (b - a) ⊔ 0 + a := add_le_add_left hhi a
      _ = a ⊔ b := by rw [sup_add, sub_add_cancel, zero_add, sup_comm]

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Reparametrizing a function on `[a, b]` by `lineMap a b` from `[0, 1]` does not change the
image. -/
theorem image_comp_lineMap_uIcc_zero_one {α : Type*} (f : 𝕜 → α) (a b : 𝕜) :
    (f ∘ AffineMap.lineMap a b) '' uIcc (0 : 𝕜) 1 = f '' uIcc a b := by
  rw [image_comp, uIcc_of_le zero_le_one, ← segment_eq_image_lineMap, segment_eq_uIcc]

end UIcc

end Set

/-- A convex set with at least two points in a vector space over a linearly ordered field is
infinite. -/
theorem Convex.infinite_of_nontrivial {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {s : Set E} (hs : Convex 𝕜 s)
    (hn : s.Nontrivial) : s.Infinite := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  -- The segment between two distinct points is infinite and lies in `s`.
  refine ((Set.Icc_infinite (zero_lt_one' 𝕜)).image
    (AffineMap.lineMap_injective 𝕜 hxy).injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hs.lineMap_mem hx hy ht

namespace TauCeti

open RealInnerProductSpace Set
open scoped Convex

/-- The homothetic copy `w + τ (G - w)`, `0 ≤ τ ≤ 1`, of a convex set `G` about a point `w ∈ G`
lies in `G`. -/
theorem _root_.Convex.image_homothety_subset {𝕜 E : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [IsOrderedAddMonoid 𝕜] [AddCommGroup E] [Module 𝕜 E] {G : Set E} (hG : Convex 𝕜 G) {w : E}
    (hw : w ∈ G) {τ : 𝕜} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) : AffineMap.homothety w τ '' G ⊆ G := by
  rintro _ ⟨y, hy, rfl⟩
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  exact hG.add_smul_sub_mem hw hy ⟨hτ0, hτ1⟩

/-- For `0 ≤ x ≤ y`, the affine point `AffineMap.lineMap a b (x / y)` lies in `segment 𝕜 a b`. -/
theorem lineMap_div_mem_segment {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {a b : E} {x y : 𝕜} (hx : 0 ≤ x) (hxy : x ≤ y) :
    AffineMap.lineMap (k := 𝕜) a b (x / y) ∈ segment 𝕜 a b :=
  lineMap_mem_segment 𝕜 a b ⟨div_nonneg hx (hx.trans hxy), div_le_one_of_le₀ hxy (hx.trans hxy)⟩

/-- For `0 ≤ x ≤ y`, the affine point `AffineMap.lineMap a b (x / y)` lies in `uIcc a b`. -/
theorem lineMap_div_mem_uIcc {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {a b x y : 𝕜} (hx : 0 ≤ x) (hxy : x ≤ y) :
    AffineMap.lineMap a b (x / y) ∈ uIcc a b := by
  simpa only [segment_eq_uIcc] using lineMap_div_mem_segment (𝕜 := 𝕜) (a := a) (b := b) hx hxy

/-- The segment from the origin to `y` is the image of `[0, 1]` under `t ↦ t • y`. -/
theorem segment_zero_left_eq_image (𝕜 : Type*) {E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddRightMono 𝕜] [AddCommGroup E] [Module 𝕜 E] (y : E) :
    [0 -[𝕜] y] = (fun t : 𝕜 ↦ t • y) '' Icc 0 1 := by
  simp [segment_eq_image']

section ScaledSegment

open scoped Pointwise

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- For `s ≥ 0`, a point `x` lies in `K + s • [0, v]` exactly when `x - α • v ∈ K` for some
`α ∈ [0, s]`. -/
theorem mem_add_smul_segment_zero_left_iff {K : Set E}
    {s : 𝕜} (hs : 0 ≤ s) {v x : E} :
    x ∈ K + s • [0 -[𝕜] v] ↔ ∃ α ∈ Icc (0 : 𝕜) s, x - α • v ∈ K := by
  rw [segment_zero_left_eq_image]
  constructor
  · rintro ⟨k, hk, _, ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩, rfl⟩
    refine ⟨s * θ, ⟨mul_nonneg hs hθ.1, mul_le_of_le_one_right hs hθ.2⟩, ?_⟩
    simpa [smul_smul] using hk
  · rintro ⟨α, hα, hx⟩
    refine ⟨x - α • v, hx, α • v, ?_, sub_add_cancel _ _⟩
    rcases hs.eq_or_lt with rfl | hs'
    · obtain rfl : α = 0 := le_antisymm hα.2 hα.1
      exact ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, zero_smul 𝕜 v⟩, by simp⟩
    · refine ⟨(α / s) • v, ⟨α / s, ⟨div_nonneg hα.1 hs, div_le_one_of_le₀ hα.2 hs⟩, rfl⟩, ?_⟩
      simp only [smul_smul, mul_div_cancel₀ α hs'.ne']

/-- For `s, t ≥ 0`, the sets `K + s • [0, v]` and `s • v + (K + t • [0, v])` together make up
`K + (s + t) • [0, v]`. -/
theorem add_smul_segment_zero_left_union_vadd (K : Set E)
    {s t : 𝕜} (hs : 0 ≤ s) (ht : 0 ≤ t) (v : E) :
    (K + s • [0 -[𝕜] v]) ∪ ((s • v) +ᵥ (K + t • [0 -[𝕜] v])) = K + (s + t) • [0 -[𝕜] v] := by
  ext x
  simp only [mem_union, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_add_smul_segment_zero_left_iff hs, mem_add_smul_segment_zero_left_iff ht,
    mem_add_smul_segment_zero_left_iff (add_nonneg hs ht)]
  constructor
  · rintro (⟨α, hα, hx⟩ | ⟨β, hβ, hx⟩)
    · exact ⟨α, ⟨hα.1, by linarith [hα.2]⟩, hx⟩
    · have e : -(s • v) + x - β • v = x - (s + β) • v := by module
      exact ⟨s + β, ⟨by linarith [hβ.1], by linarith [hβ.2]⟩, e ▸ hx⟩
  · rintro ⟨γ, hγ, hx⟩
    rcases le_total γ s with h | h
    · exact Or.inl ⟨γ, ⟨hγ.1, h⟩, hx⟩
    · have e : x - γ • v = -(s • v) + x - (γ - s) • v := by module
      exact Or.inr ⟨γ - s, ⟨by linarith, by linarith [hγ.2]⟩, e ▸ hx⟩

/-- For a convex set `K` and `s, t ≥ 0`, the sets `K + s • [0, v]` and
`s • v + (K + t • [0, v])` meet exactly in `s • v + K`. -/
theorem _root_.Convex.add_smul_segment_zero_left_inter_vadd
    {K : Set E} (hK : Convex 𝕜 K) {s t : 𝕜} (hs : 0 ≤ s) (ht : 0 ≤ t) (v : E) :
    (K + s • [0 -[𝕜] v]) ∩ ((s • v) +ᵥ (K + t • [0 -[𝕜] v])) = (s • v) +ᵥ K := by
  ext x
  simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_add_smul_segment_zero_left_iff hs, mem_add_smul_segment_zero_left_iff ht]
  constructor
  · rintro ⟨⟨α, hα, hxα⟩, β, hβ, hxβ⟩
    have hl (γ : 𝕜) : AffineMap.lineMap x (x - v) γ = x - γ • v := by
      rw [AffineMap.lineMap_apply_module]
      module
    have hconv := hK.affine_preimage (AffineMap.lineMap x (x - v))
    simp only [preimage, hl] at hconv
    have e : -(s • v) + x - β • v = x - (s + β) • v := by module
    have h := (convex_iff_ordConnected.1 hconv).out hxα (e ▸ hxβ :) ⟨hα.2, by linarith [hβ.1]⟩
    rwa [neg_add_eq_sub]
  · intro hx
    refine ⟨⟨s, ⟨hs, le_rfl⟩, by rwa [← neg_add_eq_sub]⟩, 0, ⟨le_rfl, ht⟩, by simpa using hx⟩

end ScaledSegment

/-! ### Segments and rays -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m w : E}

/-- **Membership in the segment from the origin, read off the direction and the two norms.** A
point `m` lies on `[0, w]` exactly when it points along `w` and is no further from the origin than
`w` is.

Both conjuncts are needed: for `w ≠ 0` the point `(2 : ℝ) • w` satisfies the first without
satisfying the second. -/
theorem mem_segment_zero_left_iff_sameRay_and_norm_le :
    m ∈ [(0 : E) -[ℝ] w] ↔ SameRay ℝ m w ∧ ‖m‖ ≤ ‖w‖ := by
  rw [segment_eq_image' ℝ (0 : E) w]
  simp only [mem_image, mem_Icc, zero_add, sub_zero]
  constructor
  · rintro ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    refine ⟨SameRay.sameRay_nonneg_smul_left w ht₀, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg ht₀]
    nlinarith [norm_nonneg w]
  · rintro ⟨hray, hle⟩
    rcases eq_or_ne w 0 with rfl | hw
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simpa using (norm_le_zero_iff.mp (by simpa using hle)).symm
    -- With `w ≠ 0` the ray condition `‖m‖ • w = ‖w‖ • m` solves for `m` as `(‖m‖ / ‖w‖) • w`,
    -- and the norm comparison places that scalar in `[0, 1]`.
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      refine ⟨‖m‖ / ‖w‖, ⟨by positivity, (div_le_one hwpos).mpr hle⟩, ?_⟩
      rw [div_eq_inv_mul, mul_smul, hray.norm_smul_eq, inv_smul_smul₀ hwpos.ne']

/-- **Two points of a segment from the origin with the same norm coincide.** The segment `[0, w]`
carries no two distinct points at the same distance from `0`: it is contained in a ray, on which
the norm is injective (`norm_injOn_ray_right`). -/
theorem eq_of_mem_segment_zero_left_of_norm_eq {m₁ m₂ : E} (h₁ : m₁ ∈ [(0 : E) -[ℝ] w])
    (h₂ : m₂ ∈ [(0 : E) -[ℝ] w]) (h : ‖m₁‖ = ‖m₂‖) : m₁ = m₂ := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [segment_same, mem_singleton_iff] at h₁ h₂
    rw [h₁, h₂]
  · exact norm_injOn_ray_right hw (mem_segment_zero_left_iff_sameRay_and_norm_le.mp h₁).1
      (mem_segment_zero_left_iff_sameRay_and_norm_le.mp h₂).1 h

end Normed

/-! ### Norm bounds along segments -/

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The broken path from `x` to `y'` through the meeting point of the segments `[x, x']` and
`[y, y']` at time `t` is at most as long as the two pieces:
`‖x - y'‖ ≤ t ‖x - x'‖ + (1 - t) ‖y - y'‖`. -/
theorem norm_sub_le_of_smul_add_smul_eq {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : 0 ≤ 1 - t) {x x' y y' : E}
    (he : (1 - t) • x + t • x' = (1 - t) • y + t • y') :
    ‖x - y'‖ ≤ t * ‖x - x'‖ + (1 - t) * ‖y - y'‖ := by
  have h₁ : x - ((1 - t) • x + t • x') = t • (x - x') := by module
  have h₂ : ((1 - t) • x + t • x') - y' = (1 - t) • (y - y') := by rw [he]; module
  calc ‖x - y'‖ = ‖(x - ((1 - t) • x + t • x')) + (((1 - t) • x + t • x') - y')‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖x - ((1 - t) • x + t • x')‖ + ‖((1 - t) • x + t • x') - y'‖ := norm_add_le _ _
    _ = t * ‖x - x'‖ + (1 - t) * ‖y - y'‖ := by
      rw [h₁, h₂, norm_smul, norm_smul, Real.norm_of_nonneg ht₀, Real.norm_of_nonneg ht₁]

/-- **Short chords stay in an annulus.** The points of a chord of length at most `r` between two
vectors of norm `r` have norm between `r / 2` and `r`: the two pieces of the chord add up to its
length (`dist_add_dist_of_mem_segment`), and closed balls are convex. -/
theorem norm_mem_Icc_of_mem_segment {r : ℝ} {p q z : E} (hp : ‖p‖ = r) (hq : ‖q‖ = r)
    (hpq : ‖p - q‖ ≤ r) (hz : z ∈ [p -[ℝ] q]) : r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r := by
  have hd := dist_add_dist_of_mem_segment hz
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at hd
  refine ⟨by linarith [norm_sub_norm_le p z, norm_sub_norm_le q z, norm_sub_rev z q], ?_⟩
  exact mem_closedBall_zero_iff.1 ((convex_closedBall (0 : E) r).segment_subset
    (mem_closedBall_zero_iff.2 hp.le) (mem_closedBall_zero_iff.2 hq.le) hz)

/-- **Segments stay in a centred closed ball.** If `‖x‖ ≤ r` and `‖y‖ ≤ r`, then every point
`AffineMap.lineMap x y t` with `t ∈ [0, 1]` has norm at most `r`, since closed balls are convex. -/
theorem norm_lineMap_le_of_norm_le {x y : E} {r t : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖AffineMap.lineMap x y t‖ ≤ r :=
  mem_closedBall_zero_iff.1 ((convex_closedBall (0 : E) r).lineMap_mem
    (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hy) ht)

/-- The segment from a point `T` of the open ball of radius `μ ‖c‖` about `μ • c` to `c` avoids
the origin: such points lie in the open cone of positive multiples of the ball of radius `‖c‖`
about `c`, which is convex and does not contain `0`. No sign condition on `μ` is needed, since the
ball is empty unless `μ ‖c‖ > 0`, which forces `μ > 0`. -/
theorem zero_notMem_segment_of_norm_sub_smul_lt {T c : E} {μ : ℝ}
    (hT : ‖T - μ • c‖ < μ * ‖c‖) : (0 : E) ∉ segment ℝ T c := by
  rintro ⟨a, b, ha, hb, hab, h⟩
  have hμc : 0 < μ * ‖c‖ := (norm_nonneg _).trans_lt hT
  have hμ : 0 < μ := pos_of_mul_pos_left hμc (norm_nonneg c)
  -- The point is `(a μ + b) c` plus `a` times the deviation `T - μ c`.
  have h' : (a * μ + b) • c = -(a • (T - μ • c)) := by
    rw [← sub_eq_zero, sub_neg_eq_add, smul_sub, ← h]
    module
  have hn := congrArg norm h'
  rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg ha] at hn
  -- So `b ‖c‖ ≤ 0`, hence `b = 0` and `a = 1`, and then `μ ‖c‖ = ‖T - μ c‖ < μ ‖c‖`.
  have h₁ : b * ‖c‖ ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left hT.le ha]
  obtain rfl : b = 0 := le_antisymm (by nlinarith) hb
  obtain rfl : a = 1 := by linarith
  simp only [one_mul, add_zero] at hn
  linarith

end Seminormed

/-! ### Half-open affine segments -/

section HalfOpen

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- A point `p + t • v` of an affine line lies on the segment between its points of parameters
`t₀` and `t₁` whenever `t` lies between `t₀` and `t₁`. -/
theorem add_smul_mem_segment {p v : E} {t t₀ t₁ : 𝕜} (ht : t ∈ uIcc t₀ t₁) :
    p + t • v ∈ segment 𝕜 (p + t₀ • v) (p + t₁ • v) := by
  refine (mem_segment_translate 𝕜 p).2 ?_
  rw [← segment_eq_uIcc] at ht
  simpa using image_segment 𝕜 (LinearMap.toSpanSingleton 𝕜 E v).toAffineMap t₀ t₁ ▸
    mem_image_of_mem _ ht

/-- **A nonzero affine ray parametrizes a half-open segment.** If `y - x = D • u` with `D > 0`,
then the points `x + t • u` for `0 ≤ t < D` are exactly the segment from `x` to `y` with `y`
removed. -/
theorem image_add_smul_Ico {x y u : E} {D : 𝕜} (hDpos : 0 < D) (hu : u ≠ 0)
    (hdir : y - x = D • u) :
    (fun t : 𝕜 => x + t • u) '' Ico 0 D = segment 𝕜 x y \ {y} := by
  -- The ray is the line map from `x` to `x + u`; it is injective, so it carries `Icc 0 D` minus
  -- its right end onto the segment minus its right end.
  have hf : (fun t : 𝕜 => x + t • u) = AffineMap.lineMap (k := 𝕜) x (x + u) := by
    ext t; rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  have hinj : Function.Injective fun t : 𝕜 => x + t • u :=
    (add_right_injective x).comp (smul_left_injective 𝕜 hu)
  rw [← Icc_sdiff_right, image_sdiff hinj, image_singleton, ← segment_eq_Icc hDpos.le, hf,
    image_segment, eq_add_of_sub_eq' hdir]
  simp [AffineMap.lineMap_apply_module', add_comm]

/-- **A map running along a nonzero ray is a half-open segment.** If `B x = c + d x • u` on `s` with
`u ≠ 0`, where `d` maps `s` onto `Ico 0 D` with `0 < D` and `V - c = D • u`, then `B` maps `s` onto
the segment from `c` to `V` with its endpoint `V` removed. -/
theorem image_eq_segment_sdiff_of_forall_eq_add_smul {α : Type*} {s : Set α} {B : α → E}
    {d : α → 𝕜} {D : 𝕜} {c u V : E} (hD : 0 < D) (hu : u ≠ 0) (hdimage : d '' s = Ico 0 D)
    (hB : ∀ x ∈ s, B x = c + d x • u) (hV : V - c = D • u) :
    B '' s = segment 𝕜 c V \ {V} := by
  rw [← image_add_smul_Ico hD hu hV, ← hdimage, image_image]
  exact image_congr hB

/-- A point `x` lies on the segment from `a` to any point `lineMap a x T` with `1 ≤ T`, that is,
to any point at or beyond `x` on the ray from `a` through `x`. -/
theorem mem_segment_lineMap_of_one_le {a x : E} {T : 𝕜} (hT : 1 ≤ T) :
    x ∈ segment 𝕜 a (AffineMap.lineMap a x T) := by
  rw [segment_eq_image_lineMap]
  refine ⟨T⁻¹, ⟨inv_nonneg.2 (zero_le_one.trans hT), inv_le_one_of_one_le₀ hT⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ (zero_lt_one.trans_le hT).ne',
    AffineMap.lineMap_apply_one]

end HalfOpen

/-! ### Overlaps of affine images of the unit interval -/

section Overlap

open AffineMap

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **The overlap of `[0, 1]` with an affine image of `[0, 1]`.** Let `f = lineMap a b` be an
affine function on `𝕜` taking distinct values in `[0, 1]` at two points of `[0, 1]`. Then the
overlap of `[0, 1]` with `f '' [0, 1]` is a nondegenerate interval, and its two ends are values
`f u` at points `u ∈ [0, 1]` with `u` or `f u` an end of `[0, 1]`. -/
theorem exists_lineMap_endpoint {a b t t' : 𝕜} (ht : t ∈ Icc 0 1) (ht' : t' ∈ Icc 0 1)
    (hs : lineMap a b t ∈ Icc (0 : 𝕜) 1) (hs' : lineMap a b t' ∈ Icc (0 : 𝕜) 1)
    (hne : lineMap a b t ≠ lineMap a b t') :
    ∃ u₁ u₂ : 𝕜, lineMap a b u₁ ≠ lineMap a b u₂ ∧ ∀ u ∈ ({u₁, u₂} : Set 𝕜),
      u ∈ Icc (0 : 𝕜) 1 ∧ lineMap a b u ∈ Icc (0 : 𝕜) 1 ∧
        (u = 0 ∨ u = 1 ∨ lineMap a b u = 0 ∨ lineMap a b u = 1) := by
  have hab : a ≠ b := by rintro rfl; simp at hne
  have hI : Icc (0 : 𝕜) 1 ∩ lineMap a b '' Icc (0 : 𝕜) 1 = Icc (0 ⊔ (a ⊓ b)) (1 ⊓ (a ⊔ b)) := by
    rw [← segment_eq_image_lineMap, segment_eq_uIcc, uIcc, Icc_inter_Icc]
  have hmem {u : 𝕜} (hu : u ∈ Icc (0 : 𝕜) 1) (hfu : lineMap a b u ∈ Icc (0 : 𝕜) 1) :
      lineMap a b u ∈ Icc (0 ⊔ (a ⊓ b)) (1 ⊓ (a ⊔ b)) :=
    hI ▸ ⟨hfu, mem_image_of_mem _ hu⟩
  have hlt : 0 ⊔ (a ⊓ b) < 1 ⊓ (a ⊔ b) := by
    obtain ⟨h₁, h₂⟩ := hmem ht hs
    obtain ⟨h₃, h₄⟩ := hmem ht' hs'
    by_contra! hle
    exact hne (le_antisymm (h₂.trans (hle.trans h₃)) (h₄.trans (hle.trans h₁)))
  -- Each end of the overlap is `0`, `1`, `f 0 = a` or `f 1 = b`.
  have key (e : 𝕜) (he : e ∈ Icc (0 ⊔ (a ⊓ b)) (1 ⊓ (a ⊔ b)))
      (hcases : e = 0 ∨ e = 1 ∨ e = a ∨ e = b) :
      ∃ u, lineMap a b u = e ∧ u ∈ Icc (0 : 𝕜) 1 ∧ lineMap a b u ∈ Icc (0 : 𝕜) 1 ∧
        (u = 0 ∨ u = 1 ∨ lineMap a b u = 0 ∨ lineMap a b u = 1) := by
    rw [← hI] at he
    obtain ⟨he₁, u, hu, rfl⟩ := he
    refine ⟨u, rfl, hu, he₁, ?_⟩
    rcases hcases with h | h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl ((lineMap_eq_left_iff.1 h).resolve_left hab)
    · exact .inr (.inl ((lineMap_eq_right_iff.1 h).resolve_left hab))
  obtain ⟨u₁, hu₁, h₁⟩ := key _ (left_mem_Icc.2 hlt.le) (by
    rcases max_choice 0 (a ⊓ b) with h | h <;> rw [h]
    · exact .inl rfl
    · rcases min_choice a b with h' | h' <;> rw [h'] <;> simp)
  obtain ⟨u₂, hu₂, h₂⟩ := key _ (right_mem_Icc.2 hlt.le) (by
    rcases min_choice 1 (a ⊔ b) with h | h <;> rw [h]
    · exact .inr (.inl rfl)
    · rcases max_choice a b with h' | h' <;> rw [h'] <;> simp)
  refine ⟨u₁, u₂, hu₁ ▸ hu₂ ▸ hlt.ne, ?_⟩
  rintro u (rfl | rfl)
  exacts [h₁, h₂]

end Overlap

/-! ### The inner-product forms -/

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x y : F}

/-- **Membership in the segment from the origin, read off the inner product.** The inner-product
form of `TauCeti.mem_segment_zero_left_iff_sameRay_and_norm_le`: by `sameRay_iff_norm_smul_eq` and
`inner_eq_norm_mul_iff_real`, two vectors lie on a common ray exactly when Cauchy–Schwarz is an
equality for them. -/
theorem mem_segment_zero_left_iff_real_inner_eq_norm_mul_and_norm_le :
    x ∈ [(0 : F) -[ℝ] y] ↔ ⟪x, y⟫ = ‖x‖ * ‖y‖ ∧ ‖x‖ ≤ ‖y‖ := by
  rw [mem_segment_zero_left_iff_sameRay_and_norm_le, sameRay_iff_norm_smul_eq,
    inner_eq_norm_mul_iff_real, eq_comm]

/-- **The origin lies between two vectors exactly when their inner product is minimal.** The mirror
of `TauCeti.mem_segment_zero_left_iff_real_inner_eq_norm_mul_and_norm_le`, with the origin in the
middle of the segment rather than at an end: `mem_segment_iff_sameRay` at the point `0` says that
`x` and `-y` lie on a common ray, so Cauchy–Schwarz is an equality at the other end of its range,
`⟪x, y⟫_ℝ = -(‖x‖ * ‖y‖)`.

No nondegeneracy is needed: if `x = 0` then `0` is an endpoint of the segment and both sides hold,
and symmetrically for `y`. -/
theorem zero_mem_segment_iff_real_inner_eq_neg_norm_mul :
    (0 : F) ∈ [x -[ℝ] y] ↔ ⟪x, y⟫ = -(‖x‖ * ‖y‖) := by
  rw [mem_segment_iff_sameRay, zero_sub, sub_zero, sameRay_neg_swap, sameRay_iff_norm_smul_eq,
    eq_comm, ← inner_eq_norm_mul_iff_real, inner_neg_right, norm_neg, neg_eq_iff_eq_neg]

/-- A point `x` off the segment `[0, y]` whose coefficient `⟪x, y⟫` lies in `[0, 1]` differs from
`⟪x, y⟫ • y`, which would otherwise be a point of the segment, so `‖x - ⟪x, y⟫ • y‖ > 0`. For a
unit vector `y` this is the positive distance from `x` to the line through `y`. -/
theorem norm_sub_inner_smul_pos_of_notMem_segment (hxs : x ∉ [(0 : F) -[ℝ] y])
    (h0 : 0 ≤ ⟪x, y⟫) (h1 : ⟪x, y⟫ ≤ 1) : 0 < ‖x - ⟪x, y⟫ • y‖ := by
  refine (norm_nonneg _).lt_of_ne fun h ↦ hxs ?_
  rw [eq_comm, norm_eq_zero, sub_eq_zero] at h
  rw [h, segment_zero_left_eq_image ℝ y]
  exact ⟨_, ⟨h0, h1⟩, rfl⟩

end InnerProduct

/-! ### The antipode of a direction -/

section Antipode

/-- If the segment from `x` to a positive multiple `c • y` of `y` misses the origin, then `x` is
not the antipode of `y`: the point of the segment with weights `c / (1 + c)` and `1 / (1 + c)`
would be `0`. -/
theorem ne_neg_of_zero_notMem_segment_smul {𝕜 E : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {x y : E} {c : 𝕜} (hc : 0 < c)
    (h : (0 : E) ∉ [x -[𝕜] c • y]) : x ≠ -y := by
  rintro rfl
  refine h ⟨c / (1 + c), 1 / (1 + c), by positivity, by positivity, ?_, ?_⟩
  · field_simp
    ring
  · rw [smul_neg, smul_smul, div_mul_eq_mul_div, one_mul, neg_add_cancel]

/-- The segment from a nonzero vector `v` to a positive multiple `c • v` misses the origin: every
point of it is a positive multiple of `v`. -/
theorem zero_notMem_segment_smul {𝕜 V : Type*} [Semiring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommMonoid V] [Module 𝕜 V] [Module.IsTorsionFree 𝕜 V] {v : V}
    {c : 𝕜} (hv : v ≠ 0) (hc : 0 < c) : (0 : V) ∉ [v -[𝕜] c • v] := by
  rintro ⟨a, d, ha, hd, had, h0⟩
  rw [smul_smul, ← add_smul] at h0
  -- The weight `a + d c` of `v` is positive: either `a > 0`, or `a = 0`, `d = 1` and it is `c`.
  have hpos : 0 < a + d * c := by
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at had ⊢
      rwa [had, one_mul]
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg hd hc.le)
  -- Positive scalars are regular, so the torsion-free module cancels them.
  have hreg : IsRegular (a + d * c) :=
    ⟨(strictMono_mul_left_of_pos hpos).injective, (strictMono_mul_right_of_pos hpos).injective⟩
  exact hv (hreg.isSMulRegular (h0.trans (smul_zero _).symm))

end Antipode

end TauCeti
