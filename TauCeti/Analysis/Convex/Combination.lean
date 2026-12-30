/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.AffineSpace.Basis
import TauCeti.LinearAlgebra.AffineSpace.Centroid

/-!
# Convex combinations: weighted-mean bounds, sub-convex combinations, centroids, and simplices

This file collects facts on four topics about finite convex combinations: weighted-mean bounds,
sub-convex combinations, the centroid, and the closed interiors of simplices given in an affine
chart. The weighted-mean bounds `Finset.exists_le_sum_smul_of_sum_eq_one` and
`Finset.exists_sum_smul_le_of_sum_eq_one` select a value on either side of a convex combination of
values in a linearly ordered module over a nontrivial partially ordered semiring.

Over a linearly ordered division semiring in which `a ≤ b` makes `b` a sum `a + c`, a convex set
containing `0` also contains every combination `∑ i, w i • z i` of its points with nonnegative
weights of total at most `1`, the missing weight being put on `0` (`Convex.sum_mem_of_zero_mem`).
Over a linearly ordered division ring, if the set is moreover symmetric about `0`, the coefficients
may have any sign as long as their absolute values sum to at most `1`
(`Convex.sum_mem_of_sum_abs_le_one`). In particular, over a linearly ordered field, such a set
contains the weighted cross-polytope `{x | ∑ i, a i * |b.repr x i| ≤ 1}` of a finite basis `b` as
soon as `b i ∈ a i • s` for nonnegative weights `a i`
(`Convex.weighted_crosspolytope_subset`). This containment is the step in the lower bound of
Minkowski's second theorem that places a cross-polytope spanned by vectors attaining the
successive minima inside the body; its volume is `OrthonormalBasis.volume_weighted_crosspolytope`.

Over a linearly ordered division ring, in barycentric coordinates relative to an affine basis `b`,
a convex set containing the points `b l`, `l ≠ j`, and a point `v` with nonzero `j`-th coordinate
contains every point `y` whose ratio `c = b.coord j y / b.coord j v` is nonnegative and whose
modified coordinates `b.coord l y - c * b.coord l v`, `l ≠ j`, are nonnegative
(`AffineBasis.mem_of_coord_div_nonneg`). In particular, a simplex that shares the facet opposite
`b j` and whose remaining vertex `v` has negative `j`-th coordinate contains the points with
nonpositive `j`-th coordinate whose modified coordinates are nonnegative, such as those close to a
relative interior point of the facet.

Over a linearly ordered division ring there is no topology to speak of relative interiors, but the
centroid of a finite set `s` still behaves like a relative interior point of the convex hull of
`s`: for every point `p` of the affine span of `s`, a point strictly beyond the centroid on the ray
from `p` remains in the convex hull (`Finset.exists_lineMap_centroid_mem_convexHull`). In
particular, the centroid of a nonempty finite set lies in its convex hull
(`Finset.centroid_mem_convexHull_of_nonempty`).

This is what makes a point outside a "visible" set lie off the affine span of every simplex in it,
as used for cones of geometric simplicial complexes. It also shows that an affine map injective on
the convex hull of a set is injective on its affine span
(`AffineMap.injOn_affineSpan_iff_injOn_convexHull`), so it carries an affinely independent family
to an affinely independent one as soon as it is injective on the convex hull of the family
(`AffineIndependent.map_of_injOn_convexHull`). The same holds for the image of an affinely
independent set under any map injective on its convex hull and affine there
(`AffineIndependent.image_of_injOn`). A map which agrees with an affine map on the convex
hull of a set carries that hull onto the convex hull of the image (`Set.EqOn.image_convexHull`).
These are what make the image of a simplex under a map affine on it, and injective on it, again a
simplex. Over a linearly ordered division semiring, a convex set contains every convex combination
whose points of nonzero weight lie in the set (`Convex.sum_mem_of_ne_zero`), and the average of a
nonempty finite family of its points (`Convex.inv_card_smul_sum_mem`;
`Convex.inv_smul_sum_range_mem` for points indexed by `t < T`).
A combination of points of a nonempty set `s` with nonnegative weights of any total `c` lies in the
dilate `c • convexHull 𝕜 s` (`Finset.sum_smul_mem_smul_convexHull`); this holds in semimodules over
a linearly ordered division semiring, such as `ℝ≥0`.

The closed interior of a simplex in an affine space over an ordered ring contains the segment
between any two of its points (`Affine.Simplex.lineMap_mem_closedInterior`,
`Affine.Simplex.affineSegment_subset_closedInterior`), so in a module it is convex
(`Affine.Simplex.convex_closedInterior`). Over a linearly ordered division ring, when the vertices
are the images of points `x i` of a module under an affine map `f`, the closed interior is the
image under `f` of the convex hull of the `x i`
(`Affine.Simplex.closedInterior_eq_image_convexHull`, and
`Affine.Triangle.closedInterior_eq_image_convexHull` for triangles), so questions about a simplex
can be settled in coordinates. In coordinates, a bound `f x ≤ w` by a linear map `f` that holds at
the vertices holds on the whole convex hull (`IsLinearMap.le_of_mem_convexHull`).

## References

* J.-H. Evertse, *Geometry of Numbers*, §2.3, Lemma 2.10 and the lower-bound proof of
  Theorem 2.9, printed pp.26–27: <https://pub.math.leidenuniv.nl/~evertsejh/dio19-2.pdf>.
-/

public section

open Finset
open scoped Pointwise

section WeightedMean

variable {ι R M : Type*} [Semiring R] [PartialOrder R] [Nontrivial R] [AddCommMonoid M]
  [LinearOrder M] [IsOrderedAddMonoid M] [Module R M] [PosSMulMono R M]

/-- Some value is at most its weighted mean when the nonnegative weights sum to one. -/
theorem Finset.exists_le_sum_smul_of_sum_eq_one (s : Finset ι) {w : ι → R}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1) (a : ι → M) :
    ∃ i ∈ s, a i ≤ ∑ j ∈ s, w j • a j := by
  have hs : s.Nonempty := nonempty_of_sum_ne_zero (hw.symm ▸ one_ne_zero)
  obtain ⟨i, hi, hai⟩ := exists_mem_eq_inf' hs a
  refine ⟨i, hi, ?_⟩
  calc a i = ∑ j ∈ s, w j • a i := by rw [← sum_smul, hw, one_smul]
    _ ≤ ∑ j ∈ s, w j • a j := sum_le_sum fun j hj ↦
        smul_le_smul_of_nonneg_left (hai ▸ inf'_le a hj) (hw₀ j hj)

/-- Some value is at least its weighted mean when the nonnegative weights sum to one. -/
theorem Finset.exists_sum_smul_le_of_sum_eq_one (s : Finset ι) {w : ι → R}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1) (a : ι → M) :
    ∃ i ∈ s, ∑ j ∈ s, w j • a j ≤ a i :=
  s.exists_le_sum_smul_of_sum_eq_one (M := Mᵒᵈ) hw₀ hw a

end WeightedMean

section LinearBound

variable {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β]

/-- A bound `f q ≤ w` by a linear map `f` that holds on a set `s` holds on its convex hull. -/
theorem IsLinearMap.le_of_mem_convexHull {f : E → β} (hf : IsLinearMap 𝕜 f) {s : Set E} {w : β}
    (hs : ∀ q ∈ s, f q ≤ w) {p : E} (hp : p ∈ convexHull 𝕜 s) : f p ≤ w :=
  convexHull_min (t := {q | f q ≤ w}) hs (convex_halfSpace_le hf w) hp

end LinearBound

section EqOnAffine

variable {𝕜 E F : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F]
  [Module 𝕜 F]

/-- A map which agrees with an affine map on the convex hull of a set `s` carries that convex hull
onto the convex hull of the image of `s`. -/
theorem Set.EqOn.image_convexHull {f : E → F} {g : E →ᵃ[𝕜] F} {s : Set E}
    (h : Set.EqOn f g (convexHull 𝕜 s)) : f '' convexHull 𝕜 s = convexHull 𝕜 (f '' s) := by
  rw [h.image_eq, g.image_convexHull, (h.mono (subset_convexHull 𝕜 s)).image_eq]

end EqOnAffine

namespace Convex

section DivisionSemiring

variable {𝕜 E ι : Type*} [DivisionSemiring 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] {s : Set E}

/-- A convex set contains every convex combination whose points of nonzero weight lie in the set.
Mathlib's `Convex.sum_mem` asks for all the points to lie in the set and requires a field and an
additive group. For weights given as a point of the standard simplex, this is
`Convex.sum_weights_smul_mem`. -/
theorem sum_mem_of_ne_zero (hs : Convex 𝕜 s) {t : Finset ι} {w : ι → 𝕜} {z : ι → E}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1) (hz : ∀ i ∈ t, w i ≠ 0 → z i ∈ s) :
    ∑ i ∈ t, w i • z i ∈ s := by
  classical
  have := PosMulMono.toPosMulReflectLT (α := 𝕜)
  -- Split off one point and renormalise the other weights. Mathlib does this in
  -- `Convexity.IsConvexSet.of_convexCombPair_mem`, but over a strictly ordered semiring.
  induction t using Finset.induction generalizing w with
  | empty => exact absurd hw₁ (by simp)
  | insert i t hi ih =>
    rw [sum_insert hi] at hw₁ ⊢
    have hwi : 0 ≤ w i := hw₀ i (mem_insert_self i t)
    have hwt : ∀ j ∈ t, 0 ≤ w j := fun j hj ↦ hw₀ j (mem_insert_of_mem hj)
    by_cases hwi0 : w i = 0
    · rw [hwi0, zero_add] at hw₁
      rw [hwi0, zero_smul, zero_add]
      exact ih hwt hw₁ fun j hj ↦ hz j (mem_insert_of_mem hj)
    set r : 𝕜 := ∑ j ∈ t, w j
    have hr₀ : 0 ≤ r := sum_nonneg hwt
    by_cases hr0 : r = 0
    · have hzero : ∀ j ∈ t, w j = 0 := (sum_eq_zero_iff_of_nonneg hwt).1 hr0
      rw [hr0, add_zero] at hw₁
      rw [sum_eq_zero fun j hj ↦ by rw [hzero j hj, zero_smul], add_zero, hw₁, one_smul]
      exact hz i (mem_insert_self i t) hwi0
    have hy : ∑ j ∈ t, (r⁻¹ * w j) • z j ∈ s := by
      refine ih (fun j hj ↦ mul_nonneg (inv_nonneg.2 hr₀) (hwt j hj)) ?_ fun j hj hne ↦
        hz j (mem_insert_of_mem hj) (right_ne_zero_of_mul hne)
      rw [← mul_sum, inv_mul_cancel₀ hr0]
    have hsum : r • ∑ j ∈ t, (r⁻¹ * w j) • z j = ∑ j ∈ t, w j • z j := by
      rw [smul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_inv_cancel_left₀ hr0]
    rw [← hsum]
    exact hs (hz i (mem_insert_self i t) hwi0) hy hwi hr₀ hw₁

/-- A convex set contains the average `(#t)⁻¹ • ∑ i ∈ t, z i` of finitely many of its points. -/
theorem inv_card_smul_sum_mem (hs : Convex 𝕜 s) {t : Finset ι} {z : ι → E} (ht : t.Nonempty)
    (hz : ∀ i ∈ t, z i ∈ s) : (t.card : 𝕜)⁻¹ • ∑ i ∈ t, z i ∈ s := by
  have := PosMulMono.toPosMulReflectLT (α := 𝕜)
  rw [Finset.smul_sum]
  refine hs.sum_mem_of_ne_zero (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)) ?_ fun i hi _ ↦ hz i hi
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_pos.2 ht.card_pos).ne']

/-- A convex set contains the average `(T : 𝕜)⁻¹ • ∑ t ∈ range T, z t` of its points `z t` over
the times `t < T`, for `T ≠ 0`. -/
theorem inv_smul_sum_range_mem (hs : Convex 𝕜 s) {z : ℕ → E} {T : ℕ} (hT : T ≠ 0)
    (hz : ∀ t < T, z t ∈ s) : (T : 𝕜)⁻¹ • ∑ t ∈ range T, z t ∈ s := by
  simpa only [card_range] using
    hs.inv_card_smul_sum_mem (nonempty_range_iff.2 hT) fun t ht ↦ hz t (mem_range.1 ht)

/-- A convex set containing `0` contains every combination of its points with nonnegative
weights of total at most `1`. -/
theorem sum_mem_of_zero_mem [ExistsAddOfLE 𝕜] (hs : Convex 𝕜 s) (h₀ : (0 : E) ∈ s) {t : Finset ι}
    {w : ι → 𝕜} {z : ι → E} (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i ≤ 1)
    (hz : ∀ i ∈ t, z i ∈ s) : ∑ i ∈ t, w i • z i ∈ s := by
  -- Put the missing weight `c` on the point `0`.
  obtain ⟨c, hc₀, hc⟩ : ∃ c : 𝕜, 0 ≤ c ∧ c + ∑ i ∈ t, w i = 1 := by
    obtain ⟨c, hc⟩ := exists_add_of_le hw₁
    rcases le_total 0 c with hc₀ | hc₀
    · exact ⟨c, hc₀, by rw [add_comm, ← hc]⟩
    · exact ⟨0, le_rfl, by
        rw [zero_add]
        exact hw₁.antisymm (hc.trans_le (add_le_of_nonpos_right hc₀))⟩
  simpa using hs.sum_mem_of_ne_zero (t := t.insertNone) (w := fun o ↦ o.elim c w)
    (z := fun o ↦ o.elim 0 z) (forall_mem_insertNone.2 ⟨hc₀, hw₀⟩) (by simpa using hc)
    (forall_mem_insertNone.2 ⟨fun _ ↦ h₀, fun i hi _ ↦ hz i hi⟩)

end DivisionSemiring

section DivisionRing

variable {𝕜 E ι : Type*} [DivisionRing 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {s : Set E}

/-- A convex set containing `0` and symmetric about it contains every combination of its points
whose coefficients have absolute values of total at most `1`. -/
theorem sum_mem_of_sum_abs_le_one (hs : Convex 𝕜 s) (h₀ : (0 : E) ∈ s)
    (hneg : ∀ x ∈ s, -x ∈ s) {t : Finset ι} {c : ι → 𝕜} {z : ι → E}
    (hc : ∑ i ∈ t, |c i| ≤ 1) (hz : ∀ i ∈ t, z i ∈ s) :
    ∑ i ∈ t, c i • z i ∈ s := by
  classical
  -- Move the sign of each coefficient onto its vector.
  have h (i : ι) : c i • z i = |c i| • if 0 ≤ c i then z i else -z i := by
    split_ifs with hci
    · rw [abs_of_nonneg hci]
    · rw [abs_of_neg (not_le.1 hci), neg_smul, smul_neg, neg_neg]
  simp only [h]
  refine hs.sum_mem_of_zero_mem h₀ (fun i _ ↦ abs_nonneg _) hc fun i hi ↦ ?_
  split_ifs
  exacts [hz i hi, hneg _ (hz i hi)]

end DivisionRing

section Field

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {s : Set E}

/-- **A weighted cross-polytope inside a symmetric convex set.** Let `s` be a convex set
containing `0` and symmetric about it, `b` a basis and `a` nonnegative weights with `b i ∈ a i • s`
for every `i`. Then `s` contains the weighted cross-polytope
`{x | ∑ i, a i * |b.repr x i| ≤ 1}`. -/
theorem weighted_crosspolytope_subset [Fintype ι] (hs : Convex 𝕜 s) (h₀ : (0 : E) ∈ s)
    (hneg : ∀ x ∈ s, -x ∈ s) (b : Module.Basis ι 𝕜 E) {a : ι → 𝕜} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, b i ∈ a i • s) :
    {x : E | ∑ i, a i * |b.repr x i| ≤ 1} ⊆ s := by
  have ha0 : ∀ i, a i ≠ 0 := fun i hai ↦ by
    obtain ⟨y, -, hy⟩ := hb i
    dsimp only at hy
    exact b.ne_zero i (by rw [← hy, hai, zero_smul])
  intro x hx
  have hx' : x = ∑ i, (a i * b.repr x i) • (a i)⁻¹ • b i := by
    conv_lhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [smul_smul, mul_right_comm _ _ (a i)⁻¹, ha0 i]
  rw [hx']
  refine hs.sum_mem_of_sum_abs_le_one h₀ hneg ?_ fun i _ ↦
    (Set.mem_smul_set_iff_inv_smul_mem₀ (ha0 i) _ _).1 (hb i)
  simpa [abs_mul, abs_of_nonneg (ha _)] using hx

end Field

end Convex

/-- A combination of points of a nonempty set `s` with nonnegative weights lies in the dilate of the
convex hull of `s` by the total weight. Points of weight zero need not lie in `s`. -/
theorem Finset.sum_smul_mem_smul_convexHull {𝕜 E ι : Type*} [DivisionSemiring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E] (t : Finset ι) {x : ι → 𝕜} {z : ι → E}
    {s : Set E} (hs : s.Nonempty) (hx : ∀ i ∈ t, 0 ≤ x i)
    (hxs : ∀ i ∈ t, x i ≠ 0 → z i ∈ s) :
    ∑ i ∈ t, x i • z i ∈ (∑ i ∈ t, x i) • convexHull 𝕜 s := by
  obtain h | h := (sum_nonneg hx).eq_or_lt'
  · rw [h, Set.zero_smul_set (convexHull_nonempty_iff.2 hs), Set.mem_zero]
    exact sum_eq_zero fun i hi ↦ by rw [(sum_eq_zero_iff_of_nonneg hx).1 h i hi, zero_smul]
  · -- The weights divided by their total sum to one.
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ h.ne', smul_sum]
    simp only [smul_smul]
    exact (convex_convexHull 𝕜 s).sum_mem_of_ne_zero
      (fun i hi ↦ mul_nonneg (inv_nonneg.2 h.le) (hx i hi))
      (by rw [← mul_sum, inv_mul_cancel₀ h.ne'])
      fun i hi hne ↦ subset_convexHull 𝕜 s (hxs i hi (right_ne_zero_of_mul hne))

section DivisionRing

variable {𝕜 E ι : Type*} [DivisionRing 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

namespace AffineBasis

/-- Let `b` be an affine basis, `s` a convex set containing a point `v` with nonzero `j`-th
coordinate and the basis points other than `b j`, and `y` a point whose ratio
`c = b.coord j y / b.coord j v` is nonnegative. Then `y` lies in `s` as soon as the weights
`b.coord l y - c * b.coord l v`, `l ≠ j`, are nonnegative: `y` is then the convex combination of
`v`, with weight `c`, and of the `b l`, `l ≠ j`, with these weights. -/
theorem mem_of_coord_div_nonneg (b : AffineBasis ι 𝕜 E) {s : Set E} (hs : Convex 𝕜 s)
    {j : ι} {v y : E} (hv : v ∈ s) (hb : ∀ l, l ≠ j → b l ∈ s) (hfv : b.coord j v ≠ 0)
    (hc : 0 ≤ b.coord j y / b.coord j v)
    (hμ : ∀ l, l ≠ j → 0 ≤ b.coord l y - b.coord j y / b.coord j v * b.coord l v) : y ∈ s := by
  classical
  obtain ⟨ty, hty⟩ := b.exists_finset_forall_linear_combination_coord_eq_self y
  obtain ⟨tv, htv⟩ := b.exists_finset_forall_linear_combination_coord_eq_self v
  set t : Finset ι := insert j (ty ∪ tv)
  obtain ⟨hsum_y, hcomb_y⟩ := hty t (subset_union_left.trans (subset_insert j _))
  obtain ⟨hsum_v, hcomb_v⟩ := htv t (subset_union_right.trans (subset_insert j _))
  set c := b.coord j y / b.coord j v
  set μ : ι → 𝕜 := fun l ↦ b.coord l y - c * b.coord l v
  have hμj : μ j = 0 := by simp [μ, c, div_mul_cancel₀ _ hfv]
  have hsumμ : ∑ l ∈ t, μ l = 1 - c := by
    simp only [μ, sum_sub_distrib, ← mul_sum, hsum_y, hsum_v, mul_one]
  have hcombμ : ∑ l ∈ t, μ l • b l = y - c • v := by
    simp only [μ, sub_smul, sum_sub_distrib, mul_smul, ← smul_sum, hcomb_y, hcomb_v]
  -- `y = c • v + ∑ l ∈ t, μ l • b l`, with `v` in place of the `j`-th basis point.
  have hwt : ∀ l ∈ t, 0 ≤ Function.update μ j c l := fun l _ ↦ by
    by_cases hl : l = j <;> simp [hl, hc, μ, hμ]
  have hz : ∀ l ∈ t, Function.update (⇑b) j v l ∈ s := fun l _ ↦ by
    by_cases hl : l = j <;> simp [hl, hv, hb]
  have hsum : ∑ l ∈ t, Function.update μ j c l = 1 := by
    simp [t, sum_update_of_mem, sum_sdiff_eq_sub, hμj, hsumμ]
  have hcomb : ∑ l ∈ t, Function.update μ j c l • Function.update (⇑b) j v l = y := by
    have hfun : (fun l ↦ Function.update μ j c l • Function.update (⇑b) j v l) =
        Function.update (fun l ↦ μ l • b l) j (c • v) := by
      funext l
      by_cases hl : l = j <;> simp [hl]
    simp [hfun, t, sum_update_of_mem, sum_sdiff_eq_sub, hμj, hcombμ]
  rw [← hcomb]
  exact hs.sum_mem_of_ne_zero hwt hsum fun l hl _ ↦ hz l hl

end AffineBasis

namespace Finset

/-- For every point `p` in the affine span of a finite set `s`, some point strictly beyond
the centroid of `s` on the ray from `p` still lies in the convex hull of `s`. -/
theorem exists_lineMap_centroid_mem_convexHull (s : Finset E) {p : E}
    (hp : p ∈ affineSpan 𝕜 (s : Set E)) :
    ∃ ε : 𝕜, 0 < ε ∧ AffineMap.lineMap p (s.centroid 𝕜 id) (1 + ε) ∈ convexHull 𝕜 (s : Set E) := by
  classical
  have hs : s.Nonempty := by
    simpa using (affineSpan_nonempty (k := 𝕜) (s := (s : Set E))).1 ⟨p, hp⟩
  have hrange : (s : Set E) = Set.range ((↑) : s → E) := by simp
  rw [hrange] at hp
  obtain ⟨w, hw, hpw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hp
  rw [affineCombination_eq_linear_combination _ _ _ hw] at hpw
  set n : 𝕜 := (#s : 𝕜)
  have hn : 0 < n := Nat.cast_pos.2 hs.card_pos
  have hc : s.centroid 𝕜 id = ∑ i : s, n⁻¹ • (i : E) := by
    rw [← smul_sum, sum_coe_sort s fun i ↦ i]
    simpa using centroid_vsub_eq_smul_sum_vsub 𝕜 (p := id) hs (0 : E)
  -- Choose `ε` small enough that pushing past the centroid keeps every weight nonnegative.
  set M : 𝕜 := ∑ i : s, |w i|
  have hM : 0 ≤ M := sum_nonneg fun i _ ↦ abs_nonneg (w i)
  have hM1 : 0 < M + 1 := add_pos_of_nonneg_of_pos hM zero_lt_one
  set ε : 𝕜 := n⁻¹ * (M + 1)⁻¹
  have hε : 0 < ε := mul_pos (inv_pos.2 hn) (inv_pos.2 hM1)
  have hcomm : (1 + ε) * n⁻¹ = n⁻¹ * (1 + ε) := ((Nat.cast_commute (#s) (1 + ε)).inv_left₀).symm
  set μ : s → 𝕜 := fun i ↦ (1 + ε) * n⁻¹ - ε * w i
  have hμ : ∀ i, 0 ≤ μ i := fun i ↦ by
    have hwi : ε * w i ≤ n⁻¹ :=
      calc ε * w i ≤ ε * M := mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (single_le_sum (fun i _ ↦ abs_nonneg (w i)) (mem_univ i)))
            hε.le
        _ ≤ ε * (M + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
        _ = n⁻¹ := by simp only [ε, mul_assoc, inv_mul_cancel₀ hM1.ne', mul_one]
    have h1 : n⁻¹ ≤ (1 + ε) * n⁻¹ := by
      rw [add_mul, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg hε.le (inv_nonneg.2 hn.le))
    exact sub_nonneg.2 (hwi.trans h1)
  have hμsum : ∑ i : s, μ i = 1 := by
    simp only [μ, hcomm, sum_sub_distrib, ← mul_sum, hw, sum_const, card_univ, Fintype.card_coe,
      nsmul_eq_mul, mul_one, ← mul_assoc]
    rw [inv_mul_cancel₀ hn.ne', one_mul, add_sub_cancel_right]
  refine ⟨ε, hε, ?_⟩
  have hq : AffineMap.lineMap p (s.centroid 𝕜 id) (1 + ε) = ∑ i : s, μ i • (i : E) := by
    simp only [μ, AffineMap.lineMap_apply_module, hc, hpw, sub_add_cancel_left, smul_sum,
      smul_smul, neg_mul, neg_smul, sub_smul, sum_neg_distrib, sum_sub_distrib]
    abel
  rw [hq]
  exact (convex_convexHull 𝕜 _).sum_mem_of_ne_zero (fun i _ ↦ hμ i) hμsum fun i _ _ ↦
    subset_convexHull 𝕜 _ i.property

/-- The centroid of a nonempty finite set lies in its convex hull. Mathlib's
`Finset.centroid_mem_convexHull` requires a field. -/
theorem centroid_mem_convexHull_of_nonempty {s : Finset E} (hs : s.Nonempty) :
    s.centroid 𝕜 id ∈ convexHull 𝕜 (s : Set E) := by
  have hc : s.centroid 𝕜 id ∈ affineSpan 𝕜 (s : Set E) := by
    simpa [← centroid_univ] using centroid_mem_affineSpan_of_nonempty 𝕜 ((↑) : s → E)
      (univ_nonempty_iff.2 hs.to_subtype)
  -- The point beyond the centroid on the ray from the centroid itself is the centroid.
  obtain ⟨ε, -, h⟩ := s.exists_lineMap_centroid_mem_convexHull hc
  simpa using h

end Finset

section TargetTorsor

variable {V P : Type*} [AddCommGroup V] [Module 𝕜 V] [AddTorsor V P]

namespace AffineMap

/-- An affine map whose linear part kills a direction `v` of the affine span of a set `s` is not
injective on the convex hull of `s`, unless `v = 0`. -/
theorem eq_zero_of_injOn_convexHull (f : E →ᵃ[𝕜] P) {s : Set E}
    (hf : Set.InjOn f (convexHull 𝕜 s)) {v : E} (hv : v ∈ vectorSpan 𝕜 s)
    (hfv : f.linear v = 0) : v = 0 := by
  classical
  -- `v` already lies in the vector span of a finite subset `t` of `s`.
  obtain ⟨t, hts, hv⟩ : ∃ t : Finset E, (t : Set E) ⊆ s ∧ v ∈ vectorSpan 𝕜 (t : Set E) := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨∅, by simp, by simpa using hv⟩
    rw [vectorSpan_eq_span_vsub_set_right (k := 𝕜) hp] at hv
    obtain ⟨u, hu, hvu⟩ := Submodule.mem_span_finite_of_mem_span hv
    obtain ⟨t, hts, rfl⟩ := Finset.subset_set_image_iff.1 hu
    refine ⟨insert p t, by simpa [Set.insert_subset_iff] using ⟨hp, hts⟩, ?_⟩
    rw [vectorSpan_eq_span_vsub_set_right (k := 𝕜) (mem_coe.2 (mem_insert_self p t))]
    refine Submodule.span_mono ?_ hvu
    rw [coe_image, coe_insert]
    exact Set.image_mono (Set.subset_insert _ _)
  replace hf := hf.mono (convexHull_mono hts)
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simpa using hv
  set c : E := t.centroid 𝕜 _root_.id
  have hc_hull : c ∈ convexHull 𝕜 (t : Set E) := centroid_mem_convexHull_of_nonempty ht
  have hcv : c - v ∈ affineSpan 𝕜 (t : Set E) := by
    rw [sub_eq_neg_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (by rw [direction_affineSpan]; exact neg_mem hv) (convexHull_subset_affineSpan _ hc_hull)
  obtain ⟨ε, hε, hmem⟩ := t.exists_lineMap_centroid_mem_convexHull hcv
  -- The point `ε • v + c` beyond the centroid lies in the hull and has the same image as `c`.
  have hpt : lineMap (c - v) c (1 + ε) = ε • v + c := by
    rw [lineMap_apply_module', add_smul, one_smul, sub_sub_cancel]
    abel
  rw [hpt] at hmem
  have heq : ε • v + c = c := hf hmem hc_hull <| by
    simp [← vadd_eq_add, hfv]
  simpa [hε.ne'] using heq

/-- An affine map is injective on the affine span of a set as soon as it is injective on its convex
hull. -/
theorem injOn_affineSpan_iff_injOn_convexHull (f : E →ᵃ[𝕜] P) (s : Set E) :
    Set.InjOn f (affineSpan 𝕜 s) ↔ Set.InjOn f (convexHull 𝕜 s) := by
  refine ⟨fun h ↦ h.mono (convexHull_subset_affineSpan _), fun h x hx y hy hxy ↦ ?_⟩
  have hv : x -ᵥ y ∈ vectorSpan 𝕜 s := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hx hy
  have := f.eq_zero_of_injOn_convexHull h hv (by rw [linear_apply_vsub, hxy, vsub_self])
  rwa [vsub_eq_zero_iff_eq] at this

end AffineMap

/-- The image of an affinely independent family under an affine map is affinely independent as
soon as the map is injective on the convex hull of the family. -/
theorem AffineIndependent.map_of_injOn_convexHull {p : ι → E} (hp : AffineIndependent 𝕜 p)
    (f : E →ᵃ[𝕜] P) (hf : Set.InjOn f (convexHull 𝕜 (Set.range p))) :
    AffineIndependent 𝕜 (f ∘ p) := by
  intro s w hw hfw
  refine hp s w hw (f.eq_zero_of_injOn_convexHull hf (weightedVSub_mem_vectorSpan hw p) ?_)
  rw [s.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ hw (0 : E)]
  rw [s.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ hw (f 0)] at hfw
  simpa [Finset.weightedVSubOfPoint_apply, ← f.linear_apply_vsub] using hfw

/-- Let `s` be affinely independent, and let `f` be injective on the convex hull of `s` and agree
with the affine map `A` there. Then the image `A '' s` is affinely independent. -/
theorem AffineIndependent.image_of_injOn {f : E → P} {s : Set E}
    (hs : AffineIndependent 𝕜 ((↑) : s → E)) {A : E →ᵃ[𝕜] P}
    (hA : Set.EqOn f A (convexHull 𝕜 s)) (hf : Set.InjOn f (convexHull 𝕜 s)) :
    AffineIndependent 𝕜 ((↑) : (A '' s) → P) := by
  have hinj : Set.InjOn A (convexHull 𝕜 (Set.range ((↑) : s → E))) := by
    rw [Subtype.range_coe]
    exact hf.congr hA
  have := (hs.map_of_injOn_convexHull A hinj).range
  rwa [Set.range_comp, Subtype.range_coe] at this

end TargetTorsor

end DivisionRing

namespace Affine.Simplex

section OrderedRing

variable {𝕜 V P : Type*} [Ring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V] [AddTorsor V P]

/-- A one-dimensional simplex with vertices `v₀, v₁` is the image of `[0, 1]` under
the parametrization `t ↦ v₀ + t • (v₁ - v₀)`. -/
theorem closedInterior_eq_image_add_smul_sub (K : Simplex 𝕜 V 1) :
    K.closedInterior = (fun t : 𝕜 ↦ K.points 0 + t • (K.points 1 - K.points 0)) '' Set.Icc 0 1 := by
  rw [K.closedInterior_eq_affineSegment, affineSegment_eq_segment, segment_eq_image']

/-- The closed interior of a simplex in an affine space contains the segment between any two of its
points. -/
theorem lineMap_mem_closedInterior {n : ℕ} (s : Simplex 𝕜 P n) {x y : P}
    (hx : x ∈ s.closedInterior) (hy : y ∈ s.closedInterior) {t : 𝕜}
    (ht : t ∈ Set.Icc (0 : 𝕜) 1) : AffineMap.lineMap x y t ∈ s.closedInterior := by
  obtain ⟨w₁, hw₁, hw₁', rfl⟩ := hx
  obtain ⟨w₂, hw₂, hw₂', rfl⟩ := hy
  refine ⟨AffineMap.lineMap w₁ w₂ t, ?_, fun i ↦ ?_,
    (univ.lineMap_affineCombination w₁ w₂ t s.points).symm⟩
  · simp only [AffineMap.pi_lineMap_apply, AffineMap.lineMap_apply_module, smul_eq_mul,
      sum_add_distrib, ← mul_sum, hw₁, hw₂, mul_one, sub_add_cancel]
  · rw [AffineMap.pi_lineMap_apply]
    exact (convex_Icc (0 : 𝕜) 1).lineMap_mem (hw₁' i) (hw₂' i) ht

/-- The affine segment between any two points of the closed interior of a simplex lies in the
closed interior. -/
theorem affineSegment_subset_closedInterior {n : ℕ} (s : Simplex 𝕜 P n) {x y : P}
    (hx : x ∈ s.closedInterior) (hy : y ∈ s.closedInterior) :
    affineSegment 𝕜 x y ⊆ s.closedInterior := by
  rintro _ ⟨t, ht, rfl⟩
  exact s.lineMap_mem_closedInterior hx hy ht

/-- A closed simplex is convex. -/
theorem convex_closedInterior {n : ℕ} (s : Simplex 𝕜 V n) : Convex 𝕜 s.closedInterior :=
  convex_iff_segment_subset.2 fun x hx y hy ↦
    affineSegment_eq_segment 𝕜 x y ▸ s.affineSegment_subset_closedInterior hx hy

end OrderedRing

section DivisionRing

variable {𝕜 E V P : Type*} [DivisionRing 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [AddCommGroup V] [Module 𝕜 V] [AddTorsor V P]

/-- The closed interior of a simplex whose vertices are the images of points `x i` of a module
under an affine map `f` is the image under `f` of the convex hull of the `x i`. -/
theorem closedInterior_eq_image_convexHull {n : ℕ} (s : Simplex 𝕜 P n) {f : E →ᵃ[𝕜] P}
    {x : Fin (n + 1) → E} (hx : s.points = f ∘ x) :
    s.closedInterior = f '' convexHull 𝕜 (Set.range x) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro p ⟨w, hw1, hw, rfl⟩
    refine ⟨∑ i, w i • x i, (convex_convexHull 𝕜 _).sum_mem_of_ne_zero (fun i _ ↦ (hw i).1) hw1
      (fun i _ _ ↦ subset_convexHull 𝕜 _ (Set.mem_range_self i)), ?_⟩
    rw [← Finset.univ.affineCombination_eq_linear_combination x w hw1,
      Finset.map_affineCombination _ _ _ hw1, hx]
  · rw [Set.image_subset_iff]
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      have hxi : s.points i = f (x i) := congrFun hx i
      simpa [← hxi] using s.point_mem_closedInterior i
    · refine convex_iff_segment_subset.2 fun u hu v hv _ h ↦ ?_
      rw [segment_eq_image_lineMap] at h
      obtain ⟨t, ht, rfl⟩ := h
      rw [Set.mem_preimage, f.apply_lineMap]
      exact s.lineMap_mem_closedInterior hu hv ht

end DivisionRing

end Affine.Simplex

namespace Affine.Triangle

variable {𝕜 E V P : Type*} [DivisionRing 𝕜] [LinearOrder 𝕜] [IsOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [AddCommGroup V] [Module 𝕜 V] [AddTorsor V P]

/-- A triangle whose vertices are the images of `x`, `y`, `z` under an affine map `f`
from a module has closed interior the image under `f` of the convex hull of `x`, `y`, `z`. -/
theorem closedInterior_eq_image_convexHull (t : Triangle 𝕜 P) {f : E →ᵃ[𝕜] P} {x y z : E}
    (ht : t.points = ![f x, f y, f z]) :
    t.closedInterior = f '' convexHull 𝕜 {x, y, z} := by
  rw [Simplex.closedInterior_eq_image_convexHull t (x := ![x, y, z]) (by
      rw [ht]
      ext j
      fin_cases j <;> rfl),
    Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Set.singleton_union]

end Affine.Triangle
