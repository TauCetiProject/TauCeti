/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.StdSimplex.Combination
import TauCeti.LinearAlgebra.AffineSpace.AffineMap

/-!
# Convex combinations: weighted-mean bounds, sub-convex combinations, centroids, and simplices

This file collects facts on four topics about finite convex combinations, for the most part in a
vector space over a linearly ordered field: weighted-mean bounds for scalars, sub-convex
combinations, the centroid, and the closed interiors of simplices given in an affine chart. The
weighted-mean bounds `Finset.exists_le_sum_mul_of_sum_eq_one` and
`Finset.exists_sum_mul_le_of_sum_eq_one` select a value on either side of a convex combination of
scalars.

A convex set containing `0` also contains every combination `∑ i, w i • z i` of its points with
nonnegative weights of total at most `1`, the missing weight being put on `0`
(`Convex.sum_mem_of_zero_mem`). If the set is moreover symmetric, the coefficients may have any
sign as long as their absolute values sum to at most `1` (`Convex.sum_mem_of_sum_abs_le_one`). In
particular such a set contains the weighted cross-polytope `{x | ∑ i, a i * |b.repr x i| ≤ 1}` as
soon as it contains each `(a i)⁻¹ • b i` for positive weights `a i`
(`Convex.weighted_crosspolytope_subset`). This containment is the step in the lower bound of
Minkowski's second theorem that places a cross-polytope spanned by vectors attaining the
successive minima inside the body; its volume is `OrthonormalBasis.volume_weighted_crosspolytope`.

In barycentric coordinates relative to an affine basis `b`, a convex set containing the points
`b l`, `l ≠ j`, and a point `v` with negative `j`-th coordinate contains every point `y` with
nonpositive `j`-th coordinate that is a convex combination of `v` and these basis points
(`AffineBasis.mem_of_coord_nonpos`). This shows that a simplex sharing the facet opposite `b j`
covers the points near that facet on its far side.

Over a linearly ordered field there is no topology to speak of relative interiors, but the
centroid of a nonempty finite set `s` still behaves like a relative interior point of the convex
hull of `s`: for every point `p` of the affine span of `s`, the point slightly beyond the centroid
on the ray from `p` remains in the convex hull (`Finset.exists_lineMap_centroid_mem_convexHull`).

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
simplex. A convex set contains every convex combination whose points of nonzero weight lie in the
set (`Convex.sum_mem_of_ne_zero`), over any linearly ordered division semiring, such as `ℝ≥0`, and
for modules that need not have subtraction. In the same setting, a combination of points of a
nonempty set `s` with nonnegative weights of any total `c` lies in the dilate `c • convexHull 𝕜 s`
(`Finset.sum_smul_mem_smul_convexHull`). Over a field, a convex set also contains the average of
finitely many of its points (`Convex.inv_card_smul_sum_mem`; `Convex.inv_smul_sum_range_mem` for
points indexed by `t < T`).

The closed interior of a simplex is the convex hull of its vertices
(`Affine.Simplex.convexHull_eq_closedInterior`), so it is convex
(`Affine.Simplex.convex_closedInterior`). When the vertices are the images of points `x i`
of a vector space under an injective affine map `f`, the closed interior is the image under `f` of
the convex hull of the `x i` (`Affine.Simplex.closedInterior_eq_image_convexHull`, and
`Affine.Triangle.closedInterior_eq_image_convexHull` for triangles), so questions about a simplex
can be settled in coordinates. For instance, the closed interior of a simplex in an affine
space contains the segment between any two of its points
(`Affine.Simplex.lineMap_mem_closedInterior`). Over `ℝ` this means that a point moving
linearly in the closed interior and a point moving linearly along a segment disjoint from it never
meet, so their difference, when parallel to a fixed vector `d`, keeps its sign
(`Affine.Simplex.pos_iff_pos_of_disjoint`). In coordinates, a bound `f x ≤ w` by a linear map
`f` that holds at the vertices holds on the whole convex hull
(`IsLinearMap.le_of_mem_convexHull`).

## References

* J.-H. Evertse, *Geometry of Numbers*, §2.3, Lemma 2.10 and the lower-bound proof of
  Theorem 2.9, printed pp.26–27: <https://pub.math.leidenuniv.nl/~evertsejh/dio19-2.pdf>.
-/

public section

open Finset
open scoped Pointwise

section WeightedMean

variable {ι R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Some value is at most its weighted mean when the nonnegative weights sum to one. -/
theorem Finset.exists_le_sum_mul_of_sum_eq_one (s : Finset ι) {w : ι → R}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1) (a : ι → R) :
    ∃ i ∈ s, a i ≤ ∑ j ∈ s, w j * a j := by
  have hpos : 0 < ∑ i ∈ s, w i := by
    rw [hw]
    exact one_pos
  have h := inf_le_centerMass (f := a) hw₀ hpos
  obtain ⟨i, hi, hai⟩ := exists_mem_eq_inf' (nonempty_of_sum_ne_zero hpos.ne') a
  rw [hai, centerMass_eq_of_sum_1 _ _ hw] at h
  exact ⟨i, hi, h⟩

/-- Some value is at least its weighted mean when the nonnegative weights sum to one. -/
theorem Finset.exists_sum_mul_le_of_sum_eq_one (s : Finset ι) {w : ι → R}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1) (a : ι → R) :
    ∃ i ∈ s, ∑ j ∈ s, w j * a j ≤ a i := by
  obtain ⟨i, hi, hai⟩ := s.exists_le_sum_mul_of_sum_eq_one hw₀ hw (fun i ↦ -a i)
  exact ⟨i, hi, by simpa only [mul_neg, sum_neg_distrib, neg_le_neg_iff] using hai⟩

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

/-- A closed simplex is convex. -/
theorem Affine.Simplex.convex_closedInterior {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V] {n : ℕ} (s : Simplex 𝕜 V n) :
    Convex 𝕜 s.closedInterior := by
  rw [← s.convexHull_eq_closedInterior]
  exact convex_convexHull 𝕜 _

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

namespace Convex

variable {s : Set E}

/-- A convex set contains the average `(#t)⁻¹ • ∑ i ∈ t, z i` of finitely many of its points. -/
theorem inv_card_smul_sum_mem (hs : Convex 𝕜 s) {t : Finset ι} {z : ι → E} (ht : t.Nonempty)
    (hz : ∀ i ∈ t, z i ∈ s) : (t.card : 𝕜)⁻¹ • ∑ i ∈ t, z i ∈ s := by
  rw [Finset.smul_sum]
  refine hs.sum_mem (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)) ?_ hz
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 ht.card_ne_zero)]

/-- A convex set contains the average `(T : 𝕜)⁻¹ • ∑ t ∈ range T, z t` of its points `z t` over
the times `t < T`, for `T ≠ 0`. -/
theorem inv_smul_sum_range_mem (hs : Convex 𝕜 s) {z : ℕ → E} {T : ℕ} (hT : T ≠ 0)
    (hz : ∀ t < T, z t ∈ s) : (T : 𝕜)⁻¹ • ∑ t ∈ range T, z t ∈ s := by
  simpa only [card_range] using
    hs.inv_card_smul_sum_mem (nonempty_range_iff.2 hT) fun t ht ↦ hz t (mem_range.1 ht)

/-- A convex set containing `0` contains every combination of its points with nonnegative
weights of total at most `1`. -/
theorem sum_mem_of_zero_mem (hs : Convex 𝕜 s) (h₀ : (0 : E) ∈ s) {t : Finset ι} {w : ι → 𝕜}
    {z : ι → E} (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i ≤ 1) (hz : ∀ i ∈ t, z i ∈ s) :
    ∑ i ∈ t, w i • z i ∈ s := by
  -- Put the remaining weight `1 - ∑ i ∈ t, w i` on the point `0`.
  have h := hs.sum_mem (t := t.insertNone) (w := fun o ↦ o.elim (1 - ∑ i ∈ t, w i) w)
    (z := fun o ↦ o.elim 0 z) (by simpa [Option.forall] using ⟨hw₁, hw₀⟩) (by simp)
    (by simpa [Option.forall] using ⟨h₀, hz⟩)
  simpa using h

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

/-- **A weighted cross-polytope inside a symmetric convex set.** Let `s` be a convex set
containing `0` and symmetric about it, `b` a basis and `a` positive weights with `b i ∈ a i • s`
for every `i`. Then `s` contains the weighted cross-polytope
`{x | ∑ i, a i * |b.repr x i| ≤ 1}`. -/
theorem weighted_crosspolytope_subset [Fintype ι] (hs : Convex 𝕜 s) (h₀ : (0 : E) ∈ s)
    (hneg : ∀ x ∈ s, -x ∈ s) (b : Module.Basis ι 𝕜 E) {a : ι → 𝕜} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, b i ∈ a i • s) :
    {x : E | ∑ i, a i * |b.repr x i| ≤ 1} ⊆ s := by
  intro x hx
  have hx' : x = ∑ i, (a i * b.repr x i) • (a i)⁻¹ • b i := by
    conv_lhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [smul_smul, mul_right_comm _ _ (a i)⁻¹, (ha i).ne']
  rw [hx']
  refine hs.sum_mem_of_sum_abs_le_one h₀ hneg ?_ fun i _ ↦
    (Set.mem_smul_set_iff_inv_smul_mem₀ (ha i).ne' _ _).1 (hb i)
  simpa [abs_mul, abs_of_pos (ha _)] using hx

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
  · -- The weights divided by their total are a point of the standard simplex on `t`.
    let μ : Convexity.StdSimplex 𝕜 t :=
      { weights := Finsupp.equivFunOnFinite.symm fun i ↦ (∑ i ∈ t, x i)⁻¹ * x i
        nonneg := fun i ↦ mul_nonneg (inv_nonneg.2 h.le) (hx i i.property)
        total := by
          rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
          rw [← mul_sum, sum_coe_sort t x, inv_mul_cancel₀ h.ne'] }
    have hμ (i : t) : μ.weights i = (∑ i ∈ t, x i)⁻¹ * x i := rfl
    have hmem := (convex_convexHull 𝕜 s).sum_weights_smul_mem (w := μ) (x := fun i : t ↦ z i)
      fun i hi ↦ subset_convexHull 𝕜 s (hxs i i.property (right_ne_zero_of_mul (hμ i ▸ hi)))
    simp only [Finsupp.sum_fintype, zero_smul, implies_true, hμ, mul_smul] at hmem
    rwa [← smul_sum, sum_coe_sort t fun i ↦ x i • z i,
      ← Set.mem_smul_set_iff_inv_smul_mem₀ h.ne'] at hmem

/-- A convex set over a linearly ordered division semiring contains every convex combination whose
points of nonzero weight lie in the set. Mathlib's `Convex.sum_mem` asks for a field and for all the
points to lie in the set. For weights given as a point of the standard simplex, see
`Convex.sum_weights_smul_mem`. -/
theorem Convex.sum_mem_of_ne_zero {𝕜 E ι : Type*} [DivisionSemiring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E] {s : Set E} (hs : Convex 𝕜 s)
    {t : Finset ι} {w : ι → 𝕜} {z : ι → E} (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1)
    (hz : ∀ i ∈ t, w i ≠ 0 → z i ∈ s) : ∑ i ∈ t, w i • z i ∈ s := by
  obtain ⟨i, hi, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw₁ ▸ one_ne_zero)
  have h := t.sum_smul_mem_smul_convexHull ⟨z i, hz i hi hi0⟩ hw₀ hz
  rwa [hw₁, one_smul, hs.convexHull_eq] at h

namespace AffineBasis

/-- Let `b` be an affine basis, `s` a convex set containing a point `v` with negative `j`-th
coordinate and the basis points other than `b j`, and `y` a point with nonpositive `j`-th
coordinate. Writing `c` for the ratio of the `j`-th coordinates of `y` and `v`, the point `y` lies
in `s` as soon as the weights `b.coord l y - c * b.coord l v`, `l ≠ j`, are nonnegative: `y` is
then the convex combination of `v`, with weight `c`, and of the `b l`, `l ≠ j`, with these
weights. -/
theorem mem_of_coord_nonpos [Finite ι] (b : AffineBasis ι 𝕜 E) {s : Set E} (hs : Convex 𝕜 s)
    {j : ι} {v y : E} (hv : v ∈ s) (hb : ∀ l, l ≠ j → b l ∈ s) (hfv : b.coord j v < 0)
    (hfy : b.coord j y ≤ 0)
    (hμ : ∀ l, l ≠ j → 0 ≤ b.coord l y - b.coord j y / b.coord j v * b.coord l v) : y ∈ s := by
  classical
  have := Fintype.ofFinite ι
  set c := b.coord j y / b.coord j v
  set μ : ι → 𝕜 := fun l => b.coord l y - c * b.coord l v
  have hc : 0 ≤ c := div_nonneg_of_nonpos hfy hfv.le
  have hμj : μ j = 0 := by
    simp only [μ, c]
    rw [div_mul_cancel₀ _ hfv.ne, sub_self]
  have hsumμ : ∑ l, μ l = 1 - c := by
    simp only [μ, Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_coord_apply_eq_one, mul_one]
  have hcombμ : ∑ l, μ l • b l = y - c • v := by
    simp only [μ, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
      b.linear_combination_coord_eq_self]
  -- `y = c • v + ∑ μ_l • b l`, with `v` in place of the `j`-th basis point.
  have hwt : ∀ l ∈ Finset.univ, 0 ≤ Function.update μ j c l := fun l _ => by
    by_cases hl : l = j
    · rw [hl, Function.update_self]
      exact hc
    · rw [Function.update_of_ne hl]
      exact hμ l hl
  have hz : ∀ l ∈ Finset.univ, Function.update (⇑b) j v l ∈ s := fun l _ => by
    by_cases hl : l = j
    · simpa [hl] using hv
    · simpa [hl] using hb l hl
  have hsum : ∑ l, Function.update μ j c l = 1 := by
    simp [Finset.sum_update_of_mem, Finset.sum_sdiff_eq_sub, hμj, hsumμ]
  have hcomb : ∑ l, Function.update μ j c l • Function.update (⇑b) j v l = y := by
    have hfun : (fun l => Function.update μ j c l • Function.update (⇑b) j v l) =
        Function.update (fun l => μ l • b l) j (c • v) := by
      funext l
      by_cases hl : l = j
      · simp [hl]
      · simp [hl]
    rw [hfun]
    simp [Finset.sum_update_of_mem, Finset.sum_sdiff_eq_sub, hμj, hcombμ]
  rw [← hcomb]
  exact hs.sum_mem hwt hsum hz

end AffineBasis

namespace Finset

/-- For every point `p` in the affine span of a nonempty finite set `s`, some point strictly beyond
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
    rw [centroid_def, affineCombination_eq_linear_combination _ _ _
      (sum_centroidWeights_eq_one_of_nonempty 𝕜 _ hs)]
    simp only [centroidWeights_apply, id]
    exact (sum_coe_sort s fun i => n⁻¹ • i).symm
  -- `ε` is small enough that pushing past the centroid keeps every weight nonnegative
  set M : 𝕜 := ∑ i : s, |w i|
  have hM : 0 ≤ M := sum_nonneg fun i _ => abs_nonneg (w i)
  set ε : 𝕜 := (n * (M + 1))⁻¹
  have hε : 0 < ε := inv_pos.2 (mul_pos hn (by linarith))
  set μ : s → 𝕜 := fun i => (1 + ε) * n⁻¹ - ε * w i
  have hμ : ∀ i, 0 ≤ μ i := by
    intro i
    have hwi : ε * w i ≤ n⁻¹ := by
      calc ε * w i ≤ ε * M :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans
              (single_le_sum (f := fun i : s => |w i|) (fun i _ => abs_nonneg _) (mem_univ i)))
              hε.le
        _ ≤ ε * (M + 1) := by nlinarith
        _ = n⁻¹ := by
            simp only [ε, mul_inv]
            field_simp
    have : 0 ≤ ε * n⁻¹ := (mul_pos hε (inv_pos.2 hn)).le
    simp only [μ]
    nlinarith
  have hμsum : ∑ i : s, μ i = 1 := by
    simp only [μ, sum_sub_distrib, ← mul_sum, hw, sum_const, card_univ, Fintype.card_coe,
      nsmul_eq_mul]
    field_simp
    ring
  refine ⟨ε, hε, ?_⟩
  have hq : AffineMap.lineMap p (s.centroid 𝕜 id) (1 + ε) = ∑ i : s, μ i • (i : E) := by
    rw [AffineMap.lineMap_apply_module', hc, hpw]
    simp only [μ, sub_smul, sum_sub_distrib, ← smul_sum, mul_smul]
    module
  rw [hq]
  exact (convex_convexHull 𝕜 _).sum_mem (fun i _ => hμ i) hμsum fun i _ => subset_convexHull 𝕜 _
      i.property

end Finset

namespace AffineMap

variable {F : Type*} [AddCommGroup F] [Module 𝕜 F]

/-- An affine map whose linear part kills a direction `v` of the affine span of a set `s` is not
injective on the convex hull of `s`, unless `v = 0`. -/
theorem eq_zero_of_injOn_convexHull (f : E →ᵃ[𝕜] F) {s : Set E}
    (hf : Set.InjOn f (convexHull 𝕜 s)) {v : E} (hv : v ∈ vectorSpan 𝕜 s)
    (hfv : f.linear v = 0) : v = 0 := by
  classical
  -- `v` already lies in the vector span of a finite subset `t` of `s`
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
  rcases t.eq_empty_or_nonempty with ht | ht
  · simpa [ht] using hv
  set c : E := t.centroid 𝕜 _root_.id
  have hc : c ∈ affineSpan 𝕜 (t : Set E) :=
    convexHull_subset_affineSpan _ (t.centroid_mem_convexHull ht)
  have hcv : c - v ∈ affineSpan 𝕜 (t : Set E) := by
    rw [sub_eq_neg_add]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (by rw [direction_affineSpan]; exact neg_mem hv) hc
  obtain ⟨ε, hε, hmem⟩ := t.exists_lineMap_centroid_mem_convexHull hcv
  -- the point `c + ε • v` beyond the centroid lies in the hull and has the image of `c`
  have hpt : lineMap (c - v) c (1 + ε) = ε • v + c := by
    rw [lineMap_apply_module']
    module
  rw [hpt] at hmem
  have heq : ε • v + c = c := hf hmem (t.centroid_mem_convexHull ht) <| by
    rw [add_comm, f.map_add_smul, hfv, smul_zero, add_zero]
  simpa [hε.ne'] using heq

/-- An affine map is injective on the affine span of a set as soon as it is injective on its convex
hull. -/
theorem injOn_affineSpan_iff_injOn_convexHull (f : E →ᵃ[𝕜] F) (s : Set E) :
    Set.InjOn f (affineSpan 𝕜 s) ↔ Set.InjOn f (convexHull 𝕜 s) := by
  refine ⟨fun h => h.mono (convexHull_subset_affineSpan _), fun h x hx y hy hxy => ?_⟩
  have hv : x -ᵥ y ∈ vectorSpan 𝕜 s := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hx hy
  have := f.eq_zero_of_injOn_convexHull h hv (by rw [linear_apply_vsub, hxy, vsub_self])
  rwa [vsub_eq_zero_iff_eq] at this

end AffineMap

/-- The image of an affinely independent family under an affine map is affinely independent as
soon as the map is injective on the convex hull of the family. -/
theorem AffineIndependent.map_of_injOn_convexHull {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    {p : ι → E} (hp : AffineIndependent 𝕜 p) (f : E →ᵃ[𝕜] F)
    (hf : Set.InjOn f (convexHull 𝕜 (Set.range p))) : AffineIndependent 𝕜 (f ∘ p) := by
  rw [affineIndependent_iff] at hp ⊢
  intro s w hw hfw
  refine hp s w hw ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, _⟩
  · simp
  -- the combination `∑ w i • p i` is a direction of the affine span of the points `p i`
  have hsum : ∑ i ∈ s, w i • p i = ∑ i ∈ s, w i • (p i -ᵥ p i₀) := by
    simp [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw]
  have hv : ∑ i ∈ s, w i • p i ∈ vectorSpan 𝕜 (Set.range p) := by
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ <|
      vsub_mem_vectorSpan 𝕜 (Set.mem_range_self i) (Set.mem_range_self i₀)
  refine f.eq_zero_of_injOn_convexHull hf hv ?_
  have hlin : ∀ i, f.linear (p i) = f (p i) - f 0 := fun i => by
    rw [← vsub_eq_sub, ← f.linear_apply_vsub, vsub_eq_sub, sub_zero]
  simp only [map_sum, map_smul, hlin, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw,
    zero_smul, sub_zero]
  simpa using hfw

/-- Let `s` be affinely independent, and let `f` be injective on the convex hull of `s` and agree
with the affine map `A` there. Then the image `A '' s` is affinely independent. -/
theorem AffineIndependent.image_of_injOn {F : Type*} [AddCommGroup F] [Module 𝕜 F] {f : E → F}
    {s : Set E} (hs : AffineIndependent 𝕜 ((↑) : s → E)) {A : E →ᵃ[𝕜] F}
    (hA : Set.EqOn f A (convexHull 𝕜 s)) (hf : Set.InjOn f (convexHull 𝕜 s)) :
    AffineIndependent 𝕜 ((↑) : (A '' s) → F) := by
  have hinj : Set.InjOn A (convexHull 𝕜 (Set.range ((↑) : s → E))) := by
    rw [Subtype.range_coe]
    exact hf.congr hA
  have := (hs.map_of_injOn_convexHull A hinj).range
  rwa [Set.range_comp, Subtype.range_coe] at this

namespace Affine.Simplex

/-- A one-dimensional simplex with vertices `v₀, v₁` is the image of `[0, 1]` under
the parametrization `t ↦ v₀ + t • (v₁ - v₀)`. -/
theorem closedInterior_eq_image_add_smul_sub {R F : Type*} [Ring R] [PartialOrder R]
    [IsOrderedRing R] [AddCommGroup F] [Module R F] (K : Simplex R F 1) :
    K.closedInterior = (fun t : R ↦ K.points 0 + t • (K.points 1 - K.points 0)) '' Set.Icc 0 1 := by
  rw [K.closedInterior_eq_affineSegment, affineSegment_eq_segment, segment_eq_image']

/-- The closed interior of a simplex whose vertices are the images of points `x i` of a vector space
under an affine map `f` is the image under `f` of the convex hull of the `x i`. -/
theorem closedInterior_eq_image_convexHull {V P : Type*} [AddCommGroup V] [Module 𝕜 V]
    [AddTorsor V P] {n : ℕ} (s : Simplex 𝕜 P n) {f : E →ᵃ[𝕜] P}
    {x : Fin (n + 1) → E} (hx : s.points = f ∘ x) :
    s.closedInterior = f '' convexHull 𝕜 (Set.range x) := by
  have hind : AffineIndependent 𝕜 x := AffineIndependent.of_comp f (hx ▸ s.independent)
  have hhull : convexHull 𝕜 (Set.range x) = (⟨x, hind⟩ : Simplex 𝕜 E n).closedInterior :=
    convexHull_eq_closedInterior ⟨x, hind⟩
  rw [hhull]
  ext p
  constructor
  · rintro ⟨w, hw1, hw, rfl⟩
    refine ⟨Finset.univ.affineCombination 𝕜 x w, ⟨w, hw1, hw, rfl⟩, ?_⟩
    rw [Finset.map_affineCombination _ _ _ hw1, hx]
  · rintro ⟨q, ⟨w, hw1, hw, rfl⟩, rfl⟩
    refine ⟨w, hw1, hw, ?_⟩
    rw [hx, Finset.map_affineCombination _ _ _ hw1]

/-- The closed interior of a simplex in an affine space contains the segment between any two of its
points. -/
theorem lineMap_mem_closedInterior {V P : Type*} [AddCommGroup V] [Module 𝕜 V] [AddTorsor V P]
    {n : ℕ} (s : Simplex 𝕜 P n) {x y : P} (hx : x ∈ s.closedInterior)
    (hy : y ∈ s.closedInterior) {t : 𝕜} (ht : t ∈ Set.Icc (0 : 𝕜) 1) :
    AffineMap.lineMap x y t ∈ s.closedInterior := by
  -- Read the simplex in the vector space `V`, through the translation by its first vertex.
  set e := AffineEquiv.vaddConst 𝕜 (s.points 0)
  rw [s.closedInterior_eq_image_convexHull (f := e.toAffineMap)
    (x := fun k => s.points k -ᵥ s.points 0) (funext fun k => (vsub_vadd _ _).symm)] at hx hy ⊢
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨_, (convex_convexHull 𝕜 _).lineMap_mem hu hv ht, e.toAffineMap.apply_lineMap u v t⟩

/-- **Heights over a segment disjoint from a simplex keep their sign.** Let `x`, `y` be points of
the closed interior of a real simplex and `x'`, `y'` points of a segment disjoint from it, with
`x - x' = h₀ • d` and `y - y' = h₁ • d`. Then `h₀` and `h₁` have the same sign: moving `x` to `y`
and `x'` to `y'` linearly, the two moving points never meet, so their height `h₀ + μ (h₁ - h₀)`
never vanishes. -/
theorem pos_iff_pos_of_disjoint {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {n : ℕ} (s : Simplex ℝ P n) {p₁ p₂ x y x' y' : P} {d : V}
    (hdisj : ∀ z ∈ s.closedInterior, z ∉ affineSegment ℝ p₁ p₂) (hx : x ∈ s.closedInterior)
    (hy : y ∈ s.closedInterior) (hx' : x' ∈ affineSegment ℝ p₁ p₂)
    (hy' : y' ∈ affineSegment ℝ p₁ p₂) {h₀ h₁ : ℝ} (h₀d : h₀ • d = x -ᵥ x')
    (h₁d : h₁ • d = y -ᵥ y') : 0 < h₀ ↔ 0 < h₁ := by
  -- The height of the moving point of the simplex over the moving point of the segment.
  have key (μ : ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) : h₀ + μ * (h₁ - h₀) ≠ 0 := by
    intro h
    obtain ⟨a, ha, rfl⟩ := hx'
    obtain ⟨a', ha', rfl⟩ := hy'
    have hq : AffineMap.lineMap (AffineMap.lineMap p₁ p₂ a) (AffineMap.lineMap p₁ p₂ a') μ ∈
        affineSegment ℝ p₁ p₂ :=
      ⟨AffineMap.lineMap a a' μ, (convex_Icc (0 : ℝ) 1).lineMap_mem ha ha' hμ,
        (AffineMap.lineMap p₁ p₂ : ℝ →ᵃ[ℝ] P).apply_lineMap a a' μ⟩
    have heq : AffineMap.lineMap x y μ =
        AffineMap.lineMap (AffineMap.lineMap p₁ p₂ a) (AffineMap.lineMap p₁ p₂ a') μ := by
      rw [← vsub_eq_zero_iff_eq, AffineMap.lineMap_vsub_lineMap, ← h₀d, ← h₁d,
        AffineMap.lineMap_apply_module, smul_smul, smul_smul, ← add_smul]
      convert zero_smul ℝ d using 2
      linear_combination h
    exact hdisj _ (s.lineMap_mem_closedInterior hx hy hμ) (heq ▸ hq)
  -- The height never vanishes on the connected interval `[0, 1]`, so it keeps its sign.
  have hsign := isPreconnected_Icc.sign_eq_of_continuousOn
    (f := fun μ : ℝ => h₀ + μ * (h₁ - h₀)) (by fun_prop) key
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hsign
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, hsign]

end Affine.Simplex

namespace Affine.Triangle

/-- A triangle whose vertices are the images of `x`, `y`, `z` under an affine map `f`
from a vector space has closed interior the image under `f` of the convex hull of `x`, `y`, `z`. -/
theorem closedInterior_eq_image_convexHull {V P : Type*} [AddCommGroup V] [Module 𝕜 V]
    [AddTorsor V P] (t : Triangle 𝕜 P) {f : E →ᵃ[𝕜] P} {x y z : E}
    (ht : t.points = ![f x, f y, f z]) :
    t.closedInterior = f '' convexHull 𝕜 {x, y, z} := by
  rw [Simplex.closedInterior_eq_image_convexHull t (x := ![x, y, z]) (by
      rw [ht]
      ext j
      fin_cases j <;> rfl),
    Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Set.singleton_union]

end Affine.Triangle
