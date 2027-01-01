/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Order.HarderNarasimhan.Polygon
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Ring.Multiset
import TauCeti.Algebra.Order.BigOperators.Group.Multiset
import TauCeti.Data.Finset.Max
import TauCeti.Data.Multiset.Filter

/-!
# The concave polygon of a finite list of ranks and slopes

A finite multiset `M` of pairs `(r, μ)`, a rank `r ≥ 0` and a slope `μ` in a linearly ordered
commutative ring,
determines a concave polygon: put the pieces in order of decreasing slope, start at `(0, 0)`, and
follow for each piece the segment of horizontal length `r` and slope `μ`. When the pairs are the
ranks and slopes of the graded pieces of a Harder–Narasimhan filtration, this is the
Harder–Narasimhan polygon. For another filtration the order by slope can differ from the order of
the graded pieces, and then this is only the polygon of the sorted pieces.

For nonnegative ranks, the function `Multiset.hnPolygon M` evaluates the polygon, and extends it
constantly beyond its two endpoints. It is defined as a Legendre transform, so it needs no ordering
of the pieces: for `x` between `0` and the total rank it is the least value of
`t * x + hnExcess M t`, where `hnExcess M t = ∑ r * max (μ - t) 0`. In particular the polygon of a
direct sum is the polygon of the sum of the multisets.

## Main definitions

* `Multiset.hnExcess`: the sum `∑ r * max (μ - t) 0`.
* `Multiset.hnPolygon`: the polygon as a function.

## Main results

The results on multisets hold over a linearly ordered commutative ring (`IsOrderedRing`).
The results on series hold over an ordered field.

* `Multiset.isLeast_hnPolygon`: the Legendre transform formula.
* For nonnegative ranks and slopes in decreasing order across the split,
  `Multiset.hnPolygon_add_cons_sum_fst_add`: the polygon is affine of slope `μ` on the segment of a
  piece of slope `μ`; `Multiset.hnPolygon_add_sum_fst` gives the vertices.
* For nonnegative ranks, `Multiset.hnPolygon_eq_zero_of_nonpos`, `Multiset.hnPolygon_of_sum_fst_le`:
  the constant values
  before and
  after the two endpoints; `Multiset.hnPolygon_sum_fst` is the value at the total rank.
* `Multiset.exists_hnPolygon_eq_add_mul`: for `M ≠ 0`, the interpolation at any `x` between `0` and
  the total rank, on the segment that contains `x`. The polygon of `M = 0` is `0`
  (`Multiset.hnPolygon_zero`).
* `Multiset.concaveOn_hnPolygon`: concavity on `[0, total rank]`.
* `Multiset.hnPolygon_le_hnPolygon_iff`: for equal total ranks and nonnegative ranks in the
  lower list, the order of polygons is the
  order of the functions `hnExcess`. `Multiset.add_hnPolygon_le_add_hnPolygon_iff` is the version
  for polygons raised by constants.
* `TauCeti.RankDegree.degree_sub_le_hnPolygon`: for a series `p` with semistable steps and `c`
  between its ends, the point `(rank c - rank p.head, degree c - degree p.head)` lies on or below
  the polygon of the pieces of `p`.
* `TauCeti.RankDegree.hnPolygon_rank_sub_of_slope_le`: at one vertex, it suffices to compare
  the slopes before the vertex with those from the vertex onwards.
* `TauCeti.RankDegree.hnPolygon_rank_sub_of_antitone_slope`: if the slopes of the steps of `p`
  decrease weakly, the polygon passes through these points for the terms `c` of `p`. For a
  Harder–Narasimhan series this is `TauCeti.RankDegree.IsHNSeries.hnPolygon_rank_sub`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Theorem 5.5.3.
* S. S. Shatz, *The decomposition and specialization of algebraic families of vector bundles*,
  Compositio Math. 35 (1977), §§1–3.
-/

public section

namespace Multiset

variable {𝕜 : Type*} [CommRing 𝕜] [LinearOrder 𝕜]

variable {M N A B : Multiset (𝕜 × 𝕜)}

section

variable [IsOrderedRing 𝕜]

/-- The excess of the pieces `(r, μ)` of `M` over the slope `t`: the sum `∑ r * max (μ - t) 0`. -/
def hnExcess (M : Multiset (𝕜 × 𝕜)) (t : 𝕜) : 𝕜 :=
  (M.map fun p ↦ p.1 * max (p.2 - t) 0).sum

omit [IsOrderedRing 𝕜] in
/-- The defining sum of `hnExcess`. -/
theorem hnExcess_def (M : Multiset (𝕜 × 𝕜)) (t : 𝕜) :
    hnExcess M t = (M.map fun p ↦ p.1 * max (p.2 - t) 0).sum :=
  (rfl)

omit [IsOrderedRing 𝕜] in
/-- The empty list has excess `0`. -/
@[simp]
theorem hnExcess_zero (t : 𝕜) : hnExcess (0 : Multiset (𝕜 × 𝕜)) t = 0 := by
  simp [hnExcess_def]

omit [IsOrderedRing 𝕜] in
/-- A single piece contributes its rank times the positive part of its slope minus `t`. -/
@[simp]
theorem hnExcess_singleton (p : 𝕜 × 𝕜) (t : 𝕜) :
    hnExcess {p} t = p.1 * max (p.2 - t) 0 := by
  simp [hnExcess_def]

omit [IsOrderedRing 𝕜] in
/-- Adding a piece adds its own excess. -/
@[simp]
theorem hnExcess_cons (p : 𝕜 × 𝕜) (M : Multiset (𝕜 × 𝕜)) (t : 𝕜) :
    hnExcess (p ::ₘ M) t = p.1 * max (p.2 - t) 0 + hnExcess M t := by
  simp [hnExcess_def]

omit [IsOrderedRing 𝕜] in
/-- The excess is additive in the list of pieces. -/
@[simp]
theorem hnExcess_add (M N : Multiset (𝕜 × 𝕜)) (t : 𝕜) :
    hnExcess (M + N) t = hnExcess M t + hnExcess N t := by
  simp [hnExcess_def]

/-- For nonnegative ranks the excess is nonnegative. -/
theorem hnExcess_nonneg (hM : ∀ p ∈ M, 0 ≤ p.1) (t : 𝕜) : 0 ≤ hnExcess M t := by
  rw [hnExcess_def]
  exact sum_map_nonneg fun p hp ↦ mul_nonneg (hM p hp) (le_max_right _ _)

/-- The polygon of the pieces `(rank, slope)` of `M`, evaluated at `x`: the minimum of
`t * x' + hnExcess M t` over the slopes `t` of `M` and `t = 0`, where `x' = max 0 (min x R)`
and `R` is the total rank. If `R < 0`, then `x' = 0` for every `x`. The slope `t = 0` ensures
that the minimum exists even for `M = 0`. For nonnegative ranks this is the concave polygon
with pieces in order of decreasing slope, extended constantly beyond both endpoints. -/
def hnPolygon (M : Multiset (𝕜 × 𝕜)) (x : 𝕜) : 𝕜 :=
  (insert 0 (M.map Prod.snd).toFinset).inf' (Finset.insert_nonempty _ _)
    fun t ↦ t * max 0 (min x (M.map Prod.fst).sum) + hnExcess M t

omit [IsOrderedRing 𝕜] in
/-- The defining minimum of `hnPolygon`. -/
theorem hnPolygon_def (M : Multiset (𝕜 × 𝕜)) (x : 𝕜) :
    hnPolygon M x = (insert 0 (M.map Prod.snd).toFinset).inf' (Finset.insert_nonempty _ _)
      fun t ↦ t * max 0 (min x (M.map Prod.fst).sum) + hnExcess M t :=
  (rfl)

omit [IsOrderedRing 𝕜] in
/-- The polygon of the empty list is `0`. -/
@[simp]
theorem hnPolygon_zero (x : 𝕜) : hnPolygon (0 : Multiset (𝕜 × 𝕜)) x = 0 := by
  simp [hnPolygon_def]

omit [IsOrderedRing 𝕜] in
/-- For total rank `R`, the polygon at `x` equals its value at `max 0 (min x R)`.
This argument is `0` when `R < 0`. -/
@[simp]
theorem hnPolygon_max_min (M : Multiset (𝕜 × 𝕜)) (x : 𝕜) :
    hnPolygon M (max 0 (min x (M.map Prod.fst).sum)) = hnPolygon M x := by
  have h : max 0 (min (max 0 (min x (M.map Prod.fst).sum)) (M.map Prod.fst).sum) =
      max 0 (min x (M.map Prod.fst).sum) := by
    grind
  rw [hnPolygon_def, hnPolygon_def, h]

/-- For nonnegative ranks, the excess over `t` is at least the total degree minus `t` times the
total rank. -/
theorem sum_mul_sub_le_hnExcess (hA : ∀ p ∈ A, 0 ≤ p.1) (t : 𝕜) :
    (A.map fun p ↦ p.1 * p.2).sum - t * (A.map Prod.fst).sum ≤ hnExcess A t := by
  rw [mul_comm t, ← sum_map_mul_sub, hnExcess_def]
  exact Multiset.sum_map_le_sum_map _ _ fun p hp ↦
    mul_le_mul_of_nonneg_left (le_max_left _ _) (hA p hp)

/-- If every slope is at least `t`, the excess over `t` is the total degree minus `t` times the
total rank. -/
theorem hnExcess_of_forall_le {t : 𝕜} (hA : ∀ p ∈ A, t ≤ p.2) :
    hnExcess A t = (A.map fun p ↦ p.1 * p.2).sum - t * (A.map Prod.fst).sum := by
  rw [mul_comm t, ← sum_map_mul_sub, hnExcess_def]
  refine congrArg _ (Multiset.map_congr rfl fun p hp ↦ ?_)
  rw [max_eq_left (sub_nonneg.2 (hA p hp))]

/-- If every slope is at most `t`, the excess over `t` is `0`. -/
theorem hnExcess_eq_zero_of_forall_le {t : 𝕜} (hB : ∀ p ∈ B, p.2 ≤ t) :
    hnExcess B t = 0 :=
  Multiset.sum_eq_zero fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
    rw [max_eq_right (sub_nonpos.2 (hB p hp)), mul_zero]

/-- For nonnegative ranks in `A` and `B`, with slopes in `A` at least `μ` and those in `B` at
most `μ`, the minimum of `t * x + hnExcess M t` for the pieces `A + (r, μ) ::ₘ B` occurs at
`t = μ` when `x` is the total rank of `A` plus `c` and `0 ≤ c ≤ r`. -/
private theorem segment_bounds {r μ c : 𝕜} (hA : ∀ p ∈ A, 0 ≤ p.1)
    (hB : ∀ p ∈ B, 0 ≤ p.1) (hAμ : ∀ p ∈ A, μ ≤ p.2) (hBμ : ∀ p ∈ B, p.2 ≤ μ)
    (hc : 0 ≤ c) (hcr : c ≤ r) :
    IsLeast (Set.range fun t ↦
      t * ((A.map Prod.fst).sum + c) + hnExcess (A + (r, μ) ::ₘ B) t)
      ((A.map fun p ↦ p.1 * p.2).sum + c * μ) := by
  refine ⟨⟨μ, ?_⟩, ?_⟩
  · simp only [hnExcess_add, hnExcess_cons, hnExcess_of_forall_le hAμ,
      hnExcess_eq_zero_of_forall_le hBμ, sub_self, max_self, mul_zero]
    ring
  · rintro _ ⟨t, rfl⟩
    have h₁ := sum_mul_sub_le_hnExcess hA t
    have h₂ : c * (μ - t) ≤ r * max (μ - t) 0 :=
      mul_le_mul_of_nonneg hcr (le_max_left _ _) hc (le_max_right _ _)
    have h₃ := hnExcess_nonneg hB t
    simp only [hnExcess_add, hnExcess_cons]
    apply sub_le_iff_le_add'.mp
    refine le_trans (le_of_eq ?_) (add_le_add h₁ (h₂.trans (le_add_of_nonneg_right h₃)))
    ring

/-- If `s` lies between the slopes of `B` and those of `A`, then `s * x + hnExcess (A + B) s` is
given by a formula that is affine in `s`. -/
private theorem mul_add_hnExcess_add {s : 𝕜} (x : 𝕜) (hA : ∀ a ∈ A, s ≤ a.2)
    (hB : ∀ b ∈ B, b.2 ≤ s) :
    s * x + hnExcess (A + B) s =
      (A.map fun p ↦ p.1 * p.2).sum + s * (x - (A.map Prod.fst).sum) := by
  rw [hnExcess_add, hnExcess_of_forall_le hA, hnExcess_eq_zero_of_forall_le hB]
  ring

/-- If the rank of the upper part is at least `x`, its least slope gives a value
no larger than the value at the separating slope. -/
private theorem exists_min_slope_le {x t : 𝕜} (hA : ∀ a ∈ A, t ≤ a.2) (hB : ∀ b ∈ B, b.2 ≤ t)
    (hA0 : A ≠ 0) (hx : x ≤ (A.map Prod.fst).sum) :
    ∃ a ∈ A, (∀ a' ∈ A, a.2 ≤ a'.2) ∧
      a.2 * x + hnExcess (A + B) a.2 ≤ t * x + hnExcess (A + B) t := by
  obtain ⟨a, ha, hmin⟩ := Multiset.exists_min_image Prod.snd hA0
  refine ⟨a, ha, hmin, ?_⟩
  rw [mul_add_hnExcess_add x hmin (fun b hb ↦ (hB b hb).trans (hA a ha)),
    mul_add_hnExcess_add x hA hB]
  exact add_le_add le_rfl (mul_le_mul_of_nonpos_right (hA a ha) (sub_nonpos.2 hx))

/-- If the rank of the upper part is at most `x`, the greatest slope of the lower part
gives a value no larger than the value at the separating slope. -/
private theorem exists_max_slope_le {x t : 𝕜} (hA : ∀ a ∈ A, t ≤ a.2) (hB : ∀ b ∈ B, b.2 ≤ t)
    (hB0 : B ≠ 0) (hx : (A.map Prod.fst).sum ≤ x) :
    ∃ b ∈ B, (∀ b' ∈ B, b'.2 ≤ b.2) ∧
      b.2 * x + hnExcess (A + B) b.2 ≤ t * x + hnExcess (A + B) t := by
  obtain ⟨b, hb, hmax⟩ := Multiset.exists_max_image Prod.snd hB0
  refine ⟨b, hb, hmax, ?_⟩
  rw [mul_add_hnExcess_add x (fun a ha ↦ (hB b hb).trans (hA a ha)) hmax,
    mul_add_hnExcess_add x hA hB]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hB b hb) (sub_nonneg.2 hx))

/-- Between two neighbouring slopes of `M` the function `t * x + hnExcess M t` is affine in `t`, so
moving `t` to one of them does not increase it. -/
private theorem exists_mem_slope_le (hM : M ≠ 0) {x : 𝕜} (hx : 0 ≤ x)
    (hxM : x ≤ (M.map Prod.fst).sum) (t : 𝕜) :
    ∃ p ∈ M, p.2 * x + hnExcess M p.2 ≤ t * x + hnExcess M t := by
  obtain ⟨A, B, rfl, hA', hB⟩ := exists_eq_add_forall_lt_and_forall_le M Prod.snd t
  have hA (a) (ha : a ∈ A) : t ≤ a.2 := (hA' a ha).le
  rw [Multiset.map_add, Multiset.sum_add] at hxM
  -- the nearest slope in the direction in which the affine function does not increase
  have hdir : B ≠ 0 ∧ (A.map Prod.fst).sum ≤ x ∨ A ≠ 0 ∧ x ≤ (A.map Prod.fst).sum := by
    rcases eq_or_ne A 0 with rfl | hA0
    · exact .inl ⟨by simpa using hM, by simpa using hx⟩
    · rcases eq_or_ne B 0 with rfl | hB0
      · exact .inr ⟨hA0, by simpa using hxM⟩
      · exact (le_total _ _).imp (⟨hB0, ·⟩) (⟨hA0, ·⟩)
  obtain ⟨hB0, h⟩ | ⟨hA0, h⟩ := hdir
  · obtain ⟨b, hb, -, hle⟩ := exists_max_slope_le hA hB hB0 h
    exact ⟨b, Multiset.mem_add.2 (.inr hb), hle⟩
  · obtain ⟨a, ha, -, hle⟩ := exists_min_slope_le hA hB hA0 h
    exact ⟨a, Multiset.mem_add.2 (.inl ha), hle⟩

/-- **The Legendre transform formula.** For `x` between `0` and the total rank, the value of the
polygon at `x` is the least value of `t * x + hnExcess M t`. The ranks may be negative. -/
theorem isLeast_hnPolygon {x : 𝕜} (hx : 0 ≤ x) (hxM : x ≤ (M.map Prod.fst).sum) :
    IsLeast (Set.range fun t ↦ t * x + hnExcess M t) (hnPolygon M x) := by
  rcases eq_or_ne M 0 with rfl | hM
  · obtain rfl : x = 0 := le_antisymm (by simpa using hxM) hx
    simp
  rw [hnPolygon_def, min_eq_left hxM, max_eq_right hx]
  refine ⟨?_, ?_⟩
  · obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_inf'
      (Finset.insert_nonempty 0 (M.map Prod.snd).toFinset) fun t ↦ t * x + hnExcess M t
    exact ⟨t, ht.symm⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨p, hp, hpt⟩ := exists_mem_slope_le hM hx hxM t
    exact (Finset.inf'_le _ (Finset.mem_insert_of_mem
      (Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ hp)))).trans hpt

end

section

variable [IsOrderedRing 𝕜]

/-- At the greatest minimizing slope the rank strictly above it is at most `x`. -/
private theorem rank_above_le_of_greatest {x μ : 𝕜} (hx : 0 ≤ x)
    (hxM : x ≤ (M.map Prod.fst).sum) (hmin : μ * x + hnExcess M μ = hnPolygon M x)
    (hmax : ∀ p ∈ M, p.2 * x + hnExcess M p.2 = hnPolygon M x → p.2 ≤ μ) :
    ((M.filter fun p ↦ μ < p.2).map Prod.fst).sum ≤ x := by
  obtain ⟨A, B, rfl, hA, hB⟩ := exists_eq_add_forall_lt_and_forall_le M Prod.snd μ
  rw [filter_add_eq_left_of_forall _ hA fun b hb ↦ not_lt.2 (hB b hb)]
  by_contra! h
  have hA0 : A ≠ 0 := by
    rintro rfl
    exact h.not_ge (by simpa using hx)
  -- Otherwise the next slope also minimizes, contradicting maximality.
  obtain ⟨a, ha, -, hv⟩ :=
    exists_min_slope_le (fun q hq ↦ (hA q hq).le) hB hA0 h.le
  have haμ := hA a ha
  have hμ : μ * x + hnExcess (A + B) μ ≤ a.2 * x + hnExcess (A + B) a.2 := by
    rw [hmin]
    exact (isLeast_hnPolygon hx hxM).2 ⟨a.2, rfl⟩
  exact haμ.not_ge (hmax a (Multiset.mem_add.2 (.inl ha)) ((hv.antisymm hμ).trans hmin))

/-- There is a slope `μ` of a piece of `M` minimizing `t * x + hnExcess M t` such that the
pieces of slope
`> μ` have total rank at most `x` and those of slope `≥ μ` have total rank at least `x`. -/
private theorem exists_minimizing_slope (hM : M ≠ 0) {x : 𝕜} (hx : 0 ≤ x)
    (hxM : x ≤ (M.map Prod.fst).sum) :
    ∃ p ∈ M, p.2 * x + hnExcess M p.2 = hnPolygon M x ∧
      ((M.filter fun a ↦ p.2 < a.2).map Prod.fst).sum ≤ x ∧
      x ≤ ((M.filter fun a ↦ p.2 ≤ a.2).map Prod.fst).sum := by
  let T := M.filter fun p ↦ p.2 * x + hnExcess M p.2 = hnPolygon M x
  have hT : T ≠ 0 := by
    obtain ⟨t, ht⟩ := (isLeast_hnPolygon hx hxM).1
    obtain ⟨p, hp, h⟩ := exists_mem_slope_le hM hx hxM t
    have hp' : p ∈ T := Multiset.mem_filter.2
      ⟨hp, (h.trans_eq ht).antisymm ((isLeast_hnPolygon hx hxM).2 ⟨p.2, rfl⟩)⟩
    exact Multiset.ne_zero_iff_exists_mem.2 ⟨p, hp'⟩
  let U := T.filter fun p ↦ ((M.filter fun a ↦ p.2 < a.2).map Prod.fst).sum ≤ x
  have hU : U ≠ 0 := by
    obtain ⟨p, hp, hmax⟩ := Multiset.exists_max_image Prod.snd hT
    have hp' : p ∈ U := Multiset.mem_filter.2 ⟨hp, rank_above_le_of_greatest hx hxM
      (Multiset.mem_filter.1 hp).2 fun q hq h ↦ hmax q (Multiset.mem_filter.2 ⟨hq, h⟩)⟩
    exact Multiset.ne_zero_iff_exists_mem.2 ⟨p, hp'⟩
  -- Choose the smallest eligible slope. If the second bound fails, the preceding
  -- slope also minimizes and satisfies the first bound.
  obtain ⟨p, hp, hmin⟩ := Multiset.exists_min_image Prod.snd hU
  obtain ⟨hpT, hbound⟩ := Multiset.mem_filter.1 hp
  obtain ⟨hpM, hv⟩ := Multiset.mem_filter.1 hpT
  refine ⟨p, hpM, hv, hbound, ?_⟩
  obtain ⟨A, B, hsplit, hA, hB⟩ := exists_eq_add_forall_le_and_forall_lt M Prod.snd p.2
  rw [hsplit, filter_add_eq_left_of_forall _ hA fun b hb ↦ (hB b hb).not_ge]
  by_contra! h
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact h.not_ge (by simpa [hsplit] using hxM)
  obtain ⟨b, hb, hmax, hvb⟩ :=
    exists_max_slope_le hA (fun q hq ↦ (hB q hq).le) hB0 h.le
  have hbμ := hB b hb
  rw [← hsplit] at hvb
  have hbT : b ∈ T := Multiset.mem_filter.2 ⟨hsplit.symm ▸ Multiset.mem_add.2 (.inr hb),
    (hvb.trans_eq hv).antisymm ((isLeast_hnPolygon hx hxM).2 ⟨b.2, rfl⟩)⟩
  have hbU : b ∈ U := Multiset.mem_filter.2 ⟨hbT, by
    rw [hsplit, filter_add_eq_left_of_forall _ (fun a ha ↦ hbμ.trans_le (hA a ha)) fun q hq ↦
      not_lt.2 (hmax q hq)]
    exact h.le⟩
  exact hbμ.not_ge (hmin b hbU)

/-- **Interpolation.** For a nonempty list `M`, each `x` between `0` and the total rank lies on the
segment of a piece `q`, at distance `c` from its start, and the polygon has the value (total degree
of the pieces before `q`) `+ c * (slope of q)` there. The ranks may be negative. For the empty list
see `hnPolygon_zero`. -/
theorem exists_hnPolygon_eq_add_mul (hM : M ≠ 0) {x : 𝕜} (hx : 0 ≤ x)
    (hxM : x ≤ (M.map Prod.fst).sum) :
    ∃ (A B : Multiset (𝕜 × 𝕜)) (q : 𝕜 × 𝕜) (c : 𝕜), M = A + q ::ₘ B ∧ (∀ p ∈ A, q.2 ≤ p.2) ∧
      (∀ p ∈ B, p.2 ≤ q.2) ∧ 0 ≤ c ∧ c ≤ q.1 ∧ x = (A.map Prod.fst).sum + c ∧
      hnPolygon M x = (A.map fun p ↦ p.1 * p.2).sum + c * q.2 := by
  obtain ⟨p₀, hp₀, hval, hAx, hxE⟩ := exists_minimizing_slope hM hx hxM
  obtain ⟨μ, hμ⟩ : ∃ μ, p₀.2 = μ := ⟨_, rfl⟩
  rw [← hval, hμ]
  rw [hμ] at hAx hxE
  -- `A`, `E` and `B` are the pieces of slope greater than, equal to and less than `μ`
  obtain ⟨A, N, rfl, hA, hN⟩ := exists_eq_add_forall_lt_and_forall_le M Prod.snd μ
  obtain ⟨E, B, hsplit, hE, hB⟩ := exists_eq_add_forall_le_and_forall_lt N Prod.snd μ
  subst N
  have hE0 : E ≠ 0 := by
    rintro rfl
    rcases Multiset.mem_add.1 hp₀ with h | h
    · exact (hA _ h).ne' hμ
    · exact (hB _ (by simpa using h)).ne hμ
  rw [filter_add_eq_left_of_forall _ hA fun b hb ↦ not_lt.2 (hN b hb)] at hAx
  rw [← Multiset.add_assoc, filter_add_eq_left_of_forall _
    (fun p hp ↦ (Multiset.mem_add.1 hp).elim (fun h ↦ (hA p h).le) (hE p))
    fun b hb ↦ (hB b hb).not_ge] at hxE
  rw [Multiset.map_add, Multiset.sum_add] at hxE
  obtain ⟨A', B', q, c, rfl, -, -, hc, hcq, hxc⟩ := exists_eq_add_cons_and_eq_sum_map_add
    Prod.fst Prod.snd hE0 (sub_nonneg.2 hAx) (sub_le_iff_le_add'.2 hxE)
  obtain rfl : q.2 = μ := (hN q (by simp)).antisymm (hE q (by simp))
  have hA' (p) (hp : p ∈ A + A') : q.2 ≤ p.2 :=
    (Multiset.mem_add.1 hp).elim (fun h ↦ (hA p h).le) fun h ↦ hE p (by simp [h])
  have hB' (p) (hp : p ∈ B' + B) : p.2 ≤ q.2 :=
    (Multiset.mem_add.1 hp).elim (fun h ↦ hN p (by simp [h])) fun h ↦ (hB p h).le
  have hx' : x = ((A + A').map Prod.fst).sum + c := by
    rw [Multiset.map_add, Multiset.sum_add, add_assoc, ← hxc, add_sub_cancel]
  have hsplit : A + (A' + q ::ₘ B' + B) = A + A' + q ::ₘ (B' + B) := by
    simp only [Multiset.add_assoc, Multiset.cons_add]
  refine ⟨A + A', B' + B, q, c, hsplit, hA', hB', hc, hcq, hx', ?_⟩
  rw [hsplit, mul_add_hnExcess_add x hA' (Multiset.forall_mem_cons.2 ⟨le_rfl, hB'⟩)]
  rw [hx', add_sub_cancel_left, mul_comm q.2 c]

end

variable [IsOrderedRing 𝕜]

/-- **The segments of the polygon.** Suppose the ranks in `A` and `B` are nonnegative, the
slopes in `A` are at least `μ` and those in `B` are at most `μ`. For `0 ≤ c ≤ r`, the value at
the total rank of `A` plus `c` is the total degree of `A` plus `c * μ`. -/
theorem hnPolygon_add_cons_sum_fst_add {r μ c : 𝕜} (hA : ∀ p ∈ A, 0 ≤ p.1)
    (hB : ∀ p ∈ B, 0 ≤ p.1) (hAμ : ∀ p ∈ A, μ ≤ p.2) (hBμ : ∀ p ∈ B, p.2 ≤ μ)
    (hc : 0 ≤ c) (hcr : c ≤ r) :
    hnPolygon (A + (r, μ) ::ₘ B) ((A.map Prod.fst).sum + c) =
      (A.map fun p ↦ p.1 * p.2).sum + c * μ := by
  have h := isLeast_hnPolygon (M := A + (r, μ) ::ₘ B) (x := (A.map Prod.fst).sum + c)
    (add_nonneg (sum_map_nonneg hA) hc)
    (by
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons]
      exact add_le_add le_rfl (hcr.trans (le_add_of_nonneg_right (sum_map_nonneg hB))))
  exact h.unique (segment_bounds hA hB hAμ hBμ hc hcr)

/-- **The vertices of the polygon.** If the ranks in `A` and `B` are nonnegative and every slope
of `B` is at most every slope of `A`, the polygon of `A + B` passes through the point
(total rank of `A`, total degree of `A`). -/
theorem hnPolygon_add_sum_fst (hA : ∀ p ∈ A, 0 ≤ p.1) (hB : ∀ p ∈ B, 0 ≤ p.1)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, b.2 ≤ a.2) :
    hnPolygon (A + B) (A.map Prod.fst).sum = (A.map fun p ↦ p.1 * p.2).sum := by
  obtain ⟨t, htB, htA⟩ := TauCeti.exists_between_image_of_forall_le (s := B.toFinset)
    (t := A.toFinset) (f := Prod.snd) (g := Prod.snd) fun b hb a ha ↦
      hAB a (Multiset.mem_toFinset.1 ha) b (Multiset.mem_toFinset.1 hb)
  simp only [Multiset.mem_toFinset] at htA htB
  have h := isLeast_hnPolygon (M := A + B) (x := (A.map Prod.fst).sum) (sum_map_nonneg hA)
    (by
      simp only [Multiset.map_add, Multiset.sum_add]
      exact le_add_of_nonneg_right (sum_map_nonneg hB))
  apply h.unique
  simpa only [add_zero, zero_mul, hnExcess_add, hnExcess_cons, zero_add] using
    segment_bounds (r := 0) (c := 0) hA hB htA htB le_rfl le_rfl

/-- For nonnegative ranks, the polygon starts at `(0, 0)`. -/
@[simp]
theorem hnPolygon_apply_zero (hM : ∀ p ∈ M, 0 ≤ p.1) : hnPolygon M 0 = 0 := by
  simpa using hnPolygon_add_sum_fst (A := 0) (B := M) (by simp) hM (by simp)

/-- For nonnegative ranks, the polygon ends at (total rank, total degree). -/
@[simp]
theorem hnPolygon_sum_fst (hM : ∀ p ∈ M, 0 ≤ p.1) :
    hnPolygon M (M.map Prod.fst).sum = (M.map fun p ↦ p.1 * p.2).sum := by
  simpa only [add_zero] using hnPolygon_add_sum_fst (A := M) (B := 0) hM (by simp) (by simp)

/-- For nonnegative ranks and `x ≤ 0`, the polygon has value `0`. -/
theorem hnPolygon_eq_zero_of_nonpos (hM : ∀ p ∈ M, 0 ≤ p.1) {x : 𝕜} (hx : x ≤ 0) :
    hnPolygon M x = 0 := by
  rw [← hnPolygon_max_min, max_eq_left ((min_le_left _ _).trans hx), hnPolygon_apply_zero hM]

/-- For nonnegative ranks and `x` at least the total rank, the polygon has value the total
degree. -/
theorem hnPolygon_of_sum_fst_le (hM : ∀ p ∈ M, 0 ≤ p.1) {x : 𝕜} (hx : (M.map Prod.fst).sum ≤ x) :
    hnPolygon M x = (M.map fun p ↦ p.1 * p.2).sum := by
  rw [← hnPolygon_max_min, min_eq_right hx, max_eq_right (sum_map_nonneg hM),
    hnPolygon_sum_fst hM]

/-- The polygon is concave between `0` and the total rank. -/
theorem concaveOn_hnPolygon (M : Multiset (𝕜 × 𝕜)) :
    ConcaveOn 𝕜 (Set.Icc 0 (M.map Prod.fst).sum) (hnPolygon M) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hz := convex_Icc (0 : 𝕜) (M.map Prod.fst).sum hx hy ha hb hab
  obtain ⟨t, ht⟩ := (isLeast_hnPolygon hz.1 hz.2).1
  have h₁ := mul_le_mul_of_nonneg_left ((isLeast_hnPolygon hx.1 hx.2).2 ⟨t, rfl⟩) ha
  have h₂ := mul_le_mul_of_nonneg_left ((isLeast_hnPolygon hy.1 hy.2).2 ⟨t, rfl⟩) hb
  simp only [smul_eq_mul] at ht ⊢
  refine (add_le_add h₁ h₂).trans_eq (Eq.trans ?_ ht)
  linear_combination hnExcess M t * hab

/-- **The order of polygons, with vertical shifts.** For two lists of pieces of the same total rank,
the polygon of `M` raised by `a` lies below that of `N` raised by `b` if and only if the same holds
for the excesses over every slope. Only the ranks of the lower list `M` must be nonnegative. -/
theorem add_hnPolygon_le_add_hnPolygon_iff (hM : ∀ p ∈ M, 0 ≤ p.1)
    (h : (M.map Prod.fst).sum = (N.map Prod.fst).sum) (a b : 𝕜) :
    (∀ x, a + hnPolygon M x ≤ b + hnPolygon N x) ↔
      ∀ t, a + hnExcess M t ≤ b + hnExcess N t := by
  constructor
  · intro hle t
    obtain ⟨A, B, rfl, hA, hB⟩ := exists_eq_add_forall_lt_and_forall_le M Prod.snd t
    have hA0 (p) (hp : p ∈ A) : 0 ≤ p.1 := hM p (Multiset.mem_add.2 (.inl hp))
    have hB0 (p) (hp : p ∈ B) : 0 ≤ p.1 := hM p (Multiset.mem_add.2 (.inr hp))
    have hAN : (A.map Prod.fst).sum ≤ (N.map Prod.fst).sum := by
      rw [← h, Multiset.map_add, Multiset.sum_add]
      exact le_add_of_nonneg_right (sum_map_nonneg hB0)
    have h₁ := hnPolygon_add_sum_fst hA0 hB0 fun a ha b hb ↦ (hB b hb).trans (hA a ha).le
    have h₂ := (isLeast_hnPolygon (sum_map_nonneg hA0) hAN).2 ⟨t, rfl⟩
    have h₃ := hle (A.map Prod.fst).sum
    dsimp only at h₂
    rw [hnExcess_add, hnExcess_of_forall_le fun a ha ↦ (hA a ha).le,
      hnExcess_eq_zero_of_forall_le hB]
    rw [add_zero, ← add_sub_assoc, sub_le_iff_le_add', ← h₁, add_left_comm]
    exact h₃.trans (add_le_add le_rfl h₂)
  · intro hle x
    have hx : 0 ≤ max 0 (min x (M.map Prod.fst).sum) := le_max_left _ _
    have hxM : max 0 (min x (M.map Prod.fst).sum) ≤ (M.map Prod.fst).sum :=
      max_le (sum_map_nonneg hM) (min_le_right _ _)
    rw [← hnPolygon_max_min M, ← hnPolygon_max_min N, ← h]
    obtain ⟨t, ht⟩ := (isLeast_hnPolygon (M := N) hx (hxM.trans_eq h)).1
    dsimp only at ht
    rw [← ht, add_left_comm]
    refine (add_le_add le_rfl ((isLeast_hnPolygon hx hxM).2 ⟨t, rfl⟩)).trans ?_
    rw [add_left_comm]
    exact add_le_add le_rfl (hle t)

/-- **The order of polygons.** For two lists of pieces of the same total rank, one polygon lies
below the other if and only if its excess over every slope is at most that of the other. Only the
ranks of the lower list `M` must be nonnegative. -/
theorem hnPolygon_le_hnPolygon_iff (hM : ∀ p ∈ M, 0 ≤ p.1)
    (h : (M.map Prod.fst).sum = (N.map Prod.fst).sum) :
    hnPolygon M ≤ hnPolygon N ↔ hnExcess M ≤ hnExcess N := by
  simpa only [zero_add, Pi.le_def] using add_hnPolygon_le_add_hnPolygon_iff hM h 0 0

end Multiset

namespace TauCeti.RankDegree

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {L : Type*} [Lattice L] {D : RankDegree L 𝕜} {p : LTSeries L} {c : L}

/-- The pieces `(rank, slope)` of the steps of a series. -/
def seriesPieces (D : RankDegree L 𝕜) (p : LTSeries L) : Multiset (𝕜 × 𝕜) :=
  (Finset.univ : Finset (Fin p.length)).val.map fun i ↦
    ((D.rank (p i.succ) : 𝕜) - D.rank (p i.castSucc), D.slope (p i.castSucc) (p i.succ))

omit [IsStrictOrderedRing 𝕜] in
/-- The list of pieces of a series, step by step. -/
theorem seriesPieces_def (D : RankDegree L 𝕜) (p : LTSeries L) :
    D.seriesPieces p = (Finset.univ : Finset (Fin p.length)).val.map fun i ↦
      ((D.rank (p i.succ) : 𝕜) - D.rank (p i.castSucc), D.slope (p i.castSucc) (p i.succ)) :=
  (rfl)

omit [IsStrictOrderedRing 𝕜] in
/-- The pieces of a series are the pairs (rank, slope) of its steps. -/
@[simp]
theorem mem_seriesPieces_iff {q : 𝕜 × 𝕜} :
    q ∈ D.seriesPieces p ↔ ∃ i : Fin p.length,
      ((D.rank (p i.succ) : 𝕜) - D.rank (p i.castSucc), D.slope (p i.castSucc) (p i.succ)) = q := by
  simp [seriesPieces_def]

/-- The ranks of the pieces of a series are nonnegative. -/
theorem fst_nonneg_of_mem_seriesPieces {q : 𝕜 × 𝕜} (hq : q ∈ D.seriesPieces p) : 0 ≤ q.1 := by
  obtain ⟨i, rfl⟩ := mem_seriesPieces_iff.1 hq
  exact D.cast_rank_sub_cast_rank_nonneg (p.monotone (Fin.castSucc_le_succ i))

omit [IsStrictOrderedRing 𝕜] in
/-- The total rank of the pieces of a series is the rank difference of its two ends. -/
@[simp]
theorem sum_fst_seriesPieces (D : RankDegree L 𝕜) (p : LTSeries L) :
    ((D.seriesPieces p).map Prod.fst).sum = (D.rank p.last : 𝕜) - D.rank p.head := by
  rw [seriesPieces_def, Multiset.map_map, Finset.sum_map_val]
  simp only [Function.comp_apply]
  exact Fin.sum_univ_succ_sub_castSucc fun i ↦ (D.rank (p i) : 𝕜)

/-- The rank of a step times its slope is the degree of the step. -/
private theorem rank_sub_mul_slope (D : RankDegree L 𝕜) (p : LTSeries L) (i : Fin p.length) :
    ((D.rank (p i.succ) : 𝕜) - D.rank (p i.castSucc)) * D.slope (p i.castSucc) (p i.succ) =
      D.degree (p i.succ) - D.degree (p i.castSucc) := by
  rw [D.degree_sub_degree_eq_slope_mul (p.monotone (Fin.castSucc_le_succ i)), mul_comm]

/-- The total degree of the pieces of a series is the degree difference of its two ends. -/
@[simp]
theorem sum_mul_seriesPieces (D : RankDegree L 𝕜) (p : LTSeries L) :
    ((D.seriesPieces p).map fun q ↦ q.1 * q.2).sum = D.degree p.last - D.degree p.head := by
  rw [seriesPieces_def, Multiset.map_map, Finset.sum_map_val]
  simp only [Function.comp_apply, rank_sub_mul_slope]
  exact Fin.sum_univ_succ_sub_castSucc fun i ↦ D.degree (p i)

omit [IsStrictOrderedRing 𝕜] in
/-- The excess of the pieces of a series as a sum over its steps. -/
theorem hnExcess_seriesPieces (D : RankDegree L 𝕜) (p : LTSeries L) (t : 𝕜) :
    (D.seriesPieces p).hnExcess t =
      ∑ i : Fin p.length, ((D.rank (p i.succ) : 𝕜) - D.rank (p i.castSucc)) *
        max (D.slope (p i.castSucc) (p i.succ) - t) 0 := by
  rw [Multiset.hnExcess_def, seriesPieces_def, Multiset.map_map, Finset.sum_map_val]
  simp only [Function.comp_apply]

/-- **The polygon lies above every point.** For a series `p` with semistable steps and `c` between
its ends, the point `(rank c, degree c)`, measured from the start of `p`, lies on or below the
polygon of the pieces of `p`. -/
theorem degree_sub_le_hnPolygon
    (hp : ∀ i : Fin p.length, D.Semistable (p i.castSucc) (p i.succ)) (hc : p.head ≤ c)
    (hc' : c ≤ p.last) :
    D.degree c - D.degree p.head ≤
      (D.seriesPieces p).hnPolygon ((D.rank c : 𝕜) - D.rank p.head) := by
  have h₀ : (0 : 𝕜) ≤ D.rank c - D.rank p.head := D.cast_rank_sub_cast_rank_nonneg hc
  have h₁ : (D.rank c : 𝕜) - D.rank p.head ≤ ((D.seriesPieces p).map Prod.fst).sum := by
    rw [sum_fst_seriesPieces]
    exact sub_le_sub_right (Nat.cast_le.2 (D.rank_le_rank hc')) _
  obtain ⟨t, ht⟩ := (Multiset.isLeast_hnPolygon h₀ h₁).1
  dsimp only at ht
  have h := degree_sub_sub_le_sum hp hc hc' t
  rw [← hnExcess_seriesPieces] at h
  linarith

/-- The polygon passes through the vertex at `j` if each step before `j` has slope at least
that of each step from `j` onwards. Rank and degree are measured from the start of `p`. -/
theorem hnPolygon_rank_sub_of_slope_le (j : Fin (p.length + 1))
    (hμ : ∀ i k : Fin p.length, i.castSucc < j → j ≤ k.castSucc →
      D.slope (p k.castSucc) (p k.succ) ≤ D.slope (p i.castSucc) (p i.succ)) :
    (D.seriesPieces p).hnPolygon ((D.rank (p j) : 𝕜) - D.rank p.head) =
      D.degree (p j) - D.degree p.head := by
  let piece (i : Fin p.length) : 𝕜 × 𝕜 :=
    ((D.rank (p i.succ) : 𝕜) - D.rank (p i.castSucc), D.slope (p i.castSucc) (p i.succ))
  -- The pieces of the steps before `p j` and of the steps after it.
  let A := (Finset.univ.filter fun i : Fin p.length ↦ i.castSucc < j).val.map piece
  let B := (Finset.univ.filter fun i : Fin p.length ↦ ¬i.castSucc < j).val.map piece
  have hAB : D.seriesPieces p = A + B := by
    rw [seriesPieces_def, ← Multiset.map_add, Finset.filter_val, Finset.filter_val,
      Multiset.filter_add_not]
  have hrank : (A.map Prod.fst).sum = (D.rank (p j) : 𝕜) - D.rank p.head := by
    rw [Multiset.map_map, Finset.sum_map_val]
    simp only [Function.comp_apply, piece]
    exact Fin.sum_filter_castSucc_lt_succ_sub_castSucc (fun i ↦ (D.rank (p i) : 𝕜)) j
  have hdegree : (A.map fun q ↦ q.1 * q.2).sum = D.degree (p j) - D.degree p.head := by
    rw [Multiset.map_map, Finset.sum_map_val]
    simp only [Function.comp_apply, piece, rank_sub_mul_slope]
    exact Fin.sum_filter_castSucc_lt_succ_sub_castSucc (fun i ↦ D.degree (p i)) j
  have hnonneg (q) (hq : q ∈ A + B) : 0 ≤ q.1 :=
    fst_nonneg_of_mem_seriesPieces (D := D) (p := p) (by rwa [hAB])
  rw [hAB, ← hrank, ← hdegree]
  refine Multiset.hnPolygon_add_sum_fst (fun q hq ↦ hnonneg q (Multiset.mem_add.2 (.inl hq)))
    (fun q hq ↦ hnonneg q (Multiset.mem_add.2 (.inr hq))) fun a ha b hb ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hb
  rw [Finset.mem_val, Finset.mem_filter] at hi hk
  exact hμ i k hi.2 (not_lt.1 hk.2)

/-- **The polygon passes through the terms of the series.** If the slopes of the steps of `p`
decrease weakly, the polygon of the pieces of `p` passes through the points `(rank (p j),
degree (p j))`, where rank and degree are measured from the start of `p`. -/
theorem hnPolygon_rank_sub_of_antitone_slope
    (hμ : Antitone fun i : Fin p.length ↦ D.slope (p i.castSucc) (p i.succ))
    (j : Fin (p.length + 1)) :
    (D.seriesPieces p).hnPolygon ((D.rank (p j) : 𝕜) - D.rank p.head) =
      D.degree (p j) - D.degree p.head := by
  exact hnPolygon_rank_sub_of_slope_le j fun _ _ hi hk ↦
    hμ (Fin.castSucc_lt_castSucc_iff.1 (hi.trans_le hk)).le

/-- **The Harder–Narasimhan polygon passes through the terms of the series.** Rank and degree are
measured from the start of `p`. -/
theorem IsHNSeries.hnPolygon_rank_sub (hp : D.IsHNSeries p) (j : Fin (p.length + 1)) :
    (D.seriesPieces p).hnPolygon ((D.rank (p j) : 𝕜) - D.rank p.head) =
      D.degree (p j) - D.degree p.head :=
  hnPolygon_rank_sub_of_antitone_slope hp.strictAnti_slope.antitone j

end TauCeti.RankDegree
