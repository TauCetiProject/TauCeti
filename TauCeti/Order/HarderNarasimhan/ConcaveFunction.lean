/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Order.HarderNarasimhan.Polygon
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Fin

/-!
# The concave polygon of a finite list of ranks and slopes

A finite multiset `M` of pairs `(r, μ)`, a rank `r ≥ 0` and a slope `μ` in an ordered field,
determines a concave polygon: put the pieces in order of decreasing slope, start at `(0, 0)`, and
follow for each piece the segment of horizontal length `r` and slope `μ`. This is the
Harder–Narasimhan polygon of a filtration with these graded pieces.

The function `TauCeti.hnPolygon M` evaluates the polygon, and extends it constantly beyond its
two endpoints. It is defined as a Legendre transform, so it needs no ordering of the pieces: for
`x` between `0` and the total rank it is the least value of `t * x + hnExcess M t`, where
`hnExcess M t = ∑ r * max (μ - t) 0`. In particular the polygon of a direct sum is the polygon
of the sum of the multisets.

## Main definitions

* `TauCeti.hnExcess`: the sum `∑ r * max (μ - t) 0`.
* `TauCeti.hnPolygon`: the polygon as a function.

## Main results

* `TauCeti.isLeast_hnPolygon`: the Legendre transform formula.
* `TauCeti.hnPolygon_add_mul`: the polygon is affine of slope `μ` on the segment of a piece of
  slope `μ`; this gives the vertices `TauCeti.hnPolygon_sum_fst` and the endpoint
  `TauCeti.hnPolygon_total`.
* `TauCeti.concaveOn_hnPolygon`: concavity on `[0, total rank]`.
* `TauCeti.hnPolygon_le_hnPolygon_iff`: for equal total ranks, the order of polygons is the
  order of the functions `hnExcess`.
* `TauCeti.RankDegree.IsHNSeries.degree_sub_le_hnPolygon`: the polygon of a Harder–Narasimhan
  series lies above every point `(rank c, degree c)`, and passes through the points of the series
  (`TauCeti.RankDegree.IsHNSeries.hnPolygon_rank_sub`).

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Theorem 5.5.3.
* S. S. Shatz, *The decomposition and specialization of algebraic families of vector bundles*,
  Compositio Math. 35 (1977), §§1–3.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {M N A B : Multiset (𝕜 × 𝕜)}

/-- The excess of the pieces `(r, μ)` of `M` over the slope `t`: the sum `∑ r * max (μ - t) 0`. -/
def hnExcess (M : Multiset (𝕜 × 𝕜)) (t : 𝕜) : 𝕜 :=
  (M.map fun p ↦ p.1 * max (p.2 - t) 0).sum

omit [IsStrictOrderedRing 𝕜] in
/-- The defining sum of `hnExcess`. -/
theorem hnExcess_def (M : Multiset (𝕜 × 𝕜)) (t : 𝕜) :
    hnExcess M t = (M.map fun p ↦ p.1 * max (p.2 - t) 0).sum :=
  (rfl)

omit [IsStrictOrderedRing 𝕜] in
/-- The empty list has excess `0`. -/
@[simp]
theorem hnExcess_zero (t : 𝕜) : hnExcess (0 : Multiset (𝕜 × 𝕜)) t = 0 := by
  simp [hnExcess_def]

omit [IsStrictOrderedRing 𝕜] in
/-- Adding a piece adds its own excess. -/
@[simp]
theorem hnExcess_cons (p : 𝕜 × 𝕜) (M : Multiset (𝕜 × 𝕜)) (t : 𝕜) :
    hnExcess (p ::ₘ M) t = p.1 * max (p.2 - t) 0 + hnExcess M t := by
  simp [hnExcess_def]

omit [IsStrictOrderedRing 𝕜] in
/-- The excess is additive in the list of pieces. -/
@[simp]
theorem hnExcess_add (M N : Multiset (𝕜 × 𝕜)) (t : 𝕜) :
    hnExcess (M + N) t = hnExcess M t + hnExcess N t := by
  simp [hnExcess_def]

/-- For nonnegative ranks the excess is nonnegative. -/
theorem hnExcess_nonneg (hM : ∀ p ∈ M, 0 ≤ p.1) (t : 𝕜) : 0 ≤ hnExcess M t :=
  Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
    exact mul_nonneg (hM p hp) (le_max_right _ _)

/-- The concave polygon of the pieces `(rank, slope)` of `M`, evaluated at `x`. The argument is
first moved into the interval from `0` to the total rank, so the function is constant beyond the two
endpoints. The additional value `t = 0` in the minimum only serves the case `M = 0`. -/
def hnPolygon (M : Multiset (𝕜 × 𝕜)) (x : 𝕜) : 𝕜 :=
  (insert 0 (M.map Prod.snd).toFinset).inf' (Finset.insert_nonempty _ _)
    fun t ↦ t * max 0 (min x (M.map Prod.fst).sum) + hnExcess M t

omit [IsStrictOrderedRing 𝕜] in
/-- The defining minimum of `hnPolygon`. -/
theorem hnPolygon_def (M : Multiset (𝕜 × 𝕜)) (x : 𝕜) :
    hnPolygon M x = (insert 0 (M.map Prod.snd).toFinset).inf' (Finset.insert_nonempty _ _)
      fun t ↦ t * max 0 (min x (M.map Prod.fst).sum) + hnExcess M t :=
  (rfl)

/-- The polygon is constant beyond its two endpoints. -/
theorem hnPolygon_max_min (M : Multiset (𝕜 × 𝕜)) (x : 𝕜) :
    hnPolygon M (max 0 (min x (M.map Prod.fst).sum)) = hnPolygon M x := by
  have h : max 0 (min (max 0 (min x (M.map Prod.fst).sum)) (M.map Prod.fst).sum) =
      max 0 (min x (M.map Prod.fst).sum) := by
    grind
  rw [hnPolygon_def, hnPolygon_def, h]

private theorem sum_fst_nonneg (A : Multiset (𝕜 × 𝕜)) (hA : ∀ p ∈ A, 0 ≤ p.1) :
    0 ≤ (A.map Prod.fst).sum :=
  Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
    exact hA p hp

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
private theorem sum_mul_sub (A : Multiset (𝕜 × 𝕜)) (t : 𝕜) :
    (A.map fun p ↦ p.1 * (p.2 - t)).sum =
      (A.map fun p ↦ p.1 * p.2).sum - t * (A.map Prod.fst).sum := by
  simp_rw [mul_sub, mul_comm _ t]
  rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left]

private theorem sum_mul_sub_le_hnExcess (hA : ∀ p ∈ A, 0 ≤ p.1) (t : 𝕜) :
    (A.map fun p ↦ p.1 * p.2).sum - t * (A.map Prod.fst).sum ≤ hnExcess A t := by
  rw [← sum_mul_sub, hnExcess_def]
  exact Multiset.sum_map_le_sum_map _ _ fun p hp ↦
    mul_le_mul_of_nonneg_left (le_max_left _ _) (hA p hp)

private theorem hnExcess_of_forall_le {t : 𝕜} (hA : ∀ p ∈ A, t ≤ p.2) :
    hnExcess A t = (A.map fun p ↦ p.1 * p.2).sum - t * (A.map Prod.fst).sum := by
  rw [← sum_mul_sub, hnExcess_def]
  refine congrArg _ (Multiset.map_congr rfl fun p hp ↦ ?_)
  rw [max_eq_left (sub_nonneg.2 (hA p hp))]

private theorem hnExcess_of_forall_ge {t : 𝕜} (hB : ∀ p ∈ B, p.2 ≤ t) :
    hnExcess B t = 0 :=
  Multiset.sum_eq_zero fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
    rw [max_eq_right (sub_nonpos.2 (hB p hp)), mul_zero]

/-- A point of the segment of the piece `(r, μ)` is a value of `t * x + hnExcess M t` at
`t = μ`, and no other `t` gives a smaller value. -/
private theorem segment_bounds {r μ c : 𝕜} (hA : ∀ p ∈ A, 0 ≤ p.1)
    (hB : ∀ p ∈ B, 0 ≤ p.1) (hAμ : ∀ p ∈ A, μ ≤ p.2) (hBμ : ∀ p ∈ B, p.2 ≤ μ)
    (hc : 0 ≤ c) (hcr : c ≤ r) :
    (∀ t, (A.map fun p ↦ p.1 * p.2).sum + c * μ ≤
        t * ((A.map Prod.fst).sum + c) + hnExcess (A + (r, μ) ::ₘ B) t) ∧
      μ * ((A.map Prod.fst).sum + c) + hnExcess (A + (r, μ) ::ₘ B) μ =
        (A.map fun p ↦ p.1 * p.2).sum + c * μ := by
  constructor
  · intro t
    have h₁ := sum_mul_sub_le_hnExcess hA t
    have h₂ : c * (μ - t) ≤ r * max (μ - t) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hc).trans
        (mul_le_mul_of_nonneg_right hcr (le_max_right _ _))
    have h₃ := hnExcess_nonneg hB t
    simp only [hnExcess_add, hnExcess_cons]
    linarith
  · simp only [hnExcess_add, hnExcess_cons, hnExcess_of_forall_le hAμ,
      hnExcess_of_forall_ge hBμ, sub_self, max_self, mul_zero]
    ring

/-- Every `x` between `0` and the total rank lies on the segment of one of the pieces. -/
private theorem exists_segment_of_le_sum_fst (hM : ∀ p ∈ M, 0 ≤ p.1) (hM0 : M ≠ 0) {x : 𝕜}
    (hx : 0 ≤ x)
    (hxM : x ≤ (M.map Prod.fst).sum) :
    ∃ (A B : Multiset (𝕜 × 𝕜)) (r μ c : 𝕜), M = A + (r, μ) ::ₘ B ∧ (∀ p ∈ A, μ ≤ p.2) ∧
      (∀ p ∈ B, p.2 ≤ μ) ∧ 0 ≤ c ∧ c ≤ r ∧ x = (A.map Prod.fst).sum + c := by
  induction M using Multiset.strongInductionOn generalizing x with
  | ih M ih =>
    obtain ⟨p, hp, hmax⟩ := M.toFinset.exists_max_image Prod.snd
      (Multiset.toFinset_nonempty.2 hM0)
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.1 hp)
    have hmax' : ∀ q ∈ M', q.2 ≤ p.2 := fun q hq ↦
      hmax q (Multiset.mem_toFinset.2 (Multiset.mem_cons_of_mem hq))
    rcases le_or_gt x p.1 with h | h
    · exact ⟨0, M', p.1, p.2, x, by simp, by simp, hmax', hx, h, by simp⟩
    · rw [Multiset.map_cons, Multiset.sum_cons] at hxM
      have hM'0 : M' ≠ 0 := by
        rintro rfl
        rw [Multiset.map_zero, Multiset.sum_zero] at hxM
        linarith
      obtain ⟨A, B, r, μ, c, rfl, hA, hB, hc, hcr, hxc⟩ := ih M' (Multiset.lt_cons_self _ _)
        (fun q hq ↦ hM q (Multiset.mem_cons_of_mem hq)) hM'0 (x := x - p.1) (by linarith)
        (by linarith)
      refine ⟨p ::ₘ A, B, r, μ, c, by simp [Multiset.cons_swap], ?_, hB, hc, hcr, ?_⟩
      · exact Multiset.forall_mem_cons.2 ⟨hmax' (r, μ) (by simp), hA⟩
      · rw [Multiset.map_cons, Multiset.sum_cons]
        linarith

/-- **The Legendre transform formula.** For `x` between `0` and the total rank, the value of the
polygon at `x` is the least value of `t * x + hnExcess M t`. -/
theorem isLeast_hnPolygon (hM : ∀ p ∈ M, 0 ≤ p.1) {x : 𝕜} (hx : 0 ≤ x)
    (hxM : x ≤ (M.map Prod.fst).sum) :
    IsLeast (Set.range fun t ↦ t * x + hnExcess M t) (hnPolygon M x) := by
  have hy : max 0 (min x (M.map Prod.fst).sum) = x := by rw [min_eq_left hxM, max_eq_right hx]
  obtain ⟨t₀, ht₀, hmin⟩ : ∃ t₀ ∈ insert 0 (M.map Prod.snd).toFinset,
      ∀ t, t₀ * x + hnExcess M t₀ ≤ t * x + hnExcess M t := by
    rcases eq_or_ne M 0 with rfl | hM0
    · have hx0 : x = 0 := le_antisymm (by simpa using hxM) hx
      exact ⟨0, Finset.mem_insert_self _ _, fun t ↦ by simp [hx0]⟩
    · obtain ⟨A, B, r, μ, c, rfl, hA, hB, hc, hcr, rfl⟩ :=
      exists_segment_of_le_sum_fst hM hM0 hx hxM
      obtain ⟨hlow, heq⟩ := segment_bounds (fun p hp ↦ hM p (Multiset.mem_add.2 (.inl hp)))
        (fun p hp ↦ hM p (by simp [hp])) hA hB hc hcr
      exact ⟨μ, by simp, fun t ↦ heq.le.trans (hlow t)⟩
  have h : hnPolygon M x = t₀ * x + hnExcess M t₀ := by
    rw [hnPolygon_def, hy]
    exact le_antisymm (Finset.inf'_le _ ht₀) (Finset.le_inf' _ _ fun t _ ↦ hmin t)
  exact h ▸ ⟨⟨t₀, rfl⟩, by rintro _ ⟨t, rfl⟩; exact hmin t⟩

/-- **The segments of the polygon.** If the pieces of `A` have slope at least `μ` and those of `B`
have slope at most `μ`, then on the segment of the piece `(r, μ)`, which starts at the total rank of
`A`, the polygon has slope `μ`. -/
theorem hnPolygon_add_mul {r μ c : 𝕜} (hA : ∀ p ∈ A, 0 ≤ p.1)
    (hB : ∀ p ∈ B, 0 ≤ p.1) (hAμ : ∀ p ∈ A, μ ≤ p.2) (hBμ : ∀ p ∈ B, p.2 ≤ μ)
    (hc : 0 ≤ c) (hcr : c ≤ r) :
    hnPolygon (A + (r, μ) ::ₘ B) ((A.map Prod.fst).sum + c) =
      (A.map fun p ↦ p.1 * p.2).sum + c * μ := by
  obtain ⟨hlow, heq⟩ := segment_bounds hA hB hAμ hBμ hc hcr
  have h := isLeast_hnPolygon (M := A + (r, μ) ::ₘ B) (x := (A.map Prod.fst).sum + c)
    (by
      simp only [Multiset.mem_add, Multiset.mem_cons]
      rintro p (hp | rfl | hp)
      exacts [hA p hp, hc.trans hcr, hB p hp])
    (add_nonneg (sum_fst_nonneg A hA) hc)
    (by
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons]
      linarith [sum_fst_nonneg B hB])
  refine le_antisymm (h.2 ⟨μ, heq⟩) ?_
  obtain ⟨t, ht⟩ := h.1
  exact (hlow t).trans_eq ht

/-- **The vertices of the polygon.** If every slope of `B` is at most every slope of `A`, then the
polygon of `A + B` passes through the point (total rank of `A`, total degree of `A`). -/
theorem hnPolygon_sum_fst (hA : ∀ p ∈ A, 0 ≤ p.1) (hB : ∀ p ∈ B, 0 ≤ p.1)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, b.2 ≤ a.2) :
    hnPolygon (A + B) (A.map Prod.fst).sum = (A.map fun p ↦ p.1 * p.2).sum := by
  obtain ⟨t, htA, htB⟩ : ∃ t, (∀ a ∈ A, t ≤ a.2) ∧ ∀ b ∈ B, b.2 ≤ t := by
    rcases eq_or_ne A 0 with rfl | hA0
    · rcases eq_or_ne B 0 with rfl | hB0
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨p, -, hmax⟩ := B.toFinset.exists_max_image Prod.snd
          (Multiset.toFinset_nonempty.2 hB0)
        exact ⟨p.2, by simp, fun b hb ↦ hmax b (Multiset.mem_toFinset.2 hb)⟩
    · obtain ⟨p, hp, hmin⟩ := A.toFinset.exists_min_image Prod.snd
        (Multiset.toFinset_nonempty.2 hA0)
      exact ⟨p.2, fun a ha ↦ hmin a (Multiset.mem_toFinset.2 ha),
        hAB p (Multiset.mem_toFinset.1 hp)⟩
  have h := isLeast_hnPolygon (M := A + B) (x := (A.map Prod.fst).sum)
    (fun p hp ↦ (Multiset.mem_add.1 hp).elim (hA p) (hB p)) (sum_fst_nonneg A hA)
    (by
      simp only [Multiset.map_add, Multiset.sum_add]
      linarith [sum_fst_nonneg B hB])
  refine le_antisymm (h.2 ⟨t, ?_⟩) ?_
  · simp only [hnExcess_add, hnExcess_of_forall_le htA, hnExcess_of_forall_ge htB]
    ring
  · obtain ⟨s, hs⟩ := h.1
    dsimp only at hs
    rw [← hs, hnExcess_add]
    linarith [sum_mul_sub_le_hnExcess hA s, hnExcess_nonneg hB s]

/-- The polygon starts at `(0, 0)`. -/
@[simp]
theorem hnPolygon_apply_zero (hM : ∀ p ∈ M, 0 ≤ p.1) : hnPolygon M 0 = 0 := by
  simpa using hnPolygon_sum_fst (A := 0) (B := M) (by simp) hM (by simp)

/-- The polygon ends at (total rank, total degree). -/
theorem hnPolygon_total (hM : ∀ p ∈ M, 0 ≤ p.1) :
    hnPolygon M (M.map Prod.fst).sum = (M.map fun p ↦ p.1 * p.2).sum := by
  simpa using hnPolygon_sum_fst (A := M) (B := 0) hM (by simp) (by simp)

/-- The polygon is concave between `0` and the total rank. -/
theorem concaveOn_hnPolygon (hM : ∀ p ∈ M, 0 ≤ p.1) :
    ConcaveOn 𝕜 (Set.Icc 0 (M.map Prod.fst).sum) (hnPolygon M) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hz := convex_Icc (0 : 𝕜) (M.map Prod.fst).sum hx hy ha hb hab
  obtain ⟨t, ht⟩ := (isLeast_hnPolygon hM hz.1 hz.2).1
  have h₁ := mul_le_mul_of_nonneg_left ((isLeast_hnPolygon hM hx.1 hx.2).2 ⟨t, rfl⟩) ha
  have h₂ := mul_le_mul_of_nonneg_left ((isLeast_hnPolygon hM hy.1 hy.2).2 ⟨t, rfl⟩) hb
  simp only [smul_eq_mul] at ht ⊢
  refine (add_le_add h₁ h₂).trans_eq (Eq.trans ?_ ht)
  linear_combination hnExcess M t * hab

/-- **The order of polygons.** For two lists of pieces of the same total rank, one polygon lies
below the other if and only if its excess over every slope is at most that of the other. -/
theorem hnPolygon_le_hnPolygon_iff (hM : ∀ p ∈ M, 0 ≤ p.1) (hN : ∀ p ∈ N, 0 ≤ p.1)
    (h : (M.map Prod.fst).sum = (N.map Prod.fst).sum) :
    hnPolygon M ≤ hnPolygon N ↔ hnExcess M ≤ hnExcess N := by
  constructor
  · intro hle t
    obtain ⟨A, B, rfl, hA, hB⟩ : ∃ A B, M = A + B ∧ (∀ a ∈ A, t ≤ a.2) ∧ ∀ b ∈ B, b.2 ≤ t :=
      ⟨M.filter (t < ·.2), M.filter (¬t < ·.2), (Multiset.filter_add_not _ M).symm,
        fun a ha ↦ (Multiset.mem_filter.1 ha).2.le,
        fun b hb ↦ not_lt.1 (Multiset.mem_filter.1 hb).2⟩
    have hA0 (p) (hp : p ∈ A) : 0 ≤ p.1 := hM p (Multiset.mem_add.2 (.inl hp))
    have hB0 (p) (hp : p ∈ B) : 0 ≤ p.1 := hM p (Multiset.mem_add.2 (.inr hp))
    have hAN : (A.map Prod.fst).sum ≤ (N.map Prod.fst).sum := by
      rw [← h, Multiset.map_add, Multiset.sum_add]
      linarith [sum_fst_nonneg B hB0]
    have h₁ := hnPolygon_sum_fst hA0 hB0 fun a ha b hb ↦ (hB b hb).trans (hA a ha)
    have h₂ := (isLeast_hnPolygon hN (sum_fst_nonneg A hA0) hAN).2 ⟨t, rfl⟩
    have h₃ := hle (A.map Prod.fst).sum
    dsimp only at h₂
    rw [hnExcess_add, hnExcess_of_forall_le hA, hnExcess_of_forall_ge hB]
    linarith
  · intro hle x
    have hx : 0 ≤ max 0 (min x (M.map Prod.fst).sum) := le_max_left _ _
    have hxM : max 0 (min x (M.map Prod.fst).sum) ≤ (M.map Prod.fst).sum :=
      max_le (sum_fst_nonneg M hM) (min_le_right _ _)
    rw [← hnPolygon_max_min M, ← hnPolygon_max_min N, ← h]
    obtain ⟨t, ht⟩ := (isLeast_hnPolygon hN hx (h ▸ hxM)).1
    dsimp only at ht
    rw [← ht]
    exact ((isLeast_hnPolygon hM hx hxM).2 ⟨t, rfl⟩).trans (add_le_add le_rfl (hle t))

namespace RankDegree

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

/-- The ranks of the pieces of a series are nonnegative. -/
theorem fst_nonneg_of_mem_seriesPieces {q : 𝕜 × 𝕜} (hq : q ∈ D.seriesPieces p) : 0 ≤ q.1 := by
  rw [seriesPieces_def] at hq
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hq
  exact sub_nonneg.2 (Nat.cast_le.2 (D.rank_strictMono.monotone
    (p.monotone (Fin.castSucc_le_succ i))))

omit [IsStrictOrderedRing 𝕜] in
/-- The total rank of the pieces of a series is the rank difference of its two ends. -/
@[simp]
theorem sum_fst_seriesPieces (D : RankDegree L 𝕜) (p : LTSeries L) :
    ((D.seriesPieces p).map Prod.fst).sum = (D.rank p.last : 𝕜) - D.rank p.head := by
  rw [seriesPieces_def, Multiset.map_map]
  exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans
    (Fin.sum_univ_succ_sub_castSucc fun i ↦ (D.rank (p i) : 𝕜))

omit [IsStrictOrderedRing 𝕜] in
/-- The excess of the pieces of a series as a sum over its steps. -/
theorem hnExcess_seriesPieces (D : RankDegree L 𝕜) (p : LTSeries L) (t : 𝕜) :
    hnExcess (D.seriesPieces p) t =
      ∑ i : Fin p.length, ((D.rank (p i.succ) : 𝕜) - D.rank (p i.castSucc)) *
        max (D.slope (p i.castSucc) (p i.succ) - t) 0 := by
  rw [hnExcess_def, seriesPieces_def, Multiset.map_map]
  rfl

private theorem rank_sub_mem_Icc (hc : p.head ≤ c) (hc' : c ≤ p.last) :
    0 ≤ (D.rank c : 𝕜) - D.rank p.head ∧
      (D.rank c : 𝕜) - D.rank p.head ≤ ((D.seriesPieces p).map Prod.fst).sum := by
  rw [sum_fst_seriesPieces]
  exact ⟨sub_nonneg.2 (Nat.cast_le.2 (D.rank_strictMono.monotone hc)),
    sub_le_sub_right (Nat.cast_le.2 (D.rank_strictMono.monotone hc')) _⟩

/-- **The Harder–Narasimhan polygon lies above every point.** For a Harder–Narasimhan series `p`
and `c` between its ends, the point `(rank c, degree c)`, measured from the start of `p`, lies on or
below the polygon of the pieces of `p`. -/
theorem IsHNSeries.degree_sub_le_hnPolygon (hp : D.IsHNSeries p) (hc : p.head ≤ c)
    (hc' : c ≤ p.last) :
    D.degree c - D.degree p.head ≤
      hnPolygon (D.seriesPieces p) ((D.rank c : 𝕜) - D.rank p.head) := by
  obtain ⟨h₀, h₁⟩ := rank_sub_mem_Icc (D := D) hc hc'
  obtain ⟨t, ht⟩ := (isLeast_hnPolygon (fun _ ↦ fst_nonneg_of_mem_seriesPieces) h₀ h₁).1
  dsimp only at ht
  have h := degree_sub_sub_le_sum hp.semistable hc hc' t
  rw [← hnExcess_seriesPieces] at h
  linarith

/-- **The Harder–Narasimhan polygon passes through the terms of the series.** -/
theorem IsHNSeries.hnPolygon_rank_sub (hp : D.IsHNSeries p) (j : Fin (p.length + 1)) :
    hnPolygon (D.seriesPieces p) ((D.rank (p j) : 𝕜) - D.rank p.head) =
      D.degree (p j) - D.degree p.head := by
  have hμ := hp.strictAnti_slope.antitone
  obtain ⟨t, hbefore, hafter⟩ : ∃ t : 𝕜,
      (∀ i : Fin p.length, i.castSucc < j → t ≤ D.slope (p i.castSucc) (p i.succ)) ∧
        ∀ i : Fin p.length, j ≤ i.castSucc → D.slope (p i.castSucc) (p i.succ) ≤ t := by
    induction j using Fin.lastCases with
    | last =>
      rcases Nat.eq_zero_or_pos p.length with h | h
      · exact ⟨0, fun i ↦ absurd i.isLt (by omega), fun i ↦ absurd i.isLt (by omega)⟩
      · have hn : p.length - 1 < p.length := by omega
        refine ⟨D.slope (p (Fin.castSucc ⟨_, hn⟩)) (p (Fin.succ ⟨_, hn⟩)),
          fun i _ ↦ hμ (Fin.le_def.2 (by have := i.isLt; simp only; omega)), fun i hi ↦ ?_⟩
        have := i.isLt
        simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc] at hi
        omega
    | cast k =>
      exact ⟨D.slope (p k.castSucc) (p k.succ),
        fun i hi ↦ hμ (Fin.castSucc_lt_castSucc_iff.1 hi).le,
        fun i hi ↦ hμ (Fin.castSucc_le_castSucc_iff.1 hi)⟩
  have hj : p.head ≤ p j := p.monotone (Fin.zero_le j)
  have hj' : p j ≤ p.last := p.monotone (Fin.le_last j)
  refine le_antisymm ?_ (hp.degree_sub_le_hnPolygon hj hj')
  obtain ⟨h₀, h₁⟩ := rank_sub_mem_Icc (D := D) hj hj'
  have h := (isLeast_hnPolygon (fun _ ↦ fst_nonneg_of_mem_seriesPieces) h₀ h₁).2 ⟨t, rfl⟩
  have h' := degree_sub_sub_eq_sum j hbefore hafter
  dsimp only at h
  rw [hnExcess_seriesPieces] at h
  linarith

end RankDegree

end TauCeti
