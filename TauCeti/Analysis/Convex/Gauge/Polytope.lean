/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Gauge.Hull
import Mathlib.Analysis.Convex.Combination
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# The gauge of a polytope with a vertex at the origin

Let `v_i`, for `i` in a finite set `s`, be points of a real vector space, and let
`Δ = conv({0} ∪ {v_i})`. On the cone over `Δ`, the gauge of `Δ` is the value of a linear program:
`gauge Δ p` is the least `∑ b_i` over the nonnegative combinations `p = ∑ b_i v_i`. The easy
inequality is `TauCeti.gauge_convexHull_insert_zero_sum_smul_le`, and an optimal combination
restricts to optimal combinations
(`TauCeti.gauge_convexHull_insert_zero_sum_smul_eq_of_le`).

The main result, `TauCeti.exists_dual_apply_eq_gauge_and_sum_smul_eq`, is linear programming
duality with strict complementarity. Every `p` in the cone has an optimal combination `b` and a
linear functional `l`, at most `1` on `Δ`, with `l p = gauge Δ p`, such that `b_i > 0` whenever
`l v_i = 1`. Geometrically, `{l = 1}` cuts out the smallest face of `Δ` over which `p` lies, and
`b` writes `p` as a combination of all the `v_i` on that face, with positive coefficients. This is
what makes the smallest face containing a point of a polytope an exposed face.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, §7.9, for strict
  complementarity in linear programming.
-/

public section

open Finset
open scoped Pointwise

namespace TauCeti

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] {s : Finset ι} {v : ι → E} {b b' : ι → ℝ}

/-- A nonnegative combination `∑ b_i v_i` lies in the dilate by `∑ b_i` of `conv({0} ∪ {v_i})`. -/
theorem sum_smul_mem_smul_convexHull_insert_zero (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, b i • v i ∈ (∑ i ∈ s, b i) • convexHull ℝ (insert 0 (v '' s)) := by
  rcases (sum_nonneg hb).eq_or_lt with h | h
  · rw [← h, sum_eq_zero fun i hi ↦ by
      rw [(sum_eq_zero_iff_of_nonneg hb).1 h.symm i hi, zero_smul]]
    exact ⟨0, subset_convexHull ℝ _ (Set.mem_insert _ _), smul_zero _⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ h.ne', smul_sum]
    simp only [smul_smul]
    refine Convex.sum_mem (convex_convexHull ℝ _)
      (fun i hi ↦ mul_nonneg (inv_nonneg.2 h.le) (hb i hi))
      (by rw [← mul_sum, inv_mul_cancel₀ h.ne']) fun i hi ↦
        subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hi))

/-- A nonnegative combination of the `v_i` lies in the cone over `conv({0} ∪ {v_i})`. -/
theorem sum_smul_mem_hull_convexHull_insert_zero (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, b i • v i ∈ ConvexCone.hull ℝ (convexHull ℝ (insert 0 (v '' s))) := by
  have h0 : (0 : E) ∈ convexHull ℝ (insert 0 (v '' s)) :=
    subset_convexHull ℝ _ (Set.mem_insert _ _)
  obtain ⟨x, hx, hxs⟩ := sum_smul_mem_smul_convexHull_insert_zero (v := v) hb
  rw [← hxs]
  rcases (sum_nonneg hb).eq_or_lt with h | h
  · simpa [← h] using ConvexCone.subset_hull h0
  · exact (ConvexCone.hull ℝ _).smul_mem h (ConvexCone.subset_hull hx)

/-- The gauge of `conv({0} ∪ {v_i})` at a nonnegative combination `∑ b_i v_i` is at most
`∑ b_i`. -/
theorem gauge_convexHull_insert_zero_sum_smul_le (hb : ∀ i ∈ s, 0 ≤ b i) :
    gauge (convexHull ℝ (insert 0 (v '' s))) (∑ i ∈ s, b i • v i) ≤ ∑ i ∈ s, b i :=
  gauge_le_of_mem (sum_nonneg hb) (sum_smul_mem_smul_convexHull_insert_zero hb)

/-- **Part of an optimal combination is optimal.** If the gauge of `conv({0} ∪ {v_i})` at
`∑ b_i v_i` is `∑ b_i`, and `0 ≤ b'_i ≤ b_i`, then the gauge at `∑ b'_i v_i` is `∑ b'_i`. -/
theorem gauge_convexHull_insert_zero_sum_smul_eq_of_le (hb' : ∀ i ∈ s, 0 ≤ b' i)
    (hle : ∀ i ∈ s, b' i ≤ b i)
    (h : gauge (convexHull ℝ (insert 0 (v '' s))) (∑ i ∈ s, b i • v i) = ∑ i ∈ s, b i) :
    gauge (convexHull ℝ (insert 0 (v '' s))) (∑ i ∈ s, b' i • v i) = ∑ i ∈ s, b' i := by
  have hsub : ∀ i ∈ s, 0 ≤ (b - b') i := fun i hi ↦ sub_nonneg.2 (hle i hi)
  have h₁ := gauge_convexHull_insert_zero_sum_smul_le (v := v) hb'
  have h₂ := gauge_convexHull_insert_zero_sum_smul_le (v := v) hsub
  have h₃ := gauge_add_le_of_mem_hull (convex_convexHull ℝ _)
    (sum_smul_mem_hull_convexHull_insert_zero (v := v) hb')
    (sum_smul_mem_hull_convexHull_insert_zero (v := v) hsub)
  rw [← sum_add_distrib] at h₃
  simp only [← add_smul, Pi.sub_apply, add_sub_cancel, h] at h₃
  simp only [Pi.sub_apply, sum_sub_distrib] at h₂
  linarith

/-- The case `0 ≤ c` of `apply_le_mul_gauge_convexHull_insert_zero`, used to prove duality. -/
private theorem apply_le_mul_gauge_of_nonneg (l : Module.Dual ℝ E) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ i ∈ s, l (v i) ≤ c) {p : E}
    (hp : p ∈ ConvexCone.hull ℝ (convexHull ℝ (insert 0 (v '' s)))) :
    l p ≤ c * gauge (convexHull ℝ (insert 0 (v '' s))) p := by
  have hle : ∀ x ∈ convexHull ℝ (insert 0 (v '' s)), l x ≤ c := fun x hx ↦
    convexHull_min (t := {x | l x ≤ c}) (Set.insert_subset_iff.2 ⟨by simpa using hc,
      Set.image_subset_iff.2 fun i hi ↦ hl i hi⟩) (convex_halfSpace_le l.isLinear c) hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r, hr, hr', x, hx, rfl⟩ := exists_lt_of_gauge_lt_of_mem_hull (convex_convexHull ℝ _) hp
    (lt_add_of_pos_right _ (div_pos hε (by linarith : 0 < c + 1)))
  have h₁ : c * (ε / (c + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  calc l (r • x) = r * l x := by rw [map_smul, smul_eq_mul]
    _ ≤ r * c := mul_le_mul_of_nonneg_left (hle x hx) hr.le
    _ = c * r := mul_comm _ _
    _ ≤ c * (gauge _ (r • x) + ε / (c + 1)) := mul_le_mul_of_nonneg_left hr'.le hc
    _ ≤ _ := by rw [mul_add]; gcongr

/-- Tucker's theorem for the vectors `(0, 1)`, `(p, -g)` and `(-v_i, 1)` of `E × ℝ`, written out:
`(l, c)` is the functional, and `x₀`, `t` and the `x_i` are the coefficients of the relation. -/
private theorem exists_dual_and_relation (s : Finset ι) (v : ι → E) (p : E) (g : ℝ) :
    ∃ (l : Module.Dual ℝ E) (c x₀ t : ℝ) (x : ι → ℝ), 0 ≤ c ∧ 0 ≤ x₀ ∧ (∀ i ∈ s, 0 ≤ x i) ∧
      (∀ i ∈ s, l (v i) ≤ c) ∧ c * g ≤ l p ∧ ∑ i ∈ s, x i • v i = t • p ∧
      x₀ + ∑ i ∈ s, x i = t * g ∧ 0 < x₀ + c ∧ 0 < t + (l p - c * g) ∧
      ∀ i ∈ s, 0 < x i + (c - l (v i)) := by
  classical
  let a : Option (Option s) → E × ℝ := fun o ↦
    o.elim (0, 1) fun o' ↦ o'.elim (p, -g) fun i ↦ (-v i, 1)
  obtain ⟨x, y, hx, hsum, hy, hpos⟩ :=
    exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := ℝ) a
  have hya (q : E) (r : ℝ) : y (q, r) = y (q, 0) + y (0, 1) * r := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]
    simp
  have hp : y (a (some none)) = y (p, 0) - y (0, 1) * g := by
    rw [show a (some none) = (p, -g) from rfl, hya, mul_neg, sub_eq_add_neg]
  have hv (i : s) : y (a (some (some i))) = y (0, 1) - y (v i, 0) := by
    rw [show a (some (some i)) = (-v i, 1) from rfl, hya, mul_one,
      show ((-v i, 0) : E × ℝ) = -(v i, 0) by simp, map_neg]
    ring
  obtain ⟨x', hx'⟩ : ∃ x' : ι → ℝ, ∀ i : s, x' i = x (some (some i)) :=
    ⟨fun i ↦ if h : i ∈ s then x (some (some ⟨i, h⟩)) else 0, fun i ↦ dite_eq_left i.property⟩
  rw [Fintype.sum_option, Fintype.sum_option] at hsum
  have h₁ := congrArg Prod.fst hsum
  have h₂ := congrArg Prod.snd hsum
  simp only [a, Option.elim_none, Option.elim_some, Prod.fst_add, Prod.snd_add, Prod.fst_sum,
    Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, smul_zero, zero_add,
    Prod.fst_zero, Prod.snd_zero, smul_neg, sum_neg_distrib] at h₁ h₂
  simp only [← hx'] at h₁ h₂
  rw [sum_coe_sort s fun i ↦ x' i • v i] at h₁
  rw [sum_coe_sort s x'] at h₂
  refine ⟨y ∘ₗ LinearMap.inl ℝ E ℝ, y (0, 1), x none, x (some none), x', hy none, hx none,
    fun i hi ↦ (hx' ⟨i, hi⟩).symm ▸ hx _, fun i hi ↦ ?_, ?_, (add_neg_eq_zero.1 h₁).symm,
    by linarith, hpos none, ?_, fun i hi ↦ ?_⟩
  · exact sub_nonneg.1 (hv ⟨i, hi⟩ ▸ hy (some (some ⟨i, hi⟩)))
  · exact sub_nonneg.1 (hp ▸ hy (some none))
  · exact hp ▸ hpos (some none)
  · exact hx' ⟨i, hi⟩ ▸ hv ⟨i, hi⟩ ▸ hpos (some (some ⟨i, hi⟩))

/-- **Duality with strict complementarity for the gauge of a polytope.** For every point `p` of the
cone over `Δ = conv({0} ∪ {v_i})` there are a linear functional `l`, at most `1` on every `v_i`,
with `l p = gauge Δ p`, and a nonnegative combination `p = ∑ b_i v_i` with `∑ b_i = gauge Δ p`, such
that `b_i > 0` for every `i` with `l v_i = 1`. -/
theorem exists_dual_apply_eq_gauge_and_sum_smul_eq {p : E}
    (hp : p ∈ ConvexCone.hull ℝ (convexHull ℝ (insert 0 (v '' s)))) :
    ∃ (l : Module.Dual ℝ E) (b : ι → ℝ), (∀ i ∈ s, l (v i) ≤ 1) ∧
      l p = gauge (convexHull ℝ (insert 0 (v '' s))) p ∧ (∀ i ∈ s, 0 ≤ b i) ∧
      ∑ i ∈ s, b i • v i = p ∧ ∑ i ∈ s, b i = gauge (convexHull ℝ (insert 0 (v '' s))) p ∧
      ∀ i ∈ s, l (v i) = 1 → 0 < b i := by
  set g := gauge (convexHull ℝ (insert 0 (v '' s))) p with hg
  obtain ⟨l, c, x₀, t, x, hc, hx₀, hx, hl, hgp, hxp, hxg, hpos₀, hpos, hposv⟩ :=
    exists_dual_and_relation s v p g
  have hlp : l p = c * g := (apply_le_mul_gauge_of_nonneg l hc hl hp).antisymm hgp
  -- the functional vanishes at `(p, -g)`, so this vector occurs in the relation
  have ht : 0 < t := by linarith
  have hb : ∀ i ∈ s, 0 ≤ t⁻¹ * x i := fun i hi ↦ mul_nonneg (inv_nonneg.2 ht.le) (hx i hi)
  have hbp : ∑ i ∈ s, (t⁻¹ * x i) • v i = p := by
    simp only [← smul_smul, ← smul_sum]
    rw [hxp, inv_smul_smul₀ ht.ne']
  have hbg : ∑ i ∈ s, t⁻¹ * x i = g - t⁻¹ * x₀ := by
    rw [← mul_sum, eq_sub_iff_add_eq, ← mul_add, add_comm, hxg, inv_mul_cancel_left₀ ht.ne']
  -- the combination is no better than an optimal one, so `(0, 1)` does not occur and `c > 0`
  have hle := gauge_convexHull_insert_zero_sum_smul_le (v := v) hb
  rw [hbp, ← hg, hbg] at hle
  obtain rfl : x₀ = 0 := hx₀.antisymm' <| by
    by_contra! h
    linarith [mul_pos (inv_pos.2 ht) h]
  have hc' : 0 < c := by simpa using hpos₀
  refine ⟨c⁻¹ • l, fun i ↦ t⁻¹ * x i, fun i hi ↦ ?_, ?_, hb, hbp, by simp [hbg], fun i hi h ↦ ?_⟩
  · simpa [inv_mul_le_iff₀ hc'] using hl i hi
  · simp [hlp, hc'.ne']
  · have h1 : l (v i) = c := by simpa [inv_mul_eq_iff_eq_mul₀ hc'.ne'] using h
    have := hposv i hi
    exact mul_pos (inv_pos.2 ht) (by linarith)

/-- A linear functional which is at most `c` at every `v_i` is at most `c * gauge Δ p` at every
point `p` of the cone over `Δ = conv({0} ∪ {v_i})`. -/
theorem apply_le_mul_gauge_convexHull_insert_zero (l : Module.Dual ℝ E) {c : ℝ}
    (hl : ∀ i ∈ s, l (v i) ≤ c) {p : E}
    (hp : p ∈ ConvexCone.hull ℝ (convexHull ℝ (insert 0 (v '' s)))) :
    l p ≤ c * gauge (convexHull ℝ (insert 0 (v '' s))) p := by
  obtain ⟨-, b, -, -, hb, hbp, hbg, -⟩ := exists_dual_apply_eq_gauge_and_sum_smul_eq hp
  rw [← hbg, ← hbp, map_sum, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hl i hi) (hb i hi)

end TauCeti
