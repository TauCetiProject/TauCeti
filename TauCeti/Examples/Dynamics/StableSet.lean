/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Algebra.GroupWithZero
public import TauCeti.Dynamics.StableSet

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Field.ProdMap
import TauCeti.Analysis.Normed.Group.AddCircle

/-!
# Examples of global stable and unstable sets

* The linear saddle `(u, v) ↦ (2 u, v / 2)` of `ℝ × ℝ`: the stable set of a point is the vertical
  line through it and its unstable set the horizontal line. The orbits in the stable set converge at
  the exact rate `log (1/2)`, so `W^s_{<c}(q)` is the vertical line for `log (1/2) < c ≤ 0` and the
  point `q` for `c ≤ log (1/2)`.
* The map `x ↦ x / (1 + x)` of `[0, ∞)`: every orbit converges to the fixed point `0`, but only that
  of `0` does so exponentially. Without hyperbolicity, the exponential stable set can be smaller
  than the stable set.
* The doubling map `x ↦ 2 • x` of the circle: the stable set of the fixed point `0` consists of the
  points that reach `0` after finitely many steps, the dyadic rationals, and the unstable set of its
  constant backward orbit is the whole circle, although the map is not invertible.
-/

public section

open Filter Function Set
open scoped Topology NNReal

namespace TauCeti.Examples

/-! ### The linear saddle -/

section Saddle

/-- The distance of the iterates of two points of the saddle. -/
private theorem dist_iterate_saddle (n : ℕ) (p q : ℝ × ℝ) :
    dist ((Prod.map (2 * ·) (1 / 2 * ·))^[n] p) ((Prod.map (2 * ·) (1 / 2 * ·))^[n] q) =
      max (2 ^ n * dist p.1 q.1) ((1 / 2) ^ n * dist p.2 q.2) := by
  rw [dist_iterate_prodMap_mul_left]
  norm_num

/-- Points of the saddle whose orbits are asymptotic have the same first coordinate. -/
private theorem fst_eq_of_mem_stableSet_saddle {p q : ℝ × ℝ}
    (h : p ∈ stableSet (Prod.map (2 * ·) (1 / 2 * ·)) q) : p.1 = q.1 := by
  refine dist_le_zero.1 (ge_of_tendsto' (mem_stableSet_iff.1 h) fun n ↦ ?_)
  rw [dist_iterate_saddle]
  exact (le_mul_of_one_le_left dist_nonneg (one_le_pow₀ one_le_two)).trans (le_max_left _ _)

/-- **Check**: for the saddle `(u, v) ↦ (2 u, v / 2)` and `log (1/2) < c ≤ 0`, the points
approaching the orbit of `q` at a rate below `c` form the vertical line through `q`. -/
theorem stableSetRateLT_saddle {c : ℝ} (hc : Real.log (1 / 2) < c) (hc₀ : c ≤ 0) (q : ℝ × ℝ) :
    stableSetRateLT (Prod.map (2 * ·) (1 / 2 * ·)) c q = {p | p.1 = q.1} := by
  refine Subset.antisymm (fun p hp ↦ fst_eq_of_mem_stableSet_saddle
    (stableSetRateLT_subset_stableSet hc₀ hp)) fun p hp ↦ ?_
  refine mem_stableSetRateLT_iff_exists.2 ⟨1 / 2,
    ⟨by norm_num, (Real.log_lt_iff_lt_exp (by norm_num)).1 hc⟩, dist p.2 q.2 + 1, by positivity,
    fun n ↦ ?_⟩
  rw [mem_ofPred_eq] at hp
  rw [dist_iterate_saddle, hp, dist_self, mul_zero, max_eq_right (by positivity), mul_comm]
  gcongr
  linarith

/-- **Check**: the stable set of `q` for the saddle `(u, v) ↦ (2 u, v / 2)` is the vertical line
through `q`. -/
theorem stableSet_saddle (q : ℝ × ℝ) :
    stableSet (Prod.map (2 * ·) (1 / 2 * ·)) q = {p | p.1 = q.1} := by
  refine Subset.antisymm (fun p hp ↦ fst_eq_of_mem_stableSet_saddle hp) ?_
  rw [← stableSetRateLT_saddle (Real.log_neg (by norm_num) (by norm_num)) le_rfl]
  exact stableSetRateLT_subset_stableSet le_rfl

/-- **Check**: the orbits of the saddle `(u, v) ↦ (2 u, v / 2)` approach each other at best at the
rate `log (1/2)`: for `c ≤ log (1/2)`, only `q` itself lies in `W^s_{<c}(q)`. -/
theorem stableSetRateLT_saddle_of_le {c : ℝ} (hc : c ≤ Real.log (1 / 2)) (q : ℝ × ℝ) :
    stableSetRateLT (Prod.map (2 * ·) (1 / 2 * ·)) c q = {q} := by
  refine Subset.antisymm (fun p hp ↦ ?_) (singleton_subset_iff.2 mem_stableSetRateLT_self)
  have h₁ : p.1 = q.1 := fst_eq_of_mem_stableSet_saddle (stableSetRateLT_subset_stableSet
    (hc.trans (Real.log_nonpos (by norm_num) (by norm_num))) hp)
  obtain ⟨ρ, ⟨hρ₀, hρ⟩, C, -, h⟩ := mem_stableSetRateLT_iff_exists.1 hp
  have hρ' : ρ < 1 / 2 := hρ.trans_le ((Real.le_log_iff_exp_le (by norm_num)).1 hc)
  -- `(1/2)^n d ≤ C ρ^n` for all `n`, with `2 ρ < 1`, forces `d = 0`
  have hle (n : ℕ) : dist p.2 q.2 ≤ C * (2 * ρ) ^ n := by
    have := (le_max_right _ _).trans ((dist_iterate_saddle n p q).symm.trans_le (h n))
    calc dist p.2 q.2 = 2 ^ n * ((1 / 2) ^ n * dist p.2 q.2) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ 2 ^ n * (C * ρ ^ n) := by gcongr
      _ = C * (2 * ρ) ^ n := by rw [mul_pow]; ring
  have hlim : Tendsto (fun n : ℕ ↦ C * (2 * ρ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 2 * ρ)
      (by linarith)).const_mul C
  exact Prod.ext h₁ (dist_le_zero.1 (ge_of_tendsto' hlim hle))

/-- **Check**: the unstable set of `q` for the saddle `(u, v) ↦ (2 u, v / 2)` is the horizontal line
through `q`. -/
theorem unstableSet_saddle (q : ℝ × ℝ) :
    ((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).prodCongr
      (Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num))).unstableSet q = {p | p.2 = q.2} := by
  have hsymm : ⇑((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).prodCongr
      (Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num))).symm =
        Prod.map ((2 : ℝ)⁻¹ * ·) ((1 / 2 : ℝ)⁻¹ * ·) := by
    rw [Homeomorph.prodCongr_symm, Homeomorph.coe_prodCongr, Homeomorph.mulLeft₀_symm_apply,
      Homeomorph.mulLeft₀_symm_apply]
  have hdist (n : ℕ) (p : ℝ × ℝ) : dist ((Prod.map ((2 : ℝ)⁻¹ * ·) ((1 / 2 : ℝ)⁻¹ * ·))^[n] p)
      ((Prod.map ((2 : ℝ)⁻¹ * ·) ((1 / 2 : ℝ)⁻¹ * ·))^[n] q) =
        max ((1 / 2) ^ n * dist p.1 q.1) (2 ^ n * dist p.2 q.2) := by
    rw [dist_iterate_prodMap_mul_left]
    norm_num
  ext p
  rw [Homeomorph.mem_unstableSet_iff, hsymm]
  simp only [hdist, mem_ofPred_eq]
  refine ⟨fun h ↦ dist_le_zero.1 (ge_of_tendsto' h fun n ↦ ?_), fun h ↦ ?_⟩
  · exact (le_mul_of_one_le_left dist_nonneg (one_le_pow₀ one_le_two)).trans (le_max_right _ _)
  · have (n : ℕ) : max ((1 / 2) ^ n * dist p.1 q.1) (2 ^ n * dist p.2 q.2) =
        (1 / 2) ^ n * dist p.1 q.1 := by
      rw [h, dist_self, mul_zero, max_eq_left (by positivity)]
    simp only [this]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (dist p.1 q.1)

end Saddle

/-! ### A fixed point attracting at a subexponential rate -/

section Parabolic

/-- The iterates of `x ↦ x / (1 + x)` on `[0, ∞)`. -/
theorem iterate_div_one_add (n : ℕ) (x : ℝ≥0) :
    (fun x : ℝ≥0 ↦ x / (1 + x))^[n] x = x / (1 + n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    push_cast
    field_simp
    ring

/-- The distance to `0` of the iterates of `x ↦ x / (1 + x)`. -/
private theorem dist_iterate_div_one_add (n : ℕ) (x : ℝ≥0) :
    dist ((fun x : ℝ≥0 ↦ x / (1 + x))^[n] x) ((fun x : ℝ≥0 ↦ x / (1 + x))^[n] 0) =
      x / (1 + n * x) := by
  rw [iterate_div_one_add, iterate_div_one_add, zero_div, NNReal.dist_eq]
  push_cast
  rw [sub_zero, abs_of_nonneg (by positivity)]

/-- **Check**: every orbit of `x ↦ x / (1 + x)` on `[0, ∞)` converges to `0`. -/
theorem stableSet_div_one_add : stableSet (fun x : ℝ≥0 ↦ x / (1 + x)) 0 = univ := by
  refine eq_univ_of_forall fun x ↦ mem_stableSet_iff.2 ?_
  simp only [dist_iterate_div_one_add]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx))))

/-- **Check**: no orbit of `x ↦ x / (1 + x)` on `[0, ∞)`, except that of `0`, converges to `0`
exponentially. -/
theorem stableSetRateLT_div_one_add : stableSetRateLT (fun x : ℝ≥0 ↦ x / (1 + x)) 0 0 = {0} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 mem_stableSetRateLT_self)
  obtain ⟨ρ, ⟨hρ₀, hρ⟩, C, -, h⟩ := mem_stableSetRateLT_iff_exists.1 hx
  rw [Real.exp_zero] at hρ
  have hle (n : ℕ) : (x : ℝ) ≤ C * (ρ ^ n + n * ρ ^ n * x) := by
    have := (dist_iterate_div_one_add n x).symm.trans_le (h n)
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ C * (ρ ^ n + n * ρ ^ n * x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ).add
      ((tendsto_self_mul_const_pow_of_lt_one hρ₀.le hρ).mul_const (x : ℝ))).const_mul C
  exact NNReal.coe_eq_zero.1 ((ge_of_tendsto' hlim hle).antisymm x.coe_nonneg)

end Parabolic

/-! ### The doubling map -/

section Doubling

/-- **Check**: the stable set of the fixed point `0` of the doubling map of the circle consists of
the points that some iterate of the map sends to `0`. -/
theorem stableSet_two_nsmul :
    stableSet (fun x : UnitAddCircle ↦ 2 • x) 0 = {x | ∃ n : ℕ, 2 ^ n • x = 0} := by
  have hdist (n : ℕ) (x : UnitAddCircle) :
      dist ((fun x : UnitAddCircle ↦ 2 • x)^[n] x) ((fun x : UnitAddCircle ↦ 2 • x)^[n] 0) =
        ‖2 ^ n • x‖ := by
    simp only [smul_iterate, smul_zero, dist_zero_right]
  ext x
  rw [mem_stableSet_iff]
  simp only [hdist, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨N, hN⟩ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4))
    -- the norm doubles as long as it is below `1/4`, which from time `N` on is always
    have hpow (k : ℕ) : ‖2 ^ (N + k) • x‖ = 2 ^ k * ‖2 ^ N • x‖ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, pow_succ, mul_nsmul, AddCircle.norm_nsmul_of_mul_norm_le, ih]
        · push_cast; ring
        · have := hN (N + k) (Nat.le_add_right N k)
          norm_num
          linarith
    refine ⟨N, norm_le_zero_iff.1 (ge_of_tendsto' ((tendsto_add_atTop_iff_nat N).2 h) fun k ↦ ?_)⟩
    rw [add_comm k N, hpow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)
  · refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [pow_add, mul_nsmul, hN, smul_zero, norm_zero]

/-- **Check**: every point of the circle has a backward orbit of the doubling map converging to `0`:
the unstable set of the constant backward orbit `0` is the whole circle. -/
theorem unstableSetOfBackwardOrbit_two_nsmul :
    unstableSetOfBackwardOrbit (fun x : UnitAddCircle ↦ 2 • x) (fun _ ↦ 0) = univ := by
  refine eq_univ_of_forall fun x ↦ mem_unstableSetOfBackwardOrbit_iff.2 ?_
  choose half hhalf hnorm using fun y : UnitAddCircle ↦
    AddCircle.exists_nsmul_eq_and_norm_eq_div y two_ne_zero
  have hdist (n : ℕ) : ‖half^[n] x‖ = ‖x‖ * (1 / 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', hnorm, ih]; push_cast; ring
  refine ⟨fun n ↦ half^[n] x, mem_naturalExtensionHistories.2 fun n ↦ ?_, rfl, ?_⟩
  · simp only [iterate_succ_apply', hhalf]
  · simp only [dist_zero_right, hdist]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ‖x‖

end Doubling

end TauCeti.Examples
