/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.BirthDeath
public import TauCeti.Combinatorics.ElectricalNetwork.MeanExitTime
public import TauCeti.Combinatorics.ElectricalNetwork.MetastableSet
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Data.Fintype.Fin

/-!
# Two wells separated by a long path

The network `longSaddle m` on the path `0, 1, …, n`, with `n = 2 m`, has unit conductances on the
edges and loops that make the weights `c 0 = n ^ 2`, `c n = n ^ 4`, `c i = 3` for `1 ≤ i ≤ m` and
`c i = 2` for `m < i < n`. As `n → ∞` the wells `0` and `n` become ever more metastable:

* `{0, n}` is a set of metastable points with `a = n ^ 3` and `b = 1 / n`, hence with ratio
  `1 / n ^ 2`. The walk from `0` enters `n` before it returns with probability `1 / n ^ 3`, from `n`
  it enters `0` before it returns with probability `1 / n ^ 5`, and from a vertex `i` between the
  wells it enters one of them before it returns with probability `(1 / i + 1 / (n - i)) / c i`,
  which is at least `4 / (3 n)`.

The mean exit time from `0` is approximately the weight of the valley of `0` divided by the capacity
`cap({0}, {n}) = 1 / n`, but the relative error is much larger than `1 / n ^ 2`. The potential
`P_i(τ_0 < τ_n) = 1 - i / n` is linear, so the vertices between the wells do not divide into two
classes on which it is close to `1` and to `0`:

* `cap({0}, {n}) * E_0 τ_n = n ^ 2 + 11 n / 8 - 5 / 4`, while the valley `{0, …, m}` of `0`, the
  vertices with `P_i(τ_0 < τ_n) ≥ 1 / 2`, has weight `n ^ 2 + 3 n / 2`. The difference is
  `n / 8 + 5 / 4`.
* `n` times the relative error tends to `1 / 8`, so the relative error is not `O(1 / n ^ 2)`.

So being metastable with ratio `ε` does not give the mean exit time up to a relative error `O(ε)`
that is uniform in the size of the network. This is why the ratio `δ` of capacities is a hypothesis
of the two-sided bounds `TauCeti.ElectricalNetwork.le_ofReal_capacity_mul_meanHittingTime` and
`TauCeti.ElectricalNetwork.ofReal_capacity_mul_meanHittingTime_le`. In
`TauCeti.Examples.Combinatorics.ElectricalNetwork.SaddleLimit`, where the number of vertices is
fixed, the relative error does tend to `0` at the rate of the ratio of metastability.

## References

* A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, *Metastability and low lying spectra in
  reversible Markov chains*, Comm. Math. Phys. 228 (2002), 219–255, Definition 1.1 and
  Theorem 3.5, whose error term grows with the number of vertices.
-/

public section

open Filter Finset MeasureTheory SimpleGraph Topology

namespace TauCeti.Examples.ElectricalNetworkLongSaddle

open TauCeti ElectricalNetwork

/-- The path `0, 1, …, 2 m` with unit conductances on its edges and with loops of conductance
`(2 m) ^ 2 - 1` at `0`, `(2 m) ^ 4 - 1` at `2 m` and `1` at `1, …, m`. -/
noncomputable def longSaddle (m : ℕ) : ElectricalNetwork (Fin (2 * m + 1)) where
  cond i j := (pathGraph (2 * m + 1)).unitNetwork.cond i j +
    if i = j then
      if i = 0 then (((2 * m) ^ 2 - 1 : ℕ) : ℝ)
      else if i = Fin.last (2 * m) then (((2 * m) ^ 4 - 1 : ℕ) : ℝ)
      else if (i : ℕ) ≤ m then 1 else 0
    else 0
  symm i j := by
    rw [(pathGraph (2 * m + 1)).unitNetwork.symm]
    by_cases h : i = j
    · rw [h]
    · simp [h, Ne.symm h]
  nonneg i j := add_nonneg ((pathGraph (2 * m + 1)).unitNetwork.nonneg i j) (by positivity)

variable {m : ℕ}

/-- The conductances of `longSaddle m`. -/
theorem longSaddle_cond (m : ℕ) (i j : Fin (2 * m + 1)) :
    (longSaddle m).cond i j = (pathGraph (2 * m + 1)).unitNetwork.cond i j +
      if i = j then
        if i = 0 then (((2 * m) ^ 2 - 1 : ℕ) : ℝ)
        else if i = Fin.last (2 * m) then (((2 * m) ^ 4 - 1 : ℕ) : ℝ)
        else if (i : ℕ) ≤ m then 1 else 0
      else 0 := (rfl)

/-- The graph of `longSaddle m` is the path on `2 m + 1` vertices. -/
@[simp]
theorem graph_longSaddle (m : ℕ) : (longSaddle m).graph = pathGraph (2 * m + 1) := by
  ext i j
  rw [graph_adj, longSaddle_cond]
  by_cases h : i = j
  · simp [h]
  · by_cases hij : (pathGraph (2 * m + 1)).Adj i j <;> simp [h, hij]

/-- The network `longSaddle m` is connected. -/
theorem preconnected_longSaddle (m : ℕ) : (longSaddle m).graph.Preconnected :=
  graph_longSaddle m ▸ preconnected_pathGraph _

/-- **The weights** of `longSaddle m`: `(2 m) ^ 2` at `0`, `(2 m) ^ 4` at `2 m`, and between
them `3` up to `m` and `2` above `m`. -/
theorem weight_longSaddle (m : ℕ) (i : Fin (2 * m + 1)) :
    (longSaddle m).weight i = if (i : ℕ) = 0 then (2 * m : ℝ) ^ 2
      else if (i : ℕ) = 2 * m then (2 * m : ℝ) ^ 4 else if (i : ℕ) ≤ m then 3 else 2 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    simp [weight_eq_sum, longSaddle_cond]
  have h2 : 1 ≤ (2 * m) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h4 : 1 ≤ (2 * m) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hi := i.isLt
  have hdeg : (longSaddle m).weight i = (pathGraph (2 * m + 1)).degree i +
      if (i : ℕ) = 0 then (((2 * m) ^ 2 - 1 : ℕ) : ℝ)
      else if (i : ℕ) = 2 * m then (((2 * m) ^ 4 - 1 : ℕ) : ℝ)
      else if (i : ℕ) ≤ m then 1 else 0 := by
    rw [weight_eq_sum, sum_congr rfl fun j _ => longSaddle_cond m i j, sum_add_distrib,
      ← weight_eq_sum, weight_unitNetwork, sum_ite_eq, ite_eq_left (mem_univ i)]
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  rw [hdeg, degree_pathGraph]
  by_cases h0 : (i : ℕ) = 0
  · simp [h0, hm, Nat.cast_sub h2]
  by_cases h1 : (i : ℕ) = 2 * m
  · simp [h1, hm, hm.ne', Nat.cast_sub h4]
  rw [ite_eq_left (Nat.pos_of_ne_zero h0), ite_eq_left (by omega)]
  simp only [h0, h1, ite_false]
  split_ifs <;> norm_num

/-! ### Potentials and capacities -/

/-- The edges of `longSaddle m` between two vertices `i ≤ j` have total resistance `j - i`. -/
private theorem sum_inv_cond_longSaddle {i j : Fin (2 * m + 1)} (hij : i ≤ j) :
    ∑ k : Fin (2 * m) with i ≤ k.castSucc ∧ k.castSucc < j,
      ((longSaddle m).cond k.castSucc k.succ)⁻¹ = (j : ℝ) - i := by
  have h1 (k : Fin (2 * m)) : (longSaddle m).cond k.castSucc k.succ = 1 := by
    simp [longSaddle_cond, pathGraph_adj, Fin.ext_iff]
  have hcard : #{k : Fin (2 * m) | i ≤ k.castSucc ∧ k.castSucc < j} = (j : ℕ) - i := by
    simpa [filter_le_lt_eq_Ico, j.le_last.not_gt] using
      (Fin.card_filter_univ_castSucc fun k => i ≤ k ∧ k < j).symm
  simp [h1, hcard, Nat.cast_sub (Fin.le_def.1 hij)]

/-- **The equilibrium potential** of the wells `0` and `2 m` is linear along the path. -/
theorem hitBefore_longSaddle (hm : 0 < m) (i : Fin (2 * m + 1)) :
    (longSaddle m).hitBefore {0} {Fin.last (2 * m)} i = 1 - i / (2 * m) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [hitBefore_eq_div_of_graph_eq_pathGraph (graph_longSaddle m) (Fin.zero_le _),
    sum_inv_cond_longSaddle (Fin.zero_le _), max_eq_right (Fin.zero_le i),
    sum_inv_cond_longSaddle i.le_last]
  simp
  field_simp

/-- The capacity between two vertices is the inverse of their distance. -/
private theorem capacity_longSaddle {i j : Fin (2 * m + 1)} (hij : i < j) :
    (longSaddle m).capacity {i} {j} = ((j : ℝ) - i)⁻¹ := by
  rw [capacity_eq_inv_of_graph_eq_pathGraph (graph_longSaddle m) hij (by simp) (by simp),
    sum_inv_cond_longSaddle hij.le]

/-- **The capacity between the wells** is `1 / (2 m)`. -/
theorem capacity_longSaddle_wells (m : ℕ) :
    (longSaddle m).capacity {0} {Fin.last (2 * m)} = 1 / (2 * m) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [weight_longSaddle]
  rw [capacity_longSaddle (Fin.lt_def.2 (by simpa using hm))]
  simp

/-- The capacity between a vertex `i` strictly between the wells and the two wells. -/
theorem capacity_longSaddle_pair {i : Fin (2 * m + 1)} (h0 : 0 < i) (h1 : i < Fin.last (2 * m)) :
    (longSaddle m).capacity {i} {0, Fin.last (2 * m)} = 1 / (i : ℝ) + 1 / (2 * m - i) := by
  rw [insert_eq, capacity_singleton_union_of_graph_le_pathGraph (graph_longSaddle m).le
    (by simpa using h0) (by simpa using h1), capacity_comm (disjoint_singleton.2 h0.ne'),
    capacity_longSaddle h0, capacity_longSaddle h1]
  simp

/-! ### The wells are metastable points -/

/-- From `0` the walk enters `2 m` before it returns with probability `1 / (2 m) ^ 3`. -/
theorem escapeProb_longSaddle_zero (hm : 0 < m) :
    (longSaddle m).escapeProb {0} {Fin.last (2 * m)} 0 = 1 / (2 * m) ^ 3 := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have h := capacity_singleton_left (N := longSaddle m) 0 {Fin.last (2 * m)}
  rw [capacity_longSaddle_wells, weight_longSaddle, coe_singleton] at h
  simp only [Fin.val_zero, ite_true] at h
  rw [eq_div_iff (by positivity)]
  field_simp at h
  linarith

/-- From `2 m` the walk enters `0` before it returns with probability `1 / (2 m) ^ 5`. -/
theorem escapeProb_longSaddle_last (hm : 0 < m) :
    (longSaddle m).escapeProb {Fin.last (2 * m)} {0} (Fin.last (2 * m)) = 1 / (2 * m) ^ 5 := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have h := capacity_singleton_left (N := longSaddle m) (Fin.last (2 * m)) {0}
  rw [capacity_comm (disjoint_singleton.2 (Fin.ext_iff.not.2 (by simpa using hm.ne'))),
    capacity_longSaddle_wells, weight_longSaddle, coe_singleton] at h
  simp only [Fin.val_last, ite_true, show ¬ 2 * m = 0 by omega, ite_false] at h
  rw [eq_div_iff (by positivity)]
  field_simp at h
  linarith

/-- From a vertex `i` strictly between the wells the walk enters one of them before it returns with
probability `(1 / i + 1 / (2 m - i)) / c i`. -/
theorem escapeProb_longSaddle_pair {i : Fin (2 * m + 1)} (h0 : 0 < i) (h1 : i < Fin.last (2 * m)) :
    (longSaddle m).escapeProb {i} {0, Fin.last (2 * m)} i =
      (1 / (i : ℝ) + 1 / (2 * m - i)) / (longSaddle m).weight i := by
  have h0' : 0 < (i : ℕ) := h0
  have h1' : (i : ℕ) < 2 * m := h1
  have hw : (longSaddle m).weight i ≠ 0 := by
    rw [weight_longSaddle, ite_eq_right h0'.ne', ite_eq_right h1'.ne]
    split_ifs <;> norm_num
  have h := capacity_singleton_left (N := longSaddle m) i {0, Fin.last (2 * m)}
  rw [capacity_longSaddle_pair h0 h1, coe_pair] at h
  rw [h, mul_div_cancel_left₀ _ hw]

/-- From every vertex the walk enters one of the wells before it returns with probability at least
`4 / (3 * (2 m))`. -/
theorem le_escapeProb_longSaddle (i : Fin (2 * m + 1)) :
    4 / (3 * (2 * m)) ≤
      (longSaddle m).escapeProb {i} (({0, Fin.last (2 * m)} : Finset (Fin (2 * m + 1))) :
        Set (Fin (2 * m + 1))) i := by
  by_cases hi : i ∈ ({0, Fin.last (2 * m)} : Finset (Fin (2 * m + 1)))
  · rw [escapeProb_eq_one_of_mem (mem_coe.2 hi)]
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [div_le_one (by positivity)]
      linarith
  simp only [mem_insert, mem_singleton, not_or] at hi
  have h0 : 0 < i := Fin.pos_iff_ne_zero.2 hi.1
  have h1 : i < Fin.last (2 * m) := Fin.lt_last_iff_ne_last.2 hi.2
  have h0' : 0 < (i : ℕ) := h0
  have h1' : (i : ℕ) < 2 * m := h1
  have hi0 : (0 : ℝ) < i := by exact_mod_cast h0'
  have hi1 : (0 : ℝ) < 2 * m - i := by
    rw [sub_pos]
    exact_mod_cast h1'
  have hw : (longSaddle m).weight i ≤ 3 := by
    rw [weight_longSaddle, ite_eq_right h0'.ne', ite_eq_right h1'.ne]
    split_ifs <;> norm_num
  have hcap : 4 / (2 * m) ≤ (longSaddle m).weight i *
      (longSaddle m).escapeProb {i} (({0, Fin.last (2 * m)} : Finset (Fin (2 * m + 1))) :
        Set (Fin (2 * m + 1))) i := by
    rw [← capacity_singleton_left, capacity_longSaddle_pair h0 h1,
      div_add_div _ _ hi0.ne' hi1.ne', div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [sq_nonneg ((i : ℝ) - (2 * m - i))]
  have h := hcap.trans (mul_le_mul_of_nonneg_right hw (escapeProb_nonneg _ _ _))
  rw [mul_comm (3 : ℝ), ← div_div, div_le_iff₀ three_pos]
  linarith

/-- **The wells are metastable points** with ratio `1 / (2 m) ^ 2`. -/
theorem isMetastableSet_longSaddle (hm : 0 < m) :
    (longSaddle m).IsMetastableSet {0, Fin.last (2 * m)} (1 / (2 * m) ^ 2) ((2 * m) ^ 3)
      (1 / (2 * m)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨by positivity, by positivity, ?_, ?_, fun z _ => ?_, fun x hx y hy hxy => ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  · refine le_of_eq ?_
    field_simp
  · refine le_trans ?_ (le_escapeProb_longSaddle z)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rw [escapeProb_longSaddle_zero hm, one_div]
    · rw [escapeProb_longSaddle_last hm, one_div]
      gcongr
      · linarith
      · norm_num
    · exact absurd rfl hxy

/-! ### The mean exit time and the weight of the valley -/

/-- The valley of the well `0`: the vertices up to the middle vertex `m`. -/
def valley (m : ℕ) : Finset (Fin (2 * m + 1)) := univ.filter fun i => (i : ℕ) ≤ m

/-- The vertices of the valley of `0` are those up to `m`. -/
@[simp]
theorem mem_valley {i : Fin (2 * m + 1)} : i ∈ valley m ↔ (i : ℕ) ≤ m := by
  simp [valley]

/-- The valley of `0` consists of the vertices from which the walk enters `0` before `2 m` with
probability at least `1 / 2`. -/
theorem mem_valley_iff_half_le_hitBefore (hm : 0 < m) {i : Fin (2 * m + 1)} :
    i ∈ valley m ↔ 1 / 2 ≤ (longSaddle m).hitBefore {0} {Fin.last (2 * m)} i := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  rw [mem_valley, hitBefore_longSaddle hm, le_sub_comm, div_le_iff₀ (by positivity),
    ← Nat.cast_le (α := ℝ)]
  constructor <;> intro h <;> linarith

/-- Sums against the weights of `longSaddle m`, for `m = p + 1`. -/
private theorem sum_weight_mul_longSaddle (p : ℕ) (f : ℕ → ℝ) :
    ∑ i, (longSaddle (p + 1)).weight i * f i =
      (2 * (p + 1) : ℝ) ^ 2 * f 0 + 3 * ∑ k ∈ range (p + 1), f (k + 1) +
        2 * ∑ k ∈ range p, f (p + 2 + k) + (2 * (p + 1) : ℝ) ^ 4 * f (2 * (p + 1)) := by
  -- The vertices are `0`, then `1, …, p + 1`, then `p + 2, …, 2 p + 1`, and `2 p + 2`.
  have hsplit (g : ℕ → ℝ) : ∑ k ∈ range (2 * (p + 1) + 1), g k =
      g 0 + ∑ k ∈ range (p + 1), g (k + 1) + ∑ k ∈ range p, g (p + 2 + k) + g (2 * (p + 1)) := by
    rw [sum_range_succ, show 2 * (p + 1) = 1 + (p + 1) + p by ring, sum_range_add, sum_range_add]
    simp [add_comm, add_left_comm]
  let w (k : ℕ) : ℝ := if k = 0 then (2 * (p + 1 : ℕ)) ^ 2
    else if k = 2 * (p + 1) then (2 * (p + 1 : ℕ)) ^ 4 else if k ≤ p + 1 then 3 else 2
  have h1 : ∀ k ∈ range (p + 1), w (k + 1) = 3 := fun k hk => by
    have := mem_range.1 hk
    simp [w, show k + 1 ≠ 2 * (p + 1) by omega, show k ≤ p by omega]
  have h2 : ∀ k ∈ range p, w (p + 2 + k) = 2 := fun k hk => by
    have := mem_range.1 hk
    simp [w, show p + 2 + k ≠ 2 * (p + 1) by omega, show ¬p + 2 + k ≤ p + 1 by omega]
  calc ∑ i, (longSaddle (p + 1)).weight i * f i
      = ∑ k ∈ range (2 * (p + 1) + 1), w k * f k := by
        simp_rw [weight_longSaddle]
        exact Fin.sum_univ_eq_sum_range (fun k => w k * f k) _
    _ = _ := by
        rw [hsplit, sum_congr rfl fun k hk => congrArg (· * f (k + 1)) (h1 k hk),
          sum_congr rfl fun k hk => congrArg (· * f (p + 2 + k)) (h2 k hk), ← mul_sum, ← mul_sum]
        simp [w]

/-- **The mean exit time** from the well `0`, multiplied by the capacity between the wells. -/
theorem capacity_mul_toReal_meanHittingTime_longSaddle (hm : 0 < m) :
    (longSaddle m).capacity {0} {Fin.last (2 * m)} *
      ((longSaddle m).walk.meanHittingTime (Measure.dirac 0) {Fin.last (2 * m)}).toReal =
        (2 * m) ^ 2 + (11 * m - 5) / 4 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one.2 hm
  have h := capacity_mul_toReal_meanHittingTime (N := longSaddle (p + 1))
    (B := {Fin.last (2 * (p + 1))})
    (fun v => ⟨_, mem_singleton_self _, preconnected_longSaddle _ v _⟩) 0
  rw [coe_singleton] at h
  have hp : (p + 1 : ℝ) ≠ 0 := by positivity
  simp_rw [h, hitBefore_longSaddle hm]
  rw [sum_weight_mul_longSaddle p fun k => 1 - k / (2 * (p + 1 : ℕ)),
    sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div]
  push_cast
  simp only [sum_add_distrib, sum_range_natCast, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- The mean time to cross from the well `0` to the well `2 m`. -/
theorem meanHittingTime_longSaddle (m : ℕ) :
    (longSaddle m).walk.meanHittingTime (Measure.dirac 0) {Fin.last (2 * m)} =
      ENNReal.ofReal (2 * m * ((2 * m) ^ 2 + (11 * m - 5) / 4)) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [ProbabilityTheory.Kernel.meanHittingTime_dirac_of_mem]
  have : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← ENNReal.ofReal_toReal
    ((longSaddle m).meanHittingTime_walk_ne_top (preconnected_longSaddle m) 0 _),
    ← capacity_mul_toReal_meanHittingTime_longSaddle hm, capacity_longSaddle_wells]
  congr 1
  field_simp

/-- **The weight of the valley** of `0` is `(2 m) ^ 2 + 3 m`. -/
theorem sum_weight_longSaddle_valley (m : ℕ) :
    ∑ i ∈ valley m, (longSaddle m).weight i = (2 * m) ^ 2 + 3 * m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [weight_longSaddle, valley]
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one.2 hm
  have h := sum_weight_mul_longSaddle p fun k => if k ≤ p + 1 then 1 else 0
  rw [sum_congr rfl fun k hk => ite_eq_left (by rw [mem_range] at hk; omega),
    sum_eq_zero fun k _ => ite_eq_right (show ¬p + 2 + k ≤ p + 1 by omega)] at h
  simp_rw [mul_boole] at h
  rw [valley, sum_filter, h]
  simp [show ¬2 * (p + 1) ≤ p + 1 by omega]

/-- **The error of the approximation** of `cap({0}, {2 m}) * E_0 τ_{2 m}` by the weight of the
valley of `0` is `(m + 5) / 4`. -/
theorem sum_weight_sub_capacity_mul_meanHittingTime_longSaddle (hm : 0 < m) :
    ∑ i ∈ valley m, (longSaddle m).weight i -
      (longSaddle m).capacity {0} {Fin.last (2 * m)} *
        ((longSaddle m).walk.meanHittingTime (Measure.dirac 0) {Fin.last (2 * m)}).toReal =
      (m + 5) / 4 := by
  rw [sum_weight_longSaddle_valley, capacity_mul_toReal_meanHittingTime_longSaddle hm]
  ring

/-- The relative error of the approximation of `cap({0}, {2 m}) * E_0 τ_{2 m}` by the weight of the
valley of `0`. -/
noncomputable def relativeError (m : ℕ) : ℝ :=
  (∑ i ∈ valley m, (longSaddle m).weight i -
    (longSaddle m).capacity {0} {Fin.last (2 * m)} *
      ((longSaddle m).walk.meanHittingTime (Measure.dirac 0) {Fin.last (2 * m)}).toReal) /
    ∑ i ∈ valley m, (longSaddle m).weight i

/-- The relative error is the difference of the weight of the valley of `0` and
`cap({0}, {2 m}) * E_0 τ_{2 m}`, divided by the weight of the valley. -/
theorem relativeError_def (m : ℕ) :
    relativeError m = (∑ i ∈ valley m, (longSaddle m).weight i -
      (longSaddle m).capacity {0} {Fin.last (2 * m)} *
        ((longSaddle m).walk.meanHittingTime (Measure.dirac 0) {Fin.last (2 * m)}).toReal) /
      ∑ i ∈ valley m, (longSaddle m).weight i := (rfl)

/-- The relative error is `(m + 5) / (4 ((2 m) ^ 2 + 3 m))`. -/
theorem relativeError_eq (m : ℕ) :
    relativeError m = (m + 5) / (4 * ((2 * m) ^ 2 + 3 * m)) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [relativeError, sum_weight_longSaddle_valley]
  rw [relativeError, sum_weight_sub_capacity_mul_meanHittingTime_longSaddle hm,
    sum_weight_longSaddle_valley, div_div]

/-- **The relative error is of order `1 / (2 m)`**: multiplied by the distance `2 m` of the wells,
it tends to `1 / 8`. -/
theorem tendsto_mul_relativeError :
    Tendsto (fun m : ℕ => 2 * m * relativeError m) atTop (𝓝 (1 / 8)) := by
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h : Tendsto (fun m : ℕ => (1 + 5 * (m : ℝ)⁻¹) / (8 + 6 * (m : ℝ)⁻¹)) atTop
      (𝓝 ((1 + 5 * 0) / (8 + 6 * 0))) :=
    ((hinv.const_mul 5).const_add 1).div ((hinv.const_mul 6).const_add 8) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : (0 : ℝ) < m := by exact_mod_cast hm
  rw [relativeError_eq]
  field_simp
  ring

/-- **Metastability alone does not control the error.** The wells of `longSaddle m` are metastable
points with ratio `1 / (2 m) ^ 2` (`isMetastableSet_longSaddle`), but the relative error of the
approximation of `cap({0}, {2 m}) * E_0 τ_{2 m}` by the weight of the valley of `0` is not
`O(1 / (2 m) ^ 2)`. -/
theorem not_isBigO_relativeError :
    ¬relativeError =O[atTop] fun m : ℕ => 1 / (2 * m : ℝ) ^ 2 := by
  intro h
  have h1 : (fun m : ℕ => 2 * m * relativeError m) =O[atTop] fun m : ℕ => (m : ℝ)⁻¹ := by
    refine ((Asymptotics.isBigO_refl (fun m : ℕ => (2 * m : ℝ)) atTop).mul h).trans
      (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (0 : ℝ) < m := by exact_mod_cast hm
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    field_simp
    norm_num
  have h0 := tendsto_nhds_unique tendsto_mul_relativeError
    (h1.trans_tendsto tendsto_inv_atTop_nhds_zero_nat)
  norm_num at h0

/-- **Check: ten steps between the wells.** For `m = 5` the product of capacity and mean exit time
is `225 / 2`, against the weight `115` of the valley. -/
theorem longSaddle_five :
    (longSaddle 5).capacity {0} {Fin.last (2 * 5)} *
      ((longSaddle 5).walk.meanHittingTime (Measure.dirac 0) {Fin.last (2 * 5)}).toReal = 225 / 2 ∧
    ∑ i ∈ valley 5, (longSaddle 5).weight i = 115 := by
  rw [capacity_mul_toReal_meanHittingTime_longSaddle (by norm_num),
    sum_weight_longSaddle_valley]
  norm_num

end TauCeti.Examples.ElectricalNetworkLongSaddle
