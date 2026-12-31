/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Dyadically weighted `ℓ^q` sequences

This file records monotonicity of `Memℓp` for real sequences weighted by powers `2 ^ (s * j)` of
dyadic scales, and a discrete Hardy inequality for the partial sums of such sequences.

## Main declarations

* `Memℓp.two_rpow_mul_mono` and `Memℓp.two_rpow_mul_of_lt`: for a real sequence `a`,
  `(2^{js} aⱼ)ⱼ ∈ ℓ^q` implies `(2^{js'} aⱼ)ⱼ ∈ ℓ^{q'}` when `s' ≤ s` and `q ≤ q'`, or when
  `s' < s` and `q' ≠ 0`; the monotonicity of the Besov scale, both on Euclidean space and on the
  torus, is this statement for `aⱼ = ‖Δⱼ u‖_p`.
* `lp.exists_two_rpow_mul_norm_sum_range_sub_le`: for `s < 0`, if the weighted norms
  `2^{sk} ‖xₖ‖` are bounded by `w ∈ ℓ^q`, then so are the weighted norms `2^{sj} ‖∑_{k < j - N} xₖ‖`
  of the partial sums, by a sequence of norm at most `(2^{-s} - 1)⁻¹ ‖w‖`. For `xₖ = Δₖ u` these are
  the low-frequency cut-offs of an element of a Besov space of negative regularity.
* `lp.exists_two_rpow_mul_norm_tsum_le_of_offDiagonal`: the weighted row sums of a matrix whose
  entries decay like `2^{-N |j - k|}`, `N > |s|`, away from the diagonal lie in `ℓ^q`. This is the
  sequence estimate behind series of functions whose `k`-th term is concentrated, up to such
  tails, on the `k`-th Littlewood–Paley block.
-/

public section

open scoped ENNReal

/-- **Monotonicity of dyadically weighted sequences.** If `(2^{js} aⱼ)ⱼ ∈ ℓ^q` for a real sequence
`a`, then `(2^{js'} aⱼ)ⱼ ∈ ℓ^{q'}` for `s' ≤ s` and `q ≤ q'`. -/
theorem Memℓp.two_rpow_mul_mono {a : ℕ → ℝ} {s s' : ℝ} {q q' : ℝ≥0∞}
    (h : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * a j) q) (hs : s' ≤ s) (hq : q ≤ q') :
    Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s' * j) * a j) q' := by
  refine (h.of_exponent_ge hq).mono' fun j ↦ ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (r := (2 : ℝ) ^ (s' * j)) (by positivity),
    Real.norm_of_nonneg (r := (2 : ℝ) ^ (s * j)) (by positivity)]
  gcongr
  exact one_le_two

/-- **Strict monotonicity of dyadically weighted sequences.** If `(2^{js} aⱼ)ⱼ ∈ ℓ^q` for a real
sequence `a`, then `(2^{js'} aⱼ)ⱼ ∈ ℓ^{q'}` for `s' < s`, every `q` and every `q' ≠ 0`: the
weighted sequence for `s'` decays geometrically. -/
theorem Memℓp.two_rpow_mul_of_lt {a : ℕ → ℝ} {s s' : ℝ} {q q' : ℝ≥0∞}
    (h : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * a j) q) (hs : s' < s) (hq' : q' ≠ 0) :
    Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s' * j) * a j) q' := by
  obtain ⟨C, hC⟩ := memℓp_infty_iff.1 (h.of_exponent_ge le_top)
  refine Memℓp.of_norm_le_geometric (C := C)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hs)) (fun j ↦ ?_) hq'
  have hj : ‖(2 : ℝ) ^ (s * j) * a j‖ ≤ C := hC ⟨j, rfl⟩
  rw [norm_mul, Real.norm_of_nonneg (r := (2 : ℝ) ^ (s * j)) (by positivity)] at hj
  rw [norm_mul, Real.norm_of_nonneg (r := (2 : ℝ) ^ (s' * j)) (by positivity),
    ← Real.rpow_sub_pow_mul_rpow_mul_natCast two_pos s' s j, mul_assoc, mul_comm C]
  exact mul_le_mul_of_nonneg_left hj (by positivity)

/-- **Partial sums at negative regularity.** Let `s < 0` and `w ∈ ℓ^q`. There is `a ∈ ℓ^q` with
`‖a‖ ≤ (2^{-s} - 1)⁻¹ ‖w‖` such that, for every sequence `x` with `2^{sk} ‖xₖ‖ ≤ wₖ`, the partial
sums of `x`, delayed by any `N`, satisfy `2^{sj} ‖∑_{k < j - N} xₖ‖ ≤ aⱼ`. -/
theorem lp.exists_two_rpow_mul_norm_sum_range_sub_le {s : ℝ} (hs : s < 0) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (w : lp (fun _ : ℕ ↦ ℝ) q) :
    ∃ a : lp (fun _ : ℕ ↦ ℝ) q, ‖a‖ ≤ (2 ^ (-s) - 1)⁻¹ * ‖w‖ ∧
      ∀ {V : Type*} [SeminormedAddCommGroup V] {x : ℕ → V},
        (∀ k : ℕ, 2 ^ (s * k) * ‖x k‖ ≤ w k) →
        ∀ N j : ℕ, 2 ^ (s * j) * ‖∑ k ∈ Finset.range (j - N), x k‖ ≤ a j := by
  have hr1 : (2 : ℝ) ^ s < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs
  obtain ⟨a, ha, han⟩ := lp.exists_forall_eq_sum_pow_smul_and_norm_le w (by positivity) hr1
  have hratio : (2 : ℝ) ^ s * (1 - 2 ^ s)⁻¹ = (2 ^ (-s) - 1)⁻¹ := by
    rw [Real.rpow_neg zero_le_two]
    have h1 : (2 : ℝ) ^ s ≠ 0 := by positivity
    have h2 := (sub_pos.2 hr1).ne'
    field_simp
  refine ⟨a, hratio ▸ han, fun {V _ x} hx N j ↦ ?_⟩
  rw [ha j]
  calc 2 ^ (s * j) * ‖∑ k ∈ Finset.range (j - N), x k‖
      ≤ 2 ^ (s * j) * ∑ k ∈ Finset.range j, ‖x k‖ := by
        gcongr
        exact (norm_sum_le _ _).trans <| Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le j N)) fun _ _ _ ↦ norm_nonneg _
    _ ≤ ∑ k ∈ Finset.range j, ((2 : ℝ) ^ s) ^ (j - k) • w k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hexp : (2 : ℝ) ^ (s * j) = (2 ^ s) ^ (j - k) * 2 ^ (s * k) := by
          rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos, ← mul_add]
          congr 2
          exact_mod_cast (Nat.sub_add_cancel (Finset.mem_range.1 hk).le).symm
        rw [hexp, mul_assoc, smul_eq_mul]
        gcongr
        exact hx k

/-- **Moving a dyadic weight across an off-diagonal decay.** If a number `x ≥ 0` attached to the
indices `j` and `k` satisfies `2^{sk} x ≤ K 2^{-N |j - k|} y`, then changing the part `2^{tk}` of
the weight into `2^{tj}` costs at most a factor `2^{|t| |j - k|}`. -/
theorem Real.two_rpow_mul_two_rpow_mul_le {s N K x y : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) {j k : ℕ}
    (h : 2 ^ (s * k) * x ≤ K * (2 : ℝ) ^ (-(N * |(j : ℝ) - k|)) * y) (t : ℝ) :
    2 ^ (t * j) * (2 ^ ((s - t) * k) * x) ≤ K * 2 ^ ((|t| - N) * |(j : ℝ) - k|) * |y| := by
  have ht : t * (j - k) ≤ |t| * |(j : ℝ) - k| := (le_abs_self _).trans_eq (abs_mul _ _)
  calc 2 ^ (t * j) * (2 ^ ((s - t) * k) * x)
      = 2 ^ (t * (j - k)) * (2 ^ (s * k) * x) := by
        rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        ring_nf
    _ ≤ 2 ^ (|t| * |(j : ℝ) - k|) * (K * 2 ^ (-(N * |(j : ℝ) - k|)) * |y|) := by
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two ht)
          (h.trans ?_) (by positivity) (by positivity)
        gcongr
        exact le_abs_self _
    _ = K * 2 ^ ((|t| - N) * |(j : ℝ) - k|) * |y| := by
        rw [show (|t| - N) * |(j : ℝ) - k| = |t| * |(j : ℝ) - k| + -(N * |(j : ℝ) - k|) by ring,
          Real.rpow_add two_pos]
        ring

/-- **Off-diagonal decay in a window.** For indices with `|j - k| ≤ L` the factor `2^{-N |j - k|}`
is at least `2^{-N L}`, so if `2^{sk} y ≤ w`, a bound `x ≤ K y` gives the decay
`2^{sk} x ≤ K 2^{N L} 2^{-N |j - k|} w`. -/
theorem Real.two_rpow_mul_le_of_abs_sub_le {s N K L x y w : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hy : 0 ≤ y) {j k : ℕ} (hjk : |(j : ℝ) - k| ≤ L) (hxy : x ≤ K * y)
    (hyw : 2 ^ (s * k) * y ≤ w) :
    2 ^ (s * k) * x ≤ K * 2 ^ (N * L) * (2 : ℝ) ^ (-(N * |(j : ℝ) - k|)) * w := by
  calc 2 ^ (s * k) * x ≤ 2 ^ (s * k) * (K * y) := by gcongr
    _ = K * 1 * (2 ^ (s * k) * y) := by ring
    _ ≤ K * 2 ^ (N * L + -(N * |(j : ℝ) - k|)) * w := by
        gcongr
        exact Real.one_le_rpow one_le_two (by nlinarith [mul_le_mul_of_nonneg_left hjk hN])
    _ = _ := by rw [Real.rpow_add two_pos, ← mul_assoc]

/-- **Row sums of an almost diagonal matrix.** Let `|s| < N` and let the entries `v j k` of an
infinite matrix in a Banach space satisfy `2^{sk} ‖v j k‖ ≤ K 2^{-N |j - k|} wₖ` for a sequence
`w ∈ ℓ^q`. Then every row is summable, and the weighted row sums `2^{sj} ‖∑ₖ v j k‖` are bounded by
a sequence in `ℓ^q` of norm at most `K ∑_{d ∈ ℤ} r^{|d|} ‖w‖`, where `r = 2^{|s| - N} < 1`. -/
theorem lp.exists_two_rpow_mul_norm_tsum_le_of_offDiagonal {G : Type*} [NormedAddCommGroup G]
    [CompleteSpace G] {s N K : ℝ} (hN : |s| < N) (hK : 0 ≤ K) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : lp (fun _ : ℕ ↦ ℝ) q) {v : ℕ → ℕ → G}
    (hv : ∀ j k : ℕ, 2 ^ (s * k) * ‖v j k‖ ≤ K * (2 : ℝ) ^ (-(N * |(j : ℝ) - k|)) * w k) :
    (∀ j, Summable (v j)) ∧ ∃ a : lp (fun _ : ℕ ↦ ℝ) q,
      (∀ j : ℕ, 2 ^ (s * j) * ‖∑' k, v j k‖ ≤ a j) ∧
        ‖a‖ ≤ K * (∑' d : ℤ, ((2 : ℝ) ^ (|s| - N)) ^ d.natAbs) * ‖w‖ := by
  set r : ℝ := 2 ^ (|s| - N)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hentry (j k : ℕ) :
      ‖(2 : ℝ) ^ (s * j) * ‖v j k‖‖ ≤ K * r ^ ((k : ℤ) - j).natAbs * ‖w k‖ := by
    have hr : r ^ ((k : ℤ) - j).natAbs = (2 : ℝ) ^ ((|s| - N) * |(j : ℝ) - k|) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_natAbs, Int.cast_abs,
        abs_sub_comm, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rw [Real.norm_of_nonneg (by positivity), hr]
    simpa using Real.two_rpow_mul_two_rpow_mul_le hK (norm_nonneg _) (hv j k) s
  obtain ⟨a, ha, han⟩ := lp.exists_hasSum_and_norm_le_of_summable w
    (fun d ↦ by positivity) (TauCeti.summable_pow_natAbs hr0 hr1) hK _ hentry
  have hsum (j : ℕ) : Summable fun k ↦ ‖v j k‖ :=
    (summable_mul_left_iff (by positivity)).1 (ha j).summable
  refine ⟨fun j ↦ (hsum j).of_norm, a, fun j ↦ ?_, han⟩
  rw [← (ha j).tsum_eq, tsum_mul_left]
  gcongr
  exact norm_tsum_le_tsum_norm (hsum j)
