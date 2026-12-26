/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.SNumbers.Entropy.Basic
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Carl's inequality

Polynomial decay of the Kolmogorov numbers `dₙ(T)` of a bounded operator passes to its entropy
numbers `eₙ(T)`. For every real exponent `r` there is a constant `C`, depending only on `r` and the
scalar field, such that for every operator `T` between real or complex seminormed spaces and every
`n ≥ 1`,

`max_{1 ≤ k ≤ n} k ^ r * e_k(T) ≤ C * max_{1 ≤ m ≤ n} m ^ r * d_{m-1}(T)`.

Such a comparison needs all the Kolmogorov numbers up to `n`, not just the last one: a nonzero
operator of finite rank into a normed space has `eₙ(T) > 0` for every `n`, while `dₙ(T)` vanishes
from the rank onwards. The inequality is a standard way to bound entropy numbers of embeddings of
function spaces from above, since Kolmogorov numbers can be bounded by exhibiting approximating
subspaces.

The argument is the dyadic one going back to Carl. For `r ≤ 0` the bound `e_k(T) ≤ ‖T‖ = d₀(T)`
suffices. For `r > 0`, choose subspaces `V₀, …, V_J` with `dim V_j < 2 ^ j` that approximate
`T(B_E)` to within `b / 2 ^ (r j)`. A point `T x` differs by at most `b / 2 ^ (r J)` from the
telescoping sum of the increments `u_{j+1} - u_j ∈ V_{j+1} + V_j` of its approximants. Covering the
increments at level `j` at the scale `2 ^ (j - J) b / 2 ^ (r J)` takes `2 ^ O((J - j + 1) 2 ^ j)`
balls, and altogether `2 ^ O(2 ^ J)` balls cover `T(B_E)` at a radius comparable to
`b / 2 ^ (r J)`.

## Main results

* `ContinuousLinearMap.entropyNumber_le_of_kolmogorovNumber_le`: Carl's inequality.
* `ContinuousLinearMap.isBigO_entropyNumber_of_isBigO_kolmogorovNumber`: if `dₙ(T) = O(n ^ (-r))`,
  then `eₙ(T) = O(n ^ (-r))`.

## References

* B. Carl, *Entropy numbers, s-numbers, and eigenvalue problems*, J. Funct. Anal. 41 (1981),
  290–306.
* D. Dung, V. Temlyakov, T. Ullrich, *Hyperbolic Cross Approximation*, Advanced Courses in
  Mathematics, CRM Barcelona, Birkhäuser (2018), Theorem 6.1.5.
-/

public section

open Asymptotics Filter Metric Module Set
open scoped NNReal

namespace ContinuousLinearMap

/-- The dyadic bit count `∑_{i < J} 2 ^ (i + 3) (3 + s (J - i)) ≤ 2 ^ (J + 3) (3 + 2 s)`, in the
form of an induction over the partial sums. -/
private theorem sum_two_pow_mul_le (s : ℕ) {J m l : ℕ} (h : m + l = J) :
    ∑ i ∈ Finset.range m, 2 ^ (i + 3) * (3 + s * (J - i)) ≤ 2 ^ (m + 3) * (3 + s * l + 2 * s) := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show J - m = l + 1 by omega]
    refine (Nat.add_le_add_right (ih (l := l + 1) (by omega)) _).trans_eq ?_
    ring

/-- The number of balls in the dyadic chain: covering a ball of radius `2 b / q ^ i` in dimension
at most `2 ^ (i + 3)` at scale `b / q ^ J * 2 ^ i / 2 ^ J`, for each `i < J`, takes altogether at
most `2 ^ (2 ^ (J + 3) (3 + 2 s))` balls if `2 q ≤ 2 ^ s`. -/
private theorem prod_one_add_div_pow_le {q b : ℝ} (hq : 1 ≤ q) (hb : 0 < b) {s J : ℕ}
    (hs : 2 * q ≤ 2 ^ s) {d : ℕ → ℕ} (hd : ∀ i < J, d i ≤ 2 ^ (i + 3)) :
    ∏ i ∈ Finset.range J, (1 + 2 * (2 * b / q ^ i) / (b / q ^ J * 2 ^ i / 2 ^ J)) ^ d i ≤
      2 ^ (2 ^ (J + 3) * (3 + 2 * s)) := by
  have : 0 < q := one_pos.trans_le hq
  have hfactor (i : ℕ) (hi : i < J) :
      1 + 2 * (2 * b / q ^ i) / (b / q ^ J * 2 ^ i / 2 ^ J) ≤ 2 ^ (3 + s * (J - i)) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hi
    have hratio : 2 * (2 * b / q ^ i) / (b / q ^ (i + l + 1) * 2 ^ i / 2 ^ (i + l + 1)) =
        4 * (2 * q) ^ (l + 1) := by
      rw [mul_pow]
      field_simp
      ring
    rw [hratio, show i + l + 1 - i = l + 1 by omega, pow_add _ 3, pow_mul _ s]
    have h₁ : (2 * q) ^ (l + 1) ≤ ((2 : ℝ) ^ s) ^ (l + 1) := by gcongr
    have h₂ : 1 ≤ (2 * q) ^ (l + 1) := one_le_pow₀ (by linarith)
    linarith
  calc ∏ i ∈ Finset.range J, (1 + 2 * (2 * b / q ^ i) / (b / q ^ J * 2 ^ i / 2 ^ J)) ^ d i
      ≤ ∏ i ∈ Finset.range J, (2 : ℝ) ^ (2 ^ (i + 3) * (3 + s * (J - i))) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
        have hi : i < J := Finset.mem_range.1 hi
        rw [mul_comm (2 ^ (i + 3)), pow_mul]
        exact (pow_le_pow_left₀ (by positivity) (hfactor i hi) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (hd i hi))
    _ ≤ 2 ^ (2 ^ (J + 3) * (3 + 2 * s)) := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ one_le_two (by simpa using sum_two_pow_mul_le s (Nat.add_zero J))

variable {𝕜 : Type*} [RCLike 𝕜]

/-- If `dim Vᵢ < 2 ^ i` for `i ≤ J`, then `V_{i+1} + V_i` has real dimension at most `2 ^ (i + 3)`
for `i < J`. -/
private theorem finrank_real_sup_le {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] {V : ℕ → Submodule 𝕜 F} {J : ℕ}
    (hV : ∀ j ≤ J, Module.rank 𝕜 (V j) ≤ (2 ^ j - 1 : ℕ)) {i : ℕ} (hi : i < J) :
    FiniteDimensional ℝ ((V (i + 1) ⊔ V i).restrictScalars ℝ) ∧
      finrank ℝ ((V (i + 1) ⊔ V i).restrictScalars ℝ) ≤ 2 ^ (i + 3) := by
  have hrank : Module.rank 𝕜 ↥(V (i + 1) ⊔ V i) ≤ (2 ^ (i + 2) : ℕ) := by
    refine (Submodule.rank_add_le_rank_add_rank _ _).trans
      ((add_le_add (hV (i + 1) hi) (hV i hi.le)).trans ?_)
    have : 2 ^ (i + 1) - 1 + (2 ^ i - 1) ≤ 2 ^ (i + 2) := by
      rw [pow_succ, pow_add]
      omega
    exact_mod_cast this
  have : FiniteDimensional 𝕜 ↥(V (i + 1) ⊔ V i) :=
    rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  -- Passing from `𝕜` to `ℝ` at most doubles the dimension.
  refine ⟨FiniteDimensional.trans ℝ 𝕜 ↥(V (i + 1) ⊔ V i),
    (finrank_mul_finrank ℝ 𝕜 ↥(V (i + 1) ⊔ V i)).ge.trans ?_⟩
  refine (Nat.mul_le_mul (RCLike.finrank_le_two 𝕜) (finrank_le_of_rank_le hrank)).trans_eq ?_
  ring

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `d_n(T) < c`, the images under `T` of the points of the closed unit ball have approximants
at distance less than `c` in a common subspace of dimension at most `n`. -/
private theorem exists_approximant {T : E →L[𝕜] F} {n : ℕ} {c : ℝ≥0}
    (h : T.kolmogorovNumber n < c) :
    ∃ (V : Submodule 𝕜 F) (u : E → F), Module.rank 𝕜 V ≤ n ∧
      ∀ x ∈ closedBall (0 : E) 1, u x ∈ V ∧ ‖T x - u x‖ < c := by
  obtain ⟨V, hV, hVT⟩ := exists_nnnorm_mkQL_comp_lt_of_kolmogorovNumber_lt h
  have hu (x : E) (hx : x ∈ closedBall (0 : E) 1) : ∃ y ∈ V, ‖T x - y‖ < c := by
    have hlt : infDist (T x) (V : Set F) < c := by
      rw [← V.norm_mkQL_apply]
      exact ((V.mkQL ∘L T).unit_le_opNorm x (by simpa using hx)).trans_lt (by exact_mod_cast hVT)
    simpa only [SetLike.mem_coe, dist_eq_norm] using (infDist_lt_iff ⟨0, V.zero_mem⟩).1 hlt
  choose! u hu using hu
  exact ⟨V, u, hV, hu⟩

/-- Covering the approximants at the last level of a dyadic chain, by covering the increments
`u (i + 1) x - u i x ∈ V (i + 1) + V i` between consecutive levels. -/
private theorem exists_finset_isCover_approximants {T : E →L[𝕜] F} {q b : ℝ≥0} (hq : 1 ≤ q)
    (hb : 0 < b) {s J : ℕ} (hs : 2 * q ≤ 2 ^ s) {V : ℕ → Submodule 𝕜 F} {u : ℕ → E → F}
    (hV : ∀ j ≤ J, Module.rank 𝕜 (V j) ≤ (2 ^ j - 1 : ℕ))
    (hu : ∀ j ≤ J, ∀ x ∈ closedBall (0 : E) 1, u j x ∈ V j ∧ ‖T x - u j x‖ < (b / q ^ j : ℝ≥0)) :
    ∃ N : Finset F, N.card ≤ 2 ^ (2 ^ (J + 3) * (3 + 2 * s)) ∧
      IsCover (b / q ^ J) (u J '' closedBall 0 1) N := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have : IsScalarTower ℝ 𝕜 F := .restrictScalars ℝ 𝕜 F
  have : 0 < q := one_pos.trans_le hq
  -- The approximants at level `0` vanish.
  have hu₀ (x : E) (hx : x ∈ closedBall (0 : E) 1) : u 0 x = 0 := by
    have hbot : V 0 = ⊥ := Submodule.rank_eq_zero.mp (by simpa using hV 0 J.zero_le)
    simpa [hbot] using (hu 0 J.zero_le x hx).1
  obtain ⟨N, hN, hNcard⟩ := TauCeti.exists_finset_isCover_of_forall_exists_sum
    (s := Finset.range J) (W := fun i ↦ (V (i + 1) ⊔ V i).restrictScalars ℝ)
    (R := fun i ↦ 2 * b / q ^ i) (ε := fun i ↦ b / q ^ J * 2 ^ i / 2 ^ J)
    (A := u J '' closedBall 0 1) (fun i hi ↦ (finrank_real_sup_le hV (Finset.mem_range.1 hi)).1)
    (fun i _ ↦ by positivity) <| by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨fun i ↦ u (i + 1) x - u i x, fun i hi ↦ ?_, by
        rw [Finset.sum_range_sub (fun i ↦ u i x), hu₀ x hx, sub_zero]⟩
      have hi : i < J := Finset.mem_range.1 hi
      obtain ⟨hmem, hlt⟩ := hu i hi.le x hx
      obtain ⟨hmem', hlt'⟩ := hu (i + 1) hi x hx
      refine ⟨sub_mem (Submodule.mem_sup_left hmem') (Submodule.mem_sup_right hmem), ?_⟩
      have hle : b / q ^ (i + 1) ≤ b / q ^ i := by gcongr; exact i.le_succ
      calc ‖u (i + 1) x - u i x‖
          = ‖(T x - u i x) - (T x - u (i + 1) x)‖ := by rw [sub_sub_sub_cancel_left]
        _ ≤ ‖T x - u i x‖ + ‖T x - u (i + 1) x‖ := norm_sub_le _ _
        _ ≤ (b / q ^ i : ℝ≥0) + (b / q ^ i : ℝ≥0) :=
          add_le_add hlt.le (hlt'.le.trans (by exact_mod_cast hle))
        _ = (2 * b / q ^ i : ℝ≥0) := by push_cast; ring
  refine ⟨N, ?_, hN.mono_radius ?_⟩
  · have hreal : (N.card : ℝ) ≤ 2 ^ (2 ^ (J + 3) * (3 + 2 * s)) :=
      hNcard.trans <| by
        push_cast
        exact prod_one_add_div_pow_le (by exact_mod_cast hq) (by exact_mod_cast hb)
          (by exact_mod_cast hs) fun i hi ↦ (finrank_real_sup_le hV hi).2
    exact_mod_cast hreal
  · -- The scales add up to at most `b / q ^ J`.
    simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
    refine mul_le_of_le_one_right zero_le (div_le_one_of_le₀ ?_ zero_le)
    exact_mod_cast (Nat.geomSum_lt (n := J) le_rfl fun i hi ↦ Finset.mem_range.1 hi).le

/-- The dyadic form of Carl's inequality. If `d_{2^j - 1}(T) < b / q ^ j` for `j ≤ J`, where
`q ≥ 1`, then `2 ^ (D 2 ^ J)` balls of radius `2 b / q ^ J` cover `T(B_E)`, for a number `D` that
depends only on `q`. -/
private theorem entropyNumber_two_pow_mul_le (T : E →L[𝕜] F) {q b : ℝ≥0} (hq : 1 ≤ q) (hb : 0 < b)
    {s J : ℕ} (hs : 2 * q ≤ 2 ^ s) (h : ∀ j ≤ J, T.kolmogorovNumber (2 ^ j - 1) < b / q ^ j) :
    T.entropyNumber (2 ^ (J + 3) * (3 + 2 * s)) ≤ 2 * b / q ^ J := by
  choose! V u hV hu using fun j hj ↦ exists_approximant (h j hj)
  obtain ⟨N, hcard, hN⟩ := exists_finset_isCover_approximants hq hb hs hV hu
  refine T.entropyNumber_le_of_subset_biUnion hcard ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hN.subset_iUnion_closedBall ⟨x, hx, rfl⟩)
  refine mem_iUnion₂.2 ⟨y, hy, mem_closedBall.2 ?_⟩
  calc dist (T x) y ≤ dist (T x) (u J x) + dist (u J x) y := dist_triangle _ _ _
    _ ≤ (b / q ^ J : ℝ≥0) + (b / q ^ J : ℝ≥0) :=
      add_le_add (by simpa only [dist_eq_norm] using (hu J le_rfl x hx).2.le) (mem_closedBall.1 hxy)
    _ = (2 * b / q ^ J : ℝ≥0) := by push_cast; ring

/-- A bound `(m + 1) ^ r * d_m(T) ≤ B` at `m = 0` bounds every entropy number by `B`. -/
private theorem entropyNumber_le_of_forall_lt {T : E →L[𝕜] F} {r B : ℝ} {n : ℕ}
    (h : ∀ m < n, ((m + 1 : ℕ) : ℝ) ^ r * T.kolmogorovNumber m ≤ B) (hn : 0 < n) (k : ℕ) :
    (T.entropyNumber k : ℝ) ≤ B := by
  have h₀ := h 0 hn
  simp only [zero_add, Nat.cast_one, Real.one_rpow, one_mul, kolmogorovNumber_zero] at h₀
  exact le_trans (by exact_mod_cast T.entropyNumber_le_nnnorm k) h₀

/-- Carl's inequality for a positive exponent `r` and an index `k ≥ D`, with a strict bound `b` on
the Kolmogorov side. The integer `s` with `2 ^ (r + 1) ≤ 2 ^ s` determines the constant
`D = 8 (3 + 2 s)`. -/
private theorem rpow_mul_entropyNumber_le_of_le {T : E →L[𝕜] F} {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    {s D n k : ℕ} (hs : 2 * (2 : ℝ≥0) ^ r ≤ 2 ^ s) (hD : D = 8 * (3 + 2 * s))
    (h : ∀ m < n, ((m + 1 : ℕ) : ℝ) ^ r * T.kolmogorovNumber m < b) (hkn : k ≤ n) (hkD : D ≤ k) :
    (k : ℝ) ^ r * T.entropyNumber k ≤ 2 * (2 * D) ^ r * b := by
  lift b to ℝ≥0 using hb.le
  have hD₀ : 0 < D := by omega
  -- Take the level `J` with `D 2 ^ J ≤ k < 2 D 2 ^ J`.
  obtain ⟨J, hJ₁, hJ₂⟩ : ∃ J, D * 2 ^ J ≤ k ∧ k < 2 * D * 2 ^ J := by
    refine ⟨Nat.log 2 (k / D), ?_, ?_⟩
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hD₀).1 (Nat.pow_log_le_self 2 (Nat.div_pos hkD hD₀).ne')
    · refine ((Nat.div_lt_iff_lt_mul hD₀).1 (Nat.lt_pow_succ_log_self one_lt_two _)).trans_eq ?_
      rw [Nat.succ_eq_add_one]
      ring
  have hkr : (k : ℝ) ^ r ≤ (2 * D) ^ r * ((2 : ℝ) ^ r) ^ J := by
    rw [Real.rpow_pow_comm zero_le_two, ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    exact_mod_cast hJ₂.le
  have hdyadic := T.entropyNumber_two_pow_mul_le (J := J) (NNReal.one_le_rpow one_le_two hr.le)
    (by exact_mod_cast hb) hs fun j hj ↦ by
      have hjn : 2 ^ j - 1 < n := by
        have h₁ : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right two_pos hj
        have h₂ : 2 ^ J ≤ D * 2 ^ J := Nat.le_mul_of_pos_left _ hD₀
        have h₃ : 0 < 2 ^ j := by positivity
        omega
      have hj' := h _ hjn
      rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
        ← Real.rpow_pow_comm zero_le_two] at hj'
      rw [lt_div_iff₀' (by positivity)]
      exact_mod_cast hj'
  have hindex : 2 ^ (J + 3) * (3 + 2 * s) ≤ k := by
    refine le_trans (le_of_eq ?_) hJ₁
    rw [hD]
    ring
  calc (k : ℝ) ^ r * T.entropyNumber k
      ≤ (2 * D) ^ r * ((2 : ℝ) ^ r) ^ J * (2 * b / ((2 : ℝ) ^ r) ^ J) := by
        gcongr
        exact_mod_cast (T.antitone_entropyNumber hindex).trans hdyadic
    _ = 2 * (2 * D) ^ r * b := by field_simp

/-- **Carl's inequality.** For every real exponent `r` there is a constant `C` such that, for all
bounded operators `T` between seminormed spaces over `ℝ` or `ℂ` and all `n`, a bound
`m ^ r * d_{m-1}(T) ≤ B` for `1 ≤ m ≤ n` implies `k ^ r * e_k(T) ≤ C * B` for `1 ≤ k ≤ n`. Here the
Kolmogorov numbers `d_m(T)` are indexed from `m = 0`, and `e_k(T)` is the entropy number for
`2 ^ k` balls. -/
theorem entropyNumber_le_of_kolmogorovNumber_le.{u, v} (𝕜 : Type*) [RCLike 𝕜] (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Type u) (F : Type v) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
      [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) (n : ℕ) (B : ℝ),
      (∀ m < n, ((m + 1 : ℕ) : ℝ) ^ r * T.kolmogorovNumber m ≤ B) →
      ∀ k : ℕ, 0 < k → k ≤ n → (k : ℝ) ^ r * T.entropyNumber k ≤ C * B := by
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨1, one_pos, fun E F _ _ _ _ T n B h k hk hkn ↦ ?_⟩
    exact mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) hr)
      (entropyNumber_le_of_forall_lt h (hk.trans_le hkn) k) NNReal.zero_le_coe zero_le_one
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (2 * (2 : ℝ≥0) ^ r) one_lt_two
  obtain ⟨D, hD⟩ : ∃ D, D = 8 * (3 + 2 * s) := ⟨_, rfl⟩
  have hD₀ : 0 < D := by omega
  have hC : (0 : ℝ) < 2 * (2 * D) ^ r := by positivity
  refine ⟨2 * (2 * D) ^ r, hC, fun E F _ _ _ _ T n B h k hk hkn ↦ ?_⟩
  have hbound := entropyNumber_le_of_forall_lt h (hk.trans_le hkn) k
  have hB : 0 ≤ B := NNReal.zero_le_coe.trans hbound
  rcases lt_or_ge k D with hkD | hkD
  · -- Below `D` the norm bound suffices.
    calc (k : ℝ) ^ r * T.entropyNumber k ≤ (2 * D) ^ r * B := by
          gcongr
          exact_mod_cast (by omega : k ≤ 2 * D)
      _ ≤ 2 * (2 * D) ^ r * B := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) one_le_two
  · -- From `D` on, apply the dyadic form with every bound larger than `B`.
    refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
    have hBa : B < a / (2 * (2 * D) ^ r) := (lt_div_iff₀' hC).2 ha
    simpa only [mul_div_cancel₀ a hC.ne'] using rpow_mul_entropyNumber_le_of_le hr
      (hB.trans_lt hBa) hs.le hD (fun m hm ↦ (h m hm).trans_lt hBa) hkn hkD

/-- **Polynomial decay of Kolmogorov numbers passes to entropy numbers**: if
`dₙ(T) = O(n ^ (-r))`, then `eₙ(T) = O(n ^ (-r))`. -/
theorem isBigO_entropyNumber_of_isBigO_kolmogorovNumber {T : E →L[𝕜] F} {r : ℝ}
    (h : (fun n ↦ (T.kolmogorovNumber n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-r)) :
    (fun n ↦ (T.entropyNumber n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-r) := by
  obtain ⟨C, -, hC⟩ := entropyNumber_le_of_kolmogorovNumber_le 𝕜 r
  -- Pass from `n ^ (-r)` to `(n + 1) ^ (-r)`, which has no zeros, to bound all indices.
  have hshift : (fun n : ℕ ↦ (n : ℝ) ^ (-r)) =O[atTop] fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-r) := by
    refine (IsEquivalent.rpow (fun n ↦ by positivity) ?_).isBigO
    simp only [Nat.cast_add, Nat.cast_one]
    exact (IsEquivalent.refl.add_isLittleO <|
      (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto tendsto_natCast_atTop_atTop).symm
  obtain ⟨B, hB⟩ := (isBigO_nat_atTop_iff fun n hn ↦
    absurd hn (Real.rpow_pos_of_pos (by positivity) _).ne').1 (h.trans hshift)
  refine .of_bound (C * B) (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hkey := hC E F T k B (fun m _ ↦ ?_) k hk le_rfl
  · rw [Real.norm_of_nonneg NNReal.zero_le_coe, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hk₀.le, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    exact hkey
  · have := hB m
    rwa [Real.norm_of_nonneg NNReal.zero_le_coe, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀' (by positivity)] at this

end ContinuousLinearMap
