/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.RationalDecay.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Algebra.LinearRecurrence.ExponentialPolynomial

/-!
# A geometric lower bound for rational approximation of `e^{-x}` on the half-line

The error `E_{mn}(e^{-x})` of best uniform approximation of `e^{-x}` on `[0, ∞)` by rational
functions of type `(m, n)` is at least `54⁻ⁿ / 2`, whatever the numerator degree `m`. So rational
approximation on the half-line converges at most geometrically in the denominator degree. The
bound `E_{mn}(e^{-x}) ≤ 2⁻ⁿ` of `TauCeti.expDecayError_le_half_pow` shows that this is the true
type of convergence. A bound of this kind, with `1280` in place of `54`, is due to D. J. Newman;
the constant `54` is that of Blatt and Braess.

The bound comes from the integers alone. After the substitution `x ↦ x log 4` one approximates
`4^{-x}` by `p / q` with `deg p < n` and `deg q ≤ n`, and uses the error at `0, 1, …, 2n` only.
Let `E` be the shift `f ↦ f(· + 1)` and `Δ = E - 1` the forward difference. The operator
`(E - 4)ⁿ` annihilates `4^ν p(ν)`, so `(E - 4)ⁿ q` only sees the residual `q(ν) - 4^ν p(ν)`, which
is small. On polynomials `E - 4 = Δ - 3` is invertible, and its inverse halves a common bound of
all the differences at `0`. This bounds `q` at the integers by its own maximum times the error.

## Main results

* `TauCeti.inv_pow_le_of_forall_abs_eval_sub_le`: if `deg p < n`, `deg q ≤ n`, `q ≠ 0` and
  `|4^{-ν} - p(ν) / q(ν)| ≤ ε` at the integers `0 ≤ ν ≤ 2n`, with the denominators cleared, then
  `54⁻ⁿ ≤ ε`.
* `TauCeti.inv_pow_le_expDecayError_pred`: `54⁻ⁿ ≤ E_{n-1,n}(e^{-x})` for `n ≥ 1`.
* `TauCeti.half_mul_inv_pow_le_expDecayError`: `54⁻ⁿ / 2 ≤ E_{mn}(e^{-x})` for all `m`
  and `n`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, §5, (5.20), p. 144, proof pp. 144–145.
-/

public section

open Finset Polynomial fwdDiff

namespace TauCeti

/-! ### The operators `E - a` on sequences -/

/-- The operator `E - a` on real sequences, where `E` is the shift: it sends `f` to
`ν ↦ f (ν + 1) - a * f ν`. For `a = 1` it is the forward difference. -/
private def shiftSub (a : ℝ) : Module.End ℝ (ℕ → ℝ) :=
  LinearMap.funLeft ℝ ℝ Nat.succ - a • 1

private theorem shiftSub_apply (a : ℝ) (f : ℕ → ℝ) (ν : ℕ) :
    shiftSub a f ν = f (ν + 1) - a * f ν := by
  simp [shiftSub, LinearMap.funLeft_apply]

private theorem commute_shiftSub (a b : ℝ) : Commute (shiftSub a) (shiftSub b) :=
  ((Commute.refl _).sub_left ((Commute.one_left _).smul_left a)).sub_right
    ((Commute.one_right _).smul_right b)

/-- The powers of `E - 1` are the iterated forward differences. -/
private theorem shiftSub_one_pow_apply (k : ℕ) (f : ℕ → ℝ) :
    (shiftSub 1 ^ k) f = Δ_[1]^[k] f := by
  rw [pow_apply_eq_iterate]
  congr 1
  ext g ν
  simp [shiftSub_apply, fwdDiff]

/-- Each application of `E - a` multiplies a geometric bound `C bᵛ` by at most `b + a`. -/
private theorem abs_shiftSub_pow_apply_le {a b C : ℝ} (ha : 0 ≤ a) {f : ℕ → ℝ} {N : ℕ}
    (hf : ∀ ν ≤ N, |f ν| ≤ C * b ^ ν) (k : ℕ) {ν : ℕ} (hν : ν + k ≤ N) :
    |(shiftSub a ^ k) f ν| ≤ C * (b + a) ^ k * b ^ ν := by
  induction k generalizing ν with
  | zero => simpa using hf ν hν
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, shiftSub_apply]
    calc _ ≤ |(shiftSub a ^ k) f (ν + 1)| + a * |(shiftSub a ^ k) f ν| := by
          simpa [abs_mul, abs_of_nonneg ha] using
            abs_sub ((shiftSub a ^ k) f (ν + 1)) (a * (shiftSub a ^ k) f ν)
      _ ≤ C * (b + a) ^ k * b ^ (ν + 1) + a * (C * (b + a) ^ k * b ^ ν) := by
          gcongr
          exacts [ih (by omega), ih (by omega)]
      _ = _ := by ring

/-- `E - 4 = Δ - 3` is invertible on sequences annihilated by a power of `Δ`, and its inverse
halves a common bound of the differences at `0`: from `3 Δⁱ f = Δⁱ⁺¹ f - Δⁱ (E - 4) f` the bound
passes from `Δⁱ⁺¹ f` to `Δⁱ f`. -/
private theorem abs_shiftSub_one_pow_apply_zero_le_half {f : ℕ → ℝ} {N : ℕ} {B : ℝ}
    (hf : (shiftSub 1 ^ N) f = 0) (hB : ∀ i, |(shiftSub 1 ^ i) (shiftSub 4 f) 0| ≤ B) (i : ℕ) :
    |(shiftSub 1 ^ i) f 0| ≤ B / 2 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rcases le_total N i with hi | hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, mul_apply_eq_comp, hf, map_zero, Pi.zero_apply, abs_zero]
    positivity
  · induction hi using Nat.decreasingInduction with
    | self => rw [hf, Pi.zero_apply, abs_zero]; positivity
    | of_succ i _ ih =>
      have h : (shiftSub 1 ^ i) (shiftSub 4 f) 0 =
          (shiftSub 1 ^ (i + 1)) f 0 - 3 * (shiftSub 1 ^ i) f 0 := by
        rw [← mul_apply_eq_comp, ((commute_shiftSub 1 4).pow_left i).eq, pow_succ',
          mul_apply_eq_comp, mul_apply_eq_comp, shiftSub_apply, shiftSub_apply]
        ring
      have hi' := hB i
      rw [h, abs_le] at hi'
      rw [abs_le] at ih ⊢
      constructor <;> linarith

/-- Inverting `(E - 4)ᵏ = (Δ - 3)ᵏ` divides a common bound of the differences at `0` by `2ᵏ`. -/
private theorem abs_shiftSub_one_pow_apply_zero_le {f : ℕ → ℝ} {N : ℕ} {B : ℝ}
    (hf : (shiftSub 1 ^ N) f = 0) (k : ℕ)
    (hB : ∀ i, |(shiftSub 1 ^ i) ((shiftSub 4 ^ k) f) 0| ≤ B) (i : ℕ) :
    |(shiftSub 1 ^ i) f 0| ≤ B / 2 ^ k := by
  induction k generalizing f i with
  | zero => simpa using hB i
  | succ k ih =>
    rw [pow_succ, ← div_div]
    refine abs_shiftSub_one_pow_apply_zero_le_half hf (ih ?_ ?_) i
    · rw [← mul_apply_eq_comp, ((commute_shiftSub 1 4).pow_left N).eq, mul_apply_eq_comp,
        hf, map_zero]
    · simpa only [pow_succ, mul_apply_eq_comp] using hB

/-! ### The bound at the integers -/

/-- If `deg p < n`, `deg q ≤ n` and `|q(ν) - 4^ν p(ν)| ≤ C 8^ν` at the integers `0 ≤ ν ≤ 2n`, then
all the forward differences of `q` at `0` are at most `54ⁿ C`. -/
private theorem abs_fwdDiff_iter_eval_natCast_zero_le {n : ℕ} {p q : ℝ[X]} {C : ℝ}
    (hp : p.degree < n) (hq : q.natDegree ≤ n)
    (h : ∀ ν : ℕ, ν ≤ 2 * n → |q.eval (ν : ℝ) - 4 ^ ν * p.eval (ν : ℝ)| ≤ C * 8 ^ ν) (i : ℕ) :
    |Δ_[1]^[i] (fun ν : ℕ ↦ q.eval (ν : ℝ)) 0| ≤ C * 54 ^ n := by
  set f : ℕ → ℝ := fun ν ↦ q.eval (ν : ℝ) with hf
  set g : ℕ → ℝ := fun ν ↦ 4 ^ ν * p.eval (ν : ℝ) with hg
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  -- The differences of `q` of order above `n` vanish.
  have hq0 : ∀ i, n < i → (shiftSub 1 ^ i) f = 0 := fun i hi ↦ by
    rw [shiftSub_one_pow_apply, hf, fwdDiff_iter_eval_natCast_eq_zero_of_natDegree_lt (by omega)]
  -- `(E - 4)ⁿ` annihilates `4^ν p(ν)`.
  have hp0 : (shiftSub 4 ^ n) g = 0 := by
    simpa only [hg, shiftSub, mul_comm, LinearMap.mem_ker] using
      Module.End.mem_genEigenspace_nat.1 (eval_mul_pow_mem_genEigenspace (4 : ℝ) hp)
  -- So `(E - 4)ⁿ q` is bounded through the residual, and so are its differences at `0`.
  have hs : ∀ ν ≤ n, |(shiftSub 4 ^ n) f ν| ≤ C * 12 ^ n * 8 ^ ν := fun ν hν ↦ by
    have := abs_shiftSub_pow_apply_le (a := 4) (f := f - g) (by norm_num) h n (ν := ν) (by omega)
    rw [map_sub, hp0, sub_zero] at this
    norm_num at this
    exact this
  have hd : ∀ i, |(shiftSub 1 ^ i) ((shiftSub 4 ^ n) f) 0| ≤ C * 12 ^ n * 9 ^ n := fun i ↦ by
    rcases le_or_gt i n with hi | hi
    · have := abs_shiftSub_pow_apply_le (a := 1) zero_le_one hs i (ν := 0) (by omega)
      norm_num at this
      exact this.trans (by gcongr; norm_num)
    · rw [← mul_apply_eq_comp, ((commute_shiftSub 1 4).pow_pow i n).eq, mul_apply_eq_comp,
        hq0 i hi, map_zero, Pi.zero_apply, abs_zero]
      positivity
  -- Invert `(E - 4)ⁿ`.
  have := abs_shiftSub_one_pow_apply_zero_le (hq0 (n + 1) n.lt_succ_self) n hd i
  rw [shiftSub_one_pow_apply] at this
  refine this.trans_eq ?_
  rw [mul_assoc, ← mul_pow, mul_div_assoc, ← div_pow]
  norm_num

/-- **Newman's lower bound at the integers**, in the form of Blatt and Braess. If `deg p < n`,
`deg q ≤ n`, `q ≠ 0` and `|q(ν) - 4^ν p(ν)| ≤ ε 4^ν |q(ν)|` at the integers `0 ≤ ν ≤ 2n`, which is
`|4^{-ν} - p(ν) / q(ν)| ≤ ε` where `q(ν) ≠ 0`, then `54⁻ⁿ ≤ ε`. -/
theorem inv_pow_le_of_forall_abs_eval_sub_le {n : ℕ} {p q : ℝ[X]} {ε : ℝ}
    (hp : p.degree < n) (hq : q.natDegree ≤ n) (hq0 : q ≠ 0)
    (h : ∀ ν : ℕ, ν ≤ 2 * n →
      |q.eval (ν : ℝ) - 4 ^ ν * p.eval (ν : ℝ)| ≤ ε * 4 ^ ν * |q.eval (ν : ℝ)|) :
    (1 / 54 : ℝ) ^ n ≤ ε := by
  -- Let `μ` maximise `|q(ν)| / 2^ν` over `0 ≤ ν ≤ 2n`, and let `M` be the maximum.
  obtain ⟨μ, hμ, hmax⟩ := (range (2 * n + 1)).exists_max_image
    (fun ν : ℕ ↦ |q.eval (ν : ℝ)| / 2 ^ ν) ⟨0, by simp⟩
  set M := |q.eval (μ : ℝ)| / 2 ^ μ with hM
  have hle : ∀ ν : ℕ, ν ≤ 2 * n → |q.eval (ν : ℝ)| ≤ M * 2 ^ ν := fun ν hν ↦
    (div_le_iff₀ (by positivity)).1 (hmax ν (mem_range.2 (by omega)))
  -- `q` has at most `n` zeros, so `M > 0`.
  have hMpos : 0 < M := by
    refine (show 0 ≤ M by positivity).lt_of_ne' fun hM0 ↦ hq0 ?_
    refine eq_zero_of_eval_natCast_eq_zero q fun ν hν ↦ ?_
    simpa [hM0] using hle ν (by omega)
  have hμM : |q.eval (μ : ℝ)| = M * 2 ^ μ := by rw [hM]; field_simp
  have hμn : μ ≤ 2 * n := Nat.lt_succ_iff.1 (mem_range.1 hμ)
  have hε : 0 ≤ ε := by
    by_contra! hε
    have := (abs_nonneg _).trans (h μ hμn)
    rw [hμM] at this
    exact this.not_gt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hε (by positivity))
      (by positivity))
  have hbound := abs_add_nsmul_le_two_pow_nsmul_of_abs_fwdDiff_iter_le (n := μ) fun i _ ↦
    abs_fwdDiff_iter_eval_natCast_zero_le (C := ε * M) hp hq (fun ν hν ↦ (h ν hν).trans ?_) i
  · rw [zero_add, nsmul_one, Nat.cast_id, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm,
      hμM, mul_le_mul_iff_left₀ (by positivity)] at hbound
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    exact (mul_le_mul_iff_left₀ hMpos).1 (by linarith)
  · calc ε * 4 ^ ν * |q.eval (ν : ℝ)| ≤ ε * 4 ^ ν * (M * 2 ^ ν) := by gcongr; exact hle ν hν
      _ = ε * M * 8 ^ ν := by
        rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
        ring

/-! ### The bound on the half-line -/

/-- Rational functions of type `(n - 1, n)`, `n ≥ 1`, approximate `e^{-x}` on `[0, ∞)` with an
error of at least `54⁻ⁿ`. For `n = 0` this fails, since `E_{00}(e^{-x}) = 1/2`. -/
theorem inv_pow_le_expDecayError_pred {n : ℕ} (hn : n ≠ 0) :
    (1 / 54 : ℝ) ^ n ≤ expDecayError (n - 1) n := by
  refine le_expDecayError fun ε r hrm hrn hpole hr ↦ ?_
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  -- Rescale by `x ↦ x log 4`, which turns `e^{-x}` into `4^{-x}`.
  refine inv_pow_le_of_forall_abs_eval_sub_le (p := r.num.comp (C (Real.log 4) * X))
    (q := r.denom.comp (C (Real.log 4) * X)) ?_ ?_ ?_ fun ν _ ↦ ?_
  · refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 ?_)
    rw [natDegree_comp, natDegree_C_mul_X _ hlog.ne', mul_one]
    omega
  · rwa [natDegree_comp, natDegree_C_mul_X _ hlog.ne', mul_one]
  · intro h0
    simpa [hpole 0 le_rfl] using congrArg (eval 0) h0
  · have hx : 0 ≤ Real.log 4 * ν := by positivity
    have hexp : Real.exp (-(Real.log 4 * ν)) = (4 ^ ν)⁻¹ := by
      rw [Real.exp_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have hqx := hpole _ hx
    have h := hr _ hx
    rw [hexp] at h
    simp only [eval_comp, eval_mul, eval_C, eval_X]
    calc _ = 4 ^ ν * |r.denom.eval (Real.log 4 * ν)| * |(4 ^ ν)⁻¹ -
          r.num.eval (Real.log 4 * ν) / r.denom.eval (Real.log 4 * ν)| := by
          rw [← abs_of_pos (show (0 : ℝ) < 4 ^ ν by positivity), ← abs_mul, ← abs_mul,
            abs_of_pos (show (0 : ℝ) < 4 ^ ν by positivity)]
          congr 1
          field_simp
      _ ≤ 4 ^ ν * |r.denom.eval (Real.log 4 * ν)| * ε := by gcongr
      _ = _ := by ring

/-- **Newman's geometric lower bound**, with the constant of Blatt and Braess: rational functions
of type `(m, n)` approximate `e^{-x}` on `[0, ∞)` with an error of at least `54⁻ⁿ / 2`, for every
numerator degree `m`. -/
theorem half_mul_inv_pow_le_expDecayError (m n : ℕ) :
    1 / 2 * (1 / 54 : ℝ) ^ n ≤ expDecayError m n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · linarith [inv_pow_le_expDecayError_pred hn, expDecayError_pred_le_two_mul m n]

end TauCeti
