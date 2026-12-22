/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.Symmetry
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.PSeries.Tail
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.Probability.RandomSums.Norm.Index
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Unit cotype at a larger exponent from cotype of a symmetric law

Let `ν` be a field-symmetric coefficient law, let `u` be a unit law, and let `1 ≤ q < r < ∞`.
Put `s = 3rq/(r - q)` and assume that `ν` has a finite and nonzero `s`-th moment `‖ξ‖ₛ`.
Then the unit cotype constant at exponent `r` is controlled by the `ν`-cotype constant at
exponent `q`,
`cᵘ(r;r) ≤ 2 ((r + q)/(r - q)) ^ (1/r) ‖ξ‖ₛ cᵛ(q;q)`,
at every length (`TauCeti.TypeCotype.cotypeAt_le_mul_eLpNorm_mul_cotypeAt`) and uniformly
(`TauCeti.TypeCotype.cot_le_mul_eLpNorm_mul_cot`). Thus finite cotype for a symmetric law with
enough moments gives finite unit cotype at every larger exponent, with an explicit constant. For
`r = 2q` the required moment is `s = 6q`.

The proof orders the vectors by decreasing length and applies the `ν`-cotype test to the vectors
`(k + 1) ^ (-b) xₖ`, with `b = (1/q - 1/r)/2`. Contraction with random coefficients
(`MeasureTheory.Measure.lawNorm_smul_le_eLpNorm_mul_lawNorm`) bounds the resulting `ν`-random
norm by the `Lᵠ` norm of `maxₖ |ξₖ| (k + 1) ^ (-b)` times the unit random norm. Since `bs = 3/2`,
that maximum has `Lˢ` norm at most `‖ξ‖ₛ (∑ₖ k ^ (-3/2)) ^ (1/s) ≤ 2 ‖ξ‖ₛ`. Because the lengths
decrease, the weighted `ℓᵠ` bound controls the `k`-th length by a multiple of
`(k + 1) ^ (b - 1/q)`, and summing the `r`-th powers gives the factor `((r + q)/(r - q)) ^ (1/r)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.1.19, pp. 68–69.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

/-- In a decreasing nonnegative tuple whose weighted `ℓᵠ` sum with weights `(k + 1) ^ (-b)` is
`S`, the `k`-th entry is at most `S ^ (1/q) (k + 1) ^ (b - 1/q)`: the `k + 1` largest entries
all dominate it. -/
private theorem le_rpow_inv_mul_rpow_of_antitone {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a)
    (ha₀ : ∀ k, 0 ≤ a k) {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (k : Fin n) :
    a k ≤ (∑ j : Fin n, (((j + 1 : ℕ) : ℝ) ^ (-b) * a j) ^ q) ^ q⁻¹ *
      ((k + 1 : ℕ) : ℝ) ^ (b - q⁻¹) := by
  set S := ∑ j : Fin n, (((j + 1 : ℕ) : ℝ) ^ (-b) * a j) ^ q
  set m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm : 0 < m := by positivity
  have hk₀ := ha₀ k
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ by have := ha₀ j; positivity
  have h₁ : m * (m ^ (-b) * a k) ^ q ≤ S := by
    calc
      m * (m ^ (-b) * a k) ^ q = ∑ _j ∈ Finset.Iic k, (m ^ (-b) * a k) ^ q := by
        rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Iic k, (((j + 1 : ℕ) : ℝ) ^ (-b) * a j) ^ q := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Finset.mem_Iic.mp hj
        refine Real.rpow_le_rpow (by positivity) (mul_le_mul ?_ (ha hjk) hk₀ (by positivity))
          hq.le
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (by simpa [m] using (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_succ hjk))
          (neg_nonpos.2 hb)
      _ ≤ S := Finset.sum_le_univ_sum_of_nonneg fun j ↦ by have := ha₀ j; positivity
  have h₂ : m ^ (-b) * a k ≤ (S / m) ^ q⁻¹ := by
    have h : (m ^ (-b) * a k) ^ q ≤ S / m := by
      rw [le_div_iff₀ hm]
      linarith
    calc
      m ^ (-b) * a k = ((m ^ (-b) * a k) ^ q) ^ q⁻¹ :=
        (Real.rpow_rpow_inv (by positivity) hq.ne').symm
      _ ≤ (S / m) ^ q⁻¹ := Real.rpow_le_rpow (by positivity) h (inv_nonneg.2 hq.le)
  calc
    a k = m ^ b * (m ^ (-b) * a k) := by
      rw [← mul_assoc, ← Real.rpow_add hm, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ m ^ b * (S / m) ^ q⁻¹ := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = S ^ q⁻¹ * m ^ (b - q⁻¹) := by
      rw [Real.div_rpow hS₀ hm.le, Real.rpow_sub hm]
      ring

/-- Summing the `r`-th powers of the bounds of `le_rpow_inv_mul_rpow_of_antitone`: the `ℓʳ`
norm of a decreasing nonnegative tuple is at most its weighted `ℓᵠ` norm times the `ℓʳ` norm of
the powers `(k + 1) ^ (b - 1/q)`. -/
private theorem sum_rpow_rpow_inv_le_of_antitone {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a)
    (ha₀ : ∀ k, 0 ≤ a k) {q r b : ℝ} (hq : 0 < q) (hr : 0 < r) (hb : 0 ≤ b) :
    (∑ k, a k ^ r) ^ r⁻¹ ≤ (∑ k : Fin n, ((k + 1 : ℕ) : ℝ) ^ (r * (b - q⁻¹))) ^ r⁻¹ *
      (∑ k : Fin n, (((k + 1 : ℕ) : ℝ) ^ (-b) * a k) ^ q) ^ q⁻¹ := by
  set S := ∑ k : Fin n, (((k + 1 : ℕ) : ℝ) ^ (-b) * a k) ^ q
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ by have := ha₀ k; positivity
  set T := ∑ k : Fin n, ((k + 1 : ℕ) : ℝ) ^ (r * (b - q⁻¹))
  have hT₀ : 0 ≤ T := Finset.sum_nonneg fun k _ ↦ by positivity
  have hsum : ∑ k, a k ^ r ≤ (S ^ q⁻¹) ^ r * T := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc
      a k ^ r ≤ (S ^ q⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (b - q⁻¹)) ^ r :=
        Real.rpow_le_rpow (ha₀ k) (le_rpow_inv_mul_rpow_of_antitone ha ha₀ hq hb k) hr.le
      _ = (S ^ q⁻¹) ^ r * ((k + 1 : ℕ) : ℝ) ^ (r * (b - q⁻¹)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (Nat.cast_nonneg (k + 1)) (b - q⁻¹) r, mul_comm (b - q⁻¹)]
  calc
    (∑ k, a k ^ r) ^ r⁻¹ ≤ ((S ^ q⁻¹) ^ r * T) ^ r⁻¹ :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ by have := ha₀ k; positivity) hsum
        (inv_nonneg.2 hr.le)
    _ = T ^ r⁻¹ * S ^ q⁻¹ := by
      rw [Real.mul_rpow (by positivity) hT₀, Real.rpow_rpow_inv (by positivity) hr.ne', mul_comm]

/-- The moment exponent `3rq/(r - q)` in real form. -/
private theorem three_mul_mul_div_sub_eq_ofReal {q r : ℝ≥0∞} (hqr : q < r) (hr : r ≠ ∞) :
    3 * r * q / (r - q) =
      ENNReal.ofReal (3 * r.toReal * q.toReal / (r.toReal - q.toReal)) := by
  have hqt : q ≠ ∞ := (hqr.trans_le le_top).ne
  have hrq : 0 < r.toReal - q.toReal := sub_pos.2 ((ENNReal.toReal_lt_toReal hqt hr).2 hqr)
  rw [ENNReal.ofReal_div_of_pos hrq, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hr, ENNReal.ofReal_toReal hqt, ENNReal.ofReal_ofNat]

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν u : Measure 𝕜} [IsProbabilityMeasure ν] [IsProbabilityMeasure u] {q r : ℝ≥0∞} {n : ℕ}

/-- For `1 ≤ q < r < ∞` and `b = (1/q - 1/r)/2`, the `ℓʳ` norm of a tuple of decreasing lengths
is at most `((r + q)/(r - q)) ^ (1/r)` times the `ℓᵠ` norm of the tuple `(k + 1) ^ (-b) xₖ`. -/
private theorem norm_toLp_le_of_antitone (hq : 1 ≤ q) (hqr : q < r) (hr : r ≠ ∞)
    {x : Fin n → E} (hx : Antitone fun k ↦ ‖x k‖) :
    ‖WithLp.toLp r x‖ ≤ ((r.toReal + q.toReal) / (r.toReal - q.toReal)) ^ r.toReal⁻¹ *
      ‖WithLp.toLp q fun k : Fin n ↦
        ((((k + 1 : ℕ) : ℝ) ^ (-((q.toReal⁻¹ - r.toReal⁻¹) / 2)) : ℝ) : 𝕜) • x k‖ := by
  have hqt : q ≠ ∞ := (hqr.trans_le le_top).ne
  have hq₁ : 1 ≤ q.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hqt).2 hq
  have hqr' : q.toReal < r.toReal := (ENNReal.toReal_lt_toReal hqt hr).2 hqr
  rw [PiLp.norm_eq_sum (by linarith), PiLp.norm_eq_sum (by linarith), one_div, one_div]
  set q' := q.toReal
  set r' := r.toReal
  have hr₀ : 0 < r' := by linarith
  set b := (q'⁻¹ - r'⁻¹) / 2 with hb
  have hb₀ : 0 ≤ b := by
    have : r'⁻¹ ≤ q'⁻¹ := inv_anti₀ (by positivity) hqr'.le
    linarith
  have hexp : r' * (b - q'⁻¹) = -((r' + q') / (2 * q')) := by
    rw [hb]
    field_simp
    ring
  have hα : 1 < (r' + q') / (2 * q') := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  -- The sum of the powers `(k + 1) ^ (r (b - 1/q))` is bounded by the `p`-series bound.
  have hT : ∑ k : Fin n, ((k + 1 : ℕ) : ℝ) ^ (r' * (b - q'⁻¹)) ≤ (r' + q') / (r' - q') := by
    rw [hexp, Fin.sum_univ_eq_sum_range (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (-((r' + q') / (2 * q'))))]
    refine (sum_range_natCast_add_one_rpow_neg_le hα n).trans_eq ?_
    rw [div_sub_one (by positivity), div_div_div_cancel_right₀ (by positivity)]
    ring_nf
  refine (sum_rpow_rpow_inv_le_of_antitone hx (fun k ↦ norm_nonneg (x k))
    (zero_lt_one.trans_le hq₁) hr₀ hb₀).trans (mul_le_mul (Real.rpow_le_rpow
      (Finset.sum_nonneg fun k _ ↦ by positivity) hT (inv_nonneg.2 hr₀.le)) (le_of_eq ?_)
      (by positivity) (by positivity))
  simp only [norm_smul, RCLike.norm_ofReal]
  simp only [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- With `bs = 3/2` and `s ≥ 2`, the weights `(k + 1) ^ (-b)` have `ℓˢ` norm at most
`(∑ₖ k ^ (-3/2)) ^ (1/s) ≤ 3 ^ (1/s) ≤ 2`. -/
private theorem norm_toLp_rpow_neg_le_two {s : ℝ≥0∞} {b : ℝ} (hs : 2 ≤ s.toReal)
    (hbs : b * s.toReal = 3 / 2) :
    ‖WithLp.toLp s fun k : Fin n ↦ ((((k + 1 : ℕ) : ℝ) ^ (-b) : ℝ) : 𝕜)‖ ≤ 2 := by
  have hs₀ : 0 < s.toReal := by linarith
  rw [PiLp.norm_eq_sum hs₀]
  have hpow (k : Fin n) : ‖((((k + 1 : ℕ) : ℝ) ^ (-b) : ℝ) : 𝕜)‖ ^ s.toReal =
      ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity), ← Real.rpow_mul (by positivity),
      neg_mul, hbs]
  simp only [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))]
  have h3 := sum_range_natCast_add_one_rpow_neg_le (p := 3 / 2) (by norm_num) n
  calc
    _ ≤ ((2 : ℝ) ^ s.toReal) ^ (1 / s.toReal) := by
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ by positivity) (h3.trans ?_)
        (by positivity)
      calc
        (3 / 2 : ℝ) / (3 / 2 - 1) ≤ 2 ^ (2 : ℝ) := by norm_num
        _ ≤ 2 ^ s.toReal := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
    _ = 2 := by rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hs₀.ne', Real.rpow_one]

/-- The moment exponent `s = 3rq/(r - q)` is at least `3q`. -/
private theorem three_mul_toReal_le_toReal {q r : ℝ≥0∞} (hqr : q < r) (hr : r ≠ ∞) :
    3 * q.toReal ≤ (3 * r * q / (r - q)).toReal := by
  have hqt : q ≠ ∞ := (hqr.trans_le le_top).ne
  have hrq : 0 < r.toReal - q.toReal := sub_pos.2 ((ENNReal.toReal_lt_toReal hqt hr).2 hqr)
  rw [three_mul_mul_div_sub_eq_ofReal hqr hr, ENNReal.toReal_ofReal (by positivity),
    le_div_iff₀ hrq]
  nlinarith [ENNReal.toReal_nonneg (a := q)]

/-- The moment exponent `s = 3rq/(r - q)` is at least `q`. -/
private theorem le_three_mul_mul_div_sub {q r : ℝ≥0∞} (hqr : q < r) (hr : r ≠ ∞) :
    q ≤ 3 * r * q / (r - q) := by
  refine (ENNReal.toReal_le_toReal (hqr.trans_le le_top).ne ?_).1 ?_
  · rw [three_mul_mul_div_sub_eq_ofReal hqr hr]
    exact ENNReal.ofReal_ne_top
  · linarith [three_mul_toReal_le_toReal hqr hr, ENNReal.toReal_nonneg (a := q)]

/-- For `1 ≤ q < r < ∞`, `s = 3rq/(r - q)` and `b = (1/q - 1/r)/2`, the maximum of
`|zₖ| (k + 1) ^ (-b)` over independent `ν`-distributed `zₖ` has `Lᵠ` norm at most `2 ‖ξ‖ₛ`. -/
private theorem eLpNorm_toLp_top_mul_le_two_mul (hq : 1 ≤ q) (hqr : q < r) (hr : r ≠ ∞) :
    eLpNorm (fun z : Fin n → 𝕜 ↦ WithLp.toLp ∞ (z * fun k : Fin n ↦
        ((((k + 1 : ℕ) : ℝ) ^ (-((q.toReal⁻¹ - r.toReal⁻¹) / 2)) : ℝ) : 𝕜))) q
      (Measure.pi fun _ ↦ ν) ≤ eLpNorm id (3 * r * q / (r - q)) ν * 2 := by
  set s := 3 * r * q / (r - q)
  have hqs : q ≤ s := le_three_mul_mul_div_sub hqr hr
  have : Fact (1 ≤ s) := ⟨hq.trans hqs⟩
  set w : Fin n → 𝕜 := fun k ↦
    ((((k + 1 : ℕ) : ℝ) ^ (-((q.toReal⁻¹ - r.toReal⁻¹) / 2)) : ℝ) : 𝕜)
  -- The maximum is bounded by the `ℓˢ` norm, whose `Lˢ` norm is computed coordinatewise.
  have hpt (z : Fin n → 𝕜) : ‖WithLp.toLp ∞ (z * w)‖ ≤ ‖WithLp.toLp s fun k ↦ z k • w k‖ := by
    rw [show z * w = fun k ↦ z k • w k by funext k; simp]
    simpa only [WithLp.ofLp_toLp] using PiLp.norm_toLp_ofLp_le_of_le
      (WithLp.toLp s fun k ↦ z k • w k) (zero_lt_one.trans_le this.out).ne' le_top
  calc
    _ ≤ eLpNorm (fun z : Fin n → 𝕜 ↦ WithLp.toLp s fun k ↦ z k • w k) s
        (Measure.pi fun _ ↦ ν) :=
      (eLpNorm_mono ((PiLp.continuous_toLp ∞ _).comp (by fun_prop)).aestronglyMeasurable
        hpt).trans (eLpNorm_le_eLpNorm_of_exponent_le hqs)
    _ = eLpNorm id s ν * ‖WithLp.toLp s w‖ₑ := eLpNorm_toLp_smul_pi aestronglyMeasurable_id w
    _ ≤ eLpNorm id s ν * 2 := by
      gcongr
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
      have hqt : q ≠ ∞ := (hqr.trans_le le_top).ne
      have hq'₁ : 1 ≤ q.toReal := by
        simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hqt).2 hq
      have hrq : 0 < r.toReal - q.toReal :=
        sub_pos.2 ((ENNReal.toReal_lt_toReal hqt hr).2 hqr)
      refine ENNReal.ofReal_le_ofReal (norm_toLp_rpow_neg_le_two ?_ ?_)
      · linarith [three_mul_toReal_le_toReal hqr hr]
      · have hr₀ : r.toReal ≠ 0 := by linarith
        rw [show s = _ from three_mul_mul_div_sub_eq_ofReal hqr hr,
          ENNReal.toReal_ofReal (by positivity)]
        field_simp

/-- The estimate behind `cotypeAt_le_mul_eLpNorm_mul_cotypeAt`, for a tuple whose lengths
decrease, with a finite `ν`-cotype constant. Apply the `ν`-cotype test to the tuple
`(k + 1) ^ (-b) xₖ` and bound its `ν`-random norm by contraction with random coefficients. -/
private theorem ofReal_norm_toLp_le_of_antitone (hν : SymmetricLaw 𝕜 id ν) (hu : u.IsUnitLaw)
    (hq : 1 ≤ q) (hqr : q < r) (hr : r ≠ ∞) (hmem : MemLp id (3 * r * q / (r - q)) ν)
    (hC : cotypeAt E ν q q n ≠ ∞) {x : Fin n → E} (hx : Antitone fun k ↦ ‖x k‖) :
    ENNReal.ofReal ‖WithLp.toLp r x‖ ≤
      ENNReal.ofReal (2 * ((r.toReal + q.toReal) / (r.toReal - q.toReal)) ^ r.toReal⁻¹) *
        eLpNorm id (3 * r * q / (r - q)) ν * cotypeAt E ν q q n * lawNorm u r x := by
  set w : Fin n → 𝕜 := fun k ↦
    ((((k + 1 : ℕ) : ℝ) ^ (-((q.toReal⁻¹ - r.toReal⁻¹) / 2)) : ℝ) : 𝕜)
  have hqt : q ≠ ∞ := (hqr.trans_le le_top).ne
  have hrq : 0 < r.toReal - q.toReal := sub_pos.2 ((ENNReal.toReal_lt_toReal hqt hr).2 hqr)
  calc
    ENNReal.ofReal ‖WithLp.toLp r x‖ ≤
        ENNReal.ofReal (((r.toReal + q.toReal) / (r.toReal - q.toReal)) ^ r.toReal⁻¹) *
          ENNReal.ofReal ‖WithLp.toLp q (w • x)‖ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (norm_toLp_le_of_antitone hq hqr hr hx)
    _ ≤ ENNReal.ofReal (((r.toReal + q.toReal) / (r.toReal - q.toReal)) ^ r.toReal⁻¹) *
          (cotypeAt E ν q q n * (eLpNorm id (3 * r * q / (r - q)) ν * 2 * lawNorm u r x)) := by
      gcongr
      have hmem' := hmem.mono_exponent (le_three_mul_mul_div_sub hqr hr)
      refine (hmem'.ofReal_norm_toLp_le_cotypeAt_mul hC (w • x)).trans ?_
      gcongr
      exact (lawNorm_smul_le_eLpNorm_mul_lawNorm hν hu.ae_norm_eq_one hu.symmetricLaw hq w x).trans
        (mul_le_mul' (eLpNorm_toLp_top_mul_le_two_mul hq hqr hr) (lawNorm_mono_exponent hqr.le x))
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      ring

/-- **Unit cotype at a larger exponent.** Let `ν` be a field-symmetric coefficient law, `u` a
unit law and `1 ≤ q < r < ∞`. If `ν` has a finite nonzero moment `‖ξ‖ₛ` of order
`s = 3rq/(r - q)`, then at each length the unit cotype constant at exponent `r` satisfies
`cᵘ(r;r) ≤ 2 ((r + q)/(r - q)) ^ (1/r) ‖ξ‖ₛ cᵛ(q;q)`. -/
theorem cotypeAt_le_mul_eLpNorm_mul_cotypeAt (hν : SymmetricLaw 𝕜 id ν) (hu : u.IsUnitLaw)
    (hq : 1 ≤ q) (hqr : q < r) (hr : r ≠ ∞) (hmem : MemLp id (3 * r * q / (r - q)) ν)
    (h₀ : eLpNorm id (3 * r * q / (r - q)) ν ≠ 0) :
    cotypeAt E u r r n ≤ 2 * ((r + q) / (r - q)) ^ r.toReal⁻¹ *
      eLpNorm id (3 * r * q / (r - q)) ν * cotypeAt E ν q q n := by
  have hqt : q ≠ ∞ := (hqr.trans_le le_top).ne
  have hrq : 0 < r.toReal - q.toReal := sub_pos.2 ((ENNReal.toReal_lt_toReal hqt hr).2 hqr)
  -- The constant in real form.
  have hK : 2 * ((r + q) / (r - q)) ^ r.toReal⁻¹ =
      ENNReal.ofReal (2 * ((r.toReal + q.toReal) / (r.toReal - q.toReal)) ^ r.toReal⁻¹) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos hrq, ENNReal.ofReal_add ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hr, ENNReal.ofReal_toReal hqt]
  rw [hK]
  rcases eq_or_ne (cotypeAt E ν q q n) ∞ with hC | hC
  · have hpos : 0 < 2 * ((r.toReal + q.toReal) / (r.toReal - q.toReal)) ^ r.toReal⁻¹ := by
      have : 0 < r.toReal + q.toReal := by
        have := ENNReal.toReal_nonneg (a := q)
        linarith
      positivity
    rw [hC, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 hpos).ne' h₀)]
    exact le_top
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ENNReal.div_le_of_le_mul ?_
  -- Reorder the tuple by decreasing length.
  set σ := Tuple.sortDesc fun k ↦ ‖x k‖
  have h := ofReal_norm_toLp_le_of_antitone hν hu hq hqr hr hmem hC (x := x ∘ σ)
    (Tuple.antitone_sortDesc fun k ↦ ‖x k‖)
  have hr₀ : 0 < r.toReal := (ENNReal.toReal_nonneg (a := q)).trans_lt
    ((ENNReal.toReal_lt_toReal hqt hr).2 hqr)
  have hnorm : ‖WithLp.toLp r (x ∘ σ)‖ = ‖WithLp.toLp r x‖ := by
    rw [PiLp.norm_eq_sum hr₀, PiLp.norm_eq_sum hr₀]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ fun k ↦ ‖x k‖ ^ r.toReal]
  rwa [hnorm, lawNorm_comp_equiv] at h

/-- **Unit cotype at a larger exponent**, uniformly over lengths. Let `ν` be a field-symmetric
coefficient law, `u` a unit law and `1 ≤ q < r < ∞`. If `ν` has a finite nonzero moment `‖ξ‖ₛ`
of order `s = 3rq/(r - q)`, then
`cᵘ(r;r) ≤ 2 ((r + q)/(r - q)) ^ (1/r) ‖ξ‖ₛ cᵛ(q;q)`. -/
theorem cot_le_mul_eLpNorm_mul_cot (hν : SymmetricLaw 𝕜 id ν) (hu : u.IsUnitLaw)
    (hq : 1 ≤ q) (hqr : q < r) (hr : r ≠ ∞) (hmem : MemLp id (3 * r * q / (r - q)) ν)
    (h₀ : eLpNorm id (3 * r * q / (r - q)) ν ≠ 0) :
    cot E u r r ≤ 2 * ((r + q) / (r - q)) ^ r.toReal⁻¹ *
      eLpNorm id (3 * r * q / (r - q)) ν * cot E ν q q := by
  rw [cot_def, cot_def, ENNReal.mul_iSup]
  exact iSup_mono fun n ↦ cotypeAt_le_mul_eLpNorm_mul_cotypeAt hν hu hq hqr hr hmem h₀

end TauCeti.TypeCotype
