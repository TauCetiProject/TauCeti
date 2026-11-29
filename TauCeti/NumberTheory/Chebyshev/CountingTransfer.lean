/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.NumberTheory.Chebyshev.ResidueClass
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog
import TauCeti.Analysis.SpecialFunctions.LogIntegral.AbelWeight
import TauCeti.NumberTheory.PrimeCounting

/-!
# Transferring Chebyshev estimates to prime counts in progressions

Partial summation sends the main term `d * t - c * t ^ β / β` for the von Mangoldt sum to
`d * Li t - c * Li (t ^ β)` for the prime count. A relative error on a cutoff interval retains
this main term, with a separate lower endpoint contribution and an additive prime-power error.
In particular the cancellation between the two main terms need not be estimated separately.

The partial-summation argument is the progression version of Mathlib's
`Chebyshev.primeCounting_eq_theta_div_log_add_integral`. For its application to Linnik's range,
see Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 18.
-/

public section

open Finset MeasureTheory Real
open scoped Chebyshev ArithmeticFunction.vonMangoldt

namespace Chebyshev

/-- The proper prime powers in one progression carry at most the total proper prime-power mass. -/
theorem psiAP_sub_thetaAP_le_psi_sub_theta (q : ℕ) (r : ZMod q) (x : ℝ) :
    psiAP q r x - thetaAP q r x ≤ ψ x - θ x := by
  let s := (Ioc 0 ⌊x⌋₊).filter fun n : ℕ ↦ (n : ZMod q) = r
  have hθ : thetaAP q r x = ∑ n ∈ s.filter Nat.Prime, Λ n := by
    rw [thetaAP_def, Nat.primesLE_eq_filter_Ioc_zero, filter_comm]
    exact sum_congr rfl fun p hp ↦
      (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
  have hsplit := sum_filter_add_sum_filter_not s Nat.Prime (fun n ↦ Λ n)
  rw [← hθ, ← psiAP_def] at hsplit
  rw [psi_sub_theta_eq_sum_not_prime]
  refine (sub_le_iff_le_add.mpr ?_)
  rw [← hsplit, add_comm]
  exact add_le_add_left (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter (fun n : ℕ ↦ ¬n.Prime) (filter_subset _ _))
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) _

/-- Partial summation of the log-weighted primes in a progression on `(a, b]`. -/
theorem primeCountAP_sub_eq_thetaAP_div_log_sub_add_integral (q : ℕ) (r : ZMod q) {a b : ℝ}
    (ha : 1 < a) (hab : a ≤ b) :
    (primeCountAP q r b : ℝ) - primeCountAP q r a =
      thetaAP q r b / log b - thetaAP q r a / log a +
        ∫ t in a..b, thetaAP q r t / (t * log t ^ 2) := by
  let P (n : ℕ) := n.Prime ∧ (n : ZMod q) = r
  let c (n : ℕ) : ℝ := if P n then log n else 0
  have hθ t : ∑ n ∈ Icc 0 ⌊t⌋₊, c n = thetaAP q r t := by
    simp only [thetaAP_def, Nat.primesLE_eq_filter_Icc_zero, filter_filter, c, P, sum_filter]
  have hπ t : ∑ n ∈ Icc 0 ⌊t⌋₊, (log (n : ℝ))⁻¹ * c n = (primeCountAP q r t : ℝ) := by
    rw [primeCountAP_def, Nat.primesLE_eq_filter_Icc_zero, filter_filter, card_eq_sum_ones,
      Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases hn : P n
    · have hln : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hn.1.one_lt)).ne'
      simp [c, P, hn.1, hn.2, hln]
    · simp [c, P, hn]
  have hderiv t (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun u : ℝ ↦ (log u)⁻¹) (-t⁻¹ / log t ^ 2) t := by
    have ht₁ := ha.trans_le ht.1
    exact hasDerivAt_inv_log (by linarith) ht₁.ne' (by linarith)
  have hcont : ContinuousOn (deriv fun t : ℝ ↦ (log t)⁻¹) (Set.Icc a b) := by
    rw [deriv_inv_log]
    intro t ht
    have ht₁ := ha.trans_le ht.1
    have ht₀ : t ≠ 0 := by linarith
    have htlog : log t ^ 2 ≠ 0 := pow_ne_zero _ (log_pos ht₁).ne'
    exact (by fun_prop : ContinuousAt (fun u : ℝ ↦ -u⁻¹ / log u ^ 2) t).continuousWithinAt
  have h := sum_mul_eq_sub_sub_integral_mul c (by linarith) hab
    (fun t ht ↦ (hderiv t ht).differentiableAt) hcont.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at h
  simp_rw [hθ] at h
  have hsplit := sum_Ioc_consecutive (fun n : ℕ ↦ (log (n : ℝ))⁻¹ * c n)
    (Nat.zero_le ⌊a⌋₊) (Nat.floor_mono hab)
  have hπ' t : ∑ n ∈ Ioc 0 ⌊t⌋₊, (log (n : ℝ))⁻¹ * c n = (primeCountAP q r t : ℝ) := by
    rw [← hπ, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le ⌊t⌋₊)]
    simp
  rw [hπ', hπ'] at hsplit
  rw [eq_sub_of_add_eq' hsplit] at h
  have hint : (∫ t in a..b, deriv (fun u : ℝ ↦ (log u)⁻¹) t * thetaAP q r t) =
      -(∫ t in a..b, thetaAP q r t / (t * log t ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [deriv_inv_log_apply, neg_mul, div_eq_mul_inv, mul_inv_rev]
      ring
  rw [hint] at h
  simpa only [div_eq_mul_inv, mul_comm, sub_neg_eq_add] using h

open TauCeti.Real (logIntegral intervalIntegrable_div_mul_log_sq integral_rpow_div_mul_log_sq_eq
  integral_inv_mul_log_sq_eq)

/-- The exceptional main term is interval integrable to the right of `1`. -/
private theorem intervalIntegrable_counting_main {a b β : ℝ} (d c : ℝ) (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ d * t - c * (t ^ β / β)) volume a b := by
  have hp : ContinuousOn (fun t : ℝ ↦ t ^ β) (Set.uIcc a b) :=
    continuousOn_id.rpow_const (p := β) fun t ht ↦ Or.inl <|
      (Set.ordConnected_Ioi.uIcc_subset (zero_lt_one.trans ha) (zero_lt_one.trans hb) ht).ne'
  have hc := (continuous_id.const_mul d).continuousOn.sub ((hp.div_const β).const_mul c)
  exact hc.intervalIntegrable

/-- Integration of the power-corrected main term against the partial-summation weight. -/
private theorem integral_counting_main_eq {a b β : ℝ} (d c : ℝ) (ha : 1 < a) (hb : 1 < b)
    (hβ : 0 ≤ β) :
    let M (t : ℝ) := d * t - c * (t ^ β / β)
    let L (t : ℝ) := d * logIntegral t - c * logIntegral (t ^ β)
    (∫ t in a..b, M t / (t * log t ^ 2)) = L b - L a - M b / log b + M a / log a := by
  have htpos {t : ℝ} (ht : t ∈ Set.uIcc a b) : 0 < t :=
    Set.ordConnected_Ioi.uIcc_subset (zero_lt_one.trans ha) (zero_lt_one.trans hb) ht
  have hlin : IntervalIntegrable (fun t : ℝ ↦ t) volume a b := continuous_id.intervalIntegrable a b
  have hp : IntervalIntegrable (fun t : ℝ ↦ t ^ β / β) volume a b :=
    (continuousOn_id.rpow_const (p := β) (fun _ ht ↦ Or.inl (htpos ht).ne')).div_const β
      |>.intervalIntegrable
  have hi {f} := intervalIntegrable_div_mul_log_sq (f := f) ha hb
  have hlin' := integral_rpow_div_mul_log_sq_eq ha hb (β := 1) zero_le_one
  simp only [rpow_one, div_one] at hlin'
  dsimp only
  simp only [sub_div, mul_div_assoc]
  rw [intervalIntegral.integral_sub ((hi hlin).const_mul _) ((hi hp).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hlin',
    integral_rpow_div_mul_log_sq_eq ha hb hβ]
  ring

/-- The exact transfer of a power-corrected Chebyshev main term on `(a, b]`. -/
theorem primeCountAP_sub_logIntegral_sub_eq (q : ℕ) (r : ZMod q) {a b β : ℝ} (d c : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (hβ : 0 ≤ β) :
    let M (t : ℝ) := d * t - c * (t ^ β / β)
    let L (t : ℝ) := d * logIntegral t - c * logIntegral (t ^ β)
    (primeCountAP q r b : ℝ) - L b - ((primeCountAP q r a : ℝ) - L a) =
      (thetaAP q r b - M b) / log b - (thetaAP q r a - M a) / log a +
        ∫ t in a..b, (thetaAP q r t - M t) / (t * log t ^ 2) := by
  have hb := ha.trans_le hab
  have hi {f} := intervalIntegrable_div_mul_log_sq (f := f) ha hb
  have hs := intervalIntegral.integral_sub (hi (thetaAP_mono q r).intervalIntegrable)
    (hi (intervalIntegrable_counting_main (β := β) d c ha hb))
  simp only [← sub_div] at hs
  dsimp only
  rw [hs, integral_counting_main_eq d c ha hb hβ]
  have he := primeCountAP_sub_eq_thetaAP_div_log_sub_add_integral q r ha hab
  dsimp only
  simp only [sub_div]
  linarith only [he]

/-- Transfer a relative error for `ψ` in one progression to the prime count, with the exceptional
term retained. Only the interval `[a, b]` is needed. `P` is the error at the lower endpoint after
subtracting the boundary term from partial summation. The remaining absolute error is bounded by
the total proper prime-power mass at `b` divided by `log a`.

Take `d = 1 / φ(q)` and `c = χ(a₀) / φ(q)` for the class `a₀` and the exceptional character `χ`,
or `c = 0` when the exceptional term is absent. -/
theorem abs_primeCountAP_sub_logIntegral_le (q : ℕ) (r : ZMod q) {a b β ε : ℝ} (d c : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (hβ : 0 ≤ β)
    (h : ∀ t ∈ Set.Icc a b, |psiAP q r t - (d * t - c * (t ^ β / β))| ≤
      ε * (d * t - c * (t ^ β / β))) :
    let M (t : ℝ) := d * t - c * (t ^ β / β)
    let L (t : ℝ) := d * logIntegral t - c * logIntegral (t ^ β)
    let P := (primeCountAP q r a : ℝ) - L a - (thetaAP q r a - M a) / log a
    |(primeCountAP q r b : ℝ) - L b| ≤
      |P| + ε * (L b - L a + M a / log a) + (ψ b - θ b) / log a := by
  intro M L P
  let B := ψ b - θ b
  have hb := ha.trans_le hab
  have hmass (t : ℝ) (ht : t ≤ b) : ψ t - θ t ≤ B := by
    simp only [B, psi_sub_theta_eq_sum_not_prime]
    exact sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono ht)))
      fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have herr t (ht : t ∈ Set.Icc a b) : |thetaAP q r t - M t| ≤ ε * M t + B := by
    calc
      _ = |(psiAP q r t - M t) - (psiAP q r t - thetaAP q r t)| := by congr 1; ring
      _ ≤ |psiAP q r t - M t| + |psiAP q r t - thetaAP q r t| := abs_sub _ _
      _ ≤ _ := add_le_add (h t ht) (by
        rw [abs_of_nonneg (sub_nonneg.mpr (thetaAP_le_psiAP q r t))]
        exact (psiAP_sub_thetaAP_le_psi_sub_theta q r t).trans (hmass t ht.2))
  have hbd : |(thetaAP q r b - M b) / log b| ≤ (ε * M b + B) / log b := by
    rw [abs_div, abs_of_pos (log_pos hb)]
    exact div_le_div_of_nonneg_right (herr b ⟨hab, le_rfl⟩) (log_pos hb).le
  have hM := intervalIntegrable_counting_main (β := β) d c ha hb
  have hI {f} := intervalIntegrable_div_mul_log_sq (f := f) ha hb
  have hi : |∫ t in a..b, (thetaAP q r t - M t) / (t * log t ^ 2)| ≤
      (∫ t in a..b, ε * (M t / (t * log t ^ 2)) + B * (1 / (t * log t ^ 2))) := by
    apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
    refine intervalIntegral.integral_mono_on hab
      (hI ((thetaAP_mono q r).intervalIntegrable.sub hM)).abs
      (((hI hM).const_mul ε).add ((hI (f := fun _ ↦ 1) intervalIntegrable_const).const_mul B)) ?_
    intro t ht
    have hpos : 0 ≤ t * log t ^ 2 := mul_nonneg (by linarith [ht.1]) (sq_nonneg _)
    rw [abs_div, abs_of_nonneg hpos, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_one]
    exact div_le_div_of_nonneg_right (herr t ht) hpos
  rw [intervalIntegral.integral_add ((hI hM).const_mul ε)
    ((hI (f := fun _ ↦ 1) intervalIntegrable_const).const_mul B),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_counting_main_eq d c ha hb hβ, integral_inv_mul_log_sq_eq ha hb] at hi
  have hrest := primeCountAP_sub_logIntegral_sub_eq q r d c ha hab hβ
  have he : (primeCountAP q r b : ℝ) - L b = P + (thetaAP q r b - M b) / log b +
      ∫ t in a..b, (thetaAP q r t - M t) / (t * log t ^ 2) := by
    dsimp [P]
    linarith only [hrest]
  rw [he]
  have hfirst := (abs_add_le P ((thetaAP q r b - M b) / log b)).trans (add_le_add_right hbd |P|)
  refine (abs_add_le _ _).trans (add_le_add hfirst hi) |>.trans_eq ?_
  dsimp only
  simp only [div_eq_mul_inv]
  ring

/-- The two main terms at the lower endpoint have a uniform combined budget. -/
private theorem abs_counting_main_at_cutoff_le {a β : ℝ} (d c : ℝ) (ha : 4 ≤ a)
    (hβ : 1 / 2 ≤ β) (hβ' : β ≤ 1) :
    |d * logIntegral a - c * logIntegral (a ^ β)| + |(d * a - c * (a ^ β / β)) / log a| ≤
      (3 * |d| + 4 * |c|) * a := by
  have ha₀ : 0 ≤ a := by linarith
  have halog : 1 ≤ log a := by
    have h4 : 1 ≤ log 4 := by rw [log_four_eq]; linarith [log_two_gt_d9]
    exact h4.trans (log_le_log (by norm_num) ha)
  have hβ₀ : 0 < β := by linarith
  have hp₂ : 2 ≤ a ^ β := by
    have hs : 2 ≤ sqrt a := (le_sqrt (by norm_num) ha₀).mpr (by linarith)
    rw [sqrt_eq_rpow] at hs
    exact hs.trans (rpow_le_rpow_of_exponent_le (by linarith) hβ)
  have hp : a ^ β ≤ a := by simpa using rpow_le_rpow_of_exponent_le (by linarith) hβ'
  have hdiv : a ^ β / β ≤ 2 * a :=
    (div_le_iff₀ hβ₀).mpr <| hp.trans (by nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr hβ)])
  have hLi {t : ℝ} (ht : 2 ≤ t) : 0 ≤ logIntegral t ∧ logIntegral t ≤ 2 * t := by
    have hlog : (1 : ℝ) / 2 ≤ log 2 := by linarith [log_two_gt_d9]
    have ht' := TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two ht
    simp only [pow_one, ← TauCeti.Real.logIntegral_def] at ht'
    refine ⟨TauCeti.Real.logIntegral_nonneg ht, ht'.trans ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < log 2)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hlog), ht, hlog]
  obtain ⟨hL, hLu⟩ := hLi (by linarith : 2 ≤ a)
  obtain ⟨hLp, hLpu⟩ := hLi hp₂
  have hM : |(d * a - c * (a ^ β / β)) / log a| ≤ |d| * a + |c| * (2 * a) := by
    rw [abs_div, abs_of_nonneg (zero_le_one.trans halog)]
    refine (div_le_self (abs_nonneg _) halog).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg ha₀, abs_of_nonneg (div_nonneg (by positivity) hβ₀.le)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hdiv (abs_nonneg c)) _
  -- The two coefficients come from the elementary bounds on `Li` and on the weighted main term.
  have hL' : |d * logIntegral a - c * logIntegral (a ^ β)| ≤ |d| * (2 * a) + |c| * (2 * a) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hL, abs_of_nonneg hLp]
    gcongr
    exact hLpu.trans (by linarith [hp])
  linarith only [hL', hM]

/-- On the square-root cutoff interval, the entire lower endpoint and prime-power budget is
`O(√b)` with an explicit coefficient. The multiplier `ε` of the logarithmic-integral main term
is unchanged, including in classes where the exceptional term depletes the main term. -/
theorem abs_primeCountAP_sub_logIntegral_le_sqrt (q : ℕ) (r : ZMod q) {b β ε : ℝ} (d c : ℝ)
    (hb : 16 ≤ b) (hβ : 1 / 2 ≤ β) (hβ' : β ≤ 1)
    (h : ∀ t ∈ Set.Icc (sqrt b) b, |psiAP q r t - (d * t - c * (t ^ β / β))| ≤
      ε * (d * t - c * (t ^ β / β))) :
    let L := d * logIntegral b - c * logIntegral (b ^ β)
    |(primeCountAP q r b : ℝ) - L| ≤
      ε * L + (6 + (1 + |ε|) * (3 * |d| + 4 * |c|)) * sqrt b := by
  let a := sqrt b
  have ha₄ : 4 ≤ a := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have ha : 1 < a := by linarith
  have hab : a ≤ b := (sqrt_le_left (by linarith)).mpr (by nlinarith)
  have hlog := log_pos ha
  let M := d * a - c * (a ^ β / β)
  let L := d * logIntegral a - c * logIntegral (a ^ β)
  let K := (3 * |d| + 4 * |c|) * a
  have ha₀ : 0 ≤ a := sqrt_nonneg b
  have hπ : (primeCountAP q r a : ℝ) ≤ a :=
    (Nat.cast_le.mpr ((primeCountAP_le_primeCounting q r a).trans
      (Nat.primeCounting_le_self _))).trans (Nat.floor_le ha₀)
  have hθ : thetaAP q r a / log a ≤ a := by
    apply (div_le_iff₀ hlog).mpr
    exact (thetaAP_le_theta q r a).trans ((theta_le_psi a).trans
      ((psi_le_primeCounting_mul_log' a).trans (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Nat.primeCounting_le_self _)).trans (Nat.floor_le ha₀)) hlog.le)))
  have hK : |L| + |M / log a| ≤ K := abs_counting_main_at_cutoff_le d c ha₄ hβ hβ'
  have hP : |(primeCountAP q r a : ℝ) - L - (thetaAP q r a - M) / log a| ≤ 2 * a + K := by
    rw [sub_div, sub_sub_eq_add_sub]
    calc
      _ ≤ |(primeCountAP q r a : ℝ) - L| + |M / log a| + |thetaAP q r a / log a| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by
        rw [abs_of_nonneg (div_nonneg (thetaAP_nonneg q r a) hlog.le)]
        have hπL := abs_sub (primeCountAP q r a : ℝ) L
        rw [abs_of_nonneg (by positivity : 0 ≤ (primeCountAP q r a : ℝ))] at hπL
        linarith only [hπL, hπ, hθ, hK]
  have hε : ε * (M / log a - L) ≤ |ε| * K := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [hK])) (abs_nonneg ε)
  have hpower : (ψ b - θ b) / log a ≤ 4 * a := by
    apply (div_le_iff₀ hlog).mpr
    have hblog : log b = 2 * log a := by rw [log_sqrt (by linarith)]; ring
    calc
      ψ b - θ b ≤ 2 * sqrt b * log b :=
        (le_abs_self _).trans (abs_psi_sub_theta_le_sqrt_mul_log (by linarith))
      _ = _ := by rw [hblog]; ring
  have ht := abs_primeCountAP_sub_logIntegral_le q r d c ha hab (by linarith) h
  dsimp only at ht ⊢
  linarith only [ht, hP, hε, hpower]

end Chebyshev
