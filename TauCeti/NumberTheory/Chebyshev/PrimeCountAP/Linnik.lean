/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.AbelSummation
import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm
import TauCeti.NumberTheory.PrimeCounting

/-!
# From relative Chebyshev estimates to relative prime counts in Linnik's range

Partial summation on `[√x, x]` transfers the relative estimate for `ψ` in a progression
into one for `π`. The lower endpoint and the correction for higher prime powers cost
`O(√x)`. A polynomial gap for the exceptional zero makes this error small even relative
to the depleted logarithmic-integral main term. The transfer uses
`Chebyshev.abs_primeCountAP_sub_logIntegral_le_of_psiAP`.

For the relative-error setting, see P. X. Gallagher, *A large sieve density estimate near
σ = 1*, Invent. Math. 11 (1970), 329–339, §4.
-/

public section

open Real TauCeti.Real

namespace Chebyshev

private theorem mainTerms_at_lower_endpoint {q : ℕ} (u : ℝ) (hu : 4 ≤ u)
    {β w : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) (hw : |w| ≤ 1) :
    let A := (u - w * (u ^ β / β)) / (q.totient : ℝ)
    let B := (logIntegral u - w * logIntegral (u ^ β)) / (q.totient : ℝ)
    A ≤ 3 * u ∧ 0 ≤ B ∧ B ≤ 2 * u / log 2 := by
  intro A B
  have hu₁ : 1 < u := by linarith
  have hβ₀ : 0 < β := by linarith [hβ.1]
  have hus : 2 ≤ u ^ β := calc
    2 ≤ √u := le_sqrt_of_sq_le (by norm_num; exact hu)
    _ = u ^ (1 / 2 : ℝ) := sqrt_eq_rpow u
    _ ≤ _ := rpow_le_rpow_of_exponent_le hu₁.le hβ.1
  have hup : u ^ β ≤ u := by simpa using rpow_le_rpow_of_exponent_le hu₁.le hβ.2
  have hpow : u ^ β / β ≤ 2 * u := (div_le_iff₀ hβ₀).mpr
    (hup.trans (by nlinarith only [hβ.1, show 0 ≤ u by linarith]))
  have hw' := abs_le.mp hw
  have hφ : 0 ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hdiv {b K : ℝ} (hK : 0 ≤ K) (h : b ≤ K) : b / q.totient ≤ K := by
    rcases hφ.eq_or_lt with h₀ | h₀
    · simpa [← h₀]
    · have hφ₁ : (1 : ℝ) ≤ q.totient := by exact_mod_cast (by exact_mod_cast h₀ : 0 < q.totient)
      exact (div_le_iff₀ h₀).mpr (h.trans (le_mul_of_one_le_right hK hφ₁))
  have hLi := logIntegral_nonneg hus
  refine ⟨hdiv (by positivity) ?_, div_nonneg ?_ hφ, hdiv (by positivity) ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (neg_le.mpr hw'.1) (by positivity : 0 ≤ u ^ β / β)]
  · exact (by positivity [sub_nonneg.mpr hβ.2, (log_pos hu₁).le] :
      0 ≤ u * (min 1 ((1 - β) * log u) / 2) / log u).trans
      (mul_min_one_le_logIntegral_sub_mul_logIntegral_rpow hu₁ hβ.2 hus hw'.2)
  · have hL₁ := logIntegral_le_sub_div_log_two hu₁
    have hL₂ := (logIntegral_le_sub_div_log_two (one_lt_two.trans_le hus)).trans
      (div_le_div_of_nonneg_right (sub_le_sub_right hup 2) (log_pos one_lt_two).le)
    have hm : -w * logIntegral (u ^ β) ≤ logIntegral (u ^ β) :=
      mul_le_of_le_one_left hLi (neg_le.mpr hw'.1)
    rw [mul_div_assoc]
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (log_pos one_lt_two).le,
      sub_div u 2 (log 2)]

private theorem abs_primeCountAP_sub_logIntegral_le_of_psiAP_on_sqrt
    {q : ℕ} (a : ZMod q) {x β w ε : ℝ} (hx : 4 ≤ √x)
    (hβ : β ∈ Set.Icc (1 / 2 : ℝ) 1) (hw : |w| ≤ 1) (hε : 0 ≤ ε) :
    let A := fun t : ℝ ↦ (t - w * (t ^ β / β)) / (q.totient : ℝ)
    let B := fun t : ℝ ↦ (logIntegral t - w * logIntegral (t ^ β)) / (q.totient : ℝ)
    (∀ t ∈ Set.Icc (√x) x, |psiAP q a t - A t| ≤ ε * A t) →
    |(primeCountAP q a x : ℝ) - B x| ≤ ε * B x + (9 + (2 + 6 * ε) / log 2) * √x := by
  intro A B hψ
  have hs : 1 < √x := by linarith
  have hx₀ : 0 < x := sqrt_pos.mp (by linarith)
  have hsx : √x ≤ x := sqrt_le_self_iff.mpr (.inr (by nlinarith [sq_sqrt hx₀.le]))
  have hφ (t b : ℝ) : t / (q.totient : ℝ) - w / q.totient * b = (t - w * b) / q.totient := by
    ring
  have htransfer := abs_primeCountAP_sub_logIntegral_le_of_psiAP q a hs hsx
    (by linarith [hβ.1] : 0 < β) (α := (q.totient : ℝ)⁻¹) (c := w / q.totient)
    (by simpa only [inv_mul_eq_div, hφ] using hψ)
  simp only [inv_mul_eq_div, hφ] at htransfer
  obtain ⟨hA, hB₀, hB⟩ := mainTerms_at_lower_endpoint (q := q) (√x) hx hβ hw
  have hπ : (primeCountAP q a √x : ℝ) ≤ √x :=
    (Nat.cast_le.mpr (primeCountAP_le_primeCounting q a √x)).trans
      ((Nat.cast_le.mpr (Nat.primeCounting_le_self _)).trans (Nat.floor_le (sqrt_nonneg x)))
  have hlog : log 2 ≤ log (√x) := log_le_log two_pos (by linarith)
  have hlog₀ : 0 < log 2 := log_pos one_lt_two
  have hb : (ε * A (√x)) / log (√x) ≤ (ε * (3 * √x)) / log 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA hε) (hlog₀.le.trans hlog)).trans
      (div_le_div_of_nonneg_left (by positivity) hlog₀ hlog)
  have hp : (2 * √x * log x) / log (√x) = 4 * √x := by
    rw [log_sqrt hx₀.le]
    field_simp [ne_of_gt (log_pos (hs.trans_le hsx))]
    ring
  have hBu : 0 ≤ B (√x) := hB₀
  have he : |(primeCountAP q a √x : ℝ) - B (√x)| ≤ (primeCountAP q a √x : ℝ) + B (√x) := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (primeCountAP q a √x)), abs_of_nonneg hBu]
      using abs_sub (primeCountAP q a √x : ℝ) (B (√x))
  have hdiff : ε * (B x - B (√x)) ≤ ε * B x := by gcongr; exact sub_le_self _ hB₀
  calc
    _ ≤ (√x + 2 * √x / log 2) + ε * B x + 2 * ((ε * (3 * √x)) / log 2 + 4 * √x) := by
      refine htransfer.trans ?_
      rw [mul_div_assoc, add_div, hp]
      dsimp only [A, B] at *
      linarith only [he, hB, hπ, hb, hdiff]
    _ = _ := by ring

private theorem linnikDecay_le_of_sqrt_le {q x c t : ℝ} (hq : 1 < q) (hx : 1 ≤ x)
    (hc : 0 ≤ c) (ht : √x ≤ t) :
    exp (-(c * log t / log q)) + exp (-(c * √(log t))) ≤
      exp (-(min 1 (c / 2) * log x / log q)) + exp (-(min 1 (c / 2) * √(log x))) := by
  have hlog := log_le_log (sqrt_pos_of_pos (zero_lt_one.trans_le hx)) ht
  rw [log_sqrt (zero_le_one.trans hx)] at hlog
  have hlog₀ := log_nonneg hx
  have hs : √(log x) / 2 ≤ √(log t) := by
    apply le_sqrt_of_sq_le
    nlinarith only [sq_sqrt hlog₀, hlog, hlog₀]
  have ha := mul_le_mul_of_nonneg_right (min_le_right 1 (c / 2)) hlog₀
  have hb := mul_le_mul_of_nonneg_right (min_le_right 1 (c / 2)) (sqrt_nonneg (log x))
  refine add_le_add (exp_le_exp.mpr ?_) (exp_le_exp.mpr ?_)
  · rw [← neg_div, ← neg_div]
    exact div_le_div_of_nonneg_right (by nlinarith only [ha, mul_le_mul_of_nonneg_left hlog hc])
      (log_pos hq).le
  · nlinarith only [hb, mul_le_mul_of_nonneg_left hs hc]

/-- A relative estimate for `ψ` above `q^L` transfers to one for `π` above `q^(max 8 (2L))`,
with the same exceptional correction and a decay rate of `min 1 (c/2)`. The new prefactor
is uniform in the modulus, class and zero. The exceptional coefficient `w` is in `[-1,1]`,
and a gap of at least `d/q` suffices. For the uncorrected estimate take `w = 0` and `β = 1/2`
(with `d ≤ 1`). -/
theorem exists_abs_primeCountAP_sub_logIntegral_le_linnik_of_psiAP
    {C c d : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hd : 0 < d) (L : ℝ) :
    ∃ C' > (0 : ℝ), ∀ {q : ℕ} (a : ZMod q), 2 ≤ q → ∀ {β w : ℝ},
      1 / 2 ≤ β → |w| ≤ 1 → d / q ≤ 1 - β →
      let A := fun t : ℝ ↦ (t - w * (t ^ β / β)) / (q.totient : ℝ)
      let B := fun t : ℝ ↦ (logIntegral t - w * logIntegral (t ^ β)) / (q.totient : ℝ)
      (∀ t : ℝ, (q : ℝ) ^ L ≤ t → |psiAP q a t - A t| ≤
        C * (exp (-(c * log t / log q)) + exp (-(c * √(log t)))) * A t) →
      ∀ x : ℝ, (q : ℝ) ^ max 8 (2 * L) ≤ x →
        |(primeCountAP q a x : ℝ) - B x| ≤
          C' * (exp (-(min 1 (c / 2) * log x / log q)) +
            exp (-(min 1 (c / 2) * √(log x)))) * B x := by
  let K := 16 * exp 2 / (min 1 d * log 2)
  have hK : 0 < K := by positivity [lt_min one_pos hd, log_pos one_lt_two]
  refine ⟨C + (9 + (2 + 12 * C) / log 2) * K, by positivity [log_pos one_lt_two], ?_⟩
  intro q a hq β w hβ hw hgap A B hψ x hx
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : 1 < (q : ℝ) := by linarith
  have h8 : (q : ℝ) ^ 8 ≤ x := by
    rw [← rpow_ofNat]
    exact (rpow_le_rpow_of_exponent_le hq₁.le (le_max_left ..)).trans hx
  have hx₁ : 1 ≤ x := (one_le_pow₀ hq₁.le).trans h8
  have hs : 4 ≤ √x := le_sqrt_of_sq_le ((by norm_num : (4 : ℝ) ^ 2 ≤ 2 ^ 8).trans
    ((pow_le_pow_left₀ (by norm_num) hq₂ 8).trans h8))
  have hL : (q : ℝ) ^ L ≤ √x := by
    rw [le_sqrt (by positivity) (zero_le_one.trans hx₁), ← rpow_natCast, ← rpow_mul (by positivity)]
    exact (rpow_le_rpow_of_exponent_le hq₁.le (by rw [mul_comm]; exact le_max_right ..)).trans hx
  let D := exp (-(min 1 (c / 2) * log x / log q)) + exp (-(min 1 (c / 2) * √(log x)))
  have hm : 0 ≤ min 1 (c / 2) := le_min zero_le_one (by linarith)
  have hD₂ : D ≤ 2 := by
    have e₁ := exp_le_one_iff.mpr (neg_nonpos.mpr
      (div_nonneg (mul_nonneg hm (log_nonneg hx₁)) (log_pos hq₁).le))
    have e₂ := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm (sqrt_nonneg (log x))))
    simpa only [one_add_one_eq_two] using add_le_add e₁ e₂
  have hβ₁ : β ≤ 1 := by linarith [le_trans (div_nonneg hd.le (Nat.cast_nonneg q)) hgap]
  have herror := abs_primeCountAP_sub_logIntegral_le_of_psiAP_on_sqrt a hs ⟨hβ, hβ₁⟩ hw
    (ε := C * D) (by positivity) (fun t ht ↦ by
      have h := hψ t (hL.trans ht.1)
      rcases hC.eq_or_lt with h₀ | h₀
      · simpa only [← h₀, zero_mul] using h
      · have hA : 0 ≤ A t := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) (by positivity)
        exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (linnikDecay_le_of_sqrt_le hq₁ hx₁ hc ht.1) hC) hA))
  have hβx : 2 ≤ x ^ β := (by linarith : 2 ≤ √x).trans
    ((sqrt_eq_rpow x).le.trans (rpow_le_rpow_of_exponent_le hx₁ hβ))
  have herr := sqrt_le_mul_exp_neg_sqrt_log_mul_logIntegral_sub_mul_logIntegral_rpow_div_totient
    hd (by omega : 0 < q) h8 hβx hgap (le_of_abs_le hw)
  have hB := nonneg_of_mul_nonneg_right ((sqrt_nonneg x).trans herr :
    0 ≤ K * exp (-√(log x)) * B x) (by positivity)
  have hexp : exp (-√(log x)) ≤ D := by
    refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
    linarith only [mul_le_mul_of_nonneg_right (min_le_left 1 (c / 2)) (sqrt_nonneg (log x))]
  calc
    _ ≤ (C * D) * B x + (9 + (2 + 6 * (C * D)) / log 2) * √x := herror
    _ ≤ (C * D) * B x + (9 + (2 + 12 * C) / log 2) * (K * D * B x) := by
      have hcoef : 0 ≤ 9 + (2 + 12 * C) / log 2 := by positivity [log_pos one_lt_two]
      refine add_le_add le_rfl (mul_le_mul ?_ ?_ (sqrt_nonneg x) hcoef)
      · exact add_le_add le_rfl (div_le_div_of_nonneg_right
          (by linarith only [mul_le_mul_of_nonneg_left hD₂ hC]) (log_pos one_lt_two).le)
      · exact herr.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp hK.le) hB)
    _ = _ := by ring

end Chebyshev
