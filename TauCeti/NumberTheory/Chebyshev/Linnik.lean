/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.NumberTheory.Chebyshev.AbelSummation
public import TauCeti.NumberTheory.Chebyshev.ResidueClass
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm
import TauCeti.NumberTheory.PrimeCounting

/-!
# Lower bounds for progression counts in Linnik's range

Partial summation on `[√x, x]` transfers a relative estimate for `ψ` in a progression into one
for `π`, via `Chebyshev.abs_primeCountAP_sub_logIntegral_le_of_psiAP`. The lower endpoint and the
correction for higher prime powers cost `O(√x)`. A polynomial gap for the exceptional zero makes
this error small even relative to the depleted logarithmic-integral main term.

A relative error bound for the prime count gives a lower bound even in a residue class depleted
by an exceptional zero. An effective gap for that zero then gives a polynomial bound on a cutoff
containing any prescribed number of primes in the class, uniformly in the modulus.

The relative error has the two-exponential shape of Gallagher's prime number theorem in Linnik's
range; see P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970),
329–339, §4. Here the relative estimate for `ψ` is an input, not a conclusion.

The passage from a relative error to a polynomial cutoff follows L. Alpöge's
`exists_prime_modEq_le_rpow_of_primesRel` in his formalization of the Riemann hypothesis for
Dirichlet L-functions (2026), https://github.com/leanprover-community/riemann-hypothesis.
These statements separate its depleted lower bound, gap transfer, and prime cutoff.
-/

public section

open Filter Real TauCeti.Real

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
    exp (-c * (log t / log q)) + exp (-c * sqrt (log t)) ≤
      exp (-min 1 (c / 2) * (log x / log q)) + exp (-min 1 (c / 2) * sqrt (log x)) := by
  have hlog := log_le_log (sqrt_pos_of_pos (zero_lt_one.trans_le hx)) ht
  rw [log_sqrt (zero_le_one.trans hx)] at hlog
  have hlog₀ := log_nonneg hx
  have hs : √(log x) / 2 ≤ √(log t) := by
    apply le_sqrt_of_sq_le
    nlinarith only [sq_sqrt hlog₀, hlog, hlog₀]
  have ha := mul_le_mul_of_nonneg_right (min_le_right 1 (c / 2)) hlog₀
  have hb := mul_le_mul_of_nonneg_right (min_le_right 1 (c / 2)) (sqrt_nonneg (log x))
  refine add_le_add (exp_le_exp.mpr ?_) (exp_le_exp.mpr ?_)
  · rw [← mul_div_assoc, ← mul_div_assoc]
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
      (∀ t : ℝ, (q : ℝ) ^ L ≤ t →
        |psiAP q a t - (t - w * (t ^ β / β)) / q.totient| ≤
          C * (exp (-c * (log t / log q)) + exp (-c * sqrt (log t))) *
            ((t - w * (t ^ β / β)) / q.totient)) →
      ∀ x : ℝ, (q : ℝ) ^ max 8 (2 * L) ≤ x →
        |(primeCountAP q a x : ℝ) - (logIntegral x - w * logIntegral (x ^ β)) / q.totient| ≤
          C' * (exp (-min 1 (c / 2) * (log x / log q)) + exp (-min 1 (c / 2) * sqrt (log x))) *
            ((logIntegral x - w * logIntegral (x ^ β)) / q.totient) := by
  let K := 16 * exp 2 / (min 1 d * log 2)
  have hK : 0 < K := by positivity [lt_min one_pos hd, log_pos one_lt_two]
  refine ⟨C + (9 + (2 + 12 * C) / log 2) * K, by positivity [log_pos one_lt_two], ?_⟩
  intro q a hq β w hβ hw hgap hψ x hx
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
  let D := exp (-min 1 (c / 2) * (log x / log q)) + exp (-min 1 (c / 2) * sqrt (log x))
  let B := (logIntegral x - w * logIntegral (x ^ β)) / q.totient
  have hD₂ : D ≤ 2 := by
    rw [← one_add_one_eq_two]
    dsimp only [D]
    gcongr <;> rw [exp_le_one_iff, neg_mul, neg_nonpos] <;>
      positivity [hc, log_nonneg hx₁, log_pos hq₁]
  have hβ₁ : β ≤ 1 := by linarith [le_trans (div_nonneg hd.le (Nat.cast_nonneg q)) hgap]
  have herror := abs_primeCountAP_sub_logIntegral_le_of_psiAP_on_sqrt a hs ⟨hβ, hβ₁⟩ hw
    (ε := C * D) (by positivity) (fun t ht ↦ by
      have h := hψ t (hL.trans ht.1)
      rcases hC.eq_or_lt with h₀ | h₀
      · simpa only [← h₀, zero_mul] using h
      · have hA := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) (by positivity)
        exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (linnikDecay_le_of_sqrt_le hq₁ hx₁ hc ht.1) hC) hA))
  have hβx : 2 ≤ x ^ β := (by linarith : 2 ≤ √x).trans
    ((sqrt_eq_rpow x).le.trans (rpow_le_rpow_of_exponent_le hx₁ hβ))
  have herr := sqrt_le_mul_exp_neg_sqrt_log_mul_logIntegral_sub_mul_logIntegral_rpow_div_totient
    hd (by omega : 0 < q) h8 hβx hgap (le_of_abs_le hw)
  have hB := nonneg_of_mul_nonneg_right ((sqrt_nonneg x).trans herr :
    0 ≤ K * exp (-√(log x)) * B) (by positivity)
  have hexp : exp (-√(log x)) ≤ D := by
    refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
    linarith only [mul_le_mul_of_nonneg_right (min_le_left 1 (c / 2)) (sqrt_nonneg (log x))]
  calc
    _ ≤ (C * D) * B + (9 + (2 + 6 * (C * D)) / log 2) * √x := herror
    _ ≤ (C * D) * B + (9 + (2 + 12 * C) / log 2) * (K * D * B) := by
      have hcoef : 0 ≤ 9 + (2 + 12 * C) / log 2 := by positivity [log_pos one_lt_two]
      refine add_le_add le_rfl (mul_le_mul ?_ ?_ (sqrt_nonneg x) hcoef)
      · exact add_le_add le_rfl (div_le_div_of_nonneg_right
          (by linarith only [mul_le_mul_of_nonneg_left hD₂ hC]) (log_pos one_lt_two).le)
      · exact herr.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp hK.le) hB)
    _ = _ := by ring

/-- In a progression with a relative prime-counting estimate of Linnik type, the lower bound
retains the depletion factor `min 1 ((1 - β) * log x)` when the exceptional coefficient is positive.
Take the coefficient `w = 0` if there is no exceptional zero. -/
theorem exists_primeCountAP_ge_of_relative_error {c C : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {q : ℕ} (a : ZMod q) {x β w : ℝ}, 2 ≤ q →
      (q : ℝ) ^ L ≤ x → 2 ≤ x ^ β → w ≤ 1 →
      |(primeCountAP q a x : ℝ) - (TauCeti.Real.logIntegral x -
        w * TauCeti.Real.logIntegral (x ^ β)) / q.totient| ≤
        C * (exp (-c * (log x / log q)) + exp (-c * sqrt (log x))) *
          ((TauCeti.Real.logIntegral x - w * TauCeti.Real.logIntegral (x ^ β)) / q.totient) →
      (if 0 < w then min 1 ((1 - β) * log x) else 1) * x / (4 * q.totient * log x) ≤
        primeCountAP q a x := by
  obtain ⟨L, hL⟩ := Real.exists_mul_exp_neg_div_add_exp_neg_sqrt_le C hc (log_pos one_lt_two)
    one_half_pos
  have hL₀ : (2 : ℝ) ≤ max 2 L := le_max_left ..
  refine ⟨max 2 L, by linarith, fun {q} a {x β w} hq hx hβx hw hrel ↦ ?_⟩
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : 1 ≤ (q : ℝ) := by linarith
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg hq₁
  have hx₄ : 4 ≤ x := calc
    4 ≤ (q : ℝ) ^ 2 := by rw [rpow_two]; nlinarith
    _ ≤ (q : ℝ) ^ max 2 L := rpow_le_rpow_of_exponent_le hq₁ hL₀
    _ ≤ x := hx
  have hx₁ : 1 < x := by linarith
  have hlog := log_pos hx₁
  have herr : C * (exp (-c * (log x / log q)) + exp (-c * sqrt (log x))) ≤ 1 / 2 := by
    refine hL (log_le_log two_pos hqR) ?_
    calc
      L * log (q : ℝ) ≤ max 2 L * log q := mul_le_mul_of_nonneg_right (le_max_right ..) hlogq
      _ = log ((q : ℝ) ^ max 2 L) := (log_rpow (by linarith) _).symm
      _ ≤ log x := log_le_log (by positivity) hx
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  let μ := if 0 < w then min 1 ((1 - β) * log x) else 1
  let E := (TauCeti.Real.logIntegral x - w * TauCeti.Real.logIntegral (x ^ β)) / (q.totient : ℝ)
  by_cases hμ : μ < 0
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hμ.le (by linarith)) (by positivity)).trans
      (Nat.cast_nonneg _)
  replace hμ := le_of_not_gt hμ
  have hmain : μ * x / (2 * q.totient * log x) ≤ E := by
    have hnum :=
      TauCeti.Real.ite_mul_div_le_logIntegral_sub_mul_logIntegral_rpow hx₄ hβx hw hμ
    convert div_le_div_of_nonneg_right hnum hφ.le using 1; ring
  have hE : 0 ≤ E := (by positivity : 0 ≤ μ * x / (2 * q.totient * log x)).trans hmain
  have h := (neg_le_neg (hrel.trans (mul_le_mul_of_nonneg_right herr hE))).trans
    (neg_abs_le ((primeCountAP q a x : ℝ) - E))
  calc
    μ * x / (4 * q.totient * log x) = (μ * x / (2 * q.totient * log x)) / 2 := by ring
    _ ≤ _ := by linarith

/-- An effective gap `1 - β ≥ d * q ^ (-s)` in the depleted case gives a
polynomial lower bound for the progression count. When `w ≤ 0`, the same polynomial lower bound
follows without a gap hypothesis. -/
theorem primeCountAP_ge_of_depletion_bound {q : ℕ} (a : ZMod q) {x β w d s : ℝ}
    (hx : 2 ≤ x) (hs : 0 ≤ s)
    (hgap : 0 < w → d * (q : ℝ) ^ (-s) ≤ 1 - β)
    (hcount : (if 0 < w then min 1 ((1 - β) * log x) else 1) * x /
      (4 * q.totient * log x) ≤ primeCountAP q a x) :
    (min 1 (d * log 2) / 4) * x / ((q : ℝ) ^ (s + 1) * log x) ≤ primeCountAP q a x := by
  by_cases hq : q = 0
  · subst q
    simp [zero_rpow (by linarith : s + 1 ≠ 0)]
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans_le hq₁
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hx₀ : 0 ≤ x := by linarith
  have hlog₂ : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlog := log_le_log (by norm_num : 0 < (2 : ℝ)) hx
  have hlogx := hlog₂.trans_le hlog
  by_cases hd : d ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg ((min_le_right ..).trans
          (mul_nonpos_of_nonpos_of_nonneg hd hlog₂.le)) (by norm_num)) hx₀) (by positivity)).trans
      (Nat.cast_nonneg _)
  have hd' := lt_of_not_ge hd
  have hpow : (q : ℝ) ^ (-s) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hq₁ (neg_nonpos.mpr hs)
  have hm : min 1 (d * log 2) * (q : ℝ) ^ (-s) ≤
      if 0 < w then min 1 ((1 - β) * log x) else 1 := by
    have h₁ : min 1 (d * log 2) * (q : ℝ) ^ (-s) ≤ 1 :=
      (mul_le_of_le_one_right ((lt_min zero_lt_one (mul_pos hd' hlog₂)).le) hpow).trans
        (min_le_left ..)
    split_ifs with hw
    · refine le_min h₁ ?_
      calc
        _ ≤ (d * log 2) * (q : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)
        _ = (d * (q : ℝ) ^ (-s)) * log 2 := by ring
        _ ≤ _ := mul_le_mul (hgap hw) hlog hlog₂.le
          ((by positivity : 0 ≤ d * (q : ℝ) ^ (-s)).trans (hgap hw))
    · exact h₁
  calc
    _ = (min 1 (d * log 2) * (q : ℝ) ^ (-s)) * x / (4 * q * log x) := by
      rw [rpow_add hq₀, rpow_one, rpow_neg hq₀.le]
      ring
    _ ≤ (if 0 < w then min 1 ((1 - β) * log x) else 1) * x / (4 * q * log x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hx₀) (by positivity)
    _ ≤ _ := by
      have hden : 0 < 4 * (q.totient : ℝ) * log x :=
        mul_pos (mul_pos (by norm_num) hφ) hlogx
      refine le_trans (div_le_div_of_nonneg_left ?_ hden ?_) hcount
      · exact (mul_nonneg ((by positivity : 0 ≤ min 1 (d * log 2) * (q : ℝ) ^ (-s)).trans hm) hx₀)
      · have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast q.totient_le
        gcongr

/-- A lower bound `c * x / (q ^ A * log x)` above the cutoff `q ^ L` puts any prescribed number
of primes in the class `a` below a (possibly larger) power `q ^ P` of its modulus. The exponent
`P` depends only on `A`, `L`, `c` and the number of primes, so a lower bound that is uniform
over moduli and classes gives a uniform polynomial cutoff; the bound is needed only for the
classes one cares about. -/
theorem exists_le_primeCountAP_rpow {A L c : ℝ} (hc : 0 < c) (r : ℕ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ {q : ℕ} (a : ZMod q), 2 ≤ q →
      (∀ {x : ℝ}, (q : ℝ) ^ L ≤ x → c * x / ((q : ℝ) ^ A * log x) ≤ primeCountAP q a x) →
      r ≤ primeCountAP q a ((q : ℝ) ^ P) := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, 0 ≤ k ∧ (r : ℝ) ≤ (c / 2) * 2 ^ k := by
    have ht := (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).const_mul_atTop
      (half_pos hc)
    exact ((eventually_ge_atTop 0).and (ht.eventually_ge_atTop (r : ℝ))).exists
  let P := max 1 (max L (2 * (A + k)))
  have hP : 1 ≤ P := le_max_left ..
  have hLP : L ≤ P := (le_max_left ..).trans (le_max_right ..)
  have hAP : 2 * (A + k) ≤ P := (le_max_right ..).trans (le_max_right ..)
  refine ⟨P, hP, fun {q} a hq hcount ↦ ?_⟩
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₁ : 1 < (q : ℝ) := by linarith
  have hq₀ := zero_lt_one.trans hq₁
  let x := (q : ℝ) ^ P
  have hx : 1 < x := one_lt_rpow hq₁ (by linarith)
  have hlog := log_pos hx
  have hlog' : log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
    linarith [log_le_rpow_div (zero_lt_one.trans hx).le (ε := 1 / 2) (by norm_num)]
  have hcalc : x ^ (1 / 2 : ℝ) = (q : ℝ) ^ (P / 2) := by
    rw [← rpow_mul hq₀.le, div_eq_mul_inv, div_eq_mul_inv]
    simp
  exact_mod_cast (calc
    (r : ℝ) ≤ (c / 2) * 2 ^ k := hk.2
    _ ≤ (c / 2) * (q : ℝ) ^ k := by gcongr; exact hk.1
    _ ≤ (c / 2) * (q : ℝ) ^ (P / 2 - A) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hq₁.le (by linarith)) (by positivity)
    _ = c * x / ((q : ℝ) ^ A * (2 * x ^ (1 / 2 : ℝ))) := by
      rw [rpow_sub hq₀, hcalc]
      have he : x = ((q : ℝ) ^ (P / 2)) ^ 2 := by
        rw [← hcalc, ← sqrt_eq_rpow, sq_sqrt (zero_lt_one.trans hx).le]
      rw [he]
      field_simp
    _ ≤ c * x / ((q : ℝ) ^ A * log x) := by gcongr
    _ ≤ (primeCountAP q a x : ℝ) := hcount (rpow_le_rpow_of_exponent_le hq₁.le hLP))

end Chebyshev
