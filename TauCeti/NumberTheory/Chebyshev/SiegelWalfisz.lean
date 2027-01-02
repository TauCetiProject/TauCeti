/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.NumberTheory.Chebyshev.ResidueClass
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.SqrtLog
import TauCeti.NumberTheory.Chebyshev.AbelSummation
import TauCeti.NumberTheory.Chebyshev.CharacterExpansion
import TauCeti.NumberTheory.Chebyshev.DeLaValleePoussin
import TauCeti.NumberTheory.DirichletCharacter.LFunction.PrimeNumberTheorem.Uniform
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# The Siegel–Walfisz theorem

For all `A, B > 0` there is `C` such that `|ψ(x; q, a) - x / φ(q)| ≤ C x / (log x)^A` for all
real `x ≥ 2`, all moduli `1 ≤ q ≤ (log x)^B` and all units `a` of `ZMod q`; the same holds for
the prime count `π(x; q, a)` against `Li(x) / φ(q)`. The constant depends only on `A` and `B`, not
on the modulus or the residue class. This quantifier order is what the major arcs of the circle
method need.

Classically the constant is ineffective, because the proof uses Siegel's theorem. Here the
character sums are estimated by the exception-free uniform bound
`TauCeti.character_psi_le`, which rests on the exclusion of Landau–Siegel zeros and carries no
exceptional-zero term. Its error `x (log q)^4 exp (-c log x / (√(log x) + log q))` is
`O(x exp (-c' √(log x)))` as long as `log q ≤ b √(log x)`. So the prime number theorem in
progressions holds with the de la Vallée Poussin error uniformly for `q ≤ exp (b √(log x))`, a
range that contains every `q ≤ (log x)^B`.

## Main results

* `TauCeti.SiegelWalfiszBound`: the Siegel–Walfisz bound for `ψ`, as a proposition.
* `TauCeti.exists_abs_psiAP_sub_div_totient_le_mul_exp_neg_mul_sqrt_log`: for each `b` there are
  `c > 0` and `C` with `|ψ(x; q, a) - x / φ(q)| ≤ C x exp (-c √(log x))` for all `x ≥ 1`, all
  moduli with `log q ≤ b √(log x)` and all units `a`.
* `TauCeti.exists_abs_primeCountAP_sub_logIntegral_div_totient_le_mul_exp_neg_mul_sqrt_log`: the
  same for `π(x; q, a)` against `Li(x) / φ(q)`, for `x ≥ 2`.
* `TauCeti.siegel_walfisz`: the Siegel–Walfisz theorem `SiegelWalfiszBound`.
* `TauCeti.siegel_walfisz_primeCount`: the Siegel–Walfisz theorem for prime counts.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapters 20
  and 22.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*,
  Cambridge University Press, 2007, §11.3.
-/

public section

noncomputable section

open Chebyshev Finset
open scoped Real ArithmeticFunction.vonMangoldt

namespace TauCeti

/-- The Siegel–Walfisz theorem with a logarithmic saving, as a proposition: for all `A, B > 0`
there is `C` such that `|ψ(x; q, a) - x / φ(q)| ≤ C x / (log x)^A` for all real `x ≥ 2`, all
`1 ≤ q ≤ (log x)^B` and all units `a` of `ZMod q`. The constant depends only on `A` and `B`. It
holds by `TauCeti.siegel_walfisz`. -/
def SiegelWalfiszBound : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, ∀ (x : ℝ) (q : ℕ) (a : ZMod q),
    2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B → IsUnit a →
      |psiAP q a x - x / q.totient| ≤ C * x / Real.log x ^ A

/-- The uniform residue-class bound characterizing `SiegelWalfiszBound`. -/
theorem siegelWalfiszBound_def :
    SiegelWalfiszBound ↔
      ∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, ∀ (x : ℝ) (q : ℕ) (a : ZMod q),
        2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B → IsUnit a →
          |psiAP q a x - x / q.totient| ≤ C * x / Real.log x ^ A := (Iff.rfl)

/-! ### The prime number theorem in progressions with moduli up to `exp (b √(log x))` -/

/-- If `log q ≤ b √(log x)`, the `ω(q) ≤ log q / log 2` primes dividing `q` contribute
`ω(q) log x ≤ (b / log 2) (log x)^(3/2)`, which is at most `K x exp (-c √(log x))`. -/
private theorem card_primeFactors_mul_log_le {q : ℕ} {b : ℝ} (c : ℝ) {x : ℝ} (hb : 0 ≤ b)
    (hx : 1 ≤ x) (hq : Real.log q ≤ b * √(Real.log x)) :
    (#q.primeFactors : ℝ) * Real.log x ≤
      b / Real.log 2 * (6 * Real.exp (1 / 2)) * Real.exp (c ^ 2 / 2) * x *
        Real.exp (-c * √(Real.log x)) := by
  set s := √(Real.log x)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hω : (#q.primeFactors : ℝ) ≤ b * s / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    exact (Nat.card_primeFactors_mul_log_two_le q).trans hq
  -- `s³ ≤ 6 exp s ≤ 6 exp (1 / 2) √x`.
  have hs₃ : s ^ 3 ≤ 6 * Real.exp (1 / 2) * √x := by
    have h₁ : s ^ 3 * Real.exp (-s) ≤ 6 := by
      have h := pow_mul_exp_neg_mul_le one_pos hs₀ 3
      norm_num [Nat.factorial] at h
      exact h
    have h₂ := Real.exp_mul_sqrt_log_le 1 hx
    rw [one_mul, one_pow] at h₂
    calc
      s ^ 3 = s ^ 3 * Real.exp (-s) * Real.exp s := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 6 * (Real.exp (1 / 2) * √x) := mul_le_mul h₁ h₂ (Real.exp_nonneg _) (by norm_num)
      _ = _ := by ring
  calc
    (#q.primeFactors : ℝ) * Real.log x ≤ b * s / Real.log 2 * s ^ 2 := by
      rw [Real.sq_sqrt (Real.log_nonneg hx)]
      exact mul_le_mul_of_nonneg_right hω (Real.log_nonneg hx)
    _ = b / Real.log 2 * s ^ 3 := by ring
    _ ≤ b / Real.log 2 * (6 * Real.exp (1 / 2) * √x) := by gcongr
    _ ≤ b / Real.log 2 * (6 * Real.exp (1 / 2) *
        (Real.exp (c ^ 2 / 2) * x * Real.exp (-c * s))) := by
      gcongr
      exact Real.sqrt_le_mul_exp_neg_mul_sqrt_log c hx
    _ = _ := by ring

/-- **The prime number theorem in progressions with moduli up to `exp (b √(log x))`.** For every
`b` there are `c > 0` and `C > 0` such that `|ψ(x; q, a) - x / φ(q)| ≤ C x exp (-c √(log x))`
for every `x ≥ 1`, every modulus `q ≥ 1` with `log q ≤ b √(log x)` and every unit `a` of
`ZMod q`. The constants depend only on `b`. -/
theorem exists_abs_psiAP_sub_div_totient_le_mul_exp_neg_mul_sqrt_log (b : ℝ) :
    ∃ c > 0, ∃ C > 0, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 1 ≤ x →
      Real.log q ≤ b * √(Real.log x) →
        |psiAP q a x - x / q.totient| ≤ C * x * Real.exp (-c * √(Real.log x)) := by
  classical
  obtain ⟨c₁, hc₁, C₁, hC₁, hψ⟩ := exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log_one_le
  obtain ⟨c₂, hc₂, C₂, hC₂, hχ⟩ := exists_norm_sum_mul_vonMangoldt_le_mul_exp_neg_mul_sqrt_log b
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  set b' := max b 0
  -- The classes that are not units cost `ω(q) log x ≤ K x exp (-c √(log x))`.
  set K := b' / Real.log 2 * (6 * Real.exp (1 / 2)) * Real.exp (c ^ 2 / 2)
  have hK : 0 ≤ K := by positivity
  refine ⟨c, hc, C₁ + C₂ + K, by positivity, fun q _ a ha x hx hqx ↦ ?_⟩
  set s := √(Real.log x)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hexp {c' : ℝ} (hc' : c ≤ c') : Real.exp (-c' * s) ≤ Real.exp (-c * s) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hE₀ : 0 ≤ x * Real.exp (-c * s) := by positivity
  have hE (χ : DirichletCharacter ℂ q) :
      ‖(∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ)) - if χ = 1 then (x : ℂ) else 0‖ ≤
        (C₁ + C₂ + K) * x * Real.exp (-c * s) := by
    by_cases hχ1 : χ = 1
    · subst hχ1
      simp only [↓reduceIte]
      refine (norm_sum_one_mul_vonMangoldt_sub_le hx).trans ?_
      have hnon : (#q.primeFactors : ℝ) * Real.log x ≤ K * x * Real.exp (-c * s) :=
        card_primeFactors_mul_log_le c (le_max_right b 0) hx
          (hqx.trans (mul_le_mul_of_nonneg_right (le_max_left b 0) hs₀))
      have h₁ : |ψ x - x| ≤ C₁ * x * Real.exp (-c * s) :=
        (hψ x hx).trans (mul_le_mul_of_nonneg_left (hexp (min_le_left _ _)) (by positivity))
      nlinarith
    · simp only [hχ1, ↓reduceIte, sub_zero, ← Icc_add_one_left_eq_Ioc, zero_add]
      calc
        _ ≤ C₂ * x * Real.exp (-c₂ * s) := hχ χ hχ1 x hx hqx
        _ ≤ C₂ * x * Real.exp (-c * s) :=
          mul_le_mul_of_nonneg_left (hexp (min_le_right _ _)) (by positivity)
        _ ≤ _ := by gcongr; linarith
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  calc
    _ ≤ _ := abs_psiAP_sub_div_totient_le ha x
    _ ≤ (∑ _χ : DirichletCharacter ℂ q, (C₁ + C₂ + K) * x * Real.exp (-c * s)) / q.totient := by
      gcongr with χ; exact hE χ
    _ = _ := by
      rw [sum_const, hcard, nsmul_eq_mul]
      field_simp

/-- **The prime count in progressions with moduli up to `exp (b √(log x))`.** For every `b` there
are `c > 0` and `C > 0` such that `|π(x; q, a) - Li(x) / φ(q)| ≤ C x exp (-c √(log x))` for every
`x ≥ 2`, every modulus `q ≥ 1` with `log q ≤ b √(log x)` and every unit `a` of `ZMod q`, where
`Li(x) = ∫_2^x dt / log t`. The constants depend only on `b`. -/
theorem exists_abs_primeCountAP_sub_logIntegral_div_totient_le_mul_exp_neg_mul_sqrt_log (b : ℝ) :
    ∃ c > 0, ∃ C > 0, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 2 ≤ x →
      Real.log q ≤ b * √(Real.log x) →
        |(primeCountAP q a x : ℝ) - Real.logIntegral x / q.totient| ≤
          C * x * Real.exp (-c * √(Real.log x)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, h⟩ :=
    exists_abs_psiAP_sub_div_totient_le_mul_exp_neg_mul_sqrt_log (2 * max b 0)
  set c := c₀ / 2
  have hc : 0 < c := by positivity
  set C := C₀ / Real.log 2 + (9 + (2 + 6 * C₀) / Real.log 2) * Real.exp (c ^ 2 / 2)
  refine ⟨c, hc, C, by positivity, fun q _ a ha x hx hqx ↦ ?_⟩
  have hx₀ : 0 < x := by linarith
  set s := √(Real.log x)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = Real.log x := Real.sq_sqrt (Real.log_nonneg (by linarith))
  -- Transfer the bound for `ψ` on `[√x, x]`, where `√(log t) ≥ s / 2`.
  have hsu : s / 2 ≤ √(Real.log √x) := by
    rw [Real.log_sqrt hx₀.le, ← Real.sqrt_sq (by positivity : 0 ≤ s / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set e := Real.exp (-c₀ * √(Real.log √x))
  have he₁ : e ≤ Real.exp (-c * s) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hsu hc₀.le
    rw [show c = c₀ / 2 from rfl]
    linarith
  have hψ (t : ℝ) (ht : t ∈ Set.Icc √x x) : |psiAP q a t - t / q.totient| ≤ C₀ * e * t := by
    have hx₁ : 1 ≤ √x := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt : √(Real.log √x) ≤ √(Real.log t) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) ht.1)
    have hqt : Real.log q ≤ 2 * max b 0 * √(Real.log t) := by
      calc
        Real.log q ≤ max b 0 * s := hqx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs₀)
        _ ≤ max b 0 * (2 * √(Real.log t)) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
        _ = _ := by ring
    calc
      _ ≤ C₀ * t * Real.exp (-c₀ * √(Real.log t)) := h q a ha t (hx₁.trans ht.1) hqt
      _ ≤ C₀ * t * e := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hsqrt hc₀.le]))
        (by nlinarith [ht.1])
      _ = C₀ * e * t := by ring
  have he : C₀ * e ≤ C₀ :=
    mul_le_of_le_one_right hC₀.le (he₁.trans (Real.exp_le_one_iff.2 (by nlinarith)))
  have hsq := Real.sqrt_le_mul_exp_neg_mul_sqrt_log c (by linarith : 1 ≤ x)
  calc
    _ ≤ C₀ * e * x / Real.log 2 + (9 + (2 + 6 * (C₀ * e)) / Real.log 2) * √x :=
      abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_psiAP_sub_le q a hx hψ
    _ ≤ C₀ / Real.log 2 * x * Real.exp (-c * s) +
        (9 + (2 + 6 * C₀) / Real.log 2) * (Real.exp (c ^ 2 / 2) * x * Real.exp (-c * s)) := by
      rw [show C₀ * e * x / Real.log 2 = C₀ / Real.log 2 * x * e by ring]
      gcongr
    _ = _ := by ring

/-! ### The Siegel–Walfisz theorem -/

/-- An error `O(x exp (-c √(log x)))` uniform for `log q ≤ 2 B √(log x)` is an error
`O(x / (log x)^A)` uniform for `q ≤ (log x)^B`, whatever quantity `F` is estimated. -/
private theorem exists_le_div_log_rpow_of_le_mul_exp_neg_mul_sqrt_log
    {F : (q : ℕ) → ZMod q → ℝ → ℝ} (A : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∃ c > 0, ∃ C > 0, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ x : ℝ, 2 ≤ x →
      Real.log q ≤ 2 * B * √(Real.log x) → F q a x ≤ C * x * Real.exp (-c * √(Real.log x))) :
    ∃ C : ℝ, ∀ (x : ℝ) (q : ℕ) (a : ZMod q), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
      IsUnit a → F q a x ≤ C * x / Real.log x ^ A := by
  obtain ⟨c, hc, C, hC, h⟩ := hF
  obtain ⟨M, -, hM⟩ := Real.exists_mul_exp_neg_mul_sqrt_log_le A hc
  refine ⟨C * M, fun x q a hx hq hqB ha ↦ ?_⟩
  have : NeZero q := ⟨by omega⟩
  calc
    _ ≤ C * x * Real.exp (-c * √(Real.log x)) :=
      h q a ha x hx (Real.log_le_two_mul_mul_sqrt_log_of_le_rpow hB (by linarith)
        (by exact_mod_cast hq) hqB)
    _ = C * (x * Real.exp (-c * √(Real.log x))) := mul_assoc _ _ _
    _ ≤ C * (M * x / Real.log x ^ A) := mul_le_mul_of_nonneg_left (hM x hx) hC.le
    _ = C * M * x / Real.log x ^ A := by ring

/-- **The Siegel–Walfisz theorem.** For all `A, B > 0` there is `C` such that
`|ψ(x; q, a) - x / φ(q)| ≤ C x / (log x)^A` for all `x ≥ 2`, all `1 ≤ q ≤ (log x)^B` and all
units `a` of `ZMod q`. No exceptional-zero term occurs, since the character sums are estimated
in the exception-free zero-free region. -/
theorem siegel_walfisz : SiegelWalfiszBound := by
  intro A B _ hB
  obtain ⟨c, hc, C, hC, h⟩ := exists_abs_psiAP_sub_div_totient_le_mul_exp_neg_mul_sqrt_log (2 * B)
  exact exists_le_div_log_rpow_of_le_mul_exp_neg_mul_sqrt_log A hB.le
    ⟨c, hc, C, hC, fun q _ a ha x hx ↦ h q a ha x (by linarith)⟩

/-- **The Siegel–Walfisz theorem for prime counts.** For every real `A` and every `B ≥ 0` there
is `C` such that `|π(x; q, a) - Li(x) / φ(q)| ≤ C x / (log x)^A` for all `x ≥ 2`, all
`1 ≤ q ≤ (log x)^B` and all units `a` of `ZMod q`, where `Li(x) = ∫_2^x dt / log t`. -/
theorem siegel_walfisz_primeCount (A : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ (x : ℝ) (q : ℕ) (a : ZMod q), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
      IsUnit a →
        |(primeCountAP q a x : ℝ) - Real.logIntegral x / q.totient| ≤ C * x / Real.log x ^ A :=
  exists_le_div_log_rpow_of_le_mul_exp_neg_mul_sqrt_log A hB
    (exists_abs_primeCountAP_sub_logIntegral_div_totient_le_mul_exp_neg_mul_sqrt_log (2 * B))

end TauCeti
