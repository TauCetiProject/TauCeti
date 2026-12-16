/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial, strong polynomial and weak tractability

A multivariate problem has an information complexity `N d ε`: the least number of information
operations needed to solve its `d`-variate instance to within error `ε`. Tractability asks how
this number grows with `d` and `ε⁻¹`. Following Novak and Wozniakowski, for `d ≥ 1` and
`ε ∈ (0, 1)`, the problem is

* *polynomially tractable* if `N d ε ≤ C d^q ε^{-p}` for some `C, p, q ≥ 0`;
* *strongly polynomially tractable* if `N d ε ≤ C ε^{-p}` for some `C, p ≥ 0`, a bound that does
  not depend on the dimension;
* *weakly tractable* if `log N d ε / (ε⁻¹ + d) → 0` as `ε⁻¹ + d → ∞`, that is, if `N d ε` is not
  exponential in `ε⁻¹ + d`.

Complexities are `ℕ∞`-valued, so that a problem that cannot be solved with finitely many
operations has complexity `⊤`, and the bounds are compared in `ℝ≥0∞`. Weak tractability is stated
in exponential form, `N d ε ≤ exp (η (ε⁻¹ + d))` for `ε⁻¹ + d` large and every `η > 0`; this is
the limit (4.55) of Novak–Wozniakowski, and it avoids the logarithm of `0` and of `⊤`.

## Main definitions

* `TauCeti.IsPolynomiallyTractable N`: polynomial tractability of `N`.
* `TauCeti.IsStronglyPolynomiallyTractable N`: strong polynomial tractability of `N`.
* `TauCeti.IsWeaklyTractable N`: weak tractability of `N`.

## Main results

* `TauCeti.IsStronglyPolynomiallyTractable.isPolynomiallyTractable`,
  `TauCeti.IsPolynomiallyTractable.isWeaklyTractable`: strong polynomial tractability implies
  polynomial tractability, which implies weak tractability.
* `TauCeti.IsPolynomiallyTractable.mono`, `TauCeti.IsStronglyPolynomiallyTractable.mono`,
  `TauCeti.IsWeaklyTractable.mono`: each notion passes to smaller complexities.
* `TauCeti.not_isWeaklyTractable_of_two_pow_le`: a complexity that is at least `2^d` at one
  tolerance `ε ∈ (0, 1)` suffers from the curse of dimensionality: it is not weakly tractable.

## References

* E. Novak and H. Wozniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics 6, European Mathematical Society, 2008,
  Definition 4.44, p. 149, and (4.55), p. 151.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace TauCeti

/-- Polynomial tractability of a complexity function `N d ε`: there are `C, p, q ≥ 0` with
`N d ε ≤ C d^q ε^{-p}` for every dimension `d ≥ 1` and every tolerance `ε ∈ (0, 1)`. -/
def IsPolynomiallyTractable (N : ℕ → ℝ → ℕ∞) : Prop :=
  ∃ C p q : ℝ, 0 ≤ C ∧ 0 ≤ p ∧ 0 ≤ q ∧ ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1,
    (N d ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * (d : ℝ) ^ q * ε ^ (-p))

/-- Strong polynomial tractability of a complexity function `N d ε`: there are `C, p ≥ 0` with
`N d ε ≤ C ε^{-p}` for every dimension `d ≥ 1` and every tolerance `ε ∈ (0, 1)`. -/
def IsStronglyPolynomiallyTractable (N : ℕ → ℝ → ℕ∞) : Prop :=
  ∃ C p : ℝ, 0 ≤ C ∧ 0 ≤ p ∧ ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1,
    (N d ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * ε ^ (-p))

/-- Weak tractability of a complexity function `N d ε`: `log N d ε / (ε⁻¹ + d) → 0` as
`ε⁻¹ + d → ∞`, over `d ≥ 1` and `ε ∈ (0, 1)`, stated in exponential form: for every `η > 0`,
`N d ε ≤ exp (η (ε⁻¹ + d))` once `ε⁻¹ + d` is large enough. -/
def IsWeaklyTractable (N : ℕ → ℝ → ℕ∞) : Prop :=
  ∀ η > 0, ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1, M ≤ ε⁻¹ + d →
    (N d ε : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (η * (ε⁻¹ + d)))

/-- The defining bound of polynomial tractability. -/
theorem isPolynomiallyTractable_def (N : ℕ → ℝ → ℕ∞) :
    IsPolynomiallyTractable N ↔ ∃ C p q : ℝ, 0 ≤ C ∧ 0 ≤ p ∧ 0 ≤ q ∧
      ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1,
        (N d ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * (d : ℝ) ^ q * ε ^ (-p)) :=
  Iff.rfl

/-- The defining bound of strong polynomial tractability. -/
theorem isStronglyPolynomiallyTractable_def (N : ℕ → ℝ → ℕ∞) :
    IsStronglyPolynomiallyTractable N ↔ ∃ C p : ℝ, 0 ≤ C ∧ 0 ≤ p ∧
      ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1, (N d ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * ε ^ (-p)) :=
  Iff.rfl

/-- The defining eventual bound of weak tractability. -/
theorem isWeaklyTractable_def (N : ℕ → ℝ → ℕ∞) :
    IsWeaklyTractable N ↔ ∀ η > 0, ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1,
      M ≤ ε⁻¹ + d → (N d ε : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (η * (ε⁻¹ + d))) :=
  Iff.rfl

variable {N N' : ℕ → ℝ → ℕ∞}

/-- Polynomial tractability passes to a smaller complexity function. -/
theorem IsPolynomiallyTractable.mono (h : IsPolynomiallyTractable N')
    (hle : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1, N d ε ≤ N' d ε) :
    IsPolynomiallyTractable N := by
  obtain ⟨C, p, q, hC, hp, hq, hN⟩ := h
  exact ⟨C, p, q, hC, hp, hq, fun d hd ε hε ↦
    (ENat.toENNReal_le.2 (hle d hd ε hε)).trans (hN d hd ε hε)⟩

/-- Strong polynomial tractability passes to a smaller complexity function. -/
theorem IsStronglyPolynomiallyTractable.mono (h : IsStronglyPolynomiallyTractable N')
    (hle : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1, N d ε ≤ N' d ε) :
    IsStronglyPolynomiallyTractable N := by
  obtain ⟨C, p, hC, hp, hN⟩ := h
  exact ⟨C, p, hC, hp, fun d hd ε hε ↦
    (ENat.toENNReal_le.2 (hle d hd ε hε)).trans (hN d hd ε hε)⟩

/-- Weak tractability passes to a smaller complexity function. -/
theorem IsWeaklyTractable.mono (h : IsWeaklyTractable N')
    (hle : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1, N d ε ≤ N' d ε) :
    IsWeaklyTractable N := fun η hη ↦ by
  obtain ⟨M, hM⟩ := h η hη
  exact ⟨M, fun d hd ε hε hdε ↦
    (ENat.toENNReal_le.2 (hle d hd ε hε)).trans (hM d hd ε hε hdε)⟩

/-- Strong polynomial tractability implies polynomial tractability, with `q = 0`. -/
theorem IsStronglyPolynomiallyTractable.isPolynomiallyTractable
    (h : IsStronglyPolynomiallyTractable N) : IsPolynomiallyTractable N := by
  obtain ⟨C, p, hC, hp, hN⟩ := h
  exact ⟨C, p, 0, hC, hp, le_rfl, fun d hd ε hε ↦ by simpa using hN d hd ε hε⟩

/-- Polynomial tractability implies weak tractability: a polynomial in `d` and `ε⁻¹` is
eventually below every exponential `exp (η (ε⁻¹ + d))`. -/
theorem IsPolynomiallyTractable.isWeaklyTractable (h : IsPolynomiallyTractable N) :
    IsWeaklyTractable N := by
  obtain ⟨C, p, q, hC, hp, hq, hN⟩ := h
  intro η hη
  -- Eventually `C t^(p + q) exp (-η t) ≤ 1`, and `d, ε⁻¹ ≤ t = ε⁻¹ + d`.
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + q) η hη).const_mul C)
  rw [mul_zero] at hlim
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (eventually_le_nhds zero_lt_one))
  refine ⟨M, fun d hd ε hε hdε ↦ (hN d hd ε hε).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  set t := ε⁻¹ + d
  have hε₀ : 0 < ε⁻¹ := inv_pos.2 hε.1
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  have ht : 0 < t := by positivity
  calc C * (d : ℝ) ^ q * ε ^ (-p) = C * ((d : ℝ) ^ q * ε⁻¹ ^ p) := by
        rw [Real.rpow_neg hε.1.le, Real.inv_rpow hε.1.le, mul_assoc]
    _ ≤ C * (t ^ q * t ^ p) := by
        gcongr
        · linarith
        · linarith
    _ = C * (t ^ (p + q) * Real.exp (-η * t)) * Real.exp (η * t) := by
        have hexp : Real.exp (-η * t) * Real.exp (η * t) = 1 := by
          rw [← Real.exp_add]; simp
        rw [Real.rpow_add ht]
        linear_combination (-(C * t ^ p * t ^ q)) * hexp
    _ ≤ 1 * Real.exp (η * t) := by gcongr; exact hM t hdε
    _ = Real.exp (η * t) := one_mul _

/-- **Curse of dimensionality.** A complexity function with `N d ε ≥ 2^d` for every `d ≥ 1` at
one tolerance `ε ∈ (0, 1)` is not weakly tractable. -/
theorem not_isWeaklyTractable_of_two_pow_le {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (h : ∀ d : ℕ, 1 ≤ d → (2 ^ d : ℕ∞) ≤ N d ε) : ¬ IsWeaklyTractable N := by
  intro hN
  -- With `η = log 2 / 2`, the bound `exp (η (ε⁻¹ + d))` is below `2^d` once `d > ε⁻¹`.
  obtain ⟨M, hM⟩ := hN (Real.log 2 / 2) (by positivity)
  obtain ⟨d, hd⟩ := exists_nat_gt (max (max M ε⁻¹) 1)
  have hd₁ : 1 ≤ d := by exact_mod_cast (le_max_right _ _).trans hd.le
  have hdM : M < d := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hd)
  have hdε : ε⁻¹ < d := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hd)
  have hε₀ : 0 < ε⁻¹ := inv_pos.2 hε.1
  have hle := (ENat.toENNReal_le.2 (h d hd₁)).trans (hM d hd₁ ε hε (by linarith))
  have hlt : Real.exp (Real.log 2 / 2 * (ε⁻¹ + d)) < 2 ^ d := by
    calc Real.exp (Real.log 2 / 2 * (ε⁻¹ + d)) < Real.exp (d * Real.log 2) :=
          Real.exp_lt_exp.2 (by nlinarith [Real.log_pos (one_lt_two : (1 : ℝ) < 2)])
      _ = 2 ^ d := by rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  have hlt' := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt
  push_cast at hle
  simp only [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] at hlt'
  exact hlt'.not_ge hle

end TauCeti
