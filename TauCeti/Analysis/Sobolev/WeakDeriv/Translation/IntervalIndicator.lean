/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Difference quotients of the indicator of an interval

Let `F` be a real normed space, `c : F` and `f = 𝟙_{(a, b)} c` the function equal to `c` on the
open interval `(a, b)` and to `0` elsewhere. This file shows that `f` has bounded `L¹` difference
quotients but no weak derivative, so that the difference-quotient characterisation of Sobolev
functions fails at the exponent `p = 1`, whatever the fibre `F ≠ 0`.

* The translate `f (· + t)` differs from `f` on a set of length `2 min |t| (b - a)`
  (`TauCeti.volume_Ioo_sub_sub_symmDiff_Ioo`), so
  `‖f (· + t) - f‖_{L¹} = 2 min |t| (b - a) ‖c‖`
  (`TauCeti.eLpNorm_indicator_Ioo_comp_add_sub`), and every difference quotient is bounded by
  `‖t⁻¹ • (f (· + t) - f)‖_{L¹} ≤ 2 ‖c‖`
  (`TauCeti.eLpNorm_inv_smul_indicator_Ioo_comp_add_sub_le`), with equality for
  `0 < |t| ≤ b - a`. For a real indicator the upper bound is also the general translation estimate
  for functions of bounded variation
  (`TauCeti.lintegral_enorm_comp_add_sub_le_mul_totalVariationOn`), since the variation measure
  of `𝟙_{(a, b)}` has a unit atom at each endpoint (`TauCeti.Real.variationMeasure_indicator_Ioo`);
  the computation here gives the exact value, for every fibre `F`.
* The distributional derivative of `f` is the atomic measure `(δ_a - δ_b) c`: for every test
  function `φ`, `∫ φ' f = (φ b - φ a) • c` (`TauCeti.integral_lineDeriv_smul_indicator_Ioo`).
* If `a < b` and `c ≠ 0`, `f` has no weak derivative on any open set containing `a` or `b`
  (`TauCeti.not_hasWeakLineDerivOn_indicator_Ioo`), since a weakly differentiable function has no
  jump (`TauCeti.HasWeakLineDerivOn.eq_of_ae_eq_const_Ioo`).

Together, for every nonzero real normed space `F` there is `f ∈ L¹(ℝ; F)` whose difference
quotients all have `L¹` norm at most `2`, but which has no weak derivative on `ℝ`
(`TauCeti.exists_memLp_one_eLpNorm_inv_smul_comp_add_sub_le_not_hasWeakLineDerivOn`). For
`1 < p ≤ ∞` and a fibre with the Radon–Nikodým property, bounded `Lᵖ` difference quotients do
give a weak derivative; the indicator shows that the restriction `1 < p` is needed.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.3 and the remarks following it (the difference-quotient characterisation for
  `1 < p ≤ ∞` and its failure at `p = 1`).
* W. Arendt and M. Kreuter, *Mapping theorems for Sobolev spaces of vector-valued functions*,
  Studia Math. 240 (2018), Theorem 2.2.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal symmDiff Distributions

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}

/-- The open interval `(a, b)` and its translate `(a - t, b - t)` differ on a set of length
`2 min |t| (b - a)`. -/
theorem volume_Ioo_sub_sub_symmDiff_Ioo (a b t : ℝ) :
    volume (Ioo (a - t) (b - t) ∆ Ioo a b) = ENNReal.ofReal (2 * min |t| (b - a)) := by
  rcases le_total b a with hba | hab
  · rw [ENNReal.ofReal_of_nonpos (by linarith [min_le_right |t| (b - a)]),
      Ioo_eq_empty_of_le hba, Ioo_eq_empty_of_le (by linarith)]
    simp
  -- The two intervals overlap in an interval of length `b - a - |t|`, when this is positive.
  have hinter : volume (Ioo (a - t) (b - t) ∩ Ioo a b) = ENNReal.ofReal (b - a - |t|) := by
    rw [Ioo_inter_Ioo, Real.volume_Ioo]
    congr 1
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos ht, max_eq_left (by linarith), min_eq_right (by linarith)]
      ring
  -- Each one-sided difference has length `min |t| (b - a)`.
  have hdiff : ∀ {s u : Set ℝ}, NullMeasurableSet u volume → volume s = ENNReal.ofReal (b - a) →
      volume (s ∩ u) = ENNReal.ofReal (b - a - |t|) →
      volume (s \ u) = ENNReal.ofReal (min |t| (b - a)) := by
    intro s u hu hs hsu
    have hsplit : ENNReal.ofReal (min |t| (b - a)) + ENNReal.ofReal (b - a - |t|) =
        ENNReal.ofReal (b - a) := by
      rcases le_total |t| (b - a) with h | h
      · rw [min_eq_left h, ← ENNReal.ofReal_add (abs_nonneg t) (by linarith)]
        ring_nf
      · rw [min_eq_right h, ENNReal.ofReal_of_nonpos (show b - a - |t| ≤ 0 by linarith),
          add_zero]
    refine (ENNReal.add_left_inj (a := ENNReal.ofReal (b - a - |t|)) ENNReal.ofReal_ne_top).1 ?_
    rw [hsplit, ← hs, ← hsu, add_comm]
    exact measure_inter_add_sdiff₀ s hu
  rw [measure_symmDiff_eq nullMeasurableSet_Ioo nullMeasurableSet_Ioo,
    hdiff nullMeasurableSet_Ioo (by rw [Real.volume_Ioo]; ring_nf) hinter,
    hdiff nullMeasurableSet_Ioo Real.volume_Ioo (by rw [inter_comm, hinter]),
    ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

omit [NormedSpace ℝ F] in
/-- The function equal to `c` on `(a, b)` and to `0` elsewhere differs from its translate by `t`
by `2 min |t| (b - a) ‖c‖` in `L¹`. -/
theorem eLpNorm_indicator_Ioo_comp_add_sub (c : F) (t : ℝ) :
    eLpNorm (fun x => (Ioo a b).indicator (fun _ => c) (x + t) -
        (Ioo a b).indicator (fun _ => c) x) 1 volume =
      ‖c‖ₑ * ENNReal.ofReal (2 * min |t| (b - a)) := by
  have htr : (fun x => (Ioo a b).indicator (fun _ => c) (x + t)) =
      (Ioo (a - t) (b - t)).indicator (fun _ => c) := by
    ext x
    simp only [indicator_apply, mem_Ioo, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
  change eLpNorm ((fun x => (Ioo a b).indicator (fun _ => c) (x + t)) -
    (Ioo a b).indicator (fun _ => c)) 1 volume = _
  rw [htr, eLpNorm_indicator_sub_indicator _ nullMeasurableSet_Ioo nullMeasurableSet_Ioo,
    eLpNorm_indicator_const (nullMeasurableSet_Ioo.symmDiff nullMeasurableSet_Ioo) one_ne_zero
      ENNReal.one_ne_top, volume_Ioo_sub_sub_symmDiff_Ioo]
  simp

/-- **The difference quotients of an interval indicator are bounded in `L¹`.** The function equal
to `c` on `(a, b)` and to `0` elsewhere satisfies `‖t⁻¹ • (f (· + t) - f)‖_{L¹} ≤ 2 ‖c‖` for
every real `t`, with equality when `0 < |t| ≤ b - a`
(`TauCeti.eLpNorm_inv_smul_indicator_Ioo_comp_add_sub_of_abs_le`). -/
theorem eLpNorm_inv_smul_indicator_Ioo_comp_add_sub_le (c : F) (t : ℝ) :
    eLpNorm (fun x => t⁻¹ • ((Ioo a b).indicator (fun _ => c) (x + t) -
        (Ioo a b).indicator (fun _ => c) x)) 1 volume ≤ 2 * ‖c‖ₑ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  refine (eLpNorm_const_smul t⁻¹ (fun x => (Ioo a b).indicator (fun _ => c) (x + t) -
      (Ioo a b).indicator (fun _ => c) x) 1 volume).trans_le ?_
  rw [eLpNorm_indicator_Ioo_comp_add_sub, mul_left_comm, mul_comm (2 : ℝ≥0∞)]
  gcongr
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), norm_inv, Real.norm_eq_abs,
    ← ENNReal.ofReal_ofNat 2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ (abs_pos.2 ht)]
  linarith [min_le_left |t| (b - a)]

/-- **The bound on the difference quotients of an interval indicator is attained.** If
`0 < |t| ≤ b - a`, the function equal to `c` on `(a, b)` and to `0` elsewhere satisfies
`‖t⁻¹ • (f (· + t) - f)‖_{L¹} = 2 ‖c‖`. -/
theorem eLpNorm_inv_smul_indicator_Ioo_comp_add_sub_of_abs_le (c : F) {t : ℝ} (ht : t ≠ 0)
    (htab : |t| ≤ b - a) :
    eLpNorm (fun x => t⁻¹ • ((Ioo a b).indicator (fun _ => c) (x + t) -
        (Ioo a b).indicator (fun _ => c) x)) 1 volume = 2 * ‖c‖ₑ := by
  refine (eLpNorm_const_smul t⁻¹ (fun x => (Ioo a b).indicator (fun _ => c) (x + t) -
      (Ioo a b).indicator (fun _ => c) x) 1 volume).trans ?_
  rw [eLpNorm_indicator_Ioo_comp_add_sub, min_eq_left htab, mul_left_comm, mul_comm (2 : ℝ≥0∞)]
  congr 1
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), norm_inv, Real.norm_eq_abs,
    ← ENNReal.ofReal_ofNat 2]
  congr 1
  field_simp

/-- **The distributional derivative of an interval indicator is atomic.** For `a ≤ b` and every
test function `φ`, `∫ φ' (𝟙_{(a, b)} c) = (φ b - φ a) • c`: the distributional derivative of the
function equal to `c` on `(a, b)` and to `0` elsewhere is `(δ_a - δ_b) c`. -/
theorem integral_lineDeriv_smul_indicator_Ioo [CompleteSpace F] {Ω : Opens ℝ} (hab : a ≤ b) (c : F)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (Ioo a b).indicator (fun _ => c) x = (φ b - φ a) • c := by
  have hφ : Differentiable ℝ (φ : ℝ → ℝ) := φ.contDiff.differentiable (by simp)
  have hφ' : Continuous (deriv (φ : ℝ → ℝ)) := φ.contDiff.continuous_deriv (by simp)
  have hind : (fun x => lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (Ioo a b).indicator (fun _ => c) x) =
      (Ioo a b).indicator fun x => deriv (φ : ℝ → ℝ) x • c := by
    ext x
    simp only [lineDeriv_one, indicator_apply]
    split_ifs <;> simp
  rw [hind, integral_indicator measurableSet_Ioo, integral_smul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ x) (hφ'.intervalIntegrable a b)]

/-- **An interval indicator has no weak derivative.** If `a < b` and `c ≠ 0`, the function equal
to `c` on `(a, b)` and to `0` elsewhere has no weak derivative on any open set containing `a` or
`b`. -/
theorem not_hasWeakLineDerivOn_indicator_Ioo {Ω : Opens ℝ} (hab : a < b) {c : F} (hc : c ≠ 0)
    (hΩ : a ∈ Ω ∨ b ∈ Ω) (g : ℝ → F) :
    ¬HasWeakLineDerivOn volume Ω ((Ioo a b).indicator fun _ => c) g 1 := by
  intro h
  -- Near an endpoint `e`, the indicator is constant on each side of `e`, with different values.
  have key : ∀ e ∈ Ω, ∀ y₀ y₁ : F, y₀ ≠ y₁ → (∃ δ > 0, (∀ x ∈ Ioo (e - δ) e,
      (Ioo a b).indicator (fun _ => c) x = y₀) ∧
      ∀ x ∈ Ioo e (e + δ), (Ioo a b).indicator (fun _ => c) x = y₁) → False := by
    rintro e he y₀ y₁ hy ⟨δ, hδ, h₀, h₁⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen e he
    set r := min ε δ
    have hr : 0 < r := lt_min hε hδ
    have hsub : (⟨Ioo (e - r) (e + r), isOpen_Ioo⟩ : Opens ℝ) ≤ Ω := by
      intro x hx
      refine hball ?_
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hx.1, min_le_left ε δ], by linarith [hx.2, min_le_left ε δ]⟩
    refine hy ((h.mono hsub).eq_of_ae_eq_const_Ioo (c := e) (by linarith) (by linarith) ?_ ?_)
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => h₀ x ?_
      exact ⟨by linarith [hx.1, min_le_right ε δ], hx.2⟩
    · refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => h₁ x ?_
      exact ⟨hx.1, by linarith [hx.2, min_le_right ε δ]⟩
  rcases hΩ with ha | hb
  · refine key a ha 0 c hc.symm ⟨b - a, by linarith, fun x hx => ?_, fun x hx => ?_⟩
    · exact indicator_of_notMem (s := Ioo a b) (fun hx' => by linarith [hx.2, hx'.1]) _
    · exact indicator_of_mem (s := Ioo a b) ⟨hx.1, by linarith [hx.2]⟩ _
  · refine key b hb c 0 hc ⟨b - a, by linarith, fun x hx => ?_, fun x hx => ?_⟩
    · exact indicator_of_mem (s := Ioo a b) ⟨by linarith [hx.1], hx.2⟩ _
    · exact indicator_of_notMem (s := Ioo a b) (fun hx' => by linarith [hx.1, hx'.2]) _

/-- **Bounded difference quotients do not give a weak derivative in `L¹`.** For every nonzero
real normed space `F` there is `f ∈ L¹(ℝ; F)` with `‖t⁻¹ • (f (· + t) - f)‖_{L¹} ≤ 2` for every
real `t` which has no weak derivative on `ℝ`: the indicator of `(0, 1)` times a unit vector. For
`1 < p ≤ ∞` and a fibre with the Radon–Nikodým property, bounded `Lᵖ` difference quotients do give
a weak derivative. -/
theorem exists_memLp_one_eLpNorm_inv_smul_comp_add_sub_le_not_hasWeakLineDerivOn [Nontrivial F] :
    ∃ f : ℝ → F, MemLp f 1 volume ∧
      (∀ t : ℝ, eLpNorm (fun x => t⁻¹ • (f (x + t) - f x)) 1 volume ≤ 2) ∧
      ∀ g : ℝ → F, ¬HasWeakLineDerivOn volume ⊤ f g 1 := by
  obtain ⟨c, hc⟩ := exists_norm_eq F zero_le_one
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hmem : MemLp ((Ioo (0 : ℝ) 1).indicator fun _ => c) 1 volume :=
    memLp_indicator_const 1 nullMeasurableSet_Ioo c (Or.inr (by simp))
  refine ⟨(Ioo (0 : ℝ) 1).indicator fun _ => c, hmem, fun t => ?_,
    fun g => not_hasWeakLineDerivOn_indicator_Ioo zero_lt_one hc0 (Or.inl (Opens.mem_top _)) g⟩
  have hc' : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
  simpa [hc'] using eLpNorm_inv_smul_indicator_Ioo_comp_add_sub_le (a := 0) (b := 1) c t

end TauCeti
