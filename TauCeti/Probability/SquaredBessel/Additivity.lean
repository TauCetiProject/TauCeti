/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SquaredBessel.Basic
public import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Basic
import TauCeti.Probability.Independence.NullMeasurable

/-!
# Additivity of the squared Bessel laws

The sum of two independent squared Bessel processes of dimensions `δ` and `δ'` started at `x` and
`x'` is a squared Bessel process of dimension `δ + δ'` started at `x + x'`. This is the theorem of
Shiga and Watanabe, here for the laws `TauCeti.Probability.IsBESQLaw` on a horizon `T ∈ [0, ∞]`.
The theorems assume nothing about the signs of `δ` and `δ'`, but on a horizon `T > 0` and for a
finite nonzero measure the law exists only for nonnegative dimensions.

The Laplace identity of a squared Bessel process `Z` conditions on the past of `Z`. If `Y` is
independent of `Z`, it also holds conditionally on the past of `Z` together with `Y`
(`TauCeti.Probability.IsBESQLaw.lintegral_mul_exp_of_indepFun`): freeze the value of `Y` and
integrate over it at the end. Applying this to `Z` given the path of `Z'`, and then to `Z'` given
the path of `Z`, moves both processes from the level `b` to the level `a`, and the powers of
`1 + 2λ(b - a)` multiply. Zeitouni's notes, Lemma 4.1, prove the same statement for solutions of the
squared Bessel stochastic differential equation, by Itô's formula; no stochastic calculus is used
here.

Independence is `ProbabilityTheory.IndepFun` of the two paths on `[0, T]`. The paths are
null-measurable (`TauCeti.Probability.IsBESQLaw.nullMeasurable_path`), so independence stated as
factorization of lower integrals gives this hypothesis by
`ProbabilityTheory.indepFun_iff_lintegral_mul_eq_of_nullMeasurable`.

## Main statements

* `TauCeti.Probability.IsBESQLaw.lintegral_mul_exp_of_indepFun`: the Laplace identity of a squared
  Bessel process with an additional independent variable in the functional of the past.
* `TauCeti.Probability.IsBESQLaw.add`: **additivity** of the squared Bessel laws.

## References

* Ofer Zeitouni, *Lecture 2: Local time for Brownian motion*, lecture notes,
  https://cims.nyu.edu/~zeitouni/lecture2.pdf: §4, Lemma 4.1 (additivity).
* Tokuzo Shiga and Shinzo Watanabe, *Bessel diffusions as a one-parameter family of diffusion
  processes*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 27 (1973), 37–46 (the
  original source of additivity).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability.IsBESQLaw

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} {δ δ' x x' : ℝ}
  {T : ℝ≥0∞} {Z Z' : ℝ≥0 → Ω → ℝ}

/-- **The squared Bessel Laplace transition given an independent variable.** The Laplace identity of
a squared Bessel process `Z` still holds when the functional of the path on `[0, a]` also depends on
a random variable `Y` independent of the path of `Z`. -/
theorem lintegral_mul_exp_of_indepFun [IsFiniteMeasure P] (hZ : IsBESQLaw P δ x T Z) {Y : Ω → β}
    (hY : NullMeasurable Y P)
    (hind : (fun ω (h : {h : ℝ≥0 // (h : ℝ≥0∞) ≤ T}) ↦ Z h ω) ⟂ᵢ[P] Y) {a b : ℝ≥0} (hab : a ≤ b)
    (hbT : (b : ℝ≥0∞) ≤ T) {lam : ℝ} (hlam : 0 < lam) {G : (Set.Iic a → ℝ) × β → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ω, G (fun c : Set.Iic a ↦ Z c ω, Y ω) * ENNReal.ofReal (Real.exp (-(lam * Z b ω))) ∂P =
      ENNReal.ofReal ((1 + 2 * lam * ((b : ℝ) - a)) ^ (-(δ / 2))) *
        ∫⁻ ω, G (fun c : Set.Iic a ↦ Z c ω, Y ω) *
          ENNReal.ofReal (Real.exp (-(lam / (1 + 2 * lam * ((b : ℝ) - a)) * Z a ω))) ∂P := by
  have hcT (c : Set.Iic a) : ((c : ℝ≥0) : ℝ≥0∞) ≤ T :=
    (ENNReal.coe_le_coe.2 (c.property.trans hab)).trans hbT
  -- Both sides are expectations of functions of the path and of `Y`.
  have key (d : {h : ℝ≥0 // (h : ℝ≥0∞) ≤ T}) (r : ℝ) :
      ∫⁻ ω, G (fun c : Set.Iic a ↦ Z c ω, Y ω) * ENNReal.ofReal (Real.exp (-(r * Z d ω))) ∂P =
        ∫⁻ ω', ∫⁻ ω, G (fun c : Set.Iic a ↦ Z c ω, Y ω') *
          ENNReal.ofReal (Real.exp (-(r * Z d ω))) ∂P ∂P :=
    hind.symm.lintegral_comp_prodMk_eq_lintegral_lintegral_of_nullMeasurable hY
      hZ.nullMeasurable_path
      (F := fun p ↦ G (fun c ↦ p.2 ⟨c, hcT c⟩, p.1) * ENNReal.ofReal (Real.exp (-(r * p.2 d))))
      (by fun_prop)
  rw [key ⟨b, hbT⟩, key ⟨a, hcT ⟨a, le_rfl⟩⟩, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun ω' ↦ hZ.lintegral_mul_exp a b hab hbT lam hlam
    (fun z ↦ G (z, Y ω')) (hG.comp measurable_prodMk_right)

/-- **Additivity of the squared Bessel laws** (Shiga and Watanabe; Zeitouni, *Lecture 2*,
Lemma 4.1). If `Z` and `Z'` have the squared Bessel laws of dimensions `δ` and `δ'` from `x` and
`x'` on the horizon `T`, and their paths up to `T` are independent, then `Z + Z'` has the squared
Bessel law of dimension `δ + δ'` from `x + x'`. -/
theorem add [IsFiniteMeasure P] (hZ : IsBESQLaw P δ x T Z) (hZ' : IsBESQLaw P δ' x' T Z')
    (hind : (fun ω (h : {h : ℝ≥0 // (h : ℝ≥0∞) ≤ T}) ↦ Z h ω) ⟂ᵢ[P]
      fun ω (h : {h : ℝ≥0 // (h : ℝ≥0∞) ≤ T}) ↦ Z' h ω) :
    IsBESQLaw P (δ + δ') (x + x') T (Z + Z') where
  aemeasurable h hh := (hZ.aemeasurable h hh).add (hZ'.aemeasurable h hh)
  ae_continuousOn := (hZ.ae_continuousOn.and hZ'.ae_continuousOn).mono fun _ hω ↦ hω.1.add hω.2
  ae_nonneg h hh := ((hZ.ae_nonneg h hh).and (hZ'.ae_nonneg h hh)).mono fun _ hω ↦
    add_nonneg hω.1 hω.2
  ae_eq_start := (hZ.ae_eq_start.and hZ'.ae_eq_start).mono fun _ hω ↦ congrArg₂ (· + ·) hω.1 hω.2
  lintegral_mul_exp a b hab hbT lam hlam G hG := by
    have hcT (c : Set.Iic a) : ((c : ℝ≥0) : ℝ≥0∞) ≤ T :=
      (ENNReal.coe_le_coe.2 (c.property.trans hab)).trans hbT
    have hpos : 0 < 1 + 2 * lam * ((b : ℝ) - a) := by
      nlinarith [NNReal.coe_le_coe.2 hab]
    set μ := lam / (1 + 2 * lam * ((b : ℝ) - a))
    -- Move `Z` from `b` to `a` given the path of `Z'`, then `Z'` given the path of `Z`.
    have h₁ := hZ.lintegral_mul_exp_of_indepFun hZ'.nullMeasurable_path hind hab hbT hlam
      (G := fun p ↦ G (fun c ↦ p.1 c + p.2 ⟨c, hcT c⟩) *
        ENNReal.ofReal (Real.exp (-(lam * p.2 ⟨b, hbT⟩)))) (by fun_prop)
    have h₂ := hZ'.lintegral_mul_exp_of_indepFun hZ.nullMeasurable_path hind.symm hab hbT hlam
      (G := fun p ↦ G (fun c ↦ p.2 ⟨c, hcT c⟩ + p.1 c) *
        ENNReal.ofReal (Real.exp (-(μ * p.2 ⟨a, hcT ⟨a, le_rfl⟩⟩)))) (by fun_prop)
    have hpow : (1 + 2 * lam * ((b : ℝ) - a)) ^ (-((δ + δ') / 2)) =
        (1 + 2 * lam * ((b : ℝ) - a)) ^ (-(δ / 2)) *
          (1 + 2 * lam * ((b : ℝ) - a)) ^ (-(δ' / 2)) := by
      rw [← Real.rpow_add hpos]
      congr 1
      ring
    calc ∫⁻ ω, G (fun c ↦ (Z + Z') c ω) *
          ENNReal.ofReal (Real.exp (-(lam * (Z + Z') b ω))) ∂P
        = ∫⁻ ω, G (fun c ↦ Z c ω + Z' c ω) * ENNReal.ofReal (Real.exp (-(lam * Z' b ω))) *
            ENNReal.ofReal (Real.exp (-(lam * Z b ω))) ∂P :=
          lintegral_congr fun ω ↦ by
            simp only [Pi.add_apply, mul_add, neg_add, ENNReal.ofReal_exp_add]
            ring
      _ = _ := h₁
      _ = ENNReal.ofReal ((1 + 2 * lam * ((b : ℝ) - a)) ^ (-(δ / 2))) *
            ∫⁻ ω, G (fun c ↦ Z c ω + Z' c ω) * ENNReal.ofReal (Real.exp (-(μ * Z a ω))) *
              ENNReal.ofReal (Real.exp (-(lam * Z' b ω))) ∂P := by
          congr 1
          exact lintegral_congr fun ω ↦ mul_right_comm _ _ _
      _ = _ := by
          rw [h₂, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← hpow]
          congr 1
          exact lintegral_congr fun ω ↦ by
            simp only [Pi.add_apply, mul_add, neg_add, ENNReal.ofReal_exp_add]
            exact mul_assoc _ _ _

end TauCeti.Probability.IsBESQLaw
