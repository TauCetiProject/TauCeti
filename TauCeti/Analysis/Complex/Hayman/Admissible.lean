/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Complex.Hayman.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Laurent.Darboux
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Hayman-admissible functions and Hayman's theorem

Let `G` be holomorphic on the disc of radius `ρ ∈ (0, ∞]`, and let `a(r) = r G′(r)/G(r)` and
`b(r) = r a′(r)` be Hayman's saddle-point quantities (`TauCeti.haymanA`, `TauCeti.haymanB`). The
function `G` is *Hayman-admissible* (`TauCeti.IsHaymanAdmissible`) when it is real and positive at
the real points `r` near `ρ`, `b(r) → ∞` as `r → ρ⁻`, and for some angle `θ₀(r) ∈ (0, π)`, as
`r → ρ⁻`,

* (locality) `G(r e^{iθ}) = G(r) e^{iθ a(r) - θ² b(r)/2} (1 + o(1))` uniformly in `|θ| ≤ θ₀(r)`;
* (decay) `G(r e^{iθ}) = o(G(r)/√b(r))` uniformly in `θ₀(r) ≤ |θ| ≤ π`.

For such a function the saddle-point method gives the coefficients `aₙ` of the power series of `G`.
Uniformly in `n`, the Boltzmann weights `aₙ rⁿ/G(r)` follow the Gaussian density with mean `a(r)`
and variance `b(r)`, up to an error `o(1/√b(r))`. At a radius `ζₙ` with `a(ζₙ) = n` the exponent of
the Gaussian vanishes, and this is **Hayman's theorem** `aₙ ∼ G(ζₙ)/(ζₙⁿ √(2π b(ζₙ)))`.

The coefficients need not be nonnegative, or even real: only the values of `G` at the real points
near `ρ` are assumed to be so. No hypothesis on the growth of `a` is needed either: `a(r) → ∞`
follows from admissibility.

## Main definitions

* `TauCeti.IsHaymanAdmissible G R₀ ρ`: `G` is Hayman-admissible on the disc of radius `ρ`, and real
  and positive on `(R₀, ρ)`.

## Main results

* `TauCeti.IsHaymanAdmissible.boltzmann_gaussian`: the local Gaussian law
  `aₙ rⁿ/G(r) = (2π b(r))^(-1/2) (exp(-(a(r) - n)²/(2 b(r))) + o(1))` as `r → ρ⁻`, uniformly in the
  integers `n`, with `aₙ = 0` for `n < 0`.
* `TauCeti.IsHaymanAdmissible.tendsto_haymanA`: `a(r) → ∞` as `r → ρ⁻`.
* `TauCeti.IsHaymanAdmissible.exists_strictMonoOn_haymanA`: `a` is continuous and strictly
  increasing near `ρ`, so there the saddle-point equation `a(r) = x` has at most one root.
* `TauCeti.IsHaymanAdmissible.exists_tendsto_haymanA_eq_natCast`: the saddle-point equation
  `a(ζₙ) = n` is solvable for all large `n`, with `ζₙ → ρ⁻`.
* `TauCeti.IsHaymanAdmissible.coeff_isEquivalent`: Hayman's theorem.
* `TauCeti.IsHaymanAdmissible.exists_tendsto_sq_mul_haymanB`: the angle `θ₀` satisfies
  `θ₀(r)² b(r) → ∞`, so the arc `|θ| ≤ θ₀(r)` is wide compared with the Gaussian on it.

The exponential function is admissible, and Hayman's theorem for it is Stirling's formula: see
`TauCeti.Examples.Analysis.Complex.HaymanChecks`.

## References

* W. K. Hayman, *A generalisation of Stirling's formula*, J. Reine Angew. Math. 196 (1956), 67–95.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Chapter VIII: Definition VIII.1, p. 565; Theorem VIII.4, pp. 565–566; Proposition VIII.5, p. 567;
  Notes VIII.9 and VIII.10, pp. 567–568.
* R. Wong, *Asymptotic Approximations of Integrals*, Academic Press, 1989, Chapter II, § 7:
  conditions (F₁)–(F₃), p. 123; Lemmas 2 and 3, pp. 124–125; Theorem 6, p. 126.
-/

public section

noncomputable section

open Complex Filter Topology Metric Asymptotics MeasureTheory
open scoped ENNReal Real

namespace TauCeti

/-- **Hayman admissibility.** The function `G` is holomorphic on the disc of radius `ρ`, real and
positive on `(R₀, ρ)`, `b(r) → ∞` as `r → ρ⁻`, and there is an angle `θ₀(r) ∈ (0, π)` such that, as
`r → ρ⁻`, `G(r e^{iθ})` is `G(r) e^{iθ a(r) - θ² b(r)/2} (1 + o(1))` uniformly in `|θ| ≤ θ₀(r)` and
`o(G(r)/√b(r))` uniformly in `θ₀(r) ≤ |θ| ≤ π`. Here `a` and `b` are `TauCeti.haymanA G` and
`TauCeti.haymanB G`. This is Definition VIII.1 of Flajolet–Sedgewick with the capture condition in
Hayman's form `b(r) → ∞`. -/
structure IsHaymanAdmissible (G : ℂ → ℂ) (R₀ : ℝ) (ρ : ℝ≥0∞) : Prop where
  /-- `G` is holomorphic on the disc of radius `ρ`. -/
  differentiableOn : DifferentiableOn ℂ G (eball 0 ρ)
  /-- The interval `(R₀, ρ)` consists of positive reals. -/
  nonneg : 0 ≤ R₀
  /-- The interval `(R₀, ρ)` is nonempty. -/
  lt_radius : ENNReal.ofReal R₀ < ρ
  /-- `G` is real and positive on `(R₀, ρ)`. -/
  pos : ∀ r : ℝ, R₀ < r → ENNReal.ofReal r < ρ → (G r).im = 0 ∧ 0 < (G r).re
  /-- The capture condition `b(r) → ∞`. -/
  tendsto_b : Tendsto (haymanB G) (leftNhdsRadius ρ) atTop
  /-- Locality and decay, for one angle `θ₀(r) ∈ (0, π)`. -/
  locality_decay : ∃ θ₀ : ℝ → ℝ,
    (∀ r : ℝ, R₀ < r → ENNReal.ofReal r < ρ → 0 < θ₀ r ∧ θ₀ r < π) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, |θ| ≤ θ₀ r →
      ‖G (r * exp (θ * I)) -
          G r * exp (θ * haymanA G r * I - θ ^ 2 * haymanB G r / 2)‖ ≤
        ε * (G r).re * Real.exp (-(θ ^ 2 * haymanB G r / 2))) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, θ₀ r ≤ |θ| → |θ| ≤ π →
      ‖G (r * exp (θ * I))‖ ≤ ε * (G r).re / √(haymanB G r))

/-! ### The saddle-point estimate on one circle

In this section `F θ` stands for `G(r e^{iθ})` on a fixed circle, `g = G(r)`, `A = a(r)`,
`B = b(r)`, and `t = θ₀(r)`. -/

section Circle

variable {F : ℝ → ℂ} {g A B t ε : ℝ}

/-- The modulus of the Gaussian approximation. -/
private theorem norm_gaussian_term (g A B θ : ℝ) (hg : 0 < g) :
    ‖(g : ℂ) * exp (θ * A * I - θ ^ 2 * B / 2)‖ = g * Real.exp (-(θ ^ 2 * B / 2)) := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg hg.le, norm_exp]
  congr 2
  rw [show (θ * A * I - θ ^ 2 * B / 2 : ℂ) = ((-(θ ^ 2 * B / 2) : ℝ) : ℂ) + (θ * A : ℝ) * I by
    push_cast; ring]
  simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- Locality and decay at the endpoint `θ = t` make the Gaussian small there. -/
private theorem exp_neg_sq_mul_le (hg : 0 < g) (ht : 0 < t) (htπ : t < π) (hε : ε ≤ 1 / 2)
    (hloc : ∀ θ : ℝ, |θ| ≤ t → ‖F θ - g * exp (θ * A * I - θ ^ 2 * B / 2)‖ ≤
      ε * g * Real.exp (-(θ ^ 2 * B / 2)))
    (hdec : ∀ θ : ℝ, t ≤ |θ| → |θ| ≤ π → ‖F θ‖ ≤ ε * g / √B) :
    Real.exp (-(t ^ 2 * B / 2)) ≤ 2 * (ε / √B) := by
  have habs := abs_of_pos ht
  have h₁ := hloc t habs.le
  have h₂ := hdec t habs.ge (habs.trans_le htπ.le)
  have h₃ := norm_sub_norm_le ((g : ℂ) * exp (t * A * I - t ^ 2 * B / 2)) (F t)
  rw [norm_gaussian_term _ _ _ _ hg, norm_sub_rev] at h₃
  set E := Real.exp (-(t ^ 2 * B / 2))
  have : 0 < E := Real.exp_pos _
  have h₄ : g * ((1 - ε) * E) ≤ g * (ε / √B) := by
    calc g * ((1 - ε) * E) = g * E - ε * g * E := by ring
      _ ≤ ε * g / √B := by linarith
      _ = g * (ε / √B) := by ring
  have h₅ := le_of_mul_le_mul_left h₄ hg
  have h₆ : 1 / 2 * E ≤ (1 - ε) * E := by gcongr; linarith
  linarith

/-- The Fourier integral of the Gaussian approximation is the Gaussian density with mean `A` and
variance `B`. -/
private theorem integral_gaussian_phase (hB : 0 < B) (A x : ℝ) :
    ∫ θ : ℝ, exp (-(x * θ * I)) * exp (θ * A * I - θ ^ 2 * B / 2) =
      2 * π * (Real.exp (-((A - x) ^ 2 / (2 * B))) / √(2 * π * B) : ℝ) := by
  have hb : 0 < ((B / 2 : ℝ) : ℂ).re := by simpa using hB
  have h := fourierIntegral_gaussian hb ((A - x : ℝ) : ℂ)
  have hroot : ((π / (B / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = ((2 * π / √(2 * π * B) : ℝ) : ℂ) := by
    rw [show (π / (B / 2 : ℝ) : ℂ) = ((π / (B / 2) : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow, show π / (B / 2) = (2 * π) ^ 2 / (2 * π * B) by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  rw [hroot] at h
  calc _ = ∫ θ : ℝ, exp (I * ((A - x : ℝ) : ℂ) * θ) * exp (-((B / 2 : ℝ) : ℂ) * θ ^ 2) := by
        refine integral_congr_ae (.of_forall fun θ ↦ ?_)
        simp only [← Complex.exp_add]
        congr 1
        push_cast
        ring
    _ = _ := by
        rw [h, show -((A - x : ℝ) : ℂ) ^ 2 / (4 * ((B / 2 : ℝ) : ℂ)) =
          ((-((A - x) ^ 2 / (2 * B)) : ℝ) : ℂ) by push_cast; field_simp; ring, ← ofReal_exp]
        push_cast
        ring

/-- A majorant, on the whole line, of the error of the Gaussian approximation. -/
private theorem norm_indicator_sub_le (hg : 0 < g) (hB : 1 ≤ B) (ht : 0 < t) (htπ : t < π)
    (hε₀ : 0 < ε) (hε : ε ≤ 1 / 2)
    (hloc : ∀ θ : ℝ, |θ| ≤ t → ‖F θ - g * exp (θ * A * I - θ ^ 2 * B / 2)‖ ≤
      ε * g * Real.exp (-(θ ^ 2 * B / 2)))
    (hdec : ∀ θ : ℝ, t ≤ |θ| → |θ| ≤ π → ‖F θ‖ ≤ ε * g / √B) (θ : ℝ) :
    ‖(Set.Ioc (-π) π).indicator F θ - g * exp (θ * A * I - θ ^ 2 * B / 2)‖ ≤
      ε * g * Real.exp (-(B / 2) * θ ^ 2) +
        (Set.Ioc (-π) π).indicator (fun _ ↦ ε * g / √B) θ +
        √(2 * ε) * g * Real.exp (-(B / 4) * θ ^ 2) := by
  have hind : 0 ≤ (Set.Ioc (-π) π).indicator (fun _ ↦ ε * g / √B) θ :=
    Set.indicator_nonneg (fun _ _ ↦ by positivity) θ
  rcases le_total |θ| t with h | h
  · have hmem : θ ∈ Set.Ioc (-π) π :=
      ⟨(neg_lt_neg htπ).trans_le (abs_le.1 h).1, (abs_le.1 h).2.trans htπ.le⟩
    rw [Set.indicator_of_mem hmem]
    refine (hloc θ h).trans ?_
    rw [show -(θ ^ 2 * B / 2) = -(B / 2) * θ ^ 2 by ring, add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · -- Beyond `t` both terms are small separately.
    have hF : ‖(Set.Ioc (-π) π).indicator F θ‖ ≤
        (Set.Ioc (-π) π).indicator (fun _ ↦ ε * g / √B) θ := by
      rw [norm_indicator_eq_indicator_norm]
      exact Set.indicator_le_indicator' fun hθ ↦ hdec θ h (abs_le.2 ⟨hθ.1.le, hθ.2⟩)
    have hsq : t ^ 2 ≤ θ ^ 2 := by simpa using pow_le_pow_left₀ ht.le h 2
    have hE : Real.exp (-(t ^ 2 * B / 2)) ≤ 2 * ε :=
      (exp_neg_sq_mul_le hg ht htπ hε hloc hdec).trans (by
        gcongr
        exact div_le_self hε₀.le (Real.one_le_sqrt.2 hB))
    have hhalf : Real.exp (-(B / 4) * θ ^ 2) ≤ √(2 * ε) := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ hE)
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]
      push_cast
      nlinarith
    have hgauss : ‖(g : ℂ) * exp (θ * A * I - θ ^ 2 * B / 2)‖ ≤
        √(2 * ε) * g * Real.exp (-(B / 4) * θ ^ 2) := by
      rw [norm_gaussian_term _ _ _ _ hg]
      calc g * Real.exp (-(θ ^ 2 * B / 2))
          = Real.exp (-(B / 4) * θ ^ 2) * g * Real.exp (-(B / 4) * θ ^ 2) := by
            rw [mul_comm (Real.exp _) g, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by gcongr
    have hpos : 0 ≤ ε * g * Real.exp (-(B / 2) * θ ^ 2) := by positivity
    linarith [norm_sub_le ((Set.Ioc (-π) π).indicator F θ)
      ((g : ℂ) * exp (θ * A * I - θ ^ 2 * B / 2))]

/-- The majorant of `norm_indicator_sub_le` is integrable. -/
private theorem integrable_majorant (hB : 0 < B) :
    Integrable fun θ : ℝ ↦ ε * g * Real.exp (-(B / 2) * θ ^ 2) +
        (Set.Ioc (-π) π).indicator (fun _ ↦ ε * g / √B) θ +
        √(2 * ε) * g * Real.exp (-(B / 4) * θ ^ 2) :=
  (((integrable_exp_neg_mul_sq (half_pos hB)).const_mul _).add
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp)))).add
    ((integrable_exp_neg_mul_sq (by positivity)).const_mul _)

/-- The integral of the majorant of `norm_indicator_sub_le`, relative to `2πg`, is `O(√(ε/B))`. -/
private theorem integral_majorant_le (hg : 0 < g) (hB : 0 < B) (hε₀ : 0 < ε) (hε : ε ≤ 1 / 2) :
    ∫ θ : ℝ, (ε * g * Real.exp (-(B / 2) * θ ^ 2) +
        (Set.Ioc (-π) π).indicator (fun _ ↦ ε * g / √B) θ +
        √(2 * ε) * g * Real.exp (-(B / 4) * θ ^ 2)) ≤ 2 * π * g * (3 * √ε / √B) := by
  have h₁ := (integrable_exp_neg_mul_sq (half_pos hB)).const_mul (ε * g)
  have h₂ : Integrable ((Set.Ioc (-π) π).indicator fun _ : ℝ ↦ ε * g / √B) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have h₃ := (integrable_exp_neg_mul_sq (by positivity : 0 < B / 4)).const_mul (√(2 * ε) * g)
  have h₁₂ : Integrable fun θ : ℝ ↦ ε * g * Real.exp (-(B / 2) * θ ^ 2) +
      (Set.Ioc (-π) π).indicator (fun _ ↦ ε * g / √B) θ := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    integral_gaussian, integral_gaussian, integral_indicator_const _ measurableSet_Ioc,
    Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
  have hs : ε ≤ √ε := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsπ : √2 * √π ≤ π := by
    rw [← Real.sqrt_mul zero_le_two, Real.sqrt_le_left Real.pi_pos.le]
    nlinarith [Real.two_le_pi]
  have e₁ : √(π / (B / 2)) = √2 * √π / √B := by
    rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_div (by positivity)]; congr 1; field_simp
  have e₂ : √(2 * ε) * √(π / (B / 4)) = 2 * √2 * √ε * √π / √B := by
    rw [show π / (B / 4) = 2 ^ 2 * π / B by field_simp; norm_num, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity) π, Real.sqrt_sq zero_le_two, Real.sqrt_mul zero_le_two]
    ring
  calc _ = g / √B * (ε * (√2 * √π) + 2 * π * ε + 2 * √ε * (√2 * √π)) := by
        rw [e₁, mul_right_comm (√(2 * ε)), e₂]; ring
    _ ≤ g / √B * (√ε * (2 * π) + 2 * π * √ε + 2 * √ε * π) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hn₁ : ε * (√2 * √π) ≤ √ε * π := by gcongr
        have hn₂ : √ε * (√2 * √π) ≤ √ε * π := by gcongr
        have hn₃ : 2 * π * ε ≤ 2 * π * √ε := by gcongr
        have hn₄ : 0 ≤ √ε * π := by positivity
        linarith
    _ = _ := by ring

/-- **The saddle-point estimate.** The Fourier coefficients of `F`, divided by `g`, are the values
of the Gaussian density with mean `A` and variance `B`, up to an error `3 √(ε/B)`. -/
private theorem norm_integral_div_sub_gaussian_le (hF : Continuous F) (hg : 0 < g) (hB : 1 ≤ B)
    (ht : 0 < t) (htπ : t < π) (hε₀ : 0 < ε) (hε : ε ≤ 1 / 2)
    (hloc : ∀ θ : ℝ, |θ| ≤ t → ‖F θ - g * exp (θ * A * I - θ ^ 2 * B / 2)‖ ≤
      ε * g * Real.exp (-(θ ^ 2 * B / 2)))
    (hdec : ∀ θ : ℝ, t ≤ |θ| → |θ| ≤ π → ‖F θ‖ ≤ ε * g / √B) (x : ℝ) :
    ‖(2 * π : ℂ)⁻¹ * (∫ θ in -π..π, exp (-(x * θ * I)) * F θ) / g -
      (Real.exp (-((A - x) ^ 2 / (2 * B))) / √(2 * π * B) : ℝ)‖ ≤ 3 * √ε / √B := by
  have hB₀ : 0 < B := one_pos.trans_le hB
  have hphase (θ : ℝ) : ‖exp (-(x * θ * I))‖ = 1 := by
    rw [← neg_mul, ← ofReal_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
  -- Both terms are integrals over the line, against the same phase.
  have h₁ : Integrable fun θ : ℝ ↦ exp (-(x * θ * I)) * (Set.Ioc (-π) π).indicator F θ := by
    have : Integrable ((Set.Ioc (-π) π).indicator fun θ : ℝ ↦ exp (-(x * θ * I)) * F θ) :=
      (integrable_indicator_iff measurableSet_Ioc).2
        ((show Continuous fun θ : ℝ ↦ exp (-(x * θ * I)) * F θ by fun_prop).integrableOn_Ioc)
    exact this.congr (.of_forall fun θ ↦ by simp only [Set.indicator_apply, mul_ite, mul_zero])
  have h₂ : Integrable fun θ : ℝ ↦
      exp (-(x * θ * I)) * (g * exp (θ * A * I - θ ^ 2 * B / 2)) := by
    refine ((integrable_exp_neg_mul_sq (half_pos hB₀)).const_mul g).mono'
      (by fun_prop) (.of_forall fun θ ↦ ?_)
    rw [norm_mul, hphase, one_mul, norm_gaussian_term _ _ _ _ hg]
    exact le_of_eq (by congr 2; ring)
  have hint : (∫ θ in -π..π, exp (-(x * θ * I)) * F θ) -
      g * (2 * π * (Real.exp (-((A - x) ^ 2 / (2 * B))) / √(2 * π * B) : ℝ)) =
      ∫ θ : ℝ, exp (-(x * θ * I)) *
        ((Set.Ioc (-π) π).indicator F θ - g * exp (θ * A * I - θ ^ 2 * B / 2)) := by
    simp_rw [mul_sub]
    rw [integral_sub h₁ h₂, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← integral_indicator measurableSet_Ioc, ← integral_gaussian_phase hB₀, ← integral_const_mul]
    simp only [Set.indicator_mul_right, mul_left_comm]
  have hbound := norm_integral_le_of_norm_le (integrable_majorant (ε := ε) (g := g) hB₀)
    (.of_forall fun θ ↦ by
      rw [norm_mul, hphase, one_mul]
      exact norm_indicator_sub_le hg hB ht htπ hε₀ hε hloc hdec θ :
      ∀ᵐ θ : ℝ, ‖exp (-(x * θ * I)) * ((Set.Ioc (-π) π).indicator F θ -
        g * exp (θ * A * I - θ ^ 2 * B / 2))‖ ≤ _)
  rw [← hint] at hbound
  replace hbound := hbound.trans (integral_majorant_le hg hB₀ hε₀ hε)
  have hgC : (g : ℂ) ≠ 0 := ofReal_ne_zero.2 hg.ne'
  have hπC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hnorm : ‖(2 * π * g : ℂ)‖ = 2 * π * g := by
    rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * π * g)
  rw [← hnorm, ← norm_mul, hnorm]
  refine le_of_eq_of_le (congrArg _ ?_) hbound
  generalize (∫ θ in -π..π, exp (-(x * θ * I)) * F θ) = J
  field_simp

/-- The Laurent coefficients on a circle about `0`, as integrals over the angle in `[-π, π]`. -/
private theorem circleLaurentCoeff_mul_zpow (G : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (n : ℤ) :
    circleLaurentCoeff G 0 r n * (r : ℂ) ^ n =
      (2 * π : ℂ)⁻¹ * ∫ θ in -π..π, exp (-((n : ℝ) * θ * I)) * G (r * exp (θ * I)) := by
  have hper : Function.Periodic
      (fun θ : ℝ ↦ exp (-((n : ℝ) * θ * I)) * G (r * exp (θ * I))) (2 * π) := fun θ ↦ by
    have h₁ : -((n : ℝ) * (θ + 2 * π : ℝ) * I) = -((n : ℝ) * θ * I) - n * (2 * π * I) := by
      push_cast; ring
    have h₂ : ((θ + 2 * π : ℝ) : ℂ) * I = θ * I + 2 * π * I := by push_cast; ring
    simp only [h₁, h₂, exp_periodic.sub_int_mul_eq n, exp_periodic _]
  have hshift := hper.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at hshift
  have h := zpow_smul_circleLaurentCoeff_eq_fourierCoeffOn G 0 hr.ne' n
  rw [AddCircle.fourierCoeffOn_eq_integral] at h
  rw [← hshift, mul_comm, ← ofReal_zpow, ← real_smul, h, real_smul]
  push_cast [sub_zero, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [circleMap_zero, smul_eq_mul, AddCircle.fourier_coe_apply]
  congr 2
  push_cast [sub_zero]
  field_simp

/-- The coefficients of a power series on a disc are its Laurent coefficients on every circle
inside, the negative-degree ones being zero. -/
private theorem circleLaurentCoeff_eq_of_hasSum {G : ℂ → ℂ} {ρ : ℝ≥0∞} {a : ℕ → ℂ}
    (ha : ∀ z ∈ eball (0 : ℂ) ρ, HasSum (fun n ↦ a n * z ^ n) (G z)) {r : ℝ} (hr : 0 < r)
    (hrρ : ENNReal.ofReal r < ρ) (n : ℤ) :
    circleLaurentCoeff G 0 r n = if 0 ≤ n then a n.toNat else 0 := by
  rw [(hasFPowerSeriesOnBall_of_hasSum_mul_pow (zero_le.trans_lt hrρ) ha
    ).hasLaurentSeriesOnAnnulus.circleLaurentCoeff_eq hr hrρ n]
  simp

end Circle

/-! ### Basic properties of admissible functions -/

namespace IsHaymanAdmissible

variable {G : ℂ → ℂ} {R₀ : ℝ} {ρ : ℝ≥0∞}

/-- The radius of the disc of an admissible function is positive. -/
theorem radius_pos (hG : IsHaymanAdmissible G R₀ ρ) : 0 < ρ :=
  zero_le.trans_lt hG.lt_radius

/-- An admissible function is real at the real points of `(R₀, ρ)`. -/
theorem ofReal_re (hG : IsHaymanAdmissible G R₀ ρ) {r : ℝ} (hr : R₀ < r)
    (hrρ : ENNReal.ofReal r < ρ) : ((G r).re : ℂ) = G r :=
  Complex.ext rfl (by simp [(hG.pos r hr hrρ).1])

/-- As `r → ρ⁻`, `r` eventually lies in the interval `(R₀, ρ)`. -/
theorem eventually_lt (hG : IsHaymanAdmissible G R₀ ρ) :
    ∀ᶠ r in leftNhdsRadius ρ, R₀ < r ∧ ENNReal.ofReal r < ρ :=
  eventually_lt_and_ofReal_lt_leftNhdsRadius hG.nonneg hG.lt_radius

/-- The angle `θ₀` of an admissible function satisfies `θ₀(r)² b(r) → ∞`: the arc `|θ| ≤ θ₀(r)` on
which `G` is close to a Gaussian of standard deviation `b(r)^(-1/2)` is wide compared with it. -/
theorem exists_tendsto_sq_mul_haymanB (hG : IsHaymanAdmissible G R₀ ρ) :
    ∃ θ₀ : ℝ → ℝ,
      (∀ r : ℝ, R₀ < r → ENNReal.ofReal r < ρ → 0 < θ₀ r ∧ θ₀ r < π) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, |θ| ≤ θ₀ r →
        ‖G (r * exp (θ * I)) -
            G r * exp (θ * haymanA G r * I - θ ^ 2 * haymanB G r / 2)‖ ≤
          ε * (G r).re * Real.exp (-(θ ^ 2 * haymanB G r / 2))) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ r in leftNhdsRadius ρ, ∀ θ : ℝ, θ₀ r ≤ |θ| → |θ| ≤ π →
        ‖G (r * exp (θ * I))‖ ≤ ε * (G r).re / √(haymanB G r)) ∧
      Tendsto (fun r ↦ θ₀ r ^ 2 * haymanB G r) (leftNhdsRadius ρ) atTop := by
  obtain ⟨θ₀, hθ₀, hloc, hdec⟩ := hG.locality_decay
  refine ⟨θ₀, hθ₀, hloc, hdec, tendsto_atTop.2 fun M ↦ ?_⟩
  set ε := min (1 / 2) (Real.exp (-(M / 2)) / 2)
  have hε : 0 < ε := by positivity
  filter_upwards [hloc ε hε, hdec ε hε, hG.eventually_lt,
    hG.tendsto_b.eventually_ge_atTop 1] with r hl hd hr hb
  rw [← hG.ofReal_re hr.1 hr.2] at hl
  have h := exp_neg_sq_mul_le (hG.pos r hr.1 hr.2).2 (hθ₀ r hr.1 hr.2).1 (hθ₀ r hr.1 hr.2).2
    (min_le_left _ _) hl hd
  have h' : ε / √(haymanB G r) ≤ Real.exp (-(M / 2)) / 2 :=
    (div_le_self hε.le (Real.one_le_sqrt.2 hb)).trans (min_le_right _ _)
  have := Real.exp_le_exp.1 (h.trans (by linarith : _ ≤ Real.exp (-(M / 2))))
  linarith

private theorem ordConnected_setOf_lt_and_ofReal_lt (R : ℝ) (ρ : ℝ≥0∞) :
    {r : ℝ | R < r ∧ ENNReal.ofReal r < ρ}.OrdConnected :=
  Set.ordConnected_Ioi.inter (Set.ordConnected_Iio.preimage_mono ENNReal.ofReal_mono)

/-- For an admissible function, `a` is continuous and strictly increasing near `ρ`. -/
theorem exists_strictMonoOn_haymanA (hG : IsHaymanAdmissible G R₀ ρ) :
    ∃ R : ℝ, 0 ≤ R ∧ ENNReal.ofReal R < ρ ∧
      ContinuousOn (haymanA G) {r | R < r ∧ ENNReal.ofReal r < ρ} ∧
      StrictMonoOn (haymanA G) {r | R < r ∧ ENNReal.ofReal r < ρ} := by
  obtain ⟨R, hR, hRρ, h⟩ := (mem_leftNhdsRadius_iff hG.radius_pos.ne').1
    (hG.tendsto_b.eventually_gt_atTop 0)
  have hderiv : ∀ r ∈ {r | R < r ∧ ENNReal.ofReal r < ρ}, 0 < deriv (haymanA G) r := fun r hr ↦
    pos_of_mul_pos_right (haymanB_def G r ▸ h r hr.1 hr.2) (hR.trans hr.1.le)
  have hcont : ContinuousOn (haymanA G) {r | R < r ∧ ENNReal.ofReal r < ρ} := fun r hr ↦
    (differentiableAt_of_deriv_ne_zero (hderiv r hr).ne').continuousAt.continuousWithinAt
  have hconv : Convex ℝ {r | R < r ∧ ENNReal.ofReal r < ρ} :=
    (ordConnected_setOf_lt_and_ofReal_lt R ρ).convex
  exact ⟨R, hR, hRρ, hcont, strictMonoOn_of_deriv_pos hconv hcont fun r hr ↦
    hderiv r (interior_subset hr)⟩

/-! ### Hayman's theorem -/

/-- The local Gaussian law for the Laurent coefficients of an admissible function, which vanish in
negative degree and are otherwise its power series coefficients. -/
private theorem eventually_norm_circleLaurentCoeff_sub_le (hG : IsHaymanAdmissible G R₀ ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in leftNhdsRadius ρ, ∀ n : ℤ,
      ‖circleLaurentCoeff G 0 r n * (r : ℂ) ^ n / G r -
          Real.exp (-((haymanA G r - n) ^ 2 / (2 * haymanB G r))) /
            √(2 * π * haymanB G r)‖ ≤ ε / √(haymanB G r) := by
  obtain ⟨θ₀, hθ₀, hloc, hdec⟩ := hG.locality_decay
  set δ := min (1 / 2) ((ε / 3) ^ 2)
  have hδ : 0 < δ := by positivity
  have hδε : 3 * √δ ≤ ε := by
    have : √δ ≤ ε / 3 := (Real.sqrt_le_left (by positivity)).2 (min_le_right _ _)
    linarith
  filter_upwards [hloc δ hδ, hdec δ hδ, hG.eventually_lt,
    hG.tendsto_b.eventually_ge_atTop 1] with r hl hd hr hb n
  have hr0 : 0 < r := hG.nonneg.trans_lt hr.1
  have hcont : Continuous fun θ : ℝ ↦ G (r * exp (θ * I)) :=
    hG.differentiableOn.continuousOn.comp_continuous (by fun_prop) fun θ ↦ by
      rw [mem_eball_zero_iff, ← ofReal_norm, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg hr0.le]
      exact hr.2
  have hre := hG.ofReal_re hr.1 hr.2
  rw [← hre] at hl
  have h := norm_integral_div_sub_gaussian_le hcont (hG.pos r hr.1 hr.2).2 hb (hθ₀ r hr.1 hr.2).1
    (hθ₀ r hr.1 hr.2).2 hδ (min_le_left _ _) hl hd n
  rw [← circleLaurentCoeff_mul_zpow G hr0, hre] at h
  push_cast at h ⊢
  exact h.trans (by gcongr)

/-- **The local Gaussian law.** Let `G(z) = ∑ aₙ zⁿ` be admissible. As `r → ρ⁻`, the Boltzmann
weights `aₙ rⁿ/G(r)` are `(2π b(r))^(-1/2) (exp(-(a(r) - n)²/(2 b(r))) + o(1))`, uniformly in all
integers `n`, with `aₙ = 0` for `n < 0` (Flajolet–Sedgewick, Proposition VIII.5; Wong, Chapter II,
Lemma 2). -/
theorem boltzmann_gaussian (hG : IsHaymanAdmissible G R₀ ρ) {a : ℕ → ℂ}
    (ha : ∀ z ∈ eball (0 : ℂ) ρ, HasSum (fun n ↦ a n * z ^ n) (G z)) :
    ∀ ε > (0 : ℝ), ∀ᶠ r : ℝ in leftNhdsRadius ρ, ∀ n : ℤ,
      ‖(if 0 ≤ n then a n.toNat else 0) * (r : ℂ) ^ n / G r -
          Real.exp (-((haymanA G r - n) ^ 2 / (2 * haymanB G r))) /
            √(2 * π * haymanB G r)‖ ≤ ε / √(haymanB G r) := fun ε hε ↦ by
  filter_upwards [hG.eventually_norm_circleLaurentCoeff_sub_le hε, hG.eventually_lt] with r hr hrρ n
  rw [← circleLaurentCoeff_eq_of_hasSum ha (hG.nonneg.trans_lt hrρ.1) hrρ.2]
  exact hr n

/-- The local Gaussian law in degree `-1`, where the coefficient vanishes. -/
private theorem eventually_exp_neg_haymanA_add_one_sq_le (hG : IsHaymanAdmissible G R₀ ρ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ r : ℝ in leftNhdsRadius ρ,
      Real.exp (-((haymanA G r + 1) ^ 2 / (2 * haymanB G r))) / √(2 * π * haymanB G r) ≤
        ε / √(haymanB G r) := by
  filter_upwards [hG.eventually_norm_circleLaurentCoeff_sub_le hε, hG.eventually_lt] with r hr hrρ
  have hsub : closedBall (0 : ℂ) r ⊆ eball 0 ρ := fun z hz ↦ by
    rw [mem_eball_zero_iff, ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.1 hz)).trans_lt hrρ.2
  have hzero : circleLaurentCoeff G 0 r (-1) = 0 :=
    circleLaurentCoeff_eq_zero_of_differentiable_on_off_countable_of_neg
      (hG.nonneg.trans hrρ.1.le) Set.countable_empty (hG.differentiableOn.continuousOn.mono hsub)
      (fun z hz ↦ hG.differentiableOn.differentiableAt
        (isOpen_eball.mem_nhds (hsub (ball_subset_closedBall hz.1)))) (by norm_num)
  have h := hr (-1)
  rw [hzero, zero_mul, zero_div, zero_sub, norm_neg, ← ofReal_div, norm_real,
    Real.norm_of_nonneg (by positivity)] at h
  simpa using h

/-- For an admissible function, `a(r) → ∞` as `r → ρ⁻` (Flajolet–Sedgewick, Note VIII.10; Wong,
Chapter II, Lemma 3). -/
theorem tendsto_haymanA (hG : IsHaymanAdmissible G R₀ ρ) :
    Tendsto (haymanA G) (leftNhdsRadius ρ) atTop := by
  obtain ⟨R, hR, hRρ, -, hmono⟩ := hG.exists_strictMonoOn_haymanA
  have hmem := eventually_lt_and_ofReal_lt_leftNhdsRadius hR hRρ
  have : NeZero ρ := ⟨hG.radius_pos.ne'⟩
  obtain ⟨r₁, hr₁⟩ := hmem.exists
  -- Near `ρ`, `a` is increasing, hence bounded below; so it is enough that `(a + 1)² → ∞`.
  refine tendsto_atTop.2 fun M ↦ ?_
  set K := max (|M| + 1) (|haymanA G r₁| + 1)
  filter_upwards [
    hG.eventually_exp_neg_haymanA_add_one_sq_le (ε := Real.exp (-1) / √(2 * π)) (by positivity),
    hG.tendsto_b.eventually_gt_atTop (K ^ 2), hmem,
    eventually_lt_and_ofReal_lt_leftNhdsRadius (hR.trans hr₁.1.le) hr₁.2]
    with r hr hb hrR hrr₁
  have hB : 0 < haymanB G r := (sq_nonneg K).trans_lt hb
  have hsq : K ^ 2 < (haymanA G r + 1) ^ 2 := by
    rw [Real.sqrt_mul (by positivity), ← div_div, div_le_div_iff_of_pos_right (by positivity),
      div_le_div_iff_of_pos_right (by positivity), Real.exp_le_exp, neg_le_neg_iff,
      le_div_iff₀ (by positivity)] at hr
    linarith
  have hlow : haymanA G r₁ < haymanA G r := hmono hr₁ hrR hrr₁.1
  have h₁ := le_max_left (|M| + 1) (|haymanA G r₁| + 1)
  have h₂ := le_max_right (|M| + 1) (|haymanA G r₁| + 1)
  rcases lt_abs.1 ((sq_lt_sq.1 hsq).trans_le' (le_abs_self K)) with h | h
  · linarith [le_abs_self M]
  · linarith [neg_abs_le (haymanA G r₁)]

/-- **The saddle-point equation is solvable.** For an admissible function there are radii `ζₙ → ρ⁻`
with `a(ζₙ) = n` for all large `n`. -/
theorem exists_tendsto_haymanA_eq_natCast (hG : IsHaymanAdmissible G R₀ ρ) :
    ∃ ζ : ℕ → ℝ, Tendsto ζ atTop (leftNhdsRadius ρ) ∧ ∀ᶠ n in atTop, haymanA G (ζ n) = n := by
  obtain ⟨R, hR, hRρ, hcont, hmono⟩ := hG.exists_strictMonoOn_haymanA
  have hmem := eventually_lt_and_ofReal_lt_leftNhdsRadius hR hRρ
  have : NeZero ρ := ⟨hG.radius_pos.ne'⟩
  have hbasis := hasBasis_leftNhdsRadius hG.radius_pos.ne'
  have hconn : IsPreconnected {r | R < r ∧ ENNReal.ofReal r < ρ} :=
    (ordConnected_setOf_lt_and_ofReal_lt R ρ).isPreconnected
  -- Beyond any point `s` of the interval, every large integer is a value of `a`.
  have hroot : ∀ s, R < s → ENNReal.ofReal s < ρ → ∀ᶠ n : ℕ in atTop,
      ∃ r, (R < r ∧ ENNReal.ofReal r < ρ) ∧ haymanA G r = n := fun s hs hsρ ↦ by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (haymanA G s)] with n hn
    obtain ⟨u, hu, hun⟩ :=
      (hmem.and (hG.tendsto_haymanA.eventually_ge_atTop (n : ℝ))).exists
    exact hconn.intermediate_value ⟨hs, hsρ⟩ hu hcont ⟨hn, hun⟩
  obtain ⟨s₀, hs₀⟩ := hmem.exists
  choose! ζ hζ using fun n (h : ∃ r, (R < r ∧ ENNReal.ofReal r < ρ) ∧ haymanA G r = (n : ℕ)) ↦ h
  have hev := (hroot s₀ hs₀.1 hs₀.2).mono hζ
  refine ⟨ζ, hbasis.tendsto_right_iff.2 fun S hS ↦ ?_, hev.mono fun n h ↦ h.2⟩
  obtain ⟨s, hsS, hsR⟩ :=
    ((eventually_lt_and_ofReal_lt_leftNhdsRadius hS.1 hS.2).and hmem).exists
  filter_upwards [hev, tendsto_natCast_atTop_atTop.eventually_gt_atTop (haymanA G s)] with n hn hns
  exact ⟨hsS.1.trans ((hmono.lt_iff_lt hsR hn.1).1 (hn.2 ▸ hns)), hn.1.2⟩

/-- **Hayman's theorem.** Let `G(z) = ∑ aₙ zⁿ` be admissible. Along any solutions `ζₙ → ρ⁻` of the
saddle-point equation `a(ζₙ) = n`, the coefficients satisfy `aₙ ∼ G(ζₙ)/(ζₙⁿ √(2π b(ζₙ)))`
(Flajolet–Sedgewick, Theorem VIII.4; Wong, Chapter II, Theorem 6). Such solutions exist by
`TauCeti.IsHaymanAdmissible.exists_tendsto_haymanA_eq_natCast`. -/
theorem coeff_isEquivalent (hG : IsHaymanAdmissible G R₀ ρ) {a : ℕ → ℂ}
    (ha : ∀ z ∈ eball (0 : ℂ) ρ, HasSum (fun n ↦ a n * z ^ n) (G z)) {ζ : ℕ → ℝ}
    (hζ : Tendsto ζ atTop (leftNhdsRadius ρ)) (hroot : ∀ᶠ n in atTop, haymanA G (ζ n) = n) :
    a ~[atTop] fun n ↦ G (ζ n) / ((ζ n : ℂ) ^ n * (√(2 * π * haymanB G (ζ n)) : ℂ)) := by
  refine isLittleO_iff.2 fun ε hε ↦ ?_
  filter_upwards [hζ.eventually (hG.boltzmann_gaussian ha (ε / √(2 * π)) (by positivity)),
    hζ.eventually hG.eventually_lt, hζ.eventually (hG.tendsto_b.eventually_gt_atTop 0), hroot]
    with n hn hr hb hA
  have hz : (ζ n : ℂ) ≠ 0 := ofReal_ne_zero.2 (hG.nonneg.trans_lt hr.1).ne'
  have hGz : G (ζ n) ≠ 0 := fun h ↦ by simpa [h] using (hG.pos _ hr.1 hr.2).2
  have hs : (√(2 * π * haymanB G (ζ n)) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  replace hn := hn n
  simp only [hA, Int.cast_natCast, sub_self, Nat.cast_nonneg, ite_true, Int.toNat_natCast,
    zpow_natCast, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, ofReal_one] at hn
  have hfac : a n - G (ζ n) / ((ζ n : ℂ) ^ n * (√(2 * π * haymanB G (ζ n)) : ℂ)) =
      G (ζ n) / (ζ n : ℂ) ^ n *
        (a n * (ζ n : ℂ) ^ n / G (ζ n) - 1 / (√(2 * π * haymanB G (ζ n)) : ℂ)) := by
    field_simp
  rw [Pi.sub_apply, hfac, ← div_div, norm_mul, norm_div (G _ / _), norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc _ ≤ ‖G (ζ n) / (ζ n : ℂ) ^ n‖ * (ε / √(2 * π) / √(haymanB G (ζ n))) := by gcongr
    _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]; ring

end IsHaymanAdmissible

end TauCeti

end
