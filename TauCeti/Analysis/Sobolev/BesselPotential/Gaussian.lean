/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.SpecialFunctions.Gaussian.DerivNorm
import TauCeti.Analysis.SpecialFunctions.Gaussian.RadialMoments

/-!
# The Bessel-potential norms of a Gaussian

Let `E` be a finite-dimensional real inner product space of dimension `n`, and let
`g(x) = exp(-b ‖x‖²)`, `0 < Re b`, be the Schwartz Gaussian (`SchwartzMap.gaussian`). This file
computes the norms of `g` in Mathlib's Bessel-potential spaces `H^{s,2}(E)` and places the real
Gaussians in both Sobolev scales, as elements of Tau Ceti's weak-derivative spaces `W^{k,p}(E)`
and of `H^{k,p}(E)`, identified with each other by `TauCeti.Wkp.toBesselPotentialSpace`.

## Every order

Mathlib's Bessel potential is the multiplier `(1 + ‖ξ‖²)^{s/2}`, and the Fourier transform of `g`
is the Gaussian `(π / b)^{n/2} exp(-π² ‖ξ‖² / b)`, so by Plancherel's theorem

`‖g‖²_{H^{s,2}} = (π / |b|)ⁿ ∫ (1 + ‖ξ‖²)^s exp(-2π² (Re b / |b|²) ‖ξ‖²) dξ`

for every real `s` (`TauCeti.norm_toBesselPotentialSpaceCLM_gaussian_sq`). At an integer order
`k` the weight is a polynomial, and the radial moments of the Gaussian
(`TauCeti.integral_one_add_mul_norm_sq_pow_mul_exp_neg_mul_norm_sq`) evaluate the integral:

`‖g‖²_{H^{k,2}} = (π / (2 Re b))^{n/2} ∑_{j ≤ k} (k choose j) (n/2)_j (|b|² / (2π² Re b))^j`

(`TauCeti.norm_toBesselPotentialSpaceCLM_natCast_gaussian_sq`), where `(n/2)_j` is the rising
factorial. The term `j = 0` is the squared `L²` norm `(π / (2 Re b))^{n/2}`
(`TauCeti.norm_toLp_gaussian_sq`). For the self-dual Gaussian `b = π` the value is
`2^{-n/2} ∑_{j ≤ k} (k choose j) (n/2)_j (2π)^{-j}`.

For a real parameter `b > 0` the Gaussian `exp(-b ‖x‖²)` is the value of an element of
`W^{k,p}(E)` for every `k` and every `1 < p < ∞`, which the identification with `H^{k,p}(E)` sends
to the Schwartz Gaussian (`TauCeti.Wkp.exists_value_ae_eq_and_toBesselPotentialSpace_eq_gaussian`).

## Order one on the line

The derivative has the symbol `2πi ξ`, so by the Plancherel identity
(`SchwartzMap.norm_toBesselPotentialSpaceCLM_one_sq`)

`‖u‖²_{H^{1,2}} = ‖u‖²_{L²} + (2π)⁻² ‖u'‖²_{L²}`.

For the Gaussian `g(x) = exp(-b x²)` on `ℝ`, the squared `L²` norms of `g` and `g'` are
`√(π / (2 Re b))` and `√(π / (2 Re b)) |b|² / Re b` (`TauCeti.norm_toLp_gaussian_sq`,
`TauCeti.norm_toLp_lineDerivOp_one_gaussian_sq`), so `‖g‖²_{H^{1,2}}` is
`√(π / (2 Re b)) (1 + |b|² / (4π² Re b))`
(`TauCeti.norm_toBesselPotentialSpaceCLM_one_gaussian_sq`), the case `n = k = 1` of the formula
above, whereas the sum of the squared `L²` norms of `g` and `g'` is
`√(π / (2 Re b)) (1 + |b|² / Re b)`. The two norms are equivalent, with constants `1` and `(2π)²` on
the derivative term, but not equal.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §3.
* M. Taylor, *Partial Differential Equations I*, Chapter 4, Section 1.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap BesselPotentialSpace LineDeriv Real

namespace TauCeti

/-- **The `H^{1,2}` norm of a Gaussian.** For `g(x) = exp(-b x²)` on `ℝ`, `0 < Re b`,
`‖g‖²_{H^{1,2}} = ‖g‖²_{L²} + (2π)⁻² ‖g'‖²_{L²} = √(π / (2 Re b)) (1 + |b|² / (4π² Re b))`.
Mathlib's Bessel potential has the symbol `(1 + ξ²)^{1/2}`, not `(1 + 4π² ξ²)^{1/2}`. -/
theorem norm_toBesselPotentialSpaceCLM_one_gaussian_sq {b : ℂ} (hb : 0 < b.re) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (1 : ℝ) 2 (SchwartzMap.gaussian (V := ℝ) hb)‖ ^ 2 =
      √(π / (2 * b.re)) * (1 + ‖b‖ ^ 2 / (4 * π ^ 2 * b.re)) := by
  simp only [SchwartzMap.norm_toBesselPotentialSpaceCLM_one_sq
      (OrthonormalBasis.singleton (Fin 1) ℝ), OrthonormalBasis.singleton_apply,
    Finset.univ_unique, Finset.sum_singleton, ← SchwartzMap.norm_toLp_sq, norm_toLp_gaussian_sq,
    Module.finrank_self, Nat.cast_one, ← Real.sqrt_eq_rpow, norm_toLp_lineDerivOp_one_gaussian_sq]
  field_simp
  ring

section EveryOrder

open Module Polynomial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The `H^{s,2}` norm of a Gaussian.** For `g(x) = exp(-b ‖x‖²)`, `0 < Re b`, on a real inner
product space of dimension `n` and every real `s`,
`‖g‖²_{H^{s,2}} = (π / |b|)ⁿ ∫ (1 + ‖ξ‖²)^s exp(-2π² (Re b / |b|²) ‖ξ‖²) dξ`. -/
theorem norm_toBesselPotentialSpaceCLM_gaussian_sq {b : ℂ} (hb : 0 < b.re) (s : ℝ) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (SchwartzMap.gaussian (V := E) hb)‖ ^ 2 =
      (π / ‖b‖) ^ finrank ℝ E *
        ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * Real.exp (-(2 * π ^ 2 * b.re / ‖b‖ ^ 2) * ‖ξ‖ ^ 2) := by
  simp only [SchwartzMap.norm_toBesselPotentialSpaceCLM_sq,
    SchwartzMap.norm_fourier_gaussian_apply_sq, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ξ ↦ by ring)

/-- **The `H^{k,2}` norm of a Gaussian in closed form.** For `g(x) = exp(-b ‖x‖²)`, `0 < Re b`, on a
real inner product space of dimension `n` and every natural `k`,
`‖g‖²_{H^{k,2}} = (π / (2 Re b))^{n/2} ∑_{j ≤ k} (k choose j) (n/2)_j (|b|² / (2π² Re b))^j`,
where `(n/2)_j = (n/2) (n/2 + 1) ⋯ (n/2 + j - 1)` is the rising factorial. -/
theorem norm_toBesselPotentialSpaceCLM_natCast_gaussian_sq {b : ℂ} (hb : 0 < b.re) (k : ℕ) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (SchwartzMap.gaussian (V := E) hb)‖ ^ 2 =
      (π / (2 * b.re)) ^ (finrank ℝ E / 2 : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (ascPochhammer ℝ j).eval (finrank ℝ E / 2 : ℝ) *
          (‖b‖ ^ 2 / (2 * π ^ 2 * b.re)) ^ j := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hb
  have hβ : 0 < 2 * π ^ 2 * b.re / ‖b‖ ^ 2 := by positivity
  have hint := integral_one_add_mul_norm_sq_pow_mul_exp_neg_mul_norm_sq (E := E) hβ 1 k
  simp only [one_mul] at hint
  simp only [norm_toBesselPotentialSpaceCLM_gaussian_sq, Real.rpow_natCast, hint, ← mul_assoc]
  -- The prefactors combine to the squared `L²` norm `(π / (2 Re b))^{n/2}`.
  have hpre : (π / ‖b‖) ^ finrank ℝ E * (π / (2 * π ^ 2 * b.re / ‖b‖ ^ 2)) ^ (finrank ℝ E / 2 : ℝ) =
      (π / (2 * b.re)) ^ (finrank ℝ E / 2 : ℝ) := by
    have hsq : (π / ‖b‖) ^ finrank ℝ E = ((π / ‖b‖) ^ 2) ^ (finrank ℝ E / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast (π / ‖b‖) 2, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    rw [hsq, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hpre]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  field_simp

/-- **The Gaussian in both Sobolev scales.** For `b > 0`, every `k` and every `1 < p < ∞`, the real
Gaussian `exp(-b ‖x‖²)` is the value of an element of `W^{k,p}(E)`, which the identification
`TauCeti.Wkp.toBesselPotentialSpace` of `W^{k,p}(E)` with `H^{k,p}(E)` sends to the Schwartz
Gaussian. -/
theorem Wkp.exists_value_ae_eq_and_toBesselPotentialSpace_eq_gaussian {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {b : ℝ} (hb : 0 < (b : ℂ).re) (k : ℕ) :
    ∃ u : Wkp (volume : Measure E) ⊤ p k,
      (Wkp.value k u : E → ℝ) =ᵐ[volume] (fun x ↦ Real.exp (-(b * ‖x‖ ^ 2))) ∧
        Wkp.toBesselPotentialSpace hp hp_top k u =
          SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) p (SchwartzMap.gaussian (V := E) hb) := by
  set g : 𝓢(E, ℂ) := SchwartzMap.gaussian hb
  have hg : (g : E → ℂ) = fun x ↦ ((Real.exp (-(b * ‖x‖ ^ 2)) : ℝ) : ℂ) :=
    SchwartzMap.coe_gaussian_ofReal hb
  -- The `Lᵖ` class of `g` lies in `H^{k,p}`, so its real part is a `W^{k,p}` function.
  have hsob : TemperedDistribution.MemSobolev (k : ℝ) p
      ((g.toLp p (volume : Measure E) : Lp ℂ p (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    have h := (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) p g).memSobolev_toDistr
    rwa [SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      ← Lp.toTemperedDistribution_toLp_eq (p := p)] at h
  obtain ⟨u, hu⟩ := hsob.exists_wkp_value_ae_eq_comp hp hp_top Complex.reCLM
  have hval : (Wkp.value k u : E → ℝ) =ᵐ[volume] fun x ↦ Real.exp (-(b * ‖x‖ ^ 2)) := by
    filter_upwards [hu, g.coeFn_toLp (zero_lt_one.trans hp).ne' volume] with x hx hgx
    rw [hx, Complex.reCLM_apply, hgx, hg, Complex.ofReal_re]
  refine ⟨u, hval, (Wkp.toBesselPotentialSpace_eq_iff hp hp_top).2 ?_⟩
  rw [BesselPotentialSpace.inclusionLp_toBesselPotentialSpaceCLM]
  filter_upwards [g.coeFn_toLp (zero_lt_one.trans hp).ne' volume, hval] with x hgx hx
  rw [hgx, hg, hx]

end EveryOrder

end TauCeti
