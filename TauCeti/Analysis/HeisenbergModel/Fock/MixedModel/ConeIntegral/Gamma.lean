/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.MixedModel.ConeIntegral
public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar.Gamma
import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter

/-!
# Cone integrals with a Gaussian line term

Let `v` be a Fock vector fixed by the operators `χ k • ω(u k)` whose slice at `emb a` is
`exp (-∑_w |a_w|²) conj (∏_w a_w ^ (2 m_w))` times a fixed vector `v₀`. In the cone integrand of
weight `m` the angular factor cancels the argument of this scalar, so the integrand is the gamma
weight `exp (-∑_w |a_w|²) ∏_w |a_w| ^ (2 m_w)` times `|a| ^ z` and `v₀`. So the cone integral of `v`
is `ν.real univ * complexUnitsGammaIntegral m z` times `v₀`. For `0 < m_w + z` the gamma integral
is `∏_w 2π Γ(m_w + z)`, so the multiple is positive if `ν` is also finite and nonzero.

## Main results

* `TauCeti.Fock.MixedModel.coneIntegrand_eq_complexUnitsGammaWeight_smul`: the cone integrand.
* `TauCeti.Fock.MixedModel.coneIntegral_eq_complexUnitsGammaIntegral_smul`: the cone integral.

## References

These are steps of the proofs of `New.Exchange.coneIntegrand_detVector` and
`New.Exchange.exists_integral_coneIntegrand_detVector` in
`src/Lib/SiegelWeil/Tower/TestVector.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source shows that the integral is positive;
here it is computed.
-/

public section

open Complex MeasureTheory
open scoped ComplexConjugate

namespace TauCeti.Fock.MixedModel

variable {ι ι' q Φ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype q] [DecidableEq q] [Fintype Φ] {ε' : ι' → ℤˣ} {ε : ι → ℤˣ}
  (h : MixedModel q ε' ε) (emb : (Φ → ℂ) → (q → ℂ)) {χ : K → ℂ} {u : K → unitaryGroup ε'}
  {m : Φ → ℕ} {v : FockSpace ε'} {v₀ : FockSpace ε}

/-- **The cone integrand of a vector with a Gaussian line term.** Let `χ k • ω(u k)` fix `v`, and
let the slice of `v` at `emb a` be `exp (-∑_w |a_w|²) conj (∏_w a_w ^ (2 m_w))` times `v₀`. For the
weight `m` and any real `z`, the cone integrand of `v` at `(k, a)` is the gamma weight of `a` times
`(∏_w |a_w|²) ^ z` and `v₀`. -/
theorem coneIntegrand_eq_complexUnitsGammaWeight_smul {k : K} {a : Φ → ℂˣ}
    (h_fix : χ k • weilRep ε' (u k) v = v)
    (h_slice : h.slice (emb fun w ↦ (a w : ℂ)) v =
      (cexp (-∑ w, (‖(a w : ℂ)‖ : ℂ) ^ 2) * conj (∏ w, (a w : ℂ) ^ (2 * m w))) • v₀) (z : ℝ) :
    h.coneIntegrand emb χ u (fun w ↦ m w) z v (k, a) =
      ((complexUnitsGammaWeight m a * (∏ w, ‖(a w : ℂ)‖ ^ 2) ^ z : ℝ) : ℂ) • v₀ := by
  rw [coneIntegrand_def, h_fix, h_slice, smul_smul, coe_coneCharacter_apply_eq_prod_mul_rpow,
    complexUnitsGammaWeight_def]
  congr 1
  push_cast
  have h_w (w : Φ) : ((a w : ℂ) / (‖(a w : ℂ)‖ : ℂ)) ^ (2 * (m w : ℤ)) *
      conj ((a w : ℂ) ^ (2 * m w)) = ((‖(a w : ℂ)‖ : ℂ) ^ 2) ^ m w := by
    rw [← pow_mul, ← div_norm_pow_mul_conj_pow]
    norm_cast
  simp only [← h_w, Finset.prod_mul_distrib, map_prod]
  ring

/-- **The cone integral of a vector with a Gaussian line term.** Let every `χ k • ω(u k)` fix `v`,
and let the slice of `v` at every `emb a` be `exp (-∑_w |a_w|²) conj (∏_w a_w ^ (2 m_w))` times
`v₀`. Then the cone integral of `v` of weight `m` at `z` is the total mass of `ν` times the gamma
integral of `m` at `z` times `v₀`. -/
theorem coneIntegral_eq_complexUnitsGammaIntegral_smul [MeasurableSpace K] (ν : Measure K)
    [SFinite ν] (h_fix : ∀ k, χ k • weilRep ε' (u k) v = v)
    (h_slice : ∀ a : Φ → ℂˣ, h.slice (emb fun w ↦ (a w : ℂ)) v =
      (cexp (-∑ w, (‖(a w : ℂ)‖ : ℂ) ^ 2) * conj (∏ w, (a w : ℂ) ^ (2 * m w))) • v₀) (z : ℝ) :
    h.coneIntegral emb ν χ u (fun w ↦ m w) z v =
      ((ν.real Set.univ * complexUnitsGammaIntegral m z : ℝ) : ℂ) • v₀ := by
  have h_eq (p : K × (Φ → ℂˣ)) := h.coneIntegrand_eq_complexUnitsGammaWeight_smul emb
    (h_fix p.1) (h_slice p.2) z
  simp only [Prod.mk.eta] at h_eq
  simp only [coneIntegral_def, h_eq]
  rw [integral_smul_const, integral_complex_ofReal, complexUnitsGammaIntegral_def, integral_fun_snd
    (fun a : Φ → ℂˣ ↦ complexUnitsGammaWeight m a * (∏ w, ‖(a w : ℂ)‖ ^ 2) ^ z), smul_eq_mul]

end TauCeti.Fock.MixedModel
