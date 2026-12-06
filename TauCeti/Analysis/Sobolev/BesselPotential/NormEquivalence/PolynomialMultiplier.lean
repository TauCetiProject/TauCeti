/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier

/-!
# Polynomial Fourier multipliers and the identification `W^{k,p} = H^{k,p}`

For `1 < p < ∞`, Calderón's theorem identifies the weak-derivative Sobolev space `W^{k,p}(E)` on a
finite-dimensional real inner product space `E` with the real part of the Bessel-potential space
`H^{k,p}(E, ℂ)`, through `TauCeti.Wkp.toBesselPotentialSpace`. This file shows that the
identification intertwines constant-coefficient differential operators on the Sobolev side with
Fourier multipliers of polynomial symbols on the distribution side.

On the Sobolev side, the iterated weak directional derivative along `m : Fin j → E` is the
bounded operator `TauCeti.Wkp.iteratedLineDerivL k j m : W^{k+j,p}(E) → W^{k,p}(E)`. On the
distribution side it is the iterated derivative `∂^{m}` of tempered distributions, which is the
Fourier multiplier with the monomial symbol `(2πi)ʲ ∏ₗ ⟪ξ, m l⟫`
(`TemperedDistribution.fourierMultiplierCLM_two_pi_I_pow_mul_prod_inner`). The identification
carries one to the other (`TauCeti.Wkp.toDistr_toBesselPotentialSpace_iteratedLineDerivL`).

A constant-coefficient differential operator `P = ∑ᵢ cᵢ ∂^{mᵢ}` with complex coefficients and terms
of orders `jᵢ ≤ J` has the polynomial symbol `∑ᵢ cᵢ (2πi)^{jᵢ} ∏ₗ ⟪ξ, mᵢ l⟫`, and every polynomial
function of `ξ` is such a symbol, by expanding it in the coordinates `⟪ξ, bₗ⟫` of a basis. For
`u ∈ W^{k+J,p}(E)` the Fourier multiplier with this symbol sends the tempered distribution of `u` to
`∑ᵢ cᵢ` times the tempered distributions of the weak derivatives `∂^{mᵢ} u ∈ W^{k,p}(E)`, an
element of `H^{k,p}(E, ℂ)`
(`TauCeti.Wkp.fourierMultiplierCLM_toDistr_toBesselPotentialSpace`). So a polynomial multiplier of
degree `J` maps the image of `W^{k+J,p}(E)` into `H^{k,p}(E, ℂ)`, and on that image it is computed
by weak derivatives.

## Main declarations

* `TauCeti.Wkp.toDistr_toBesselPotentialSpace_iteratedLineDerivL`: the identification commutes
  with iterated directional derivatives.
* `TauCeti.Wkp.fourierMultiplierCLM_toDistr_toBesselPotentialSpace`: the identification commutes
  with Fourier multipliers of polynomial symbols.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §3.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Section 7.1 (the
  Fourier transform of derivatives of tempered distributions).
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution
open scoped ENNReal LineDeriv BesselPotentialSpace

namespace TauCeti.Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (hp : 1 < p) (hp_top : p ≠ ∞)
include hp hp_top

/-- **The identification commutes with iterated derivatives.** For `u ∈ W^{k+j,p}(E)` and
directions `m : Fin j → E`, the tempered distribution of the iterated weak derivative
`TauCeti.Wkp.iteratedLineDerivL k j m u ∈ W^{k,p}(E)` is the iterated derivative `∂^{m}` of the
tempered distribution of `u`. -/
theorem toDistr_toBesselPotentialSpace_iteratedLineDerivL (k j : ℕ) (m : Fin j → E)
    (u : Wkp (volume : Measure E) ⊤ p (k + j)) :
    (toBesselPotentialSpace hp hp_top k (iteratedLineDerivL k j m u)).toDistr =
      ∂^{m} (toBesselPotentialSpace hp hp_top (k + j) u).toDistr := by
  induction j with
  | zero =>
    rw [iteratedLineDerivL_zero, LineDeriv.iteratedLineDerivOp_fin_zero]
    -- `k + 0` reduces definitionally to `k`, so both sides apply `toBesselPotentialSpace` at
    -- order `k` to `u`. (`ContinuousLinearMap.id_apply` does not rewrite this goal, whose argument
    -- `u` is indexed by `k + 0` rather than `k`.)
    rfl
  | succ j ih =>
    -- `iteratedLineDerivL` differentiates along `m 0` first, while `∂^{m}` applies `∂_{m 0}` last;
    -- the two orders agree because `∂_{m 0}` is a Fourier multiplier.
    rw [iteratedLineDerivL_succ, ContinuousLinearMap.comp_apply, ih,
      ← lineDerivOp_toDistr_toBesselPotentialSpace_of_hasWeakLineDerivOn hp hp_top hp hp_top
        (hasWeakLineDerivOn_lineDerivL (m 0) (k + j) u),
      ← fourierMultiplierCLM_two_pi_I_smul_inner, iteratedLineDerivOp_fourierMultiplierCLM
        (by fun_prop), fourierMultiplierCLM_two_pi_I_smul_inner,
      LineDeriv.iteratedLineDerivOp_succ_left]
    -- `k + j + 1` and `k + (j + 1)` are the same order, by the defining equation of `Nat.add`.
    rfl

open Real Complex in
/-- **The identification commutes with Fourier multipliers of polynomial symbols.** Let
`P = ∑ᵢ cᵢ ∂^{mᵢ}` be a constant-coefficient differential operator with complex coefficients `cᵢ`
and terms of orders `jᵢ ≤ J`, with polynomial symbol `∑ᵢ cᵢ (2πi)^{jᵢ} ∏ₗ ⟪ξ, mᵢ l⟫`. For
`u ∈ W^{k+J,p}(E)`, the Fourier multiplier with this symbol maps the tempered distribution of `u`
to `∑ᵢ cᵢ` times the tempered distributions of the iterated weak derivatives
`∂^{mᵢ} u ∈ W^{k,p}(E)` of the truncations of `u` to `W^{k+jᵢ,p}(E)`. -/
theorem fourierMultiplierCLM_toDistr_toBesselPotentialSpace {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {j : ι → ℕ} (m : ∀ i, Fin (j i) → E) {k J : ℕ} (hj : ∀ i, j i ≤ J)
    (u : Wkp (volume : Measure E) ⊤ p (k + J)) :
    fourierMultiplierCLM ℂ
        (fun ξ ↦ ∑ i ∈ s, c i * ((2 * π * I) ^ j i * ∏ l, (inner ℝ ξ (m i l) : ℂ)))
        (toBesselPotentialSpace hp hp_top (k + J) u).toDistr =
      ∑ i ∈ s, c i • (toBesselPotentialSpace hp hp_top k (iteratedLineDerivL k (j i) (m i)
        (toOrderL (Nat.add_le_add_left (hj i) k) u))).toDistr := by
  have hsymb (i : ι) :
      (fun ξ : E ↦ (2 * π * I) ^ j i * ∏ l, (inner ℝ ξ (m i l) : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).fun_mul (.prod _ fun l _ ↦ by fun_prop)
  rw [fourierMultiplierCLM_sum ℂ fun i _ ↦ (Function.HasTemperateGrowth.const _).fun_mul (hsymb i),
    sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toDistr_toBesselPotentialSpace_iteratedLineDerivL,
    ← inclusion_toBesselPotentialSpace_toOrderL, BesselPotentialSpace.toDistr_inclusion,
    ← fourierMultiplierCLM_two_pi_I_pow_mul_prod_inner, ← smul_apply,
    ← fourierMultiplierCLM_smul (hsymb i)]
  -- The symbol `fun ξ ↦ c i * g ξ` is `c i • g` by the pointwise definition of scalar
  -- multiplication of functions.
  rfl

end TauCeti.Wkp
