/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Taper
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth expiry tapers of program-trader hedging demand

In the feedback model of Sircar and Papanicolaou, program traders hold `ρᵢ` delta hedges of
claims `i` with prices `Cᵢ(x, t)` at spot `x` and time `t`. A hedge that is switched off abruptly
at the maturity `Tᵢ` of its claim makes the program-trader demand, and through market clearing the
asset price, jump at `Tᵢ`. Here each hedge is instead tapered off smoothly over
`[Tᵢ - εᵢ, Tᵢ]` by the weight

`wᵢ(t) = θ((Tᵢ - t) / εᵢ) = 1 - θ((t - (Tᵢ - εᵢ)) / εᵢ)`

(`TauCeti.smoothTaper`, `TauCeti.smoothTaper_eq_one_sub`), where `θ` is the smooth
transition `Real.smoothTransition`, `θ(s) = e^(-1/s) / (e^(-1/s) + e^(-1/(1 - s)))` on `(0, 1)`,
equal to `0` for `s ≤ 0` and to `1` for `s ≥ 1`. The program-trader demand is then

`𝓗(x, t) = ∑ᵢ ρᵢ wᵢ(t) ∂ₓCᵢ(x, t)`

(`TauCeti.Finance.taperedHedgeDemand`), specified on the whole time line, before, during and after
every maturity. For `εᵢ > 0`:

* `wᵢ` is smooth, takes values in `[0, 1]` and is nonincreasing; it equals `1` exactly on
  `t ≤ Tᵢ - εᵢ` and `0` exactly on `t ≥ Tᵢ` (`TauCeti.smoothTaper_eq_one_iff`,
  `TauCeti.smoothTaper_eq_zero_iff`);
* every derivative of `wᵢ` of positive order vanishes outside `(Tᵢ - εᵢ, Tᵢ)`, in particular at
  both joins `Tᵢ - εᵢ` and `Tᵢ` (`TauCeti.iteratedDeriv_smoothTaper_eq_zero_of_notMem_Ioo`);
* at the midpoint `Tᵢ - εᵢ / 2` the weight is `1 / 2` and its derivative is `-2 / εᵢ`
  (`TauCeti.smoothTaper_sub_half`, `TauCeti.deriv_smoothTaper_sub_half`);
* `wᵢ(t)` vanishes faster than every power of `Tᵢ - t`
  (`TauCeti.exists_smoothTaper_le_mul_abs_pow`), so a tapered hedge has zero terminal
  trace even when the hedge ratio blows up polynomially at maturity, uniformly over the spot
  (`TauCeti.tendstoUniformly_smoothTaper_mul`).

For the demand, settled claims drop out of the sum
(`TauCeti.Finance.taperedHedgeDemand_eq_sum_filter`), the demand is untapered before every
taper starts and zero after every maturity. Its spot derivative `𝓗ₓ = ∑ᵢ ρᵢ wᵢ Cᵢ,ₓₓ`, which
enters the clearing margin `1 - 𝓗 - x 𝓗ₓ`, is
`TauCeti.Finance.hasDerivAt_taperedHedgeDemand_spot`. Its time derivative, which enters the drift
of the clearing price, includes the weight derivatives:
`𝓗ₜ = ∑ᵢ ρᵢ (wᵢ' ∂ₓCᵢ + wᵢ ∂ₜ∂ₓCᵢ)` (`TauCeti.Finance.hasDerivAt_taperedHedgeDemand_time`).

The taper only changes the demand; the terminal cash flow `hᵢ(X_{Tᵢ})` of each claim is not
tapered.

## References

* R. Sircar, G. Papanicolaou, *General Black–Scholes models accounting for increased market
  volatility from hedging strategies*, Applied Mathematical Finance 5 (1998), 45–82, §2.6.
-/

public section

noncomputable section

namespace TauCeti.Finance

variable {ι : Type*} [Fintype ι] (ρ T ε : ι → ℝ) (C : ι → ℝ → ℝ → ℝ)

/-- The program-trader demand `𝓗(x, t) = ∑ᵢ ρᵢ wᵢ(t) ∂ₓCᵢ(x, t)` at spot `x` and time `t` of
traders holding `ρᵢ` delta hedges of claims `i` with prices `Cᵢ(x, t)`, each hedge tapered off by
the smooth taper `wᵢ = smoothTaper (T i) (ε i)` over `[Tᵢ - εᵢ, Tᵢ]`. -/
def taperedHedgeDemand (x t : ℝ) : ℝ :=
  ∑ i, ρ i * smoothTaper (T i) (ε i) t * deriv (fun y ↦ C i y t) x

/-- Unfold the tapered hedging demand. -/
theorem taperedHedgeDemand_def (x t : ℝ) :
    taperedHedgeDemand ρ T ε C x t =
      ∑ i, ρ i * smoothTaper (T i) (ε i) t * deriv (fun y ↦ C i y t) x :=
  (rfl)

variable {ρ T ε C}

/-- Only the claims that have not yet matured contribute to the tapered hedging demand. -/
theorem taperedHedgeDemand_eq_sum_filter (hε : ∀ i, 0 ≤ ε i) (x t : ℝ) :
    taperedHedgeDemand ρ T ε C x t =
      ∑ i with t < T i, ρ i * smoothTaper (T i) (ε i) t * deriv (fun y ↦ C i y t) x := by
  rw [taperedHedgeDemand_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [smoothTaper_eq_zero_of_le (hε i) (not_lt.1 h), mul_zero, zero_mul]

/-- After every maturity the tapered hedging demand vanishes. -/
theorem taperedHedgeDemand_eq_zero_of_forall_le (hε : ∀ i, 0 ≤ ε i) {t : ℝ} (ht : ∀ i, T i ≤ t)
    (x : ℝ) : taperedHedgeDemand ρ T ε C x t = 0 := by
  simp [taperedHedgeDemand_def, smoothTaper_eq_zero_of_le (hε _) (ht _)]

/-- Before every taper starts the tapered hedging demand is the untapered delta-hedging demand
`∑ᵢ ρᵢ ∂ₓCᵢ`. -/
theorem taperedHedgeDemand_eq_sum_of_forall_le_sub (hε : ∀ i, 0 < ε i) {t : ℝ}
    (ht : ∀ i, t ≤ T i - ε i) (x : ℝ) :
    taperedHedgeDemand ρ T ε C x t = ∑ i, ρ i * deriv (fun y ↦ C i y t) x := by
  simp [taperedHedgeDemand_def, smoothTaper_eq_one_of_le_sub (hε _) (ht _)]

/-- The spot derivative of the tapered hedging demand is the tapered gamma sum
`𝓗ₓ = ∑ᵢ ρᵢ wᵢ(t) Γᵢ`, where `Γᵢ` is the spot derivative of the delta of claim `i`. -/
theorem hasDerivAt_taperedHedgeDemand_spot {Γ : ι → ℝ} {x t : ℝ}
    (hC : ∀ i, HasDerivAt (fun y ↦ deriv (fun z ↦ C i z t) y) (Γ i) x) :
    HasDerivAt (fun y ↦ taperedHedgeDemand ρ T ε C y t)
      (∑ i, ρ i * smoothTaper (T i) (ε i) t * Γ i) x := by
  simp only [taperedHedgeDemand_def]
  exact HasDerivAt.fun_sum fun i _ ↦ (hC i).const_mul _

/-- The time derivative of the tapered hedging demand includes the derivatives of the smooth
tapers: `𝓗ₜ = ∑ᵢ ρᵢ (wᵢ'(t) ∂ₓCᵢ + wᵢ(t) cᵢ)`, where `cᵢ` is the time derivative of the delta of
claim `i`. -/
theorem hasDerivAt_taperedHedgeDemand_time {c : ι → ℝ} {x t : ℝ}
    (hC : ∀ i, HasDerivAt (fun τ ↦ deriv (fun y ↦ C i y τ) x) (c i) t) :
    HasDerivAt (fun τ ↦ taperedHedgeDemand ρ T ε C x τ)
      (∑ i, ρ i * (deriv (smoothTaper (T i) (ε i)) t * deriv (fun y ↦ C i y t) x +
        smoothTaper (T i) (ε i) t * c i)) t := by
  simp only [taperedHedgeDemand_def]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  convert ((hasDerivAt_smoothTaper (T i) (ε i) t).const_mul (ρ i)).mul (hC i) using 1
  rw [deriv_smoothTaper]
  ring

end TauCeti.Finance
