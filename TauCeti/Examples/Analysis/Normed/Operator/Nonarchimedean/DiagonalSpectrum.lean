/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.Analysis.Matrix.CharPowerSeries.Geometric
public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.Spectrum
import TauCeti.Analysis.Normed.Operator.RowCompact.Diagonal

/-!
# Invertibility and spectrum of `diag (ϖ ^ i)`

Let `K` be a complete ultrametric nontrivially normed field, `ϖ ∈ K` with `0 < ‖ϖ‖ < 1` (for
instance `p` in `ℚ_p`), and `u = diag (ϖ ^ i)` the diagonal operator on `C₀(ℕ, K)`. It is
row compact, with Fredholm series the infinite product `H_u(T) = ∏ i, (1 - ϖ ^ i T)`
(`Matrix.hasProd_charPowerSeries_diagonal`), and this file computes what the invertibility
criterion `1 - a u` invertible `↔` `H_u(a) ≠ 0` says about it:

* `1 - a • u` is invertible exactly when `a` is not one of the powers `ϖ⁻¹ ^ i`
  (`TauCeti.DiagonalSpectrumExample.isUnit_one_sub_smul_iff`), and these powers are exactly the
  zeros of `H_u` (`TauCeti.DiagonalSpectrumExample.evalAt_charPowerSeries_eq_zero_iff`);
* the spectrum of `u` is `{0} ∪ {ϖ ^ i | i ∈ ℕ}`
  (`TauCeti.DiagonalSpectrumExample.spectrum_eq`).

The spectral value `0` is invisible to the Fredholm series, which takes the value `H_u(0) = 1`
there: `u` is injective (`TauCeti.DiagonalSpectrumExample.injective`) but not surjective
(`TauCeti.DiagonalSpectrumExample.not_surjective`), so `0` lies in its spectrum
(`TauCeti.DiagonalSpectrumExample.zero_mem_spectrum`). The criterion only describes the nonzero
spectrum.

For the ratio `p` in the p-adic field, the coefficient of degree `n` has valuation
`n.choose 2` (`TauCeti.DiagonalSpectrumExample.valuation_coeff_charPowerSeries`).

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §7.
-/

public section

open Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty BoundedContinuousFunction

namespace TauCeti.DiagonalSpectrumExample

variable {K : Type*} [NontriviallyNormedField K] {ϖ : K} (hϖ : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ < 1)
  {d : ℕ →ᵇ K} (hd : ∀ i, d i = ϖ ^ i)

include hϖ1 hd in
/-- The entries `ϖ ^ i` tend to zero. -/
private theorem tendsto_cofinite : Tendsto d cofinite (𝓝 0) := by
  rw [show ⇑d = (ϖ ^ ·) from funext hd, Nat.cofinite_eq_atTop]
  exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ1

include hϖ hd in
/-- `diag (ϖ ^ i)` is injective. -/
theorem injective : Function.Injective (diagonalCLM d) :=
  diagonalCLM_injective fun i ↦ hd i ▸ (IsRegular.of_ne_zero (pow_ne_zero i hϖ)).right

include hϖ1 hd in
/-- `diag (ϖ ^ i)` is not surjective. -/
theorem not_surjective : ¬Function.Surjective (diagonalCLM d) := by
  have hd₀ : (mkOfDiscrete d (tendsto_cofinite hϖ1 hd)).toBCF = d := by ext; simp
  exact hd₀ ▸ not_surjective_diagonalCLM_toBCF _

include hϖ1 hd in
/-- The spectrum of `diag (ϖ ^ i)` is `{0} ∪ {ϖ ^ i | i ∈ ℕ}`. -/
theorem spectrum_eq : spectrum K (diagonalCLM d) = insert 0 (Set.range (ϖ ^ ·)) := by
  rw [spectrum_diagonalCLM_of_tendsto (tendsto_cofinite hϖ1 hd), show ⇑d = (ϖ ^ ·) from funext hd]

include hϖ1 hd in
/-- Although the Fredholm series of `diag (ϖ ^ i)` takes the value `1` at `0`, the operator has
`0` in its spectrum. -/
theorem zero_mem_spectrum : 0 ∈ spectrum K (diagonalCLM d) :=
  spectrum_eq hϖ1 hd ▸ Set.mem_insert 0 _

include hϖ hϖ1 hd in
/-- **Invertibility of `1 - a • diag (ϖ ^ i)`.** The operator `1 - a • diag (ϖ ^ i)` is
invertible exactly when `a` is none of the powers `ϖ⁻¹ ^ i`. -/
theorem isUnit_one_sub_smul_iff (a : K) :
    IsUnit (1 - a • diagonalCLM d) ↔ a ∉ Set.range (ϖ⁻¹ ^ ·) := by
  rw [isUnit_one_sub_smul_diagonalCLM_iff (tendsto_cofinite hϖ1 hd)]
  simp [hd, isUnit_iff_ne_zero, sub_eq_zero, eq_comm (a := (1 : K)), mul_eq_one_iff_eq_inv₀,
    pow_ne_zero _ hϖ, inv_pow, eq_comm (a := a)]

variable [IsUltrametricDist K] [CompleteSpace K]

include hϖ hϖ1 hd in
/-- **The zeros of `∏ (1 - ϖ ^ i T)`.** The zeros of the Fredholm series of `diag (ϖ ^ i)` are the
powers `ϖ⁻¹ ^ i`. -/
theorem evalAt_charPowerSeries_eq_zero_iff (a : K) :
    (diagonalCLM d).charPowerSeries.evalAt a = 0 ↔ a ∈ Set.range (ϖ⁻¹ ^ ·) := by
  rw [evalAt_charPowerSeries_diagonalCLM_eq_zero_iff (tendsto_cofinite hϖ1 hd)]
  simp [hd, mul_eq_one_iff_eq_inv₀, pow_ne_zero _ hϖ, inv_pow, eq_comm]

/-- The Fredholm coefficients for the diagonal of successive powers of `p` have triangular
p-adic valuations, starting with two zeros. -/
theorem valuation_coeff_charPowerSeries {p : ℕ} [Fact p.Prime] {a : ℕ →ᵇ ℚ_[p]}
    (ha : ∀ i, a i = (p : ℚ_[p]) ^ i) (n : ℕ) :
    (PowerSeries.coeff n (diagonalCLM a).charPowerSeries).valuation = n.choose 2 := by
  have hu := isRowCompact_diagonalCLM (tendsto_cofinite Padic.norm_p_lt_one ha)
  rw [hu.charPowerSeries_eq_charPowerSeries_matrixCoeff, matrixCoeff_diagonalCLM,
    funext ha, Matrix.coeff_charPowerSeries]
  have h := Matrix.norm_charCoeff_diagonal_pow (Padic.norm_p_lt_one (p := p)) n
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  rw [Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg] at h
  have hc := norm_pos_iff.mp (lt_of_lt_of_eq (by positivity) h.symm)
  rw [Padic.norm_eq_zpow_neg_valuation hc, zpow_right_inj₀ (by positivity) hp.ne',
    neg_inj] at h
  exact h

end TauCeti.DiagonalSpectrumExample
