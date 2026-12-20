/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Regularization

/-!
# Bessel-potential regularity from first derivatives

For `1 < p < ∞`, a tempered distribution lies in Mathlib's Bessel-potential space `H^{s+1,p}`
exactly when it and all its first directional derivatives lie in `H^{s,p}`. Mathlib proves the
inclusion `H^{s+1,2} ⊆ H^{s,2}` and that derivatives map `H^{s,2}` to `H^{s-1,2}`
(`TemperedDistribution.MemSobolev.mono`, `TemperedDistribution.MemSobolev.lineDerivOp`) by
Plancherel, since for `p = 2` every bounded symbol is a multiplier. For other `p`, the symbols
involved, `(1 + ‖ξ‖ ^ 2) ^ (-t / 2)` with `t ≥ 0` and `⟪ξ, v⟫ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2)`, are
symbols of order `0` (`TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le`,
`TauCeti.exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le`), so they satisfy
Mihlin's condition, and the Mihlin–Hörmander multiplier theorem makes them bounded on `Lᵖ`
(`TauCeti.exists_fourierMultiplierCLM_eq_and_norm_le_of_norm_iteratedFDeriv_le`). The converse
direction needs the derivatives only along an orthonormal basis: `J¹ f = J⁻¹ (J² f)` with
`J² = 1 - (2π)⁻² Δ`. The same identity, applied to `J⁻² f`, writes every element of `H^{s-1,p}` as
`u + ∑ᵢ ∂ᵢ wᵢ` with `u` and `wᵢ` in `H^{s,p}`; this is how statements about `H^{s,p}` pass down to
lower orders. At even orders no multiplier theorem is needed, and every `1 ≤ p ≤ ∞` is allowed:
iterating `J² = 1 - (2π)⁻² Δ`, the iterated derivatives of `f` of order at most `2ℓ` in `H^{s,p}`
put `f` in `H^{s+2ℓ,p}`.

Use the regularity criteria to characterize Sobolev membership through directional derivatives,
either in all directions or along an orthonormal basis. The order-two operator identity relates
the Bessel potential to the Laplacian, with the factor `2π` from Mathlib's Fourier normalization.

## Main declarations

* `TemperedDistribution.besselPotential_two_eq_sub_laplacian`: the Bessel potential of order `2`
  is `1 - (2π)⁻² Δ`.
* `TemperedDistribution.sub_besselPotential_neg_two_mul_eq_sum`: the difference `f - J^{-2n} f` as
  a finite sum of Bessel potentials of `Δf`.
* `TemperedDistribution.besselPotential_two_smulLeftCLM`,
  `TemperedDistribution.smulLeftCLM_besselPotential_two`: the commutator of `J²` with
  multiplication by a Schwartz function, with the derivatives on the distribution or outside.
* `TemperedDistribution.besselPotential_eq_id_of_subsingleton`: on a zero-dimensional space every
  Bessel potential is the identity.
* `TemperedDistribution.besselPotential_injective`: every Bessel potential is injective.
* `TemperedDistribution.lineDerivOp_lineDerivOp_eq_smul_sub_besselPotential_two`: on the line,
  `∂_m ∂_w = 4π² m w (1 - J²)`.
* `TemperedDistribution.MemSobolev.sum`: `H^{s,p}` is closed under finite sums.
* `TemperedDistribution.MemSobolev.smul_of_tower`: `H^{s,p}` is closed under scalar
  multiplication by scalars acting through `ℂ`, such as real numbers.
* `TemperedDistribution.MemSobolev.toBesselPotentialSpace_eq_of_toDistr_eq`: the element of
  `H^{s,p}` defined by the tempered distribution of `v ∈ H^{s,p}` is `v`.
* `TemperedDistribution.MemSobolev.toBesselPotentialSpace_add`,
  `TemperedDistribution.MemSobolev.toBesselPotentialSpace_neg`,
  `TemperedDistribution.MemSobolev.toBesselPotentialSpace_sub`,
  `TemperedDistribution.MemSobolev.toBesselPotentialSpace_smul`,
  `TemperedDistribution.MemSobolev.toBesselPotentialSpace_sum`: the element of `H^{s,p}` defined
  by a tempered distribution in `H^{s,p}` depends linearly on it.
* `TemperedDistribution.MemSobolev.toTemperedDistribution_add`,
  `TemperedDistribution.MemSobolev.toTemperedDistribution_sub`,
  `TemperedDistribution.MemSobolev.toTemperedDistribution_smul`: the `Lᵠ` functions in `H^{s,p}`
  are closed under sums, differences and complex multiples.
* `TemperedDistribution.MemSobolev.toBesselPotentialSpace_toTemperedDistribution_add`,
  `TemperedDistribution.MemSobolev.toBesselPotentialSpace_toTemperedDistribution_sub`,
  `TemperedDistribution.MemSobolev.toBesselPotentialSpace_toTemperedDistribution_smul`,
  `TemperedDistribution.MemSobolev.toBesselPotentialSpace_toTemperedDistribution_sum_smul`: the
  element of `H^{s,p}` defined by such a function depends linearly on it.
* `TemperedDistribution.besselPotential_fourierMultiplierCLM`: Fourier multipliers of temperate
  growth commute with the Bessel potentials.
* `TemperedDistribution.sobolevSubmodule`: `H^{s,p}` as a complex submodule of tempered
  distributions.
* `TemperedDistribution.realSobolevSubmodule`: the real `Lᵖ` functions whose complexification
  lies in `H^{s,p}`, as a real submodule of `Lᵖ`.
* `TemperedDistribution.realSobolevFunctions`: the pointwise representatives of these, as a real
  submodule of the functions `E → ℝ`.
* `TemperedDistribution.exists_memSobolev_ae_eq_of_mem_realSobolevFunctions`: two real functions
  `f`, `g` in `realSobolevFunctions E s p` give a complex `H^{s,p}` function `f + i g`.
* `TemperedDistribution.mem_realSobolevFunctions_of_ae_eq_ofReal`: a real function represented
  by a complex `H^{s,p}` function lies in `realSobolevFunctions E s p`.
* `TemperedDistribution.memLp_of_mem_realSobolevFunctions`,
  `TemperedDistribution.mem_realSobolevFunctions_zero_iff`: these lie in `Lᵖ`, and at order `0`
  they are exactly the real `Lᵖ` functions.
* `TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_norm_iteratedFDeriv_le`: for
  `1 < p < ∞`, Fourier multipliers whose symbols satisfy Mihlin's condition map `H^{s,p}` to
  `H^{s,p}`; a symbol without temperate growth gives the junk value `0`, so only symbols of
  temperate growth are covered.
* `MemSobolev.fourierMultiplierCLM_ofReal_of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow`: for
  `1 < p < ∞`, real symbols of order `0`, whose `k`-th derivatives are bounded by
  `C_k (1 + ‖x‖ ^ 2) ^ (-k / 2)`, map `H^{s,p}` to `H^{s,p}`.
* `TemperedDistribution.MemSobolev.mono_of_one_lt`: `H^{s,p} ⊆ H^{s',p}` for `s' ≤ s`.
* `TemperedDistribution.MemSobolev.lineDerivOp_of_one_lt`: `∂_m` maps `H^{s,p}` to `H^{s-1,p}`.
* `TemperedDistribution.memSobolev_add_one_of_lineDerivOp`: if `f` and its derivatives along an
  orthonormal basis lie in `H^{s,p}`, then `f` lies in `H^{s+1,p}`.
* `TemperedDistribution.memSobolev_add_one_iff`: `f ∈ H^{s+1,p}` exactly when `f ∈ H^{s,p}` and
  `∂_m f ∈ H^{s,p}` for every direction `m`.
* `TemperedDistribution.memSobolev_add_two_mul_of_forall_iteratedLineDerivOp`: for every
  `1 ≤ p ≤ ∞`, if all iterated derivatives of `f` of order at most `2ℓ` lie in `H^{s,p}`, then
  `f ∈ H^{s+2ℓ,p}`, since `J^{2ℓ} = (1 - (2π)⁻² Δ)^ℓ`.
* `TemperedDistribution.memSobolev_natCast_add_one_iff`: at a natural order `k`,
  `f ∈ H^{k+1,p}` exactly when `f ∈ H^{0,p}` and `∂_m f ∈ H^{k,p}` for every direction `m`.
* `TemperedDistribution.memSobolev_sub_one_iff`: dually, `f ∈ H^{s-1,p}` exactly when
  `f = u + ∑ᵢ ∂ᵢ wᵢ` with `u` and `wᵢ` in `H^{s,p}`, along an orthonormal basis.
* `TemperedDistribution.memSobolev_zero_smulLeftCLM_of_ae_eq`: a Schwartz multiple of an `L²`
  function with a bounded representative lies in `H^{0,p}`.
* `TemperedDistribution.memSobolev_smulLeftCLM_lineDerivOp`: for `1 < p < ∞`, if every Schwartz
  multiple of `f` lies in `H^{r,p}`, then every Schwartz multiple of `∂_w f` lies in `H^{r-1,p}`.
* `TemperedDistribution.memSobolev_smulLeftCLM_besselPotential_two`: for `1 < p < ∞`, if every
  Schwartz multiple of `f` lies in `H^{r,p}`, then every Schwartz multiple of `J² f` lies in
  `H^{r-2,p}`.

## References

* M. Taylor, *Partial Differential Equations I*, Chapter 4, §1.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §3
  (the Bessel-potential spaces `ℒᵖ_k` and their characterization by derivatives).
-/

public section

namespace TemperedDistribution

open MeasureTheory Module
open scoped Real Laplacian LineDeriv SchwartzMap ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

section normed

variable [NormedSpace ℂ F]

/-- The Bessel potential of order `2` is `1 - (2π)⁻² Δ`. The factor `(2π)⁻²` comes from
Mathlib's normalisation of the Fourier transform. -/
theorem besselPotential_two_eq_sub_laplacian (f : 𝓢'(E, F)) :
    besselPotential E F 2 f = f - ((2 * π) ^ 2)⁻¹ • Δ f := by
  -- The Bessel symbol of order `2` is `1 + ‖x‖²`, so the Bessel potential splits as the
  -- identity plus the Fourier multiplier with symbol `‖x‖²`.
  have hsymb : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
      (fun _ ↦ (1 : ℂ)) + fun x ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    ext x
    norm_num
  have hsplit : besselPotential E F 2 f =
      f + fourierMultiplierCLM F (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) f := by
    rw [besselPotential, hsymb, fourierMultiplierCLM_apply,
      smulLeftCLM_add (by fun_prop) (by fun_prop)]
    simp [fourierMultiplierCLM_apply]
  -- Mathlib writes `Δ` as the Fourier multiplier with symbol `-(2π)² ‖x‖²`.
  have hΔ : ((2 * π) ^ 2)⁻¹ • Δ f =
      -fourierMultiplierCLM F (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) f := by
    rw [laplacian_eq_fourierMultiplierCLM, smul_smul, mul_neg,
      inv_mul_cancel₀ (by positivity), neg_one_smul]
  rw [hsplit, hΔ, sub_neg_eq_add]

/-- **Iterating `f - J⁻² f = -(2π)⁻² J⁻² Δf`.** For every `n`,
`f - J^{-2n} f = -(2π)⁻² ∑_{i < n} J^{-2(i+1)} Δf`, where `J^s` is the Bessel potential of order
`s`. -/
theorem sub_besselPotential_neg_two_mul_eq_sum (n : ℕ) (f : 𝓢'(E, F)) :
    f - besselPotential E F (-(2 * n)) f =
      -((2 * π) ^ 2)⁻¹ • ∑ i ∈ Finset.range n, besselPotential E F (-(2 * (i + 1))) (Δ f) := by
  have hstep (i : ℕ) : besselPotential E F (-(2 * i)) f - besselPotential E F (-(2 * (i + 1))) f =
      -((2 * π) ^ 2)⁻¹ • besselPotential E F (-(2 * (i + 1))) (Δ f) := by
    have h := congrArg (besselPotential E F (-(2 * (i + 1))))
      (besselPotential_two_eq_sub_laplacian f)
    rw [besselPotential_besselPotential_apply, map_sub, ContinuousLinearMap.map_smul_of_tower,
      show (2 : ℝ) + -(2 * (i + 1)) = -(2 * i) by ring] at h
    rw [h, neg_smul]
    abel
  have hsum := Finset.sum_range_sub' (fun i : ℕ ↦ besselPotential E F (-(2 * i)) f) n
  simp only [Nat.cast_add, Nat.cast_one, hstep, Nat.cast_zero, mul_zero, neg_zero,
    besselPotential_zero, ContinuousLinearMap.id_apply] at hsum
  rw [← hsum, Finset.smul_sum]

/-- The commutator of `J² = 1 - (2π)⁻² Δ` with multiplication by a Schwartz function `φ`, with
the derivatives on `u`: `J² (φ u) = φ J² u - (2π)⁻² ∑ᵢ (∂ᵢ² φ u + 2 ∂ᵢ φ ∂ᵢ u)` for an
orthonormal basis of `E`. -/
theorem besselPotential_two_smulLeftCLM {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : 𝓢(E, ℂ)) (u : 𝓢'(E, F)) :
    besselPotential E F 2 (smulLeftCLM F (φ : E → ℂ) u) =
      smulLeftCLM F (φ : E → ℂ) (besselPotential E F 2 u) - ((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ) •
        ∑ i, (smulLeftCLM F ((∂_{b i} (∂_{b i} φ) : 𝓢(E, ℂ)) : E → ℂ) u +
          (smulLeftCLM F ((∂_{b i} φ : 𝓢(E, ℂ)) : E → ℂ) (∂_{b i} u) +
            smulLeftCLM F ((∂_{b i} φ : 𝓢(E, ℂ)) : E → ℂ) (∂_{b i} u))) := by
  rw [besselPotential_two_eq_sub_laplacian, besselPotential_two_eq_sub_laplacian,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [laplacian_eq_sum b, map_sub, map_smul, map_sum,
    lineDerivOp_smulLeftCLM_schwartzMap, LineDeriv.lineDerivOp_add, Finset.sum_add_distrib,
    smul_add]
  module

/-- The commutator of `J² = 1 - (2π)⁻² Δ` with multiplication by a Schwartz function `φ`, with
the derivatives outside: `φ J² w = J² (φ w) + (2π)⁻² ∑ᵢ (2 ∂ᵢ (∂ᵢ φ w) - ∂ᵢ² φ w)` for an
orthonormal basis of `E`. -/
theorem smulLeftCLM_besselPotential_two {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : 𝓢(E, ℂ)) (w : 𝓢'(E, F)) :
    smulLeftCLM F (φ : E → ℂ) (besselPotential E F 2 w) =
      besselPotential E F 2 (smulLeftCLM F (φ : E → ℂ) w) + ((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ) •
        ∑ i, ((∂_{b i} (smulLeftCLM F ((∂_{b i} φ : 𝓢(E, ℂ)) : E → ℂ) w) +
          ∂_{b i} (smulLeftCLM F ((∂_{b i} φ : 𝓢(E, ℂ)) : E → ℂ) w)) -
          smulLeftCLM F ((∂_{b i} (∂_{b i} φ) : 𝓢(E, ℂ)) : E → ℂ) w) := by
  rw [besselPotential_two_smulLeftCLM b]
  simp only [lineDerivOp_smulLeftCLM_schwartzMap, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    smul_sub, smul_add]
  abel

/-- On a zero-dimensional space every Bessel potential is the identity: its symbol
`(1 + ‖ξ‖²) ^ (s / 2)` is `1` at the only frequency `ξ = 0`. -/
theorem besselPotential_eq_id_of_subsingleton [Subsingleton E] (s : ℝ) :
    besselPotential E F s = ContinuousLinearMap.id ℂ _ := by
  rw [besselPotential, show (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) = fun _ ↦ 1 from
    funext fun x ↦ by simp [Subsingleton.elim x 0], fourierMultiplierCLM_const, one_smul]

/-- The Bessel potential `J^s` is injective on the tempered distributions, with left inverse
`J^{-s}`. -/
theorem besselPotential_injective (s : ℝ) : Function.Injective (besselPotential E F s) :=
  fun f g h ↦ by simpa using congrArg (besselPotential E F (-s)) h

/-- Fourier multipliers whose symbols have temperate growth commute with the Bessel potentials. -/
theorem besselPotential_fourierMultiplierCLM {g : E → ℂ} (hg : g.HasTemperateGrowth) (s : ℝ)
    (f : 𝓢'(E, F)) :
    besselPotential E F s (fourierMultiplierCLM F g f) =
      fourierMultiplierCLM F g (besselPotential E F s f) := by
  have hw : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  simp only [besselPotential]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply hg hw,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hw hg, mul_comm]

/-- Directional derivatives commute with the Bessel potentials: `∂_m J^s f = J^s ∂_m f`. -/
theorem lineDerivOp_besselPotential (s : ℝ) (m : E) (f : 𝓢'(E, F)) :
    ∂_{m} (besselPotential E F s f) = besselPotential E F s (∂_{m} f) :=
  lineDerivOp_fourierMultiplierCLM (by fun_prop) m f

/-- **Two derivatives on the line are a combination of `1` and `J²`.** On the line the symbol of
`∂_m ∂_w` is `(2πi)² m w ξ² = -4π² m w ((1 + ξ²) - 1)`, so
`∂_m ∂_w f = 4π² m w (f - J² f)`. -/
theorem lineDerivOp_lineDerivOp_eq_smul_sub_besselPotential_two (m w : ℝ) (f : 𝓢'(ℝ, F)) :
    ∂_{m} (∂_{w} f) = ((4 * π ^ 2 * m * w : ℝ) : ℂ) • (f - besselPotential ℝ F 2 f) := by
  -- The multiplier with symbol `ξ²` is `J² - 1`.
  have hsq : fourierMultiplierCLM F (fun x : ℝ ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) f =
      besselPotential ℝ F 2 f - f := by
    have h := besselPotential_two_eq_sub_laplacian f
    rw [laplacian_eq_fourierMultiplierCLM, smul_smul, mul_neg,
      inv_mul_cancel₀ (by positivity), neg_one_smul, sub_neg_eq_add] at h
    rw [h, add_sub_cancel_left]
  have hsymb : ((fun x : ℝ ↦ ((inner ℝ x w : ℝ) : ℂ)) * fun x : ℝ ↦ ((inner ℝ x m : ℝ) : ℂ)) =
      ((m * w : ℝ) : ℂ) • fun x : ℝ ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs]
    push_cast
    ring
  calc ∂_{m} (∂_{w} f)
      = ((2 * π * Complex.I) * ((2 * π * Complex.I) * ((m * w : ℝ) : ℂ))) •
          fourierMultiplierCLM F (fun x : ℝ ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) f := by
        -- Compose the two derivative multipliers into the multiple of the symbol `ξ²`.
        rw [lineDeriv_eq_fourierMultiplierCLM w, LineDeriv.lineDerivOp_smul,
          lineDeriv_eq_fourierMultiplierCLM m,
          fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop), hsymb,
          fourierMultiplierCLM_smul (by fun_prop), smul_apply]
        simp only [smul_smul]
    _ = ((4 * π ^ 2 * m * w : ℝ) : ℂ) • (f - besselPotential ℝ F 2 f) := by
        -- Substitute `J² - 1` for the symbol `ξ²` and normalize the scalar.
        rw [hsq, ← neg_sub, smul_neg, ← neg_smul]
        congr 1
        push_cast
        linear_combination (-(4 : ℂ) * π ^ 2 * m * w) * Complex.I_sq

variable [CompleteSpace F]

/-- A finite sum of tempered distributions in `H^{s,p}` lies in `H^{s,p}`. -/
theorem MemSobolev.sum {ι : Type*} {t : Finset ι} {s : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    {g : ι → 𝓢'(E, F)} (hg : ∀ i ∈ t, MemSobolev s p (g i)) : MemSobolev s p (∑ i ∈ t, g i) :=
  Finset.sum_induction g (MemSobolev s p) (fun _ _ => MemSobolev.add)
    (memSobolev_fun_zero E F s p) hg

/-- `H^{s,p}` is closed under scalar multiplication by any scalars acting on tempered
distributions through `ℂ`, such as real numbers. -/
theorem MemSobolev.smul_of_tower {R : Type*} [SMul R ℂ] [SMul R 𝓢'(E, F)]
    [IsScalarTower R ℂ 𝓢'(E, F)] {s : ℝ} {p : ENNReal} [Fact (1 ≤ p)] (c : R) {f : 𝓢'(E, F)}
    (hf : MemSobolev s p f) : MemSobolev s p (c • f) := by
  rw [← smul_one_smul ℂ c f]
  exact hf.smul _

/-- The element of `H^{s,p}` defined by `f` is `v` whenever `f` is the tempered distribution
of `v`. -/
theorem MemSobolev.toBesselPotentialSpace_eq_of_toDistr_eq {s : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    {f : 𝓢'(E, F)} (hf : MemSobolev s p f) {v : BesselPotentialSpace E F s p}
    (h : f = v.toDistr) : hf.toBesselPotentialSpace = v :=
  BesselPotentialSpace.ext (by rw [toBesselPotentialSpace_toDistr, h])

/-- The element of `H^{s,p}` defined by a sum is the sum of the elements defined by the
summands. -/
@[simp]
theorem MemSobolev.toBesselPotentialSpace_add {s : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    {f g : 𝓢'(E, F)} (hf : MemSobolev s p f) (hg : MemSobolev s p g)
    (h : MemSobolev s p (f + g)) :
    h.toBesselPotentialSpace = hf.toBesselPotentialSpace + hg.toBesselPotentialSpace :=
  BesselPotentialSpace.ext (by simp)

/-- The element of `H^{s,p}` defined by a negation is the negation of the element defined by
`f`. -/
@[simp]
theorem MemSobolev.toBesselPotentialSpace_neg {s : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    {f : 𝓢'(E, F)} (hf : MemSobolev s p f) (h : MemSobolev s p (-f)) :
    h.toBesselPotentialSpace = -hf.toBesselPotentialSpace :=
  BesselPotentialSpace.ext (by simp)

/-- The element of `H^{s,p}` defined by a difference is the difference of the elements defined
by its terms. -/
@[simp]
theorem MemSobolev.toBesselPotentialSpace_sub {s : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    {f g : 𝓢'(E, F)} (hf : MemSobolev s p f) (hg : MemSobolev s p g)
    (h : MemSobolev s p (f - g)) :
    h.toBesselPotentialSpace = hf.toBesselPotentialSpace - hg.toBesselPotentialSpace :=
  BesselPotentialSpace.ext (by simp)

/-- The element of `H^{s,p}` defined by a complex multiple of `f` is the same multiple of the
element defined by `f`. -/
@[simp]
theorem MemSobolev.toBesselPotentialSpace_smul {s : ℝ} {p : ENNReal} [Fact (1 ≤ p)] (c : ℂ)
    {f : 𝓢'(E, F)} (hf : MemSobolev s p f) (h : MemSobolev s p (c • f)) :
    h.toBesselPotentialSpace = c • hf.toBesselPotentialSpace :=
  BesselPotentialSpace.ext (by simp)

/-- The element of `H^{s,p}` defined by a finite sum is the sum of the elements defined by the
summands. -/
@[simp]
theorem MemSobolev.toBesselPotentialSpace_sum {ι : Type*} {t : Finset ι} {s : ℝ} {p : ENNReal}
    [Fact (1 ≤ p)] {g : ι → 𝓢'(E, F)} (hg : ∀ i ∈ t, MemSobolev s p (g i))
    (h : MemSobolev s p (∑ i ∈ t, g i)) :
    h.toBesselPotentialSpace = ∑ i ∈ t.attach, (hg i i.property).toBesselPotentialSpace :=
  BesselPotentialSpace.ext <| by
    rw [MemSobolev.toBesselPotentialSpace_toDistr, ← Finset.sum_attach t g]
    simp only [BesselPotentialSpace.toDistr_sum, MemSobolev.toBesselPotentialSpace_toDistr]

/-- The element of `H^{s,p}` defined by a finite linear combination of `Lᵠ` functions in
`H^{s,p}` is the same linear combination of the elements defined by these functions. -/
theorem MemSobolev.toBesselPotentialSpace_toTemperedDistribution_sum_smul {ι : Type*}
    {t : Finset ι} {s : ℝ} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {μ : Measure E}
    [μ.HasTemperateGrowth] {a : ι → ℂ} {f : ι → Lp F q μ}
    (hf : ∀ i ∈ t, MemSobolev s p (f i : 𝓢'(E, F)))
    (h : MemSobolev s p ((∑ i ∈ t, a i • f i : Lp F q μ) : 𝓢'(E, F))) :
    h.toBesselPotentialSpace = ∑ i ∈ t.attach, a i • (hf i i.property).toBesselPotentialSpace := by
  simp only [Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_smul,
    MemSobolev.toBesselPotentialSpace_sum fun i hi ↦ (hf i hi).smul (a i),
    fun (i : t) ↦ (hf i i.property).toBesselPotentialSpace_smul (a i)]

/-- The sum of two `Lᵠ` functions in `H^{s,p}` lies in `H^{s,p}`. -/
theorem MemSobolev.toTemperedDistribution_add {s : ℝ} {p q : ENNReal} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] {μ : Measure E} [μ.HasTemperateGrowth] {f g : Lp F q μ}
    (hf : MemSobolev s p (f : 𝓢'(E, F))) (hg : MemSobolev s p (g : 𝓢'(E, F))) :
    MemSobolev s p ((f + g : Lp F q μ) : 𝓢'(E, F)) := by
  rw [Lp.toTemperedDistribution_add]
  exact hf.add hg

/-- The difference of two `Lᵠ` functions in `H^{s,p}` lies in `H^{s,p}`. -/
theorem MemSobolev.toTemperedDistribution_sub {s : ℝ} {p q : ENNReal} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] {μ : Measure E} [μ.HasTemperateGrowth] {f g : Lp F q μ}
    (hf : MemSobolev s p (f : 𝓢'(E, F))) (hg : MemSobolev s p (g : 𝓢'(E, F))) :
    MemSobolev s p ((f - g : Lp F q μ) : 𝓢'(E, F)) := by
  rw [Lp.toTemperedDistribution_sub]
  exact hf.sub hg

/-- A complex multiple of an `Lᵠ` function in `H^{s,p}` lies in `H^{s,p}`. -/
theorem MemSobolev.toTemperedDistribution_smul {s : ℝ} {p q : ENNReal} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] {μ : Measure E} [μ.HasTemperateGrowth] {f : Lp F q μ}
    (hf : MemSobolev s p (f : 𝓢'(E, F))) (c : ℂ) :
    MemSobolev s p ((c • f : Lp F q μ) : 𝓢'(E, F)) := by
  rw [Lp.toTemperedDistribution_smul]
  exact hf.smul c

/-- The element of `H^{s,p}` defined by the sum of two `Lᵠ` functions in `H^{s,p}` is the sum of
the elements defined by these functions. -/
theorem MemSobolev.toBesselPotentialSpace_toTemperedDistribution_add {s : ℝ} {p q : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {μ : Measure E} [μ.HasTemperateGrowth] {f g : Lp F q μ}
    (hf : MemSobolev s p (f : 𝓢'(E, F))) (hg : MemSobolev s p (g : 𝓢'(E, F)))
    (h : MemSobolev s p ((f + g : Lp F q μ) : 𝓢'(E, F))) :
    h.toBesselPotentialSpace = hf.toBesselPotentialSpace + hg.toBesselPotentialSpace :=
  BesselPotentialSpace.ext (by simp [Lp.toTemperedDistribution_add])

/-- The element of `H^{s,p}` defined by the difference of two `Lᵠ` functions in `H^{s,p}` is the
difference of the elements defined by these functions. -/
theorem MemSobolev.toBesselPotentialSpace_toTemperedDistribution_sub {s : ℝ} {p q : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {μ : Measure E} [μ.HasTemperateGrowth] {f g : Lp F q μ}
    (hf : MemSobolev s p (f : 𝓢'(E, F))) (hg : MemSobolev s p (g : 𝓢'(E, F)))
    (h : MemSobolev s p ((f - g : Lp F q μ) : 𝓢'(E, F))) :
    h.toBesselPotentialSpace = hf.toBesselPotentialSpace - hg.toBesselPotentialSpace :=
  BesselPotentialSpace.ext (by simp [Lp.toTemperedDistribution_sub])

/-- The element of `H^{s,p}` defined by a complex multiple of an `Lᵠ` function in `H^{s,p}` is the
same multiple of the element defined by that function. -/
theorem MemSobolev.toBesselPotentialSpace_toTemperedDistribution_smul {s : ℝ} {p q : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {μ : Measure E} [μ.HasTemperateGrowth] (c : ℂ) {f : Lp F q μ}
    (hf : MemSobolev s p (f : 𝓢'(E, F))) (h : MemSobolev s p ((c • f : Lp F q μ) : 𝓢'(E, F))) :
    h.toBesselPotentialSpace = c • hf.toBesselPotentialSpace :=
  BesselPotentialSpace.ext (by simp [Lp.toTemperedDistribution_smul])

/-- An `Lᵖ` function that agrees almost everywhere with a smooth compactly supported function lies
in every Bessel-potential space `H^{s,p}`. -/
theorem memSobolev_of_ae_eq_of_hasCompactSupport {s : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    {u : E → F} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u)
    {v : Lp F p (volume : Measure E)} (hv : v =ᵐ[volume] u) : MemSobolev s p (v : 𝓢'(E, F)) := by
  have hv' : v = (hc.toSchwartzMap hu).toLp p := by
    refine Lp.ext (hv.trans ?_)
    filter_upwards [(hc.toSchwartzMap hu).coeFn_toLp
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'] with x hx
    simp [hx]
  rw [hv', Lp.toTemperedDistribution_toLp_eq (p := p)]
  exact (hc.toSchwartzMap hu).memSobolev

/-- **Even-order Bessel-potential regularity from iterated derivatives.** If every iterated
directional derivative of order at most `2ℓ` of a tempered distribution `f` lies in `H^{s,p}`,
then `f` lies in `H^{s+2ℓ,p}`, for every exponent `1 ≤ p ≤ ∞`. The Bessel potential
`J^{2ℓ} = (1 - (2π)⁻² Δ)^ℓ` is a differential operator of order `2ℓ`, so no multiplier theorem is
needed. At order one the situation differs: at `p = 1` and `p = ∞`, first derivatives in `Lᵖ` do
not give `H^{1,p}` (`TauCeti.exists_wkp_value_ae_eq_and_not_memSobolev_one_one`,
`TauCeti.exists_wkp_value_ae_eq_and_not_memSobolev_one_top`). -/
theorem memSobolev_add_two_mul_of_forall_iteratedLineDerivOp {s : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    {ℓ : ℕ} {f : 𝓢'(E, F)} (h : ∀ n ≤ 2 * ℓ, ∀ v : Fin n → E, MemSobolev s p (∂^{v} f)) :
    MemSobolev (s + 2 * ℓ) p f := by
  induction ℓ generalizing f with
  | zero => simpa using h 0 le_rfl Fin.elim0
  | succ ℓ ih =>
    set b := stdOrthonormalBasis ℝ E
    -- `J² f = f - (2π)⁻² ∑ᵢ ∂_{bᵢ} ∂_{bᵢ} f`, and `∂^{v} ∂_{bᵢ} ∂_{bᵢ}` is an iterated derivative
    -- of order `n + 2`, so the iterated derivatives of `J² f` of order `n ≤ 2ℓ` lie in `H^{s,p}`.
    have hJ (n : ℕ) (hn : n ≤ 2 * ℓ) (v : Fin n → E) :
        MemSobolev s p (∂^{v} (besselPotential E F 2 f)) := by
      rw [besselPotential_two_eq_sub_laplacian, laplacian_eq_sum b, sub_eq_add_neg,
        LineDeriv.iteratedLineDerivOp_add, LineDeriv.iteratedLineDerivOp_neg,
        LineDeriv.iteratedLineDerivOp_smul, LineDeriv.iteratedLineDerivOp_sum]
      refine (h n (by omega) v).add (MemSobolev.neg (MemSobolev.smul_of_tower _
        (MemSobolev.sum fun i _ ↦ ?_)))
      simpa only [LineDeriv.iteratedLineDerivOp_succ_right, Fin.init_snoc, Fin.snoc_last] using
        h (n + 2) (by omega) (Fin.snoc (Fin.snoc v (b i)) (b i))
    have h2 := ih hJ
    rw [memSobolev_besselPotential_iff] at h2
    rwa [show s + 2 * ((ℓ + 1 : ℕ) : ℝ) = 2 + (s + 2 * ℓ) by push_cast; ring]

variable (E F) in
/-- The tempered distributions in the Bessel-potential space `H^{s,p}`, as a complex submodule of
`𝓢'(E, F)`. This is the image in `𝓢'(E, F)` of Mathlib's bundled `BesselPotentialSpace`. -/
def sobolevSubmodule (s : ℝ) (p : ENNReal) [Fact (1 ≤ p)] : Submodule ℂ 𝓢'(E, F) where
  carrier := {f | MemSobolev s p f}
  add_mem' := MemSobolev.add
  zero_mem' := memSobolev_fun_zero E F s p
  smul_mem' c _ h := h.smul c

/-- Membership in `sobolevSubmodule` is `MemSobolev`. -/
@[simp]
theorem mem_sobolevSubmodule {s : ℝ} {p : ENNReal} [Fact (1 ≤ p)] {f : 𝓢'(E, F)} :
    f ∈ sobolevSubmodule E F s p ↔ MemSobolev s p f :=
  Iff.rfl

variable (E) in
/-- The real `Lᵖ` functions whose complexified tempered distribution lies in the
Bessel-potential space `H^{s,p}`, as a real submodule of `Lᵖ`. -/
noncomputable def realSobolevSubmodule (s : ℝ) (p : ENNReal) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp ℝ p (volume : Measure E)) :=
  ((sobolevSubmodule E ℂ s p).restrictScalars ℝ).comap
    (((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) p).restrictScalars ℝ).toLinearMap ∘ₗ
      Complex.ofRealCLM.compLpₗ (p := p) (μ := (volume : Measure E)))

/-- A real `Lᵖ` function lies in `realSobolevSubmodule` exactly when its complexification lies
in `H^{s,p}`. -/
theorem mem_realSobolevSubmodule {s : ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    {u : Lp ℝ p (volume : Measure E)} :
    u ∈ realSobolevSubmodule E s p ↔
      MemSobolev s p (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) :=
  Iff.rfl

end normed

section inner

variable [InnerProductSpace ℂ F] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Mihlin multipliers act on `H^{s,p}`.** For `1 < p < ∞`, the Fourier multiplier with a symbol
satisfying Mihlin's condition of order `N`, `2N > dim E`, away from the origin maps `H^{s,p}` to
`H^{s,p}`. For `p = 2` every bounded symbol does (`MemSobolev.fourierMultiplierCLM_of_bounded`).

Temperate growth of `g` is not assumed: if `g` lacks it, `fourierMultiplierCLM F g` is the junk
value `0` (`TemperedDistribution.fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth`), so the
statement has content only for symbols of temperate growth, and symbols singular at the origin,
such as the Riesz symbols `ξⱼ / ‖ξ‖`, are not covered. -/
theorem MemSobolev.fourierMultiplierCLM_of_norm_iteratedFDeriv_le (hp : 1 < p)
    (hp_top : p ≠ ∞) {s : ℝ} {f : 𝓢'(E, F)} (hf : MemSobolev s p f) {g : E → ℂ}
    {N : ℕ} (hN : finrank ℝ E < 2 * N) {A : ℝ≥0}
    (hgA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k g ξ‖ ≤ A / ‖ξ‖ ^ k) :
    MemSobolev s p (fourierMultiplierCLM F g f) := by
  -- without temperate growth the symbol acts as `0`
  by_cases hg : g.HasTemperateGrowth
  swap
  · rw [fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth hg]
    exact (sobolevSubmodule E F s p).zero_mem
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On the zero space every symbol is constant.
    have hconst : g = fun _ ↦ g 0 := funext fun x ↦ congrArg g (Subsingleton.elim x 0)
    rw [hconst, fourierMultiplierCLM_const]
    exact hf.smul (g 0)
  -- Fourier multipliers commute, so the Bessel potential of `T_g f` is `T_g` applied to the
  -- `Lᵖ` function `J^s f`, an `Lᵖ` function by the Mihlin–Hörmander theorem.
  obtain ⟨f', hf'⟩ := hf
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_fourierMultiplierCLM_eq_and_norm_le_of_norm_iteratedFDeriv_le (F := F) hN hp
      hp_top
  obtain ⟨g', hg', -⟩ := hC hg hgA f'
  refine ⟨g', ?_⟩
  rw [besselPotential, fourierMultiplierCLM_fourierMultiplierCLM_apply hg (by fun_prop),
    mul_comm, ← fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) hg,
    ← besselPotential, hf', hg']

/-- **Order-zero real symbols act on `H^{s,p}`.** For `1 < p < ∞`, the Fourier multiplier with a
real symbol `g` of order `0` in Hörmander's sense, `‖D^k g x‖ ≤ C_k (1 + ‖x‖ ^ 2) ^ (-k / 2)` for
every `k`, maps `H^{s,p}` to `H^{s,p}`. This is the Japanese-bracket form of Mihlin's condition in
`MemSobolev.fourierMultiplierCLM_of_norm_iteratedFDeriv_le`. As there, temperate growth of `g` is
not assumed: without it the multiplier is the junk value `0`. -/
theorem MemSobolev.fourierMultiplierCLM_ofReal_of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow
    (hp : 1 < p) (hp_top : p ≠ ∞) {s : ℝ} {f : 𝓢'(E, F)} (hf : MemSobolev s p f) {g : E → ℝ}
    (hgk : ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ) / 2)) :
    MemSobolev s p (fourierMultiplierCLM F (fun x ↦ (g x : ℂ)) f) := by
  -- without temperate growth the multiplier is `0`, and the complexification is temperate only
  -- if `g` is
  by_cases hg : g.HasTemperateGrowth
  swap
  · have hc : ¬ (fun x ↦ (g x : ℂ)).HasTemperateGrowth := fun hc ↦ hg <| by
      simpa using (show (fun x ↦ ((g x : ℂ)).re).HasTemperateGrowth by fun_prop)
    rw [fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth hc]
    exact (sobolevSubmodule E F s p).zero_mem
  choose C hC using hgk
  set N := finrank ℝ E + 1
  refine hf.fourierMultiplierCLM_of_norm_iteratedFDeriv_le hp hp_top (N := N)
    (by omega) (A := ∑ k ∈ Finset.range (N + 1), ‖C k‖₊) fun k hk ξ hξ ↦ ?_
  have hreal : ‖iteratedFDeriv ℝ k (fun x ↦ (g x : ℂ)) ξ‖ = ‖iteratedFDeriv ℝ k g ξ‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hg.1.contDiffAt (mod_cast le_top)
  have hCk : ‖C k‖ ≤ ∑ k ∈ Finset.range (N + 1), ‖C k‖₊ := by
    exact_mod_cast Finset.single_le_sum (f := fun k ↦ ‖C k‖₊) (fun i _ ↦ bot_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [hreal, ← mul_one_div]
  calc ‖iteratedFDeriv ℝ k g ξ‖ ≤ ‖C k‖ * (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) :=
        (hC k ξ).trans (by gcongr; exact Real.le_norm_self _)
    _ ≤ _ := by
        gcongr
        simpa [add_comm, one_div] using
          TauCeti.norm_sq_add_rpow_div_two_le zero_le_one (norm_ne_zero_iff.2 hξ)
            (neg_nonpos.2 (Nat.cast_nonneg k))

/-- For `1 < p < ∞`, `H^{s,p}` is contained in `H^{s',p}` whenever `s' ≤ s`. For `p = 2` this is
`MemSobolev.mono`. -/
theorem MemSobolev.mono_of_one_lt (hp : 1 < p) (hp_top : p ≠ ∞) {s s' : ℝ} (h : s' ≤ s)
    {f : 𝓢'(E, F)} (hf : MemSobolev s p f) : MemSobolev s' p f := by
  rw [← sub_add_cancel s' s, ← memSobolev_besselPotential_iff, besselPotential]
  refine hf.fourierMultiplierCLM_ofReal_of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow hp hp_top
    fun k ↦ ?_
  -- The symbol `(1 + ‖x‖ ^ 2) ^ ((s' - s) / 2)` has nonpositive order.
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E)
    ((s' - s) / 2) k
  refine ⟨|C|, fun x ↦ (hC x).trans ?_⟩
  gcongr
  · exact le_abs_self C
  · exact le_add_of_nonneg_right (by positivity)
  · linarith

/-- For `1 < p < ∞`, the directional derivative maps `H^{s,p}` to `H^{s-1,p}`. For `p = 2` this is
`MemSobolev.lineDerivOp`. -/
theorem MemSobolev.lineDerivOp_of_one_lt (hp : 1 < p) (hp_top : p ≠ ∞) {s : ℝ} {f : 𝓢'(E, F)}
    (hf : MemSobolev s p f) {m : E} : MemSobolev (s - 1) p (∂_{m} f) := by
  rw [SubNegMonoid.sub_eq_add_neg s 1, add_comm, ← memSobolev_besselPotential_iff,
    besselPotential_neg_one_lineDerivOp_eq f]
  refine (hf.fourierMultiplierCLM_ofReal_of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow hp hp_top
    fun k ↦ ?_).smul _
  -- The symbol `⟪x, m⟫ (1 + ‖x‖ ^ 2) ^ (-1 / 2)` has order `0`.
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le m
    (-1 / 2) k
  refine ⟨C, fun x ↦ (hC x).trans_eq ?_⟩
  ring_nf

/-- For `1 < p < ∞`, a tempered distribution in `H^{s,p}` whose derivatives along an orthonormal
basis lie in `H^{s,p}` lies in `H^{s+1,p}`. -/
theorem memSobolev_add_one_of_lineDerivOp (hp : 1 < p) (hp_top : p ≠ ∞) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {s : ℝ} {f : 𝓢'(E, F)} (hf : MemSobolev s p f)
    (hdf : ∀ i, MemSobolev s p (∂_{b i} f)) : MemSobolev (s + 1) p f := by
  -- With `J^r` the Bessel potential of order `r`, membership of `f` in `H^{s+1,p}` is membership
  -- of `J¹ f = J⁻¹ (J² f)` in `H^{s,p}`, and `J² f = f - (2π)⁻² ∑ᵢ ∂ᵢ ∂ᵢ f`. The operator `J⁻¹`
  -- maps `f` and each `∂ᵢ ∂ᵢ f` into `H^{s,p}`.
  have hJ : besselPotential E F 1 f = besselPotential E F (-1) f -
      ((2 * π) ^ 2)⁻¹ • ∑ i, besselPotential E F (-1) (∂_{b i} (∂_{b i} f)) := by
    calc besselPotential E F 1 f
        = besselPotential E F (-1) (besselPotential E F 2 f) := by
          rw [besselPotential_besselPotential_apply]
          norm_num
      _ = _ := by
          rw [besselPotential_two_eq_sub_laplacian, laplacian_eq_sum b, map_sub,
            ContinuousLinearMap.map_smul_of_tower, map_sum]
  rw [add_comm, ← memSobolev_besselPotential_iff, hJ, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  refine MemSobolev.sub ?_ (MemSobolev.smul _ (MemSobolev.sum fun i _ => ?_))
  · rw [memSobolev_besselPotential_iff]
    exact hf.mono_of_one_lt hp hp_top (by linarith)
  · rw [memSobolev_besselPotential_iff, neg_add_eq_sub]
    exact (hdf i).lineDerivOp_of_one_lt hp hp_top

/-- For `1 < p < ∞`, a tempered distribution lies in `H^{s+1,p}` exactly when it and all its
first directional derivatives lie in `H^{s,p}`. -/
theorem memSobolev_add_one_iff (hp : 1 < p) (hp_top : p ≠ ∞) {s : ℝ} {f : 𝓢'(E, F)} :
    MemSobolev (s + 1) p f ↔ MemSobolev s p f ∧ ∀ m : E, MemSobolev s p (∂_{m} f) := by
  refine ⟨fun hf => ⟨hf.mono_of_one_lt hp hp_top (by linarith), fun m => by
      simpa using hf.lineDerivOp_of_one_lt hp hp_top (m := m)⟩,
    fun h => memSobolev_add_one_of_lineDerivOp hp hp_top (stdOrthonormalBasis ℝ E) h.1
      fun i => h.2 _⟩

/-- For `1 < p < ∞` and a natural order `k`, a tempered distribution lies in `H^{k+1,p}` exactly
when it lies in `H^{0,p}` and all its first directional derivatives lie in `H^{k,p}`. -/
theorem memSobolev_natCast_add_one_iff (hp : 1 < p) (hp_top : p ≠ ∞) {k : ℕ} {f : 𝓢'(E, F)} :
    MemSobolev ((k : ℝ) + 1) p f ↔ MemSobolev 0 p f ∧ ∀ m : E, MemSobolev k p (∂_{m} f) := by
  induction k generalizing f with
  | zero => simpa using memSobolev_add_one_iff hp hp_top (s := 0) (f := f)
  | succ k ih =>
      -- `H^{k+1,p}` is `H^{0,p}` together with `H^{k,p}` for the derivatives, and the latter is
      -- implied by `H^{k+1,p}` for the derivatives.
      rw [Nat.cast_succ, memSobolev_add_one_iff hp hp_top, ih]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, fun m => (h.2 m).mono_of_one_lt hp hp_top (by linarith)⟩, h.2⟩⟩

/-- A Schwartz multiple of an `L²` function with a bounded representative lies in `Lᵖ`. -/
theorem memSobolev_zero_smulLeftCLM_of_ae_eq {u : Lp F 2 (volume : Measure E)}
    {g : E → F} (hg : MemLp g ∞ volume) (hug : u =ᵐ[volume] g) (ψ : 𝓢(E, ℂ)) :
    MemSobolev 0 p (smulLeftCLM F (ψ : E → ℂ) (u : 𝓢'(E, F))) := by
  have hmem : MemLp (fun x ↦ ψ x • g x) p volume :=
    (ψ.memLp p (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').smul hg
  refine memSobolev_zero_iff.2 ⟨hmem.toLp _, ?_⟩
  ext φ
  rw [Lp.smulLeftCLM_toTemperedDistribution_apply ψ.hasTemperateGrowth,
    Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hug, hmem.coeFn_toLp] with x hx hx'
  rw [hx', hx]

/-- For `1 < p < ∞`, if every Schwartz multiple of `f` lies in `H^{r,p}`, then every Schwartz
multiple of `∂_w f` lies in `H^{r - 1,p}`, by the Leibniz rule `ψ ∂_w f = ∂_w (ψ f) - (∂_w ψ) f`. -/
theorem memSobolev_smulLeftCLM_lineDerivOp (hp : 1 < p) (hp_top : p ≠ ∞) {r : ℝ}
    {f : 𝓢'(E, F)} (hf : ∀ ψ : 𝓢(E, ℂ), MemSobolev r p (smulLeftCLM F (ψ : E → ℂ) f)) (w : E)
    (ψ : 𝓢(E, ℂ)) : MemSobolev (r - 1) p (smulLeftCLM F (ψ : E → ℂ) (∂_{w} f)) := by
  have h := lineDerivOp_smulLeftCLM ψ.hasTemperateGrowth f w
  have hψ : (fun x ↦ fderiv ℝ (ψ : E → ℂ) x w) = ⇑(∂_{w} ψ : 𝓢(E, ℂ)) :=
    funext fun x ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv w ψ x).symm
  rw [hψ] at h
  rw [eq_sub_of_add_eq' h.symm]
  exact ((hf ψ).lineDerivOp_of_one_lt hp hp_top).sub
    ((hf (∂_{w} ψ : 𝓢(E, ℂ))).mono_of_one_lt hp hp_top (by linarith))

/-- For `1 < p < ∞`, if every Schwartz multiple of `f` lies in `H^{r,p}`, then every Schwartz
multiple of `J² f = f - (2π)⁻² Δ f` lies in `H^{r - 2,p}`. -/
theorem memSobolev_smulLeftCLM_besselPotential_two (hp : 1 < p) (hp_top : p ≠ ∞)
    {r : ℝ} {f : 𝓢'(E, F)}
    (hf : ∀ ψ : 𝓢(E, ℂ), MemSobolev r p (smulLeftCLM F (ψ : E → ℂ) f)) (ψ : 𝓢(E, ℂ)) :
    MemSobolev (r - 2) p (smulLeftCLM F (ψ : E → ℂ) (besselPotential E F 2 f)) := by
  set b := stdOrthonormalBasis ℝ E
  rw [besselPotential_two_eq_sub_laplacian, laplacian_eq_sum b, map_sub,
    ContinuousLinearMap.map_smul_of_tower, map_sum, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  refine ((hf ψ).mono_of_one_lt hp hp_top (by linarith)).sub
    (MemSobolev.smul _ (MemSobolev.sum fun i _ ↦ ?_))
  have h := memSobolev_smulLeftCLM_lineDerivOp hp hp_top
    (memSobolev_smulLeftCLM_lineDerivOp hp hp_top hf (b i)) (b i) ψ
  rwa [show r - 1 - 1 = r - 2 by ring] at h

/-- For `1 < p < ∞`, a tempered distribution lies in `H^{s-1,p}` exactly when it is `u + ∑ᵢ ∂ᵢ wᵢ`
for distributions `u` and `wᵢ` in `H^{s,p}`, the derivatives being taken along an orthonormal
basis. For `u` one may take `J⁻² f`, where `J^r` is the Bessel potential of order `r`: since
`J² = 1 - (2π)⁻² ∑ᵢ ∂ᵢ ∂ᵢ`, this gives `f = u + ∑ᵢ ∂ᵢ (-(2π)⁻² ∂ᵢ u)`. -/
theorem memSobolev_sub_one_iff (hp : 1 < p) (hp_top : p ≠ ∞) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {s : ℝ} {f : 𝓢'(E, F)} :
    MemSobolev (s - 1) p f ↔ ∃ (u : 𝓢'(E, F)) (w : ι → 𝓢'(E, F)), MemSobolev s p u ∧
      (∀ i, MemSobolev s p (w i)) ∧ f = u + ∑ i, ∂_{b i} (w i) := by
  refine ⟨fun hf => ?_, ?_⟩
  · have hu : MemSobolev (s + 1) p (besselPotential E F (-2) f) := by
      rw [memSobolev_besselPotential_iff]
      convert hf using 1
      ring
    refine ⟨besselPotential E F (-2) f,
      fun i => -((2 * π) ^ 2)⁻¹ • ∂_{b i} (besselPotential E F (-2) f),
      hu.mono_of_one_lt hp hp_top (by linarith),
      fun i => MemSobolev.smul_of_tower _
        (by simpa using hu.lineDerivOp_of_one_lt hp hp_top (m := b i)), ?_⟩
    calc f = besselPotential E F 2 (besselPotential E F (-2) f) := by
          rw [besselPotential_besselPotential_apply]
          norm_num
      _ = _ := by
          rw [besselPotential_two_eq_sub_laplacian, laplacian_eq_sum b, Finset.smul_sum,
            sub_eq_add_neg, ← Finset.sum_neg_distrib]
          simp [RCLike.real_smul_eq_coe_smul (K := ℂ), LineDeriv.lineDerivOp_smul]
  · rintro ⟨u, w, hu, hw, rfl⟩
    exact (hu.mono_of_one_lt hp hp_top (by linarith)).add
      (MemSobolev.sum fun i _ => (hw i).lineDerivOp_of_one_lt hp hp_top)

end inner

section realFunctions

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (E) in
/-- The real functions on `E` that agree almost everywhere with an element of
`realSobolevSubmodule E s p`: the pointwise representatives of real `H^{s,p}` functions.
Membership only depends on the function up to a null set
(`mem_realSobolevFunctions_of_ae_eq`). -/
def realSobolevFunctions (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℝ (E → ℝ) where
  carrier := {f | ∃ u ∈ realSobolevSubmodule E s p, u =ᵐ[volume] f}
  add_mem' := by
    rintro f g ⟨u, hu, huf⟩ ⟨v, hv, hvg⟩
    refine ⟨u + v, add_mem hu hv, ?_⟩
    filter_upwards [Lp.coeFn_add u v, huf, hvg] with x h h₁ h₂
    rw [h, Pi.add_apply, h₁, h₂, Pi.add_apply]
  zero_mem' := ⟨0, zero_mem _, Lp.coeFn_zero ℝ p volume⟩
  smul_mem' := by
    rintro c f ⟨u, hu, huf⟩
    refine ⟨c • u, Submodule.smul_mem _ c hu, ?_⟩
    filter_upwards [Lp.coeFn_smul c u, huf] with x h h'
    rw [h, Pi.smul_apply, h', Pi.smul_apply]

/-- A real function lies in `realSobolevFunctions E s p` exactly when it agrees almost everywhere
with a real `Lᵖ` function whose complexification lies in `H^{s,p}`. -/
theorem mem_realSobolevFunctions {s : ℝ} {f : E → ℝ} :
    f ∈ realSobolevFunctions E s p ↔
      ∃ u : Lp ℝ p (volume : Measure E), u =ᵐ[volume] f ∧
        MemSobolev s p (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) :=
  exists_congr fun _ ↦ and_comm

/-- The values of an element of `realSobolevSubmodule E s p` lie in `realSobolevFunctions E s p`. -/
theorem coeFn_mem_realSobolevFunctions {s : ℝ} {u : Lp ℝ p (volume : Measure E)}
    (hu : u ∈ realSobolevSubmodule E s p) : (u : E → ℝ) ∈ realSobolevFunctions E s p :=
  ⟨u, hu, .rfl⟩

/-- Membership in `realSobolevFunctions E s p` is invariant under almost-everywhere equality. -/
theorem mem_realSobolevFunctions_of_ae_eq {s : ℝ} {f g : E → ℝ}
    (hf : f ∈ realSobolevFunctions E s p) (hfg : f =ᵐ[volume] g) :
    g ∈ realSobolevFunctions E s p :=
  let ⟨u, hu, huf⟩ := hf
  ⟨u, hu, huf.trans hfg⟩

/-- Two real functions `f`, `g` in `realSobolevFunctions E s p` assemble into a complex `H^{s,p}`
function: `f + i g` agrees almost everywhere with a complex `Lᵖ` function in `H^{s,p}`. -/
theorem exists_memSobolev_ae_eq_of_mem_realSobolevFunctions {s : ℝ} {f g : E → ℝ}
    (hf : f ∈ realSobolevFunctions E s p) (hg : g ∈ realSobolevFunctions E s p) :
    ∃ h : Lp ℂ p (volume : Measure E), h =ᵐ[volume] (fun x ↦ (f x : ℂ) + Complex.I * g x) ∧
      MemSobolev s p (h : 𝓢'(E, ℂ)) := by
  obtain ⟨a, hae, ha⟩ := mem_realSobolevFunctions.1 hf
  obtain ⟨b, hbe, hb⟩ := mem_realSobolevFunctions.1 hg
  refine ⟨Complex.ofRealCLM.compLp a + Complex.I • Complex.ofRealCLM.compLp b, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp a)
        (Complex.I • Complex.ofRealCLM.compLp b),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp b),
      Complex.ofRealCLM.coeFn_compLp (p := p) (μ := volume) a,
      Complex.ofRealCLM.coeFn_compLp (p := p) (μ := volume) b, hae, hbe]
      with x h h' ha' hb' ha'' hb''
    rw [h, Pi.add_apply, h', Pi.smul_apply, ha', hb']
    simp [ha'', hb'']
  · have e := map_add (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) p)
      (Complex.ofRealCLM.compLp a) (Complex.I • Complex.ofRealCLM.compLp b)
    rw [map_smul, Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply] at e
    rw [e]
    exact ha.add (hb.smul Complex.I)

/-- A real function that agrees almost everywhere with a complex `Lᵖ` function in `H^{s,p}` lies in
`realSobolevFunctions E s p`. This recovers real `H^{s,p}` functions from complex ones whose
values are real. -/
theorem mem_realSobolevFunctions_of_ae_eq_ofReal {s : ℝ} {g : E → ℝ}
    {v : Lp ℂ p (volume : Measure E)} (hv : MemSobolev s p (v : 𝓢'(E, ℂ)))
    (hvg : v =ᵐ[volume] fun x ↦ (g x : ℂ)) : g ∈ realSobolevFunctions E s p := by
  have hg : MemLp g p volume := by
    simpa [Function.comp_def] using Complex.reCLM.comp_memLp' ((Lp.memLp v).ae_eq hvg)
  refine mem_realSobolevFunctions.2 ⟨hg.toLp g, hg.coeFn_toLp, ?_⟩
  have heq : Complex.ofRealCLM.compLp (hg.toLp g) = v := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (p := p) (μ := volume) (hg.toLp g),
      hg.coeFn_toLp, hvg] with x h₁ h₂ h₃
    rw [h₁, h₃, Complex.ofRealCLM_apply, h₂]
  rwa [heq]

/-- Every element of `realSobolevFunctions E s p` lies in `Lᵖ`, whatever the order `s`. -/
theorem memLp_of_mem_realSobolevFunctions {s : ℝ} {f : E → ℝ}
    (hf : f ∈ realSobolevFunctions E s p) : MemLp f p volume :=
  let ⟨u, _, huf⟩ := hf
  (Lp.memLp u).ae_eq huf

/-- A real function lies in `realSobolevFunctions E 0 p` exactly when it lies in `Lᵖ`. -/
@[simp]
theorem mem_realSobolevFunctions_zero_iff {f : E → ℝ} :
    f ∈ realSobolevFunctions E 0 p ↔ MemLp f p volume :=
  ⟨memLp_of_mem_realSobolevFunctions,
    fun hf ↦ ⟨hf.toLp f, memSobolev_zero_iff.2 ⟨_, rfl⟩, hf.coeFn_toLp⟩⟩

/-- For `1 < p < ∞`, the real `H^{s,p}` functions decrease as the order increases. -/
theorem realSobolevFunctions_mono (hp : 1 < p) (hp_top : p ≠ ∞) {s s' : ℝ} (h : s' ≤ s) :
    realSobolevFunctions E s p ≤ realSobolevFunctions E s' p :=
  fun _ ⟨u, hu, huf⟩ ↦ ⟨u, MemSobolev.mono_of_one_lt hp hp_top h hu, huf⟩

/-- A smooth compactly supported real function lies in every real Bessel-potential space. -/
theorem mem_realSobolevFunctions_of_hasCompactSupport {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (s : ℝ) :
    f ∈ realSobolevFunctions E s p := by
  have hm : MemLp f p volume := hf.continuous.memLp_of_hasCompactSupport hc
  refine ⟨hm.toLp _, ?_, hm.coeFn_toLp⟩
  refine memSobolev_of_ae_eq_of_hasCompactSupport (u := fun x ↦ (f x : ℂ))
    (Complex.ofRealCLM.contDiff.comp hf) (hc.comp_left Complex.ofReal_zero) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (hm.toLp _), hm.coeFn_toLp] with x h₁ h₂
  simp [h₁, h₂]

end realFunctions

end TemperedDistribution
