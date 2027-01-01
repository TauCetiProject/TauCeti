/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Fourier multipliers on tempered distributions

Mathlib's Fourier multiplier `TemperedDistribution.fourierMultiplierCLM F g` on tempered
distributions conjugates multiplication by a temperate-growth symbol `g` with the Fourier
transform. This file records that it is additive in the symbol, the tempered analogue of
`SchwartzMap.fourierMultiplierCLM_add`.

It also records how multipliers interact with frequency localization. A tempered distribution
`u` is localized in frequency to the complement of a set `s` when its Fourier transform vanishes
on `s` (`Distribution.IsVanishingOn (𝓕 u) s`). Every multiplier whose symbol vanishes on `s`
produces such a distribution. A multiplier whose symbol equals one away from a closed subset of
`s` fixes `u`, one whose symbol is supported in `s` annihilates `u`, and directional derivatives,
which are the multipliers with symbols `2πi ⟪ξ, m⟫`, preserve the localization. This is how
band-limited functions are reproduced by a multiplier with a smooth compactly supported symbol,
the starting point of Bernstein's inequalities.

The multipliers are Mathlib's, defined for a normed target space `F`. The statements that
derivatives and the Laplacian preserve the vanishing of the Fourier transform do not involve
multipliers, and hold for tempered distributions with values in any topological vector space `F`
over `ℂ`.

## Main results

* `TemperedDistribution.fourierMultiplierCLM_add`: Fourier multipliers are additive in the symbol.
* `TemperedDistribution.fourierMultiplierCLM_eq_sum_fourierMultiplierCLM_of_eq_sum_mul`: a
  decomposition `g = ∑ₖ g hₖ` of a symbol splits its multiplier as `g(D) = ∑ₖ g(D) hₖ(D)`.
* `TemperedDistribution.fourierMultiplierCLM_postcomp`: Fourier multipliers commute with a
  continuous linear map applied to the values.
* `TemperedDistribution.fourierMultiplierCLM_apply_apply_transpose`: the transpose of a multiplier
  is the multiplier on Schwartz functions with the reflected symbol, `(T_g u) f = u (T_{g(-·)} f)`.
* `TemperedDistribution.fourierMultiplierCLM_apply_apply_of_even`: a multiplier with an even
  symbol is the transpose of the multiplier on Schwartz functions, `(T_g u) f = u (T_g f)`.
* `TemperedDistribution.fourierMultiplierCLM_two_pi_I_smul_inner`: the directional derivative `∂ₘ`
  is the Fourier multiplier with symbol `2πi ⟪ξ, m⟫`.
* `TemperedDistribution.fourierMultiplierCLM_two_pi_I_pow_mul_prod_inner`: the iterated directional
  derivative `∂^{m}` along `m : Fin k → E` is the Fourier multiplier with the monomial symbol
  `(2πi)ᵏ ∏ᵢ ⟪ξ, mᵢ⟫`.
* `TemperedDistribution.hasTemperateGrowth_two_pi_I_pow_mul_prod_inner`: this monomial symbol has
  temperate growth.
* `TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_comm`: any two Fourier
  multipliers commute.
* `TemperedDistribution.lineDerivOp_fourierMultiplierCLM`,
  `TemperedDistribution.iteratedLineDerivOp_fourierMultiplierCLM`: directional derivatives and
  their iterates commute with Fourier multipliers.
* `TemperedDistribution.fourierMultiplierCLM_fourierInv_delta`: a Fourier multiplier with symbol
  `g` acts on the plane wave `𝓕⁻ δ_ξ` as multiplication by `g(ξ)`.
* `TemperedDistribution.fourierInv_delta_zero`: the inverse Fourier transform of `δ₀` is the
  constant function `1` (`MeasureTheory.volume.toTemperedDistribution`).
* `TemperedDistribution.fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth`: the multiplier of
  a symbol without temperate growth is the junk value `0`.
* `TemperedDistribution.fourierMultiplierCLM_eq_self_of_isVanishingOn`: a multiplier whose symbol
  is one outside the set where `𝓕 u` vanishes fixes `u`.
* `TemperedDistribution.fourierMultiplierCLM_eq_zero_of_isVanishingOn`: a multiplier whose symbol
  is supported in the set where `𝓕 u` vanishes annihilates `u`.
* `TemperedDistribution.isVanishingOn_fourier_fourierMultiplierCLM`: the Fourier transform of a
  multiplier vanishes wherever its symbol does, and so does that of a finite sum of multipliers
  wherever all of their symbols do
  (`TemperedDistribution.isVanishingOn_fourier_sum_fourierMultiplierCLM`), in particular outside
  a set containing the supports of real symbols
  (`TemperedDistribution.isVanishingOn_fourier_sum_fourierMultiplierCLM_of_support_subset`).
* `TemperedDistribution.isVanishingOn_fourier_lineDerivOp`,
  `TemperedDistribution.isVanishingOn_fourier_iteratedLineDerivOp`,
  `TemperedDistribution.isVanishingOn_fourier_laplacian`: derivatives and the Laplacian preserve
  the vanishing of the Fourier transform.
-/

public section

namespace TemperedDistribution

open Distribution
open scoped SchwartzMap FourierTransform LineDeriv Laplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section TVS

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

/-- **Differentiation does not enlarge the spectrum.** If the Fourier transform of `u` vanishes on
`s`, so does that of `∂_m u`. -/
theorem isVanishingOn_fourier_lineDerivOp {u : 𝓢'(E, F)} {s : Set E}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) s) (m : E) :
    IsVanishingOn (𝓕 (∂_{m} u : 𝓢'(E, F)) : 𝓢'(E, F)) s := by
  intro ψ hψ
  have h := hu _ ((SchwartzMap.tsupport_smulLeftCLM_subset (inner ℝ · m) ψ).trans
    (Set.inter_subset_left.trans hψ))
  rw [fourier_apply] at h ⊢
  simp [SchwartzMap.lineDerivOp_fourier_eq, FourierTransform.fourier_smul, h]

/-- **Differentiation does not enlarge the spectrum.** If the Fourier transform of `u` vanishes on
`s`, so does that of every iterated derivative `∂_{m₁} ⋯ ∂_{mₖ} u`. -/
theorem isVanishingOn_fourier_iteratedLineDerivOp {u : 𝓢'(E, F)} {s : Set E}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) s) {k : ℕ} (m : Fin k → E) :
    IsVanishingOn (𝓕 (∂^{m} u : 𝓢'(E, F)) : 𝓢'(E, F)) s := by
  induction k with
  | zero => simpa [LineDeriv.iteratedLineDerivOp_zero] using hu
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    exact isVanishingOn_fourier_lineDerivOp (ih _) _

/-- **The Laplacian does not enlarge the spectrum.** If the Fourier transform of `u` vanishes on
`s`, so does that of `Δ u`. -/
theorem isVanishingOn_fourier_laplacian {u : 𝓢'(E, F)} {s : Set E}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) s) :
    IsVanishingOn (𝓕 (Δ u : 𝓢'(E, F)) : 𝓢'(E, F)) s := by
  intro ψ hψ
  -- Over a general `F`, `Δ u` is the sum of second derivatives along `stdOrthonormalBasis ℝ E`
  -- by the definition of `LineDeriv.laplacianCLM`.
  rw [← laplacianCLM_apply, LineDeriv.laplacianCLM, sum_apply, fourier_apply, sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply,
    LineDeriv.lineDerivOpCLM_apply, ← fourier_apply]
  exact isVanishingOn_fourier_lineDerivOp (isVanishingOn_fourier_lineDerivOp hu _) _ ψ hψ

end TVS

variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Fourier multiplier of a symbol without temperate growth is the junk value `0`, because
`TemperedDistribution.smulLeftCLM` is `0` for such a symbol. -/
@[simp]
theorem fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth {g : E → ℂ}
    (hg : ¬ g.HasTemperateGrowth) : fourierMultiplierCLM F g = 0 := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [fourierMultiplierCLM_apply, smulLeftCLM_eq_zero_of_not_hasTemperateGrowth hg, zero_apply,
    FourierTransform.fourierInv_zero, zero_apply]

/-- Fourier multipliers commute with a continuous linear map `L` applied to the values of a tempered
distribution. -/
theorem fourierMultiplierCLM_postcomp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (g : E → ℂ) (L : F →L[ℂ] G) (u : 𝓢'(E, F)) :
    fourierMultiplierCLM G g (PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L u) =
      PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L (fourierMultiplierCLM F g u) := by
  ext ψ
  simp only [fourierMultiplierCLM_apply_apply, PointwiseConvergenceCLM.postcomp_apply_apply]

/-- **Fourier multipliers commute**, `T_{g₁} (T_{g₂} u) = T_{g₂} (T_{g₁} u)`, for arbitrary symbols:
if one of them does not have temperate growth, its multiplier is `0` and both sides vanish. -/
theorem fourierMultiplierCLM_fourierMultiplierCLM_comm (g₁ g₂ : E → ℂ) (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F g₁ (fourierMultiplierCLM F g₂ u) =
      fourierMultiplierCLM F g₂ (fourierMultiplierCLM F g₁ u) := by
  by_cases h₁ : g₁.HasTemperateGrowth
  · by_cases h₂ : g₂.HasTemperateGrowth
    · rw [fourierMultiplierCLM_fourierMultiplierCLM_apply h₂ h₁,
        fourierMultiplierCLM_fourierMultiplierCLM_apply h₁ h₂, mul_comm]
    · simp [h₂]
  · simp [h₁]

/-- **The transpose of a Fourier multiplier.** The Fourier multiplier `T_g` on tempered
distributions is the transpose of the multiplier on Schwartz functions with the reflected symbol:
`(T_g u) f = u (T_{g(-·)} f)`. Multiplying `𝓕⁻ f`, the reflection of `𝓕 f`, by `g` gives the
reflection of `g(-·) • 𝓕 f`, and the Fourier transform of a reflection is the inverse Fourier
transform. Without temperate growth of `g`, neither does `g(-·)` have it, and both sides vanish. -/
theorem fourierMultiplierCLM_apply_apply_transpose (g : E → ℂ) (u : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    fourierMultiplierCLM F g u f = u (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ g (-ξ)) f) := by
  by_cases hgt : g.HasTemperateGrowth
  · rw [fourierMultiplierCLM_apply_apply, SchwartzMap.fourier_smulLeftCLM_fourierInv_eq hgt]
  have hgt' : ¬ (fun ξ ↦ g (-ξ)).HasTemperateGrowth := fun h ↦ hgt <| by
    simpa [Function.comp_def] using h.comp (by fun_prop : (fun ξ : E ↦ -ξ).HasTemperateGrowth)
  simp [hgt, hgt', SchwartzMap.fourierMultiplierCLM_apply]

/-- **Multipliers with even symbols are symmetric.** If the symbol `g` is even, the Fourier
multiplier `T_g` on tempered distributions is the transpose of the one on Schwartz functions:
`(T_g u) f = u (T_g f)`. -/
theorem fourierMultiplierCLM_apply_apply_of_even {g : E → ℂ} (hg : g.Even) (u : 𝓢'(E, F))
    (f : 𝓢(E, ℂ)) :
    fourierMultiplierCLM F g u f = u (SchwartzMap.fourierMultiplierCLM ℂ g f) := by
  rw [fourierMultiplierCLM_apply_apply_transpose, show (fun ξ ↦ g (-ξ)) = g from funext hg]

/-- Fourier multipliers on tempered distributions are additive in the symbol. -/
theorem fourierMultiplierCLM_add {g₁ g₂ : E → ℂ} (hg₁ : g₁.HasTemperateGrowth)
    (hg₂ : g₂.HasTemperateGrowth) :
    fourierMultiplierCLM F (g₁ + g₂) = fourierMultiplierCLM F g₁ + fourierMultiplierCLM F g₂ := by
  ext f u
  simp [SchwartzMap.smulLeftCLM_add hg₁ hg₂]

/-- **A partition of a symbol splits its multiplier.** If `g = ∑_{k ∈ s} g hₖ`, with the `hₖ` of
temperate growth, then `g(D) u = ∑_{k ∈ s} g(D) hₖ(D) u` for every tempered distribution `u`. -/
theorem fourierMultiplierCLM_eq_sum_fourierMultiplierCLM_of_eq_sum_mul {ι : Type*} {g : E → ℂ}
    {h : ι → E → ℂ} {s : Finset ι} (hh : ∀ k ∈ s, (h k).HasTemperateGrowth)
    (hgh : ∀ ξ, g ξ = ∑ k ∈ s, g ξ * h k ξ) (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F g u =
      ∑ k ∈ s, fourierMultiplierCLM F g (fourierMultiplierCLM F (h k) u) := by
  -- Without temperate growth both sides are the junk value `0`.
  by_cases hg : g.HasTemperateGrowth
  swap
  · simp [fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth hg]
  have hsymb : g = fun ξ ↦ ∑ k ∈ s, (h k * g) ξ :=
    funext fun ξ ↦ (hgh ξ).trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  conv_lhs => rw [hsymb, fourierMultiplierCLM_sum F fun k hk ↦ (hh k hk).mul hg]
  rw [_root_.sum_apply]
  exact Finset.sum_congr rfl fun k hk ↦
    (fourierMultiplierCLM_fourierMultiplierCLM_apply (hh k hk) hg u).symm

open Real Complex in
/-- The directional derivative `∂ₘ` is the Fourier multiplier with symbol `2πi ⟪ξ, m⟫`. -/
theorem fourierMultiplierCLM_two_pi_I_smul_inner (m : E) (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F ((2 * π * I) • fun ξ ↦ (inner ℝ ξ m : ℂ)) u = ∂_{m} u := by
  rw [fourierMultiplierCLM_smul (by fun_prop), smul_apply,
    ← lineDeriv_eq_fourierMultiplierCLM]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open Real Complex in
/-- The monomial symbol `(2πi)ᵏ ∏ᵢ ⟪ξ, mᵢ⟫` of the iterated directional derivative `∂^{m}` has
temperate growth. -/
theorem hasTemperateGrowth_two_pi_I_pow_mul_prod_inner {k : ℕ} (m : Fin k → E) :
    (fun ξ : E ↦ (2 * π * I) ^ k * ∏ i, (inner ℝ ξ (m i) : ℂ)).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const _).fun_mul (.prod _ fun i _ ↦ by fun_prop)

open Real Complex in
/-- The iterated directional derivative `∂^{m} = ∂_{m 0} ⋯ ∂_{m (k - 1)}` is the Fourier multiplier
with the monomial symbol `(2πi)ᵏ ∏ᵢ ⟪ξ, mᵢ⟫`. -/
theorem fourierMultiplierCLM_two_pi_I_pow_mul_prod_inner {k : ℕ} (m : Fin k → E)
    (u : 𝓢'(E, F)) :
    fourierMultiplierCLM F (fun ξ ↦ (2 * π * I) ^ k * ∏ i, (inner ℝ ξ (m i) : ℂ)) u = ∂^{m} u := by
  induction k with
  | zero =>
    simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply,
      LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ k ih =>
    have hsymb : (fun ξ : E ↦ (2 * π * I) ^ (k + 1) * ∏ i, (inner ℝ ξ (m i) : ℂ)) =
        (fun ξ ↦ (2 * π * I) ^ k * ∏ i, (inner ℝ ξ (Fin.tail m i) : ℂ)) *
          (2 * π * I) • fun ξ ↦ (inner ℝ ξ (m 0) : ℂ) := by
      ext ξ
      simp only [Fin.prod_univ_succ, Fin.tail, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsymb, ← fourierMultiplierCLM_fourierMultiplierCLM_apply
        (hasTemperateGrowth_two_pi_I_pow_mul_prod_inner (Fin.tail m)) (by fun_prop), ih,
      fourierMultiplierCLM_two_pi_I_smul_inner, LineDeriv.iteratedLineDerivOp_succ_left]

/-- A directional derivative, the Fourier multiplier with symbol `2πi ⟪ξ, m⟫`, commutes with every
Fourier multiplier. -/
theorem lineDerivOp_fourierMultiplierCLM (g : E → ℂ) (m : E) (u : 𝓢'(E, F)) :
    ∂_{m} (fourierMultiplierCLM F g u) = fourierMultiplierCLM F g (∂_{m} u) := by
  rw [lineDeriv_eq_fourierMultiplierCLM, lineDeriv_eq_fourierMultiplierCLM, map_smul,
    fourierMultiplierCLM_fourierMultiplierCLM_comm]

/-- Iterated directional derivatives commute with Fourier multipliers. -/
theorem iteratedLineDerivOp_fourierMultiplierCLM (g : E → ℂ) {k : ℕ} (m : Fin k → E)
    (u : 𝓢'(E, F)) :
    ∂^{m} (fourierMultiplierCLM F g u) = fourierMultiplierCLM F g (∂^{m} u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, ih, lineDerivOp_fourierMultiplierCLM,
      LineDeriv.iteratedLineDerivOp_succ_left]

omit [NormedAddCommGroup F] [NormedSpace ℂ F] in
/-- **Fourier multipliers act on plane waves by their symbol.** The Fourier multiplier with symbol
`g` of temperate growth multiplies the plane wave `𝓕⁻ δ_ξ` by `g ξ`. -/
theorem fourierMultiplierCLM_fourierInv_delta {g : E → ℂ} (hg : g.HasTemperateGrowth) (ξ : E) :
    fourierMultiplierCLM ℂ g (𝓕⁻ (delta ξ)) = g ξ • 𝓕⁻ (delta ξ) := by
  rw [fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq, smulLeftCLM_delta hg,
    FourierTransform.fourierInv_smul]

omit [NormedAddCommGroup F] [NormedSpace ℂ F] in
/-- **The inverse Fourier transform of `δ₀` is the constant function `1`**, which as a tempered
distribution is integration against the volume. -/
theorem fourierInv_delta_zero :
    𝓕⁻ (delta (0 : E)) =
      (MeasureTheory.volume : MeasureTheory.Measure E).toTemperedDistribution := by
  ext f
  simp [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]

/-- **A multiplier localizes the spectrum to the support of its symbol.** If the symbol `g`
vanishes on `s`, then the Fourier transform of `fourierMultiplierCLM F g u` vanishes on `s`, for
every tempered distribution `u`. -/
theorem isVanishingOn_fourier_fourierMultiplierCLM {g : E → ℂ} {s : Set E}
    (hgs : ∀ ξ ∈ s, g ξ = 0) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (fourierMultiplierCLM F g u) : 𝓢'(E, F)) s := by
  intro ψ hψ
  have h : SchwartzMap.smulLeftCLM ℂ g ψ = 0 := by
    by_cases hg : g.HasTemperateGrowth
    · ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply hg, _root_.zero_apply]
      by_cases hξ : ξ ∈ s
      · rw [hgs ξ hξ, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hξ (hψ h), smul_zero]
    · simp [hg]
  rw [fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq, smulLeftCLM_apply_apply,
    h, map_zero]

/-- **The spectrum of a finite sum of Fourier multipliers.** If the symbols `gᵢ`, `i ∈ t`, vanish on
`s`, then the Fourier transform of `∑_{i ∈ t} gᵢ(D) u` vanishes on `s`. -/
theorem isVanishingOn_fourier_sum_fourierMultiplierCLM {ι : Type*} {g : ι → E → ℂ}
    {t : Finset ι} {s : Set E} (h : ∀ i ∈ t, ∀ ξ ∈ s, g i ξ = 0) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (∑ i ∈ t, fourierMultiplierCLM F (g i) u) : 𝓢'(E, F)) s := fun f hf ↦ by
  rw [FourierTransform.fourier_sum, _root_.sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ isVanishingOn_fourier_fourierMultiplierCLM (h i hi) u f hf

/-- **The spectrum of a finite sum of Fourier multipliers with real symbols.** If the supports of
the symbols `ψᵢ`, `i ∈ t`, lie in `K`, then the Fourier transform of `∑_{i ∈ t} ψᵢ(D) u` vanishes
outside `K`. -/
theorem isVanishingOn_fourier_sum_fourierMultiplierCLM_of_support_subset {ι : Type*}
    {ψ : ι → E → ℝ} {t : Finset ι} {K : Set E} (h : ∀ i ∈ t, Function.support (ψ i) ⊆ K)
    (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (∑ i ∈ t, fourierMultiplierCLM F (fun ξ ↦ (ψ i ξ : ℂ)) u) : 𝓢'(E, F)) Kᶜ :=
  isVanishingOn_fourier_sum_fourierMultiplierCLM (fun i hi ξ (hξ : ξ ∉ K) ↦
    Complex.ofReal_eq_zero.2 (Function.notMem_support.1 fun h' ↦ hξ (h i hi h'))) u

/-- **A multiplier equal to one near the spectrum is the identity.** If the Fourier transform of a
tempered distribution `u` vanishes on `s`, and the symbol `g` of temperate growth equals one
outside a closed subset of `s` (that is, `tsupport (g - 1) ⊆ s`), then the Fourier multiplier
with symbol `g` fixes `u`. -/
theorem fourierMultiplierCLM_eq_self_of_isVanishingOn {u : 𝓢'(E, F)} {s : Set E}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) s) {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (hgs : tsupport (g - 1) ⊆ s) : fourierMultiplierCLM F g u = u := by
  have h : smulLeftCLM F g (𝓕 u) = 𝓕 u := by
    ext ψ
    rw [smulLeftCLM_apply_apply, ← sub_eq_zero, ← map_sub]
    refine hu _ (subset_trans ?_ hgs)
    have : ⇑(SchwartzMap.smulLeftCLM ℂ g ψ - ψ) = fun ξ ↦ (g - 1) ξ • ψ ξ := by
      ext ξ
      simp [SchwartzMap.smulLeftCLM_apply_apply hg, sub_mul]
    rw [this]
    exact tsupport_smul_subset_left _ _
  rw [fourierMultiplierCLM_apply, h, FourierTransform.fourierInv_fourier_eq]

/-- **A multiplier supported off the spectrum annihilates.** If the Fourier transform of a
tempered distribution `u` vanishes on `s` and the symbol `g` is supported in `s`
(`tsupport g ⊆ s`), then the Fourier multiplier with symbol `g` annihilates `u`. -/
theorem fourierMultiplierCLM_eq_zero_of_isVanishingOn {u : 𝓢'(E, F)} {s : Set E}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) s) {g : E → ℂ} (hgs : tsupport g ⊆ s) :
    fourierMultiplierCLM F g u = 0 := by
  have h : smulLeftCLM F g (𝓕 u) = 0 := by
    ext ψ
    rw [smulLeftCLM_apply_apply, zero_apply]
    exact hu _ ((SchwartzMap.tsupport_smulLeftCLM_subset g ψ).trans
      (Set.inter_subset_right.trans hgs))
  rw [fourierMultiplierCLM_apply, h, FourierTransform.fourierInv_zero]

end TemperedDistribution
