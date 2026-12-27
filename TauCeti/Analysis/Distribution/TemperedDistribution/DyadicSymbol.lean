/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicPartition
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.Nat.Interval

/-!
# Fourier multipliers of order `m` on Littlewood–Paley blocks

A Fourier multiplier `g(D) = 𝓕⁻ g 𝓕` whose symbol satisfies the symbol estimates
`‖D^i g ξ‖ ≤ C_i (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of order `m` acts on a function whose Fourier
transform lives at frequencies `‖ξ‖ ~ R` essentially as multiplication by `R ^ m`. The main example
is the Bessel potential `J^s = 𝓕⁻ (1 + ‖ξ‖ ^ 2) ^ (s / 2) 𝓕` of order `s`. This file makes that
precise at the level of convolution kernels, and deduces the localized estimates

`‖g(D) Δⱼ u‖_p ≤ C 2^{jm} ‖Δⱼ u‖_p`, `1 ≤ p ≤ ∞`,

for the inhomogeneous Littlewood–Paley blocks `Δⱼ` with a constant independent of `j` and `p`. These
estimates compare the Bessel-potential spaces `H^{s,p}` with the Besov spaces `B^s_{p,q}`, whose
norms are weighted sequence norms of the `‖Δⱼ u‖_p`, and they make `g(D)` lower the Besov
smoothness by `m`.

* `ContDiffBump.exists_mul_inhomogeneousLittlewoodPaley_eq`: the symbol-level statement. There is
  `C` such that for every `j` some Schwartz function `σⱼ` agrees with `g` on the support of the
  piece `ψⱼ`, `σⱼ ψⱼ = g ψⱼ`, with `‖𝓕⁻ σⱼ‖₁ ≤ C W 2^{jm}`; for the Bessel symbol this is
  `ContDiffBump.exists_mul_inhomogeneousLittlewoodPaley_eq_one_add_norm_sq_rpow_mul`. Being a
  statement about symbols, it also applies to Fourier series, where the symbols are sampled at the
  integer points.
* `TemperedDistribution.exists_fourierMultiplierCLM_compL_littlewoodPaleyBlock_eq`: there is `C`
  such that for every `j` the operator `g(D) Δⱼ` factors as `T_{σⱼ} Δⱼ`, where `T_{σⱼ}` is the
  Fourier multiplier by a Schwartz symbol `σⱼ` whose kernel satisfies `‖𝓕⁻ σⱼ‖₁ ≤ C W 2^{jm}`
  when `W` is a constant in the symbol estimates of `g` of order at most `dim E + 1`; `C` depends
  neither on `g` nor on `W`. The
  symbol is `σⱼ = Ψⱼ g` for the enlarged cutoff `Ψⱼ` (`ContDiffBump.enlargedLittlewoodPaley`),
  which equals `1` on the support of the piece `ψⱼ`. The kernel bound is
  `TauCeti.IsDyadicFamily.exists_integral_norm_fourierInv_smul_le` for the dyadic family of
  enlarged cutoffs (`ContDiffBump.isDyadicFamily_enlargedLittlewoodPaley`).
* `TemperedDistribution.exists_fourierMultiplierCLM_littlewoodPaleyBlock_eq_and_norm_le`: the
  localized estimates themselves. A Fourier multiplier with Schwartz symbol `σ` is the convolution
  with `𝓕⁻ σ`, so Young's inequality bounds it on every `Lᵖ` by `‖𝓕⁻ σ‖₁`; applied to `Δⱼ u`, the
  factorization gives `‖g(D) Δⱼ u‖_p ≤ C W 2^{jm} ‖Δⱼ u‖_p` whenever `Δⱼ u` is an `Lᵖ` function.
  The corresponding `Lᵖ` estimate for the blocks of any smooth dyadic family
  (`TauCeti.IsDyadicFamily.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_and_norm_le`) covers
  the enlarged Littlewood–Paley blocks
  (`TemperedDistribution.exists_fourierMultiplierCLM_enlargedLittlewoodPaleyBlock_eq_and_norm_le`).
* `TemperedDistribution.exists_besselPotential_compL_littlewoodPaleyBlock_eq`,
  `TemperedDistribution.exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le`, and
  `TemperedDistribution.exists_besselPotential_enlargedLittlewoodPaleyBlock_eq_and_norm_le`: the
  corresponding statements for the Bessel potential `J^s`, whose symbol is of order `s`
  (`TauCeti.exists_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le`).
* `TauCeti.IsDyadicFamily.exists_besselPotential_fourierMultiplierCLM_eq_and_norm_le`: the estimate
  `‖J^s ψⱼ(D) f‖_p ≤ C 2^{js} ‖f‖_p` for the blocks of any smooth dyadic family.
* `TemperedDistribution.exists_besselPotential_eq_and_norm_le_of_littlewoodPaleyBlock_eq_zero`: the
  same estimate `‖J^s v‖_p ≤ C 2^{js} ‖v‖_p` for any `v ∈ Lᵖ` whose Littlewood–Paley blocks `Δₖ v`
  vanish unless `|j - k| < L`. Such a `v` is the sum of these boundedly many blocks, so this
  follows from the block estimate.
* `TemperedDistribution.exists_besselPotential_eq_and_norm_le_of_isVanishingOn`: the case of any
  `v ∈ Lᵖ` whose Fourier transform lives in a dyadic annulus `2^j a ≤ ‖ξ‖ ≤ 2^j b` (in the ball of
  radius `b` when `j = 0`).

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Lemma 6.2.1.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Lemma 2.2 and Proposition 2.78.
-/

public section

open scoped FourierTransform SchwartzMap LineDeriv ContDiff ENNReal
open FourierTransform MeasureTheory Metric Module

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symbol `(1 + ‖ξ‖ ^ 2) ^ (s / 2)` of the Bessel potential of order `s` has temperate growth
and the symbol estimates of order `s` up to order `finrank ℝ E + 1`, with a common constant. -/
private theorem hasTemperateGrowth_and_exists_norm_iteratedFDeriv_besselSymbol_le (s : ℝ) :
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth ∧
      ∃ W, ∀ i ≤ finrank ℝ E + 1, ∀ ξ : E,
        ‖iteratedFDeriv ℝ i (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) ξ‖ ≤
          W * (1 + ‖ξ‖ ^ 2) ^ ((s - i) / 2) :=
  ⟨TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow _,
    TauCeti.exists_forall_norm_iteratedFDeriv_le_mul_one_add_norm_sq_rpow fun i _ ↦
      TauCeti.exists_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le s i⟩

namespace ContDiffBump

variable (φ : ContDiffBump (0 : E))

/-- **Symbols on the Littlewood–Paley pieces.** For every real `m` there is a constant `C` with the
following property. Let `g` be a smooth function with the symbol estimates
`‖D^i g ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of order `m` for `i ≤ n + 1`, where `n = dim E`. For
every `j` there is a Schwartz function `σⱼ` that agrees with `g` on the support of the piece `ψⱼ`,
`σⱼ ψⱼ = g ψⱼ`, and whose kernel satisfies

`∫ ‖𝓕⁻ σⱼ x‖ dx ≤ C W 2^{jm}`.

The symbol is `σⱼ = Ψⱼ g` for the enlarged cutoff `Ψⱼ` (`ContDiffBump.enlargedLittlewoodPaley`),
which equals `1` on the support of `ψⱼ`. -/
theorem exists_mul_inhomogeneousLittlewoodPaley_eq (m : ℝ) :
    ∃ C, ∀ {g : E → ℂ} {W : ℝ}, ContDiff ℝ ∞ g →
      (∀ i ≤ finrank ℝ E + 1, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ j : ℕ, ∃ σ : 𝓢(E, ℂ),
        (∀ ξ, σ ξ * φ.inhomogeneousLittlewoodPaley j ξ =
          g ξ * φ.inhomogeneousLittlewoodPaley j ξ) ∧
          ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * W * (2 ^ j) ^ m := by
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  have hΨ := φ.isDyadicFamily_enlargedLittlewoodPaley L
  obtain ⟨C, hC⟩ := hΨ.exists_integral_norm_fourierInv_smul_le m
  refine ⟨C, fun {g W} hg hgW j ↦ ?_⟩
  -- The symbol `σⱼ = Ψⱼ g`.
  set χ : E → ℝ := φ.enlargedLittlewoodPaley L j
  set σ : 𝓢(E, ℂ) :=
    ((hΨ.hasCompactSupport j).smul_right (f' := g)).toSchwartzMap ((hΨ.contDiff j).smul hg)
  have hσ : ⇑σ = fun ξ ↦ χ ξ • g ξ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  refine ⟨σ, fun ξ ↦ ?_, ?_⟩
  · -- `Ψⱼ ψⱼ = ψⱼ`.
    have h : (χ ξ : ℂ) * φ.inhomogeneousLittlewoodPaley j ξ = φ.inhomogeneousLittlewoodPaley j ξ :=
      mod_cast φ.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL j ξ
    simp only [hσ, Complex.real_smul]
    linear_combination g ξ * h
  · rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ)]
    exact hC hg hgW j

/-- **The Bessel symbol on the Littlewood–Paley pieces.** For every real `s` there is a constant `C`
such that for every `j` some Schwartz function `σⱼ` agrees with the symbol `(1 + ‖ξ‖ ^ 2) ^ (s / 2)`
of the Bessel potential `J^s` on the support of the piece `ψⱼ`,
`σⱼ ψⱼ = (1 + ‖ξ‖ ^ 2) ^ (s / 2) ψⱼ`, and has kernel bounded by

`∫ ‖𝓕⁻ σⱼ x‖ dx ≤ C 2^{js}`. -/
theorem exists_mul_inhomogeneousLittlewoodPaley_eq_one_add_norm_sq_rpow_mul (s : ℝ) :
    ∃ C, ∀ j : ℕ, ∃ σ : 𝓢(E, ℂ),
      (∀ ξ, σ ξ * φ.inhomogeneousLittlewoodPaley j ξ =
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * φ.inhomogeneousLittlewoodPaley j ξ) ∧
        ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * (2 ^ j) ^ s := by
  obtain ⟨C, hC⟩ := φ.exists_mul_inhomogeneousLittlewoodPaley_eq s
  obtain ⟨hg, W, hW⟩ := hasTemperateGrowth_and_exists_norm_iteratedFDeriv_besselSymbol_le (E := E) s
  exact ⟨C * W, hC hg.1 hW⟩

end ContDiffBump

namespace TemperedDistribution

variable [NormedSpace ℂ F] (φ : ContDiffBump (0 : E))

/-- **Fourier multipliers on Littlewood–Paley blocks.** For every real `m` there is a constant `C`
with the following property. Let `g` be a function of temperate growth with the symbol estimates
`‖D^i g ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of order `m` for `i ≤ n + 1`, where `n = dim E`. For
every `j` the Fourier multiplier `g(D)`, applied after the Littlewood–Paley block `Δⱼ`, is the
Fourier multiplier by a Schwartz symbol `σⱼ` applied after `Δⱼ`, where the kernel of `σⱼ` satisfies

`∫ ‖𝓕⁻ σⱼ x‖ dx ≤ C W 2^{jm}`.

The symbol `σⱼ` is `g` cut off to the frequencies of `Δⱼ` by the enlarged cutoff `Ψⱼ`, and the
factorization `g(D) Δⱼ = T_{σⱼ} Δⱼ` holds because `Ψⱼ ψⱼ = ψⱼ`. -/
theorem exists_fourierMultiplierCLM_compL_littlewoodPaleyBlock_eq (m : ℝ) :
    ∃ C, ∀ {g : E → ℂ} {W : ℝ}, g.HasTemperateGrowth →
      (∀ i ≤ finrank ℝ E + 1, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ j : ℕ, ∃ σ : 𝓢(E, ℂ),
        fourierMultiplierCLM F g ∘L littlewoodPaleyBlock F φ j =
            fourierMultiplierCLM F σ ∘L littlewoodPaleyBlock F φ j ∧
          ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * W * (2 ^ j) ^ m := by
  obtain ⟨C, hC⟩ := φ.exists_mul_inhomogeneousLittlewoodPaley_eq m
  refine ⟨C, fun {g W} hg hgW j ↦ ?_⟩
  obtain ⟨σ, hσ, hσC⟩ := hC hg.1 hgW j
  refine ⟨σ, ?_, hσC⟩
  -- Both sides are Fourier multipliers; their symbols agree since `σⱼ ψⱼ = g ψⱼ`.
  rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compL_fourierMultiplierCLM
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) hg,
    fourierMultiplierCLM_compL_fourierMultiplierCLM
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) σ.hasTemperateGrowth]
  congr 1
  funext ξ
  simp only [Pi.mul_apply]
  linear_combination -(hσ ξ)

/-- **Fourier multipliers of Littlewood–Paley blocks in `Lᵖ`.** For every real `m` there is a
constant `C ≥ 0`, depending only on `m` and `φ`, with the following property. Let `g` be a function
of temperate growth with the symbol estimates `‖D^i g ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of
order `m` for `i ≤ n + 1`, where `n = dim E`, and let `1 ≤ p ≤ ∞`. If the block `Δⱼ u` of a
tempered distribution `u` is an `Lᵖ` function `f`, then `g(D) Δⱼ u` is an `Lᵖ` function `h` with

`‖h‖_p ≤ C W 2^{jm} ‖f‖_p`. -/
theorem exists_fourierMultiplierCLM_littlewoodPaleyBlock_eq_and_norm_le [CompleteSpace F]
    (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : E → ℂ} {W : ℝ}, g.HasTemperateGrowth →
      (∀ i ≤ finrank ℝ E + 1, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (u : 𝓢'(E, F))
      (f : Lp F p (volume : Measure E)), littlewoodPaleyBlock F φ j u = f →
      ∃ h : Lp F p (volume : Measure E),
        fourierMultiplierCLM F g (littlewoodPaleyBlock F φ j u) = h ∧
          ‖h‖ ≤ C * W * 2 ^ (m * j) * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_fourierMultiplierCLM_compL_littlewoodPaleyBlock_eq (F := F) φ m
  refine ⟨max C 0, le_max_right _ _, fun {g W} hg hgW {p} _ j u f hf ↦ ?_⟩
  have hW : 0 ≤ W :=
    TauCeti.nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow (hgW 0 (Nat.zero_le _))
  obtain ⟨σ, hσ, hσC⟩ := hC hg hgW j
  obtain ⟨h, hh, hhf⟩ := exists_fourierMultiplierCLM_eq_and_norm_le σ f
  refine ⟨h, ?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_apply, hσ, ContinuousLinearMap.comp_apply, hf, hh]
  · have h2 : ((2 : ℝ) ^ j) ^ m = 2 ^ (m * j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
    calc ‖h‖ ≤ (∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖) * ‖f‖ := hhf
      _ ≤ max C 0 * W * 2 ^ (m * j) * ‖f‖ := by
        rw [← h2]
        gcongr
        exact hσC.trans (by gcongr; exact le_max_left _ _)

/-- **Fourier multipliers of enlarged Littlewood–Paley blocks in `Lᵖ`.** For every width `L` and
every real `m` there is a constant `C ≥ 0`, depending only on `m`, `φ`, and `L`, with the following
property. Let `g` be a function of temperate growth with the symbol estimates
`‖D^i g ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of order `m` for `i ≤ n + 1`, where `n = dim E`. For
every `1 ≤ p ≤ ∞`, every `j`, and every `f ∈ Lᵖ`, the distribution `g(D) Δ'ⱼ f` is an `Lᵖ`
function `h` with

`‖h‖_p ≤ C W 2^{jm} ‖f‖_p`. -/
theorem exists_fourierMultiplierCLM_enlargedLittlewoodPaleyBlock_eq_and_norm_le [CompleteSpace F]
    (L : ℕ) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : E → ℂ} {W : ℝ}, g.HasTemperateGrowth →
      (∀ i ≤ finrank ℝ E + 1, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ h : Lp F p (volume : Measure E),
        fourierMultiplierCLM F g (enlargedLittlewoodPaleyBlock F φ L j (f : 𝓢'(E, F))) = h ∧
          ‖h‖ ≤ C * W * 2 ^ (m * j) * ‖f‖ := by
  simpa only [enlargedLittlewoodPaleyBlock_apply] using
    (φ.isDyadicFamily_enlargedLittlewoodPaley
      L).exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_and_norm_le (F := F) m

/-- **Bessel potentials on Littlewood–Paley blocks.** There is a constant `C` such that for every
`j` the Bessel potential `J^s` of order `s`, applied after the Littlewood–Paley block `Δⱼ`, is the
Fourier multiplier by a Schwartz symbol `σⱼ` applied after `Δⱼ`, where the kernel of `σⱼ` satisfies

`∫ ‖𝓕⁻ σⱼ x‖ dx ≤ C 2^{js}`. -/
theorem exists_besselPotential_compL_littlewoodPaleyBlock_eq (s : ℝ) :
    ∃ C, ∀ j : ℕ, ∃ σ : 𝓢(E, ℂ),
      besselPotential E F s ∘L littlewoodPaleyBlock F φ j =
          fourierMultiplierCLM F σ ∘L littlewoodPaleyBlock F φ j ∧
        ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * (2 ^ j) ^ s := by
  obtain ⟨C, hC⟩ := exists_fourierMultiplierCLM_compL_littlewoodPaleyBlock_eq (F := F) φ s
  obtain ⟨hg, W, hW⟩ := hasTemperateGrowth_and_exists_norm_iteratedFDeriv_besselSymbol_le (E := E) s
  exact ⟨C * W, hC hg hW⟩

/-- **Bessel potentials of Littlewood–Paley blocks in `Lᵖ`.** There is a constant `C ≥ 0`,
depending only on `s` and `φ`, such that for every `1 ≤ p ≤ ∞` and every `j`: if the block
`Δⱼ u` of a tempered distribution `u` is an `Lᵖ` function `f`, then `J^s Δⱼ u` is an `Lᵖ`
function `g` with

`‖g‖_p ≤ C 2^{js} ‖f‖_p`. -/
theorem exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le [CompleteSpace F] (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (u : 𝓢'(E, F))
      (f : Lp F p (volume : Measure E)), littlewoodPaleyBlock F φ j u = f →
      ∃ g : Lp F p (volume : Measure E),
        besselPotential E F s (littlewoodPaleyBlock F φ j u) = g ∧
          ‖g‖ ≤ C * 2 ^ (s * j) * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_fourierMultiplierCLM_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ s
  obtain ⟨hg, W, hW⟩ := hasTemperateGrowth_and_exists_norm_iteratedFDeriv_besselSymbol_le (E := E) s
  have hW0 : 0 ≤ W :=
    TauCeti.nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow (hW 0 (Nat.zero_le _))
  exact ⟨C * W, by positivity, hC hg hW⟩

/-- **Bessel potentials on the blocks of a dyadic family.** For every smooth dyadic family `ψ` and
every real `s` there is a constant `C ≥ 0` such that for every `1 ≤ p ≤ ∞`, every `j`, and every
`f ∈ Lᵖ`, the distribution `J^s ψⱼ(D) f` is an `Lᵖ` function `g` with

`‖g‖_p ≤ C 2^{js} ‖f‖_p`. -/
theorem _root_.TauCeti.IsDyadicFamily.exists_besselPotential_fourierMultiplierCLM_eq_and_norm_le
    [CompleteSpace F] {ψ : ℕ → E → ℝ} (hψ : TauCeti.IsDyadicFamily ψ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        besselPotential E F s (fourierMultiplierCLM F (fun ξ ↦ (ψ j ξ : ℂ)) (f : 𝓢'(E, F))) = g ∧
          ‖g‖ ≤ C * 2 ^ (s * j) * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    hψ.exists_fourierMultiplierCLM_fourierMultiplierCLM_eq_and_norm_le (F := F) s
  obtain ⟨hg, W, hW⟩ := hasTemperateGrowth_and_exists_norm_iteratedFDeriv_besselSymbol_le (E := E) s
  have hW0 : 0 ≤ W :=
    TauCeti.nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow (hW 0 (Nat.zero_le _))
  exact ⟨C * W, by positivity, hC hg hW⟩

/-- **Bessel potentials of enlarged Littlewood–Paley blocks in `Lᵖ`.** For every width `L`, there
is a constant `C ≥ 0`, depending only on `s`, `φ`, and `L`, such that for every `1 ≤ p ≤ ∞`, every
`j`, and every `f ∈ Lᵖ`, the distribution `J^s Δ'ⱼ f` is an `Lᵖ` function `g` with

`‖g‖_p ≤ C 2^{js} ‖f‖_p`. -/
theorem exists_besselPotential_enlargedLittlewoodPaleyBlock_eq_and_norm_le [CompleteSpace F]
    (L : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        besselPotential E F s (enlargedLittlewoodPaleyBlock F φ L j (f : 𝓢'(E, F))) = g ∧
          ‖g‖ ≤ C * 2 ^ (s * j) * ‖f‖ := by
  simpa only [enlargedLittlewoodPaleyBlock_apply] using
    (φ.isDyadicFamily_enlargedLittlewoodPaley
      L).exists_besselPotential_fourierMultiplierCLM_eq_and_norm_le (F := F) s

/-- **Bessel potentials of a distribution with boundedly many blocks.** For `t : ℝ` and `L : ℕ`
there is a constant `C ≥ 0`, depending only on `φ`, `t` and `L`, with the following property. Let
`1 ≤ p ≤ ∞` and let `v ∈ Lᵖ` have Littlewood–Paley blocks `Δₖ v = 0` whenever `|j - k| ≥ L`. Then
`J^t v` is an `Lᵖ` function `g` with

`‖g‖_p ≤ C 2^{jt} ‖v‖_p`. -/
theorem exists_besselPotential_eq_and_norm_le_of_littlewoodPaleyBlock_eq_zero [CompleteSpace F]
    (t : ℝ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (v : Lp F p (volume : Measure E)),
      (∀ k : ℕ, k + L ≤ j ∨ j + L ≤ k → littlewoodPaleyBlock F φ k (v : 𝓢'(E, F)) = 0) →
        ∃ g : Lp F p (volume : Measure E),
          besselPotential E F t v = g ∧ ‖g‖ ≤ C * 2 ^ (t * j) * ‖v‖ := by
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨C₁, hC₁, hJ⟩ := exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ t
  set K : ℝ := C₁ * 2 ^ (|t| * L) * max C₀ 0
  refine ⟨2 * L * K, by positivity, fun {p} _ j v hL ↦ ?_⟩
  -- Only the blocks `Δₖ v` with `j - L ≤ k < j + L` survive, so `v` is their sum.
  have hv : ∑ k ∈ Finset.Ico (j - L) (j + L), littlewoodPaleyBlock F φ k (v : 𝓢'(E, F)) = v :=
    sum_littlewoodPaleyBlock_eq_self φ _ fun k hk ↦ hL k <| by
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
      omega
  choose f hf hfC using fun k ↦ hC₀ (p := p) k v
  choose g hg hgC using fun k ↦ hJ (p := p) k (v : 𝓢'(E, F)) (f k) (hf k)
  refine ⟨∑ k ∈ Finset.Ico (j - L) (j + L), g k, ?_, ?_⟩
  · rw [← hv, map_sum, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hg k
  -- Each surviving block costs `2^{kt} ≤ 2^{|t| L} 2^{jt}`, and there are at most `2 L` of them.
  have hgk (k : ℕ) (hk : k ∈ Finset.Ico (j - L) (j + L)) :
      ‖g k‖ ≤ K * 2 ^ (t * j) * ‖v‖ := by
    calc ‖g k‖ ≤ C₁ * 2 ^ (t * k) * ‖f k‖ := hgC k
      _ ≤ C₁ * (2 ^ (|t| * L) * 2 ^ (t * j)) * (max C₀ 0 * ‖v‖) := by
        gcongr
        · exact Real.rpow_mul_natCast_le_of_mem_Ico one_le_two t hk
        · exact (hfC k).trans (by gcongr; exact le_max_left C₀ 0)
      _ = K * 2 ^ (t * j) * ‖v‖ := by ring
  calc ‖∑ k ∈ Finset.Ico (j - L) (j + L), g k‖
      ≤ ∑ k ∈ Finset.Ico (j - L) (j + L), K * 2 ^ (t * j) * ‖v‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hgk)
    _ = (Finset.Ico (j - L) (j + L)).card * (K * 2 ^ (t * j) * ‖v‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * L * (K * 2 ^ (t * j) * ‖v‖) := by
        gcongr
        exact_mod_cast Nat.card_Ico_add_le_two_mul_of_sub_le j L le_rfl
    _ = 2 * L * K * 2 ^ (t * j) * ‖v‖ := by ring

open Distribution in
/-- **Bessel potentials on a dyadic annulus.** For `t : ℝ`, `a > 0` and every `b` there is a
constant `C ≥ 0`, depending only on `t`, `a` and `b`, with the following property. Let
`1 ≤ p ≤ ∞` and let `v ∈ Lᵖ` have Fourier transform vanishing outside the closed ball of radius
`2^j b` and, when `j > 0`, on the open ball of radius `2^j a`. Then `J^t v` is an `Lᵖ` function
`g` with

`‖g‖_p ≤ C 2^{jt} ‖v‖_p`. -/
theorem exists_besselPotential_eq_and_norm_le_of_isVanishingOn [CompleteSpace F] (t : ℝ) {a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (v : Lp F p (volume : Measure E)),
      IsVanishingOn (𝓕 (v : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ →
        (0 < j → IsVanishingOn (𝓕 (v : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ j * a))) →
          ∃ g : Lp F p (volume : Measure E),
            besselPotential E F t v = g ∧ ‖g‖ ≤ C * 2 ^ (t * j) * ‖v‖ := by
  -- Cut `v` into the blocks of any fixed bump function.
  let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus (F := F) φ ha b
  obtain ⟨C, hC0, hC⟩ :=
    exists_besselPotential_eq_and_norm_le_of_littlewoodPaleyBlock_eq_zero (F := F) φ t L
  exact ⟨C, hC0, fun j v hb ha' ↦ hC j v fun k ↦ hL j k _ hb ha'⟩

end TemperedDistribution
