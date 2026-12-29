/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus
public import TauCeti.Analysis.Sobolev.Torus.BesselPotentialSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Periodic Bessel-potential spaces between periodic Besov spaces

On the torus `𝕋ᵈ = UnitAddTorus d` the Bessel potential `J^s` of order `s : ℝ` multiplies the
Fourier coefficients by `⟨n⟩^s = (1 + ‖n‖²)^{s/2}`. For `1 ≤ p ≤ ∞`, a formal Fourier series
`c : ℤᵈ → ℂ` lies in the **periodic Bessel-potential space** `H^{s,p}(𝕋ᵈ)`
(`TauCeti.UnitAddTorus.MemSobolev s p c`) when `J^s c` is the Fourier series of a function in
`Lᵖ(𝕋ᵈ)`: some `f ∈ Lᵖ(𝕋ᵈ)` has `f̂(n) = ⟨n⟩^s c(n)` for every `n`. At `s = 0` these are the
coefficient sequences of the functions in `Lᵖ(𝕋ᵈ)` (`TauCeti.UnitAddTorus.memSobolev_zero_iff`).
The predicate and its linear structure are in `TauCeti.Analysis.Sobolev.Torus.Basic`.

This file proves that `H^{s,p}(𝕋ᵈ)` lies between two periodic Besov spaces with the same
smoothness and integrability,

`B^s_{p,1}(𝕋ᵈ) ⊆ H^{s,p}(𝕋ᵈ) ⊆ B^s_{p,∞}(𝕋ᵈ)`,

for every bump function `φ` defining the blocks `Δⱼ` of `TauCeti.UnitAddTorus.MemBesov`, every
`s : ℝ` and every `1 ≤ p ≤ ∞`, with norm bounds. This is the periodic counterpart of
`TemperedDistribution.MemBesov.memSobolev` and `TemperedDistribution.MemSobolev.memBesov` on `ℝᵈ`.

## The argument

Both inclusions rest on the localized estimate `‖J^s Δⱼ c‖_p ≤ C 2^{js} ‖Δⱼ c‖_p`, with `C`
independent of `j`, `p` and `c`. On the support of the piece `ψⱼ` the symbol `⟨ξ⟩^s` agrees with a
Schwartz function `σⱼ` whose kernel has `‖𝓕⁻ σⱼ‖_{L¹(ℝᵈ)} ≤ C 2^{js}`
(`ContDiffBump.exists_mul_inhomogeneousLittlewoodPaley_eq_one_add_norm_sq_rpow_mul`), and the
Fourier multiplier on `𝕋ᵈ` with the symbol `σⱼ` sampled on `ℤᵈ` is bounded on `Lᵖ(𝕋ᵈ)` by
`‖𝓕⁻ σⱼ‖_{L¹(ℝᵈ)}` (`TauCeti.UnitAddTorus.eLpNorm_tsum_mul_mFourierCoeff_mul_mFourier_le`).

* If `f̂ = ⟨·⟩^s c` with `f ∈ Lᵖ(𝕋ᵈ)`, then `Δⱼ c` is the multiplier with the symbol `⟨·⟩^{-s}`,
  localized to the piece `ψⱼ`, applied to the block `Δⱼ f̂`. The blocks are bounded on `Lᵖ(𝕋ᵈ)`
  uniformly in `j` (`TauCeti.UnitAddTorus.exists_norm_littlewoodPaleyBlockLp_mFourierCoeff_le`),
  so `2^{js} ‖Δⱼ c‖_p ≤ C ‖f‖_p` for every `j`: this is `c ∈ B^s_{p,∞}(𝕋ᵈ)`.
* If the weighted block norms `2^{js} ‖Δⱼ c‖_p` are summable, then by the localized estimate the
  trigonometric polynomials `gⱼ = J^s Δⱼ c` are summable in `Lᵖ(𝕋ᵈ)`, which is complete. Every
  Fourier coefficient is a continuous functional on `Lᵖ(𝕋ᵈ)`, so the sum `f = ∑ⱼ gⱼ` has
  `f̂(n) = ∑ⱼ ψⱼ(n) ⟨n⟩^s c(n) = ⟨n⟩^s c(n)`, since the pieces `ψⱼ` sum to one: this is
  `c ∈ H^{s,p}(𝕋ᵈ)`.

Composing the two inclusions with the strict monotonicity of the Besov scale shows that
`H^{s,p}(𝕋ᵈ)` decreases in `s` (`TauCeti.UnitAddTorus.MemSobolev.of_le`).

At `p = q = 2` the two inclusions close up: `B^s_{2,2}(𝕋ᵈ) = H^{s,2}(𝕋ᵈ)`, with equivalent
norms. By Parseval's identity for each block, the squared Besov norm is the frequency series

`∑ⱼ (2^{js} ‖Δⱼ c‖₂)² = ∑ₙ (∑ⱼ (2^{js} ψⱼ(n))²) ‖c(n)‖²`,

and on the support of `ψⱼ` the dyadic weight `2^{js}` is comparable to the Bessel weight
`(1 + ‖n‖²)^{s/2}`, while the squares `ψⱼ(n)²` sum to a quantity bounded above and below. So the
weight `∑ⱼ (2^{js} ψⱼ(n))²` is comparable to `((1 + ‖n‖²)^{s/2})²`
(`ContDiffBump.exists_tsum_rpow_mul_inhomogeneousLittlewoodPaley_sq_le`,
`ContDiffBump.exists_one_add_norm_sq_rpow_sq_le_mul_tsum_rpow_mul_inhomogeneousLittlewoodPaley_sq`),
and the frequency series is comparable to `∑ₙ ((1 + ‖n‖²)^{s/2})² ‖c(n)‖²`, which is
`‖J^s c‖₂²` by Parseval's identity in `H^{s,2}(𝕋ᵈ)`
(`TauCeti.UnitAddTorus.hasSum_sq_mul_norm_sq_of_mFourierCoeff_eq`). This is the periodic
counterpart of `TemperedDistribution.memBesov_two_two_iff_memSobolev` on `ℝᵈ`.

The norm bounds make the inclusions continuous linear maps between the Banach spaces
`TauCeti.UnitAddTorus.BesovSpace` and `TauCeti.UnitAddTorus.BesselPotentialSpace`,

`B^s_{p,1}(𝕋ᵈ) → H^{s,p}(𝕋ᵈ) → B^s_{p,∞}(𝕋ᵈ)` and `H^{s,p}(𝕋ᵈ) → H^{s',p}(𝕋ᵈ)` for `s' ≤ s`,

which keep the Fourier coefficients and whose norms are bounded uniformly in `p`.

As in `TauCeti.UnitAddTorus.MemBesov`, `Lᵖ(𝕋ᵈ)` is taken for the product of the Haar probability
measures on the circle factors.

## Main declarations

* `TauCeti.UnitAddTorus.memSobolev_of_finite_support`: the trigonometric polynomials lie in
  `H^{s,p}(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.exists_rpow_mul_norm_littlewoodPaleyBlockLp_le_of_mFourierCoeff_eq` and
  `TauCeti.UnitAddTorus.MemSobolev.memBesov`: `H^{s,p}(𝕋ᵈ) ⊆ B^s_{p,∞}(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.exists_mFourierCoeff_eq_and_norm_le_tsum_of_memBesov` and
  `TauCeti.UnitAddTorus.MemBesov.memSobolev`: `B^s_{p,1}(𝕋ᵈ) ⊆ H^{s,p}(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.MemSobolev.of_le`: `H^{s,p}(𝕋ᵈ) ⊆ H^{s',p}(𝕋ᵈ)` for `s' ≤ s`.
* `TauCeti.UnitAddTorus.tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp` and
  `TauCeti.UnitAddTorus.summable_sq_rpow_mul_norm_littlewoodPaleyBlockLp_iff`: the weighted `L²`
  square function as a frequency series.
* `TauCeti.UnitAddTorus.memBesov_two_two_iff_memSobolev`: `B^s_{2,2}(𝕋ᵈ) = H^{s,2}(𝕋ᵈ)`, with the
  norm bounds
  `TauCeti.UnitAddTorus.exists_tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp_le_of_mFourierCoeff_eq`
  and
  `exists_norm_sq_le_mul_tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp_of_mFourierCoeff_eq`.
* `TauCeti.UnitAddTorus.BesselPotentialSpace.toBesovSpace`: the continuous inclusion
  `H^{s,p}(𝕋ᵈ) → B^s_{p,∞}(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.BesovSpace.toBesselPotentialSpace`: the continuous inclusion
  `B^s_{p,1}(𝕋ᵈ) → H^{s,p}(𝕋ᵈ)`.
* `TauCeti.UnitAddTorus.BesselPotentialSpace.inclusion`: the continuous inclusion
  `H^{s,p}(𝕋ᵈ) → H^{s',p}(𝕋ᵈ)` for `s' ≤ s`.

## References

* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3 (the periodic Besov and Bessel-potential spaces).
* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Theorem 6.2.4 (the inclusions
  on `ℝᵈ`, whose proof is followed here).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Littlewood–Paley blocks and `H^{s,p}(𝕋ᵈ)` live on `Lᵖ` for the product of the Haar
-- probability measures on the circle factors, given by this instance.
attribute [local instance 2000] instMeasureSpaceUnitAddCircle

variable {s : ℝ} {p : ℝ≥0∞} {c : (d → ℤ) → ℂ} {φ : ContDiffBump (0 : EuclideanSpace ℝ d)}

/-! ### `H^{s,p}(𝕋ᵈ) ⊆ B^s_{p,∞}(𝕋ᵈ)` -/

variable (φ) in
/-- **`H^{s,p}(𝕋ᵈ) ⊆ B^s_{p,∞}(𝕋ᵈ)`, quantitatively.** There is `C ≥ 0`, depending only on `φ` and
`s`, such that for every `1 ≤ p ≤ ∞`: if the Fourier coefficients of `f ∈ Lᵖ(𝕋ᵈ)` are
`f̂(n) = (1 + ‖n‖²)^{s/2} c(n)`, then `2^{js} ‖Δⱼ c‖_p ≤ C ‖f‖_p` for every `j`. -/
theorem exists_rpow_mul_norm_littlewoodPaleyBlockLp_le_of_mFourierCoeff_eq (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : (d → ℤ) → ℂ)
      (f : Lp ℂ p (volume : Measure (UnitAddTorus d))),
      (∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n) →
      ∀ j : ℕ, 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, hC₁, hblock⟩ := exists_norm_littlewoodPaleyBlockLp_mFourierCoeff_le φ
  obtain ⟨C₂, hC₂⟩ := φ.exists_mul_inhomogeneousLittlewoodPaley_eq_one_add_norm_sq_rpow_mul (-s)
  choose σ hσ hσC using hC₂
  refine ⟨max C₂ 0 * C₁, by positivity, fun p _ c f hf j ↦ ?_⟩
  -- `Δⱼ c` is the multiplier with the symbol `σⱼ`, equal to `⟨ξ⟩^{-s}` near the support of `ψⱼ`,
  -- applied to the block `Δⱼ f̂`.
  have h := norm_littlewoodPaleyBlockLp_le_of_mul_eq (c := c) (σ j) j
    (littlewoodPaleyBlockLp φ p j (mFourierCoeff f)) fun n ↦ by
      -- The Bessel weights of orders `-s` and `s` are inverse to each other.
      have hw : (((1 + ‖latticePoint n‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
          (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, one_add_norm_sq_rpow_neg_mul_rpow, Complex.ofReal_one]
      rw [mFourierCoeff_littlewoodPaleyBlockLp, hf n, ← mul_assoc, hσ j]
      linear_combination (-(φ.inhomogeneousLittlewoodPaley j (latticePoint n) : ℂ) * c n) * hw
  -- `2^{js} 2^{-js} = 1`.
  have h2 : (2 : ℝ) ^ (s * j) * ((2 : ℝ) ^ j) ^ (-s) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    simp [mul_comm]
  calc 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖
      ≤ 2 ^ (s * j) * ((max C₂ 0 * ((2 : ℝ) ^ j) ^ (-s)) * (C₁ * ‖f‖)) := by
        gcongr
        refine h.trans ?_
        gcongr
        · exact (hσC j).trans (by gcongr; exact le_max_left _ _)
        · exact hblock p j f
    _ = max C₂ 0 * C₁ * ‖f‖ := by
        linear_combination (max C₂ 0 * C₁ * ‖f‖) * h2

/-- **`H^{s,p}(𝕋ᵈ) ⊆ B^s_{p,∞}(𝕋ᵈ)`.** -/
theorem MemSobolev.memBesov [Fact (1 ≤ p)] (hc : MemSobolev s p c)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) : MemBesov φ s p ∞ c := by
  obtain ⟨C, -, hC⟩ := exists_rpow_mul_norm_littlewoodPaleyBlockLp_le_of_mFourierCoeff_eq φ s
  obtain ⟨f, hf⟩ := memSobolev_def.1 hc
  refine memBesov_def.2 (memℓp_infty_iff.2 ⟨C * ‖f‖, ?_⟩)
  rintro _ ⟨j, rfl⟩
  dsimp only
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC p c f hf j

/-! ### `B^s_{p,1}(𝕋ᵈ) ⊆ H^{s,p}(𝕋ᵈ)` -/

variable (φ) in
/-- **`B^s_{p,1}(𝕋ᵈ) ⊆ H^{s,p}(𝕋ᵈ)`, quantitatively.** There is `C ≥ 0`, depending only on `φ` and
`s`, such that for every `1 ≤ p ≤ ∞` and every `c ∈ B^s_{p,1}(𝕋ᵈ)` some `f ∈ Lᵖ(𝕋ᵈ)` has the
Fourier coefficients `f̂(n) = (1 + ‖n‖²)^{s/2} c(n)` and

`‖f‖_p ≤ C ∑ⱼ 2^{js} ‖Δⱼ c‖_p`. -/
theorem exists_mFourierCoeff_eq_and_norm_le_tsum_of_memBesov (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : (d → ℤ) → ℂ), MemBesov φ s p 1 c →
      ∃ f : Lp ℂ p (volume : Measure (UnitAddTorus d)),
        (∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n) ∧
          ‖f‖ ≤ C * ∑' j : ℕ, 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖ := by
  obtain ⟨C, hC⟩ := φ.exists_mul_inhomogeneousLittlewoodPaley_eq_one_add_norm_sq_rpow_mul s
  choose σ hσ hσC using hC
  refine ⟨max C 0, le_max_right _ _, fun p _ c hc ↦ ?_⟩
  -- The pieces `gⱼ = J^s Δⱼ c`, the blocks of `σⱼ c`.
  set g : ℕ → Lp ℂ p (volume : Measure (UnitAddTorus d)) := fun j ↦
    littlewoodPaleyBlockLp φ p j (fun n ↦ σ j (latticePoint n) * c n)
  have h2 (j : ℕ) : ((2 : ℝ) ^ j) ^ s = 2 ^ (s * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
  have hg (j : ℕ) : ‖g j‖ ≤ max C 0 * (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖) := by
    refine (norm_littlewoodPaleyBlockLp_le_of_mul_eq (σ j) j (littlewoodPaleyBlockLp φ p j c)
      fun n ↦ by rw [mFourierCoeff_littlewoodPaleyBlockLp]; ring).trans ?_
    rw [← mul_assoc]
    gcongr
    exact (hσC j).trans (by rw [h2]; gcongr; exact le_max_left _ _)
  have hsum : Summable fun j : ℕ ↦ 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖ := by
    have h := (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).1 (memBesov_def.1 hc)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    exact h.congr fun j ↦ Real.norm_of_nonneg (by positivity)
  refine ⟨∑' j, g j, fun n ↦ ?_, tsum_of_norm_bounded (hsum.hasSum.mul_left (max C 0)) hg⟩
  -- The coefficients of `∑ⱼ gⱼ` are `∑ⱼ ψⱼ(n) ⟨n⟩^s c(n) = ⟨n⟩^s c(n)`.
  have hψ : HasSum (fun j ↦ (φ.inhomogeneousLittlewoodPaley j (latticePoint n) : ℂ)) 1 := by
    have h := Complex.hasSum_ofReal.2 (φ.hasSum_inhomogeneousLittlewoodPaley (latticePoint n))
    rwa [Complex.ofReal_one] at h
  rw [← mFourierCoeffCLM_apply,
    (mFourierCoeffCLM p n).map_tsum (Summable.of_norm_bounded (hsum.mul_left (max C 0)) hg)]
  refine ((hψ.mul_left ((((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n)).congr_fun
    fun j ↦ ?_).tsum_eq.trans (mul_one _)
  simp only [g, mFourierCoeffCLM_apply, mFourierCoeff_littlewoodPaleyBlockLp]
  linear_combination (c n) * hσ j (latticePoint n)

/-- **`B^s_{p,1}(𝕋ᵈ) ⊆ H^{s,p}(𝕋ᵈ)`.** -/
theorem MemBesov.memSobolev [Fact (1 ≤ p)] (hc : MemBesov φ s p 1 c) : MemSobolev s p c := by
  obtain ⟨C, -, hC⟩ := exists_mFourierCoeff_eq_and_norm_le_tsum_of_memBesov φ s
  obtain ⟨f, hf, -⟩ := hC p c hc
  exact memSobolev_def.2 ⟨f, hf⟩

/-! ### Consequences -/

/-- **Trigonometric polynomials lie in every periodic Bessel-potential space.** -/
theorem memSobolev_of_finite_support [Fact (1 ≤ p)] (hc : (Function.support c).Finite) :
    MemSobolev s p c :=
  (memBesov_of_finite_support (φ := (default : ContDiffBump (0 : EuclideanSpace ℝ d)))
    (q := 1) hc).memSobolev

/-- **Monotonicity of the periodic Bessel-potential scale.** `H^{s,p}(𝕋ᵈ) ⊆ H^{s',p}(𝕋ᵈ)` for
`s' ≤ s`: for `s' < s` this is `H^{s,p} ⊆ B^s_{p,∞} ⊆ B^{s'}_{p,1} ⊆ H^{s',p}`. -/
theorem MemSobolev.of_le [Fact (1 ≤ p)] (hc : MemSobolev s p c) {s' : ℝ} (hs : s' ≤ s) :
    MemSobolev s' p c := by
  rcases hs.eq_or_lt with rfl | hs
  · exact hc
  · exact ((hc.memBesov default).of_lt hs one_ne_zero).memSobolev

/-! ### `B^s_{2,2}(𝕋ᵈ) = H^{s,2}(𝕋ᵈ)` -/

/-- `(2^j)^s = 2^{sj}`, converting the dyadic weights of the bump-function lemmas into those of the
periodic Besov spaces. -/
private theorem two_pow_rpow_eq (s : ℝ) (j : ℕ) : ((2 : ℝ) ^ j) ^ s = 2 ^ (s * j) := by
  rw [mul_comm, Real.rpow_natCast_mul zero_le_two]

/-- Both forms of the weighted `L²` square function: the series converge together, and their sums
agree. -/
private theorem summable_iff_and_tsum_eq :
    ((Summable fun j : ℕ ↦ (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2) ↔
      Summable fun n ↦ (∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j
        (latticePoint n)) ^ 2) * ‖c n‖ ^ 2) ∧
    ∑' j : ℕ, (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2 =
      ∑' n, (∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j
        (latticePoint n)) ^ 2) * ‖c n‖ ^ 2 := by
  set b : ℕ → (d → ℤ) → ℝ := fun j n ↦
    (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j (latticePoint n)) ^ 2 * ‖c n‖ ^ 2
  have hb0 : 0 ≤ Function.uncurry b := fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Parseval's identity for each block gives the sums over the frequencies `n`.
  have hrow (j : ℕ) : HasSum (b j) ((2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2) := by
    have h := (hasSum_norm_sq_littlewoodPaleyBlockLp (φ := φ) j c).mul_left
      (((2 : ℝ) ^ (s * j)) ^ 2)
    rw [← mul_pow] at h
    exact h.congr_fun fun n ↦ by ring
  -- Only finitely many blocks meet each frequency, so the sums over `j` converge.
  have hcol (n : d → ℤ) : HasSum (fun j ↦ b j n) ((∑' j : ℕ, (2 ^ (s * j) *
      φ.inhomogeneousLittlewoodPaley j (latticePoint n)) ^ 2) * ‖c n‖ ^ 2) := by
    have h := φ.summable_rpow_mul_inhomogeneousLittlewoodPaley_sq s (latticePoint n)
    simp only [two_pow_rpow_eq] at h
    exact h.hasSum.mul_right _
  have hrows : Summable (Function.uncurry b) ↔
      Summable fun j : ℕ ↦ (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2 := by
    rw [summable_prod_of_nonneg hb0]
    simp only [Function.uncurry_apply_pair, fun j ↦ (hrow j).tsum_eq]
    exact ⟨And.right, fun h ↦ ⟨fun j ↦ (hrow j).summable, h⟩⟩
  have hcols : Summable (Function.uncurry b) ↔ Summable fun n ↦ (∑' j : ℕ, (2 ^ (s * j) *
      φ.inhomogeneousLittlewoodPaley j (latticePoint n)) ^ 2) * ‖c n‖ ^ 2 := by
    rw [← (Equiv.prodComm _ _).summable_iff,
      summable_prod_of_nonneg (f := Function.uncurry b ∘ Equiv.prodComm _ _) fun _ ↦ hb0 _]
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Function.uncurry_apply_pair, fun n ↦ (hcol n).tsum_eq]
    exact ⟨And.right, fun h ↦ ⟨fun n ↦ (hcol n).summable, h⟩⟩
  refine ⟨hrows.symm.trans hcols, ?_⟩
  by_cases hb : Summable (Function.uncurry b)
  · calc ∑' j : ℕ, (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2 = ∑' j, ∑' n, b j n :=
          tsum_congr fun j ↦ (hrow j).tsum_eq.symm
      _ = ∑' n, ∑' j, b j n :=
          (hb.tsum_comm' (fun j ↦ (hrow j).summable) fun n ↦ (hcol n).summable).symm
      _ = _ := tsum_congr fun n ↦ (hcol n).tsum_eq
  · rw [tsum_eq_zero_of_not_summable (hrows.not.1 hb),
      tsum_eq_zero_of_not_summable (hcols.not.1 hb)]

/-- **The weighted `L²` square function, summability.** The squared weighted block norms
`(2^{js} ‖Δⱼ c‖₂)²` are summable exactly when the frequency series
`∑ₙ (∑ⱼ (2^{js} ψⱼ(n))²) ‖c(n)‖²` converges. -/
theorem summable_sq_rpow_mul_norm_littlewoodPaleyBlockLp_iff :
    (Summable fun j : ℕ ↦ (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2) ↔
      Summable fun n ↦ (∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j
        (latticePoint n)) ^ 2) * ‖c n‖ ^ 2 :=
  summable_iff_and_tsum_eq.1

/-- **The weighted `L²` square function.** By Parseval's identity for each block,
`∑ⱼ (2^{js} ‖Δⱼ c‖₂)² = ∑ₙ (∑ⱼ (2^{js} ψⱼ(n))²) ‖c(n)‖²`. Both series converge together
(`TauCeti.UnitAddTorus.summable_sq_rpow_mul_norm_littlewoodPaleyBlockLp_iff`), so the identity holds
for every formal Fourier series `c`. -/
theorem tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp :
    ∑' j : ℕ, (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2 =
      ∑' n, (∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j
        (latticePoint n)) ^ 2) * ‖c n‖ ^ 2 :=
  summable_iff_and_tsum_eq.2

/-- The terms `(∑ⱼ (2^{js} ψⱼ(n))²) ‖c(n)‖²` of the weighted `L²` square function are comparable to
the terms `((1 + ‖n‖²)^{s/2})² ‖c(n)‖²` of the squared `H^{s,2}(𝕋ᵈ)` norm, with constants depending
only on `φ` and `s`. -/
private theorem exists_tsum_sq_rpow_mul_le_and_sq_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : (d → ℤ) → ℂ) (n : d → ℤ),
      (∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j (latticePoint n)) ^ 2) *
          ‖c n‖ ^ 2 ≤ C * (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2)) ^ 2 * ‖c n‖ ^ 2) ∧
        ((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2)) ^ 2 * ‖c n‖ ^ 2 ≤
          C * ((∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j
            (latticePoint n)) ^ 2) * ‖c n‖ ^ 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := φ.exists_tsum_rpow_mul_inhomogeneousLittlewoodPaley_sq_le s
  obtain ⟨C₂, -, h₂⟩ :=
    φ.exists_one_add_norm_sq_rpow_sq_le_mul_tsum_rpow_mul_inhomogeneousLittlewoodPaley_sq s
  simp only [two_pow_rpow_eq] at h₁ h₂
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun c n ↦ ⟨?_, ?_⟩⟩ <;> rw [← mul_assoc] <;>
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  · exact (h₁ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · exact (h₂ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (tsum_nonneg fun _ ↦ sq_nonneg _))

/-- **`B^s_{2,2}(𝕋ᵈ) = H^{s,2}(𝕋ᵈ)`.** A formal Fourier series lies in the periodic Besov space
`B^s_{2,2}(𝕋ᵈ)` built from any bump function `φ` exactly when it lies in the periodic
Bessel-potential space `H^{s,2}(𝕋ᵈ)`. -/
theorem memBesov_two_two_iff_memSobolev : MemBesov φ s 2 2 c ↔ MemSobolev s 2 c := by
  obtain ⟨C, -, hC⟩ := exists_tsum_sq_rpow_mul_le_and_sq_le (φ := φ) (s := s)
  rw [memBesov_def, memℓp_gen_iff (by simp), memSobolev_two_iff]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [summable_sq_rpow_mul_norm_littlewoodPaleyBlockLp_iff]
  exact ⟨fun h ↦ (h.mul_left C).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ (hC c n).2,
    fun h ↦ (h.mul_left C).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ (hC c n).1⟩

/-- If `f ∈ L²(𝕋ᵈ)` has the Fourier coefficients `f̂(n) = (1 + ‖n‖²)^{s/2} c(n)`, then the frequency
series `∑ₙ (∑ⱼ (2^{js} ψⱼ(n))²) ‖c(n)‖²` of the weighted `L²` square function converges. -/
private theorem summable_tsum_sq_rpow_mul_of_mFourierCoeff_eq
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (hf : ∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n) :
    Summable fun n ↦ (∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j
      (latticePoint n)) ^ 2) * ‖c n‖ ^ 2 := by
  obtain ⟨C, -, hC⟩ := exists_tsum_sq_rpow_mul_le_and_sq_le (φ := φ) (s := s)
  exact ((hasSum_sq_mul_norm_sq_of_mFourierCoeff_eq hf).summable.mul_left C).of_nonneg_of_le
    (fun n ↦ by positivity) fun n ↦ (hC c n).1

variable (φ) in
/-- **`H^{s,2}(𝕋ᵈ) ⊆ B^s_{2,2}(𝕋ᵈ)`, quantitatively.** There is `C ≥ 0`, depending only on `φ` and
`s`, such that if `f ∈ L²(𝕋ᵈ)` has the Fourier coefficients `f̂(n) = (1 + ‖n‖²)^{s/2} c(n)`, then
`∑ⱼ (2^{js} ‖Δⱼ c‖₂)² ≤ C ‖f‖₂²`. -/
theorem exists_tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp_le_of_mFourierCoeff_eq (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : (d → ℤ) → ℂ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))),
      (∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n) →
      ∑' j : ℕ, (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2 ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_tsum_sq_rpow_mul_le_and_sq_le (φ := φ) (s := s)
  refine ⟨C, hC0, fun c f hf ↦ ?_⟩
  have hf' := hasSum_sq_mul_norm_sq_of_mFourierCoeff_eq hf
  rw [tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp, ← hf'.tsum_eq, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n ↦ (hC c n).1)
    (summable_tsum_sq_rpow_mul_of_mFourierCoeff_eq (φ := φ) hf) (hf'.summable.mul_left C)

variable (φ) in
/-- **`B^s_{2,2}(𝕋ᵈ) ⊆ H^{s,2}(𝕋ᵈ)`, quantitatively.** There is `C ≥ 0`, depending only on `φ` and
`s`, such that if `f ∈ L²(𝕋ᵈ)` has the Fourier coefficients `f̂(n) = (1 + ‖n‖²)^{s/2} c(n)`, then
`‖f‖₂² ≤ C ∑ⱼ (2^{js} ‖Δⱼ c‖₂)²`. -/
theorem exists_norm_sq_le_mul_tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp_of_mFourierCoeff_eq
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : (d → ℤ) → ℂ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))),
      (∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n) →
      ‖f‖ ^ 2 ≤ C * ∑' j : ℕ, (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_tsum_sq_rpow_mul_le_and_sq_le (φ := φ) (s := s)
  refine ⟨C, hC0, fun c f hf ↦ ?_⟩
  have hf' := hasSum_sq_mul_norm_sq_of_mFourierCoeff_eq hf
  rw [tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp, ← hf'.tsum_eq, ← tsum_mul_left]
  exact hf'.summable.tsum_le_tsum (fun n ↦ (hC c n).2)
    ((summable_tsum_sq_rpow_mul_of_mFourierCoeff_eq (φ := φ) hf).mul_left C)

/-! ### The continuous inclusions -/

variable [Fact (1 ≤ p)]

variable (φ) in
/-- The `B^s_{p,∞}(𝕋ᵈ)` norm of a formal Fourier series is at most a constant multiple of its
`H^{s,p}(𝕋ᵈ)` norm, uniformly in `p`. -/
private theorem exists_norm_besovSpace_le_of_coeff_eq (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : BesselPotentialSpace d s p)
      (v : BesovSpace φ s p ∞), v.coeff = u.coeff → ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_rpow_mul_norm_littlewoodPaleyBlockLp_le_of_mFourierCoeff_eq φ s
  refine ⟨C, hC, fun p _ u v huv ↦ ?_⟩
  rw [BesovSpace.norm_eq_ciSup, ← u.norm_toLp, huv]
  exact ciSup_le (h p u.coeff u.toLp u.mFourierCoeff_toLp)

variable (φ) in
/-- The `H^{s,p}(𝕋ᵈ)` norm of a formal Fourier series is at most a constant multiple of its
`B^s_{p,1}(𝕋ᵈ)` norm, uniformly in `p`. -/
private theorem exists_norm_besselPotentialSpace_le_of_coeff_eq (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : BesovSpace φ s p 1)
      (v : BesselPotentialSpace d s p), v.coeff = u.coeff → ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_mFourierCoeff_eq_and_norm_le_tsum_of_memBesov φ s
  refine ⟨C, hC, fun p _ u v huv ↦ ?_⟩
  obtain ⟨f, hf, hfu⟩ := h p u.coeff u.memBesov_coeff
  -- `f` is the Bessel potential of `v`, since both have the same Fourier coefficients.
  have hv : v = ⟨u.coeff, f, hf⟩ := BesselPotentialSpace.ext huv
  rw [hv, ← BesselPotentialSpace.norm_toLp, BesovSpace.norm_eq_tsum_rpow ENNReal.one_ne_top]
  simpa using hfu

namespace BesselPotentialSpace

variable (φ) in
/-- **The inclusion `H^{s,p}(𝕋ᵈ) ⊆ B^s_{p,∞}(𝕋ᵈ)`**, as a continuous linear map that keeps the
Fourier coefficients. Its norm is bounded uniformly in `p`
(`TauCeti.UnitAddTorus.BesselPotentialSpace.exists_norm_toBesovSpace_le`). At the level of the
predicates this is `TauCeti.UnitAddTorus.MemSobolev.memBesov`. -/
def toBesovSpace : BesselPotentialSpace d s p →L[ℂ] BesovSpace φ s p ∞ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := ⟨u.coeff, u.memSobolev_coeff.memBesov φ⟩
      map_add' _ _ := BesovSpace.ext rfl
      map_smul' _ _ := BesovSpace.ext rfl } <| by
    obtain ⟨C, -, hC⟩ := exists_norm_besovSpace_le_of_coeff_eq φ s
    exact ⟨C, fun u ↦ hC p u _ rfl⟩

@[simp]
theorem coeff_toBesovSpace (u : BesselPotentialSpace d s p) :
    (toBesovSpace φ u).coeff = u.coeff := (rfl)

/-- The inclusion `H^{s,p}(𝕋ᵈ) → B^s_{p,∞}(𝕋ᵈ)` is injective. -/
theorem toBesovSpace_injective :
    Function.Injective (toBesovSpace φ : BesselPotentialSpace d s p → BesovSpace φ s p ∞) :=
  fun u v h ↦ ext <| by simpa using congrArg BesovSpace.coeff h

variable (φ) in
/-- **`H^{s,p}(𝕋ᵈ) ⊆ B^s_{p,∞}(𝕋ᵈ)`, uniformly in `p`.** There is `C ≥ 0`, depending only on `φ`
and `s`, with `‖u‖_{B^s_{p,∞}} ≤ C ‖u‖_{H^{s,p}}` for every `1 ≤ p ≤ ∞`. -/
theorem exists_norm_toBesovSpace_le (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : BesselPotentialSpace d s p),
      ‖toBesovSpace φ u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_besovSpace_le_of_coeff_eq φ s
  exact ⟨C, hC, fun p _ u ↦ h p u _ (coeff_toBesovSpace u)⟩

end BesselPotentialSpace

namespace BesovSpace

/-- **The inclusion `B^s_{p,1}(𝕋ᵈ) ⊆ H^{s,p}(𝕋ᵈ)`**, as a continuous linear map that keeps the
Fourier coefficients. Its norm is bounded uniformly in `p`
(`TauCeti.UnitAddTorus.BesovSpace.exists_norm_toBesselPotentialSpace_le`). At the level of the
predicates this is `TauCeti.UnitAddTorus.MemBesov.memSobolev`. -/
def toBesselPotentialSpace : BesovSpace φ s p 1 →L[ℂ] BesselPotentialSpace d s p :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := u.memBesov_coeff.memSobolev.toBesselPotentialSpace
      map_add' _ _ := BesselPotentialSpace.ext (by simp)
      map_smul' _ _ := BesselPotentialSpace.ext (by simp) } <| by
    obtain ⟨C, -, hC⟩ := exists_norm_besselPotentialSpace_le_of_coeff_eq φ s
    exact ⟨C, fun u ↦ hC p u _ (MemSobolev.coeff_toBesselPotentialSpace _)⟩

@[simp]
theorem coeff_toBesselPotentialSpace (u : BesovSpace φ s p 1) :
    (toBesselPotentialSpace u).coeff = u.coeff :=
  MemSobolev.coeff_toBesselPotentialSpace _

/-- The inclusion `B^s_{p,1}(𝕋ᵈ) → H^{s,p}(𝕋ᵈ)` is injective. -/
theorem toBesselPotentialSpace_injective :
    Function.Injective (toBesselPotentialSpace : BesovSpace φ s p 1 → BesselPotentialSpace d s p) :=
  fun u v h ↦ ext <| by simpa using congrArg BesselPotentialSpace.coeff h

variable (φ) in
/-- **`B^s_{p,1}(𝕋ᵈ) ⊆ H^{s,p}(𝕋ᵈ)`, uniformly in `p`.** There is `C ≥ 0`, depending only on `φ`
and `s`, with `‖u‖_{H^{s,p}} ≤ C ‖u‖_{B^s_{p,1}}` for every `1 ≤ p ≤ ∞`. -/
theorem exists_norm_toBesselPotentialSpace_le (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : BesovSpace φ s p 1),
      ‖toBesselPotentialSpace u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_besselPotentialSpace_le_of_coeff_eq φ s
  exact ⟨C, hC, fun p _ u ↦ h p u _ (coeff_toBesselPotentialSpace u)⟩

/-- The composite `B^s_{p,1}(𝕋ᵈ) ⊆ H^{s,p}(𝕋ᵈ) ⊆ B^s_{p,∞}(𝕋ᵈ)` is the inclusion of the Besov
scale. -/
@[simp]
theorem toBesovSpace_toBesselPotentialSpace (u : BesovSpace φ s p 1) :
    BesselPotentialSpace.toBesovSpace φ (toBesselPotentialSpace u) =
      inclusion φ p le_rfl le_top u :=
  ext (by simp)

end BesovSpace

namespace BesselPotentialSpace

variable {s' s'' : ℝ}

/-- For `s' ≤ s` the `H^{s',p}(𝕋ᵈ)` norm of a formal Fourier series is at most a constant multiple
of its `H^{s,p}(𝕋ᵈ)` norm, uniformly in `p`: for `s' < s` pass through
`B^s_{p,∞}(𝕋ᵈ) ⊆ B^{s'}_{p,1}(𝕋ᵈ)`. -/
private theorem exists_norm_le_of_coeff_eq_of_le (hs : s' ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : BesselPotentialSpace d s p)
      (v : BesselPotentialSpace d s' p), v.coeff = u.coeff → ‖v‖ ≤ C * ‖u‖ := by
  rcases hs.eq_or_lt with rfl | hs
  · exact ⟨1, zero_le_one, fun p _ u v h ↦ by rw [ext h, one_mul]⟩
  · let φ : ContDiffBump (0 : EuclideanSpace ℝ d) := default
    obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_toBesovSpace_le φ s
    obtain ⟨C₂, hC₂, h₂⟩ := BesovSpace.exists_norm_toBesselPotentialSpace_le φ s'
    have hr : 0 ≤ (1 - (2 : ℝ) ^ (s' - s))⁻¹ := inv_nonneg.2 (sub_nonneg.2
      (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (sub_nonpos.2 hs.le)))
    refine ⟨C₂ * ((1 - 2 ^ (s' - s))⁻¹ * C₁), by positivity, fun p _ u v h ↦ ?_⟩
    have hv : v = BesovSpace.toBesselPotentialSpace
        (BesovSpace.inclusionOfLT φ p ∞ 1 hs (toBesovSpace φ u)) := ext (by simpa using h)
    calc ‖v‖ ≤ C₂ * ((1 - 2 ^ (s' - s))⁻¹ * (C₁ * ‖u‖)) := by
          rw [hv]
          refine (h₂ p _).trans ?_
          gcongr
          exact (BesovSpace.norm_inclusionOfLT_le hs _).trans (by gcongr; exact h₁ p u)
      _ = C₂ * ((1 - 2 ^ (s' - s))⁻¹ * C₁) * ‖u‖ := by ring

variable (p) in
/-- **Monotonicity of the periodic Bessel-potential scale.** For `s' ≤ s` the inclusion
`H^{s,p}(𝕋ᵈ) ⊆ H^{s',p}(𝕋ᵈ)`, as a continuous linear map that keeps the Fourier coefficients. Its
norm is bounded uniformly in `p`
(`TauCeti.UnitAddTorus.BesselPotentialSpace.exists_norm_inclusion_le`). At the level of the
predicate this is `TauCeti.UnitAddTorus.MemSobolev.of_le`. -/
def inclusion (hs : s' ≤ s) : BesselPotentialSpace d s p →L[ℂ] BesselPotentialSpace d s' p :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := (u.memSobolev_coeff.of_le hs).toBesselPotentialSpace
      map_add' _ _ := ext (by simp)
      map_smul' _ _ := ext (by simp) } <| by
    obtain ⟨C, -, hC⟩ := exists_norm_le_of_coeff_eq_of_le (d := d) hs
    exact ⟨C, fun u ↦ hC p u _ (MemSobolev.coeff_toBesselPotentialSpace _)⟩

@[simp]
theorem coeff_inclusion (hs : s' ≤ s) (u : BesselPotentialSpace d s p) :
    (inclusion p hs u).coeff = u.coeff :=
  MemSobolev.coeff_toBesselPotentialSpace _

/-- The inclusion `H^{s,p}(𝕋ᵈ) → H^{s',p}(𝕋ᵈ)` is injective. -/
theorem inclusion_injective (hs : s' ≤ s) :
    Function.Injective
      (inclusion p hs : BesselPotentialSpace d s p → BesselPotentialSpace d s' p) :=
  fun u v h ↦ ext <| by simpa using congrArg coeff h

/-- The inclusion of `H^{s,p}(𝕋ᵈ)` into itself is the identity. -/
@[simp]
theorem inclusion_self (u : BesselPotentialSpace d s p) : inclusion p le_rfl u = u :=
  ext (by simp)

/-- Inclusions between periodic Bessel-potential spaces compose. -/
@[simp]
theorem inclusion_inclusion (hs : s' ≤ s) (hs' : s'' ≤ s') (u : BesselPotentialSpace d s p) :
    inclusion p hs' (inclusion p hs u) = inclusion p (hs'.trans hs) u :=
  ext (by simp)

variable (d) in
/-- **`H^{s,p}(𝕋ᵈ) ⊆ H^{s',p}(𝕋ᵈ)`, uniformly in `p`.** For `s' ≤ s` there is `C ≥ 0`, depending
only on `d`, `s` and `s'`, with `‖u‖_{H^{s',p}} ≤ C ‖u‖_{H^{s,p}}` for every `1 ≤ p ≤ ∞`. -/
theorem exists_norm_inclusion_le (hs : s' ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : BesselPotentialSpace d s p),
      ‖inclusion p hs u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_of_coeff_eq_of_le (d := d) hs
  exact ⟨C, hC, fun p _ u ↦ h p u _ (coeff_inclusion hs u)⟩

end BesselPotentialSpace

end TauCeti.UnitAddTorus
