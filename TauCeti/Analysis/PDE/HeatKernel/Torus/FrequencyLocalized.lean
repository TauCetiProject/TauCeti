/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.DyadicPartition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.SchwartzMultiplier
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.FrequencyLocalized

/-!
# The heat flow of frequency-localized functions on the torus

On the torus `𝕋ᵈ = UnitAddTorus d` the Laplacian acts on the Fourier mode `eₙ(x) = e^{2πi n·x}` by
`Δ eₙ = -4π² ‖n‖² eₙ`, so the heat semigroup `e^{tΔ}` multiplies the `n`-th Fourier coefficient by
`exp(-4π² t ‖n‖²)`. This file defines `e^{tΔ}` on all formal Fourier series `c : ℤᵈ → ℂ`
(`TauCeti.UnitAddTorus.heatSemigroup`), and bounds it on `Lᵖ(𝕋ᵈ)`, `1 ≤ p ≤ ∞`, for functions whose
frequencies lie in an annulus.

* `e^{tΔ}` is a contraction of `Lᵖ(𝕋ᵈ)`.
* If the frequencies of `f ∈ Lᵖ(𝕋ᵈ)` lie in the annulus `ν r ≤ ‖n‖ ≤ ν R`, then
  `‖e^{tΔ} f‖_p ≤ C exp(-π² r² ν² t / 4) ‖f‖_p`, with `C` depending only on `d`, `r` and `R`, and
  not on `p`, on the scale `ν > 0` or on `t ≥ 0`.

The second bound applies to the blocks `ψⱼ(D) c = ∑ₙ ψⱼ(n) c(n) eₙ` of a formal Fourier series, for
the pieces `ψⱼ` of an arbitrary smooth dyadic partition of `ℝᵈ`, or more generally of a smooth
dyadic family (`TauCeti.IsDyadicFamily`). The heat semigroup commutes with the blocks and contracts
each of them. Once `j` is large, `ψⱼ` is supported in an annulus of radii comparable to `2^j`, so
the block decays like `exp(-κ 4^j t)`. For the partition `ψ₀ = χ`, `ψⱼ = χ(2^{-j} ·) - χ(2^{1-j} ·)`
of a cutoff function `χ` which is `1` on the ball of radius `r` and `0` outside the ball of radius
`R` (`TauCeti.IsDyadicTelescope`), this happens from `j = 1` on, with explicit rate:

`‖e^{tΔ} ψ_{j+1}(D) c‖_p ≤ C exp(-π² r² 4^j t / 4) ‖ψ_{j+1}(D) c‖_p`.

These are the periodic counterparts of the estimates on `ℝᵈ` in
`TauCeti.Analysis.PDE.HeatKernel.FrequencyLocalized`.

## The argument

If a Schwartz function `σ` on `ℝᵈ` agrees with the heat symbol `exp(-4π² t ‖ξ‖²)` at the frequencies
of `f`, then `e^{tΔ} f` is the Fourier multiplier with symbol `σ` applied to `f`. By transference
from `ℝᵈ` (`SchwartzMap.exists_mFourierCoeff_eq_mul_and_norm_le`) its `Lᵖ(𝕋ᵈ)` norm is at most
`‖𝓕⁻ σ‖_{L¹(ℝᵈ)} ‖f‖_p`. With `σ` the Gaussian itself, `𝓕⁻ σ` is the heat kernel of `ℝᵈ`, a
probability density, which gives the contraction. For frequencies in an annulus, `σ` can be the
Gaussian cut off to a larger annulus (`TauCeti.cutoffHeatSymbol`), whose kernel has exponentially
small `L¹` norm (`TauCeti.exists_integral_norm_fourierInv_mul_exp_le`).

## Main declarations

* `TauCeti.UnitAddTorus.heatSemigroup`: `e^{tΔ}` on formal Fourier series, with
  `TauCeti.UnitAddTorus.heatSemigroup_zero` and the semigroup law
  `TauCeti.UnitAddTorus.heatSemigroup_heatSemigroup_apply`.
* `TauCeti.UnitAddTorus.exists_mFourierCoeff_eq_heatSemigroup_and_norm_le`: `e^{tΔ}` maps `Lᵖ(𝕋ᵈ)`
  to itself and is a contraction there.
* `TauCeti.UnitAddTorus.exists_norm_le_of_mFourierCoeff_eq_heatSemigroup`: the exponential decay for
  frequencies in an annulus.
* `TauCeti.UnitAddTorus.mFourierCoeff_dyadicBlockLp_heatSemigroup`: the heat semigroup commutes with
  the blocks of a dyadic family.
* `TauCeti.UnitAddTorus.norm_dyadicBlockLp_heatSemigroup_le` and
  `TauCeti.UnitAddTorus.exists_norm_dyadicBlockLp_heatSemigroup_le`: the contraction and the decay
  of the blocks of a dyadic family.
* `TauCeti.UnitAddTorus.exists_norm_dyadicBlockLp_succ_heatSemigroup_le_of_isDyadicTelescope`: the
  decay of the blocks of a cutoff function, with explicit rate.
* `TauCeti.UnitAddTorus.exists_two_rpow_mul_norm_dyadicBlockLp_heatSemigroup_le`: the gain of `2σ`
  orders of smoothness on each block, at the cost of a factor `max 1 (t^{-σ})`.
* `TauCeti.UnitAddTorus.exists_tendsto_and_norm_dyadicBlockLp_heatSemigroup_sub_le`: the heat flow
  of a block tends to the block as `t → 0`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemma 2.4 (the
  heat flow on frequency-localized functions).
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter VII,
  Section 3 (the transference of multipliers to the torus).
-/

public section

noncomputable section

open Filter MeasureTheory Real Topology
open scoped ENNReal NNReal FourierTransform SchwartzMap

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

-- Mathlib's monomials `mFourierLp` live on `Lᵖ` for the product of the Haar probability measures on
-- the circle factors, the volume this scope gives; use it here so that the bounds do too.
open scoped TauCeti.UnitAddTorus.Haar

variable {d : Type*} [Fintype d]

/-! ### The heat semigroup on formal Fourier series -/

variable (d) in
/-- The **heat semigroup** `e^{tΔ}` on formal Fourier series on the torus `𝕋ᵈ`: it multiplies the
`n`-th Fourier coefficient by `exp(-4π² t ‖n‖²)`, the eigenvalue of `e^{tΔ}` on the Fourier mode
`eₙ(x) = e^{2πi n·x}`. -/
def heatSemigroup (t : ℝ≥0) : ((d → ℤ) → ℂ) →ₗ[ℂ] (d → ℤ) → ℂ where
  toFun c n := (rexp (-(4 * π ^ 2 * t * ‖latticePoint n‖ ^ 2)) : ℂ) * c n
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

@[simp]
theorem heatSemigroup_apply (t : ℝ≥0) (c : (d → ℤ) → ℂ) (n : d → ℤ) :
    heatSemigroup d t c n = (rexp (-(4 * π ^ 2 * t * ‖latticePoint n‖ ^ 2)) : ℂ) * c n :=
  (rfl)

variable (d) in
/-- At time `0` the heat semigroup is the identity. -/
@[simp]
theorem heatSemigroup_zero : heatSemigroup d 0 = LinearMap.id :=
  LinearMap.ext fun c ↦ funext fun n ↦ by simp

/-- **The semigroup law** `e^{t₂Δ} e^{t₁Δ} = e^{(t₁+t₂)Δ}` on formal Fourier series. -/
@[simp]
theorem heatSemigroup_heatSemigroup_apply (t₁ t₂ : ℝ≥0) (c : (d → ℤ) → ℂ) :
    heatSemigroup d t₂ (heatSemigroup d t₁ c) = heatSemigroup d (t₁ + t₂) c := by
  funext n
  simp only [heatSemigroup_apply, NNReal.coe_add, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add]
  congr 3
  ring

/-! ### The heat flow on `Lᵖ(𝕋ᵈ)` -/

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Transference of the heat flow.** If a Schwartz function `σ` on `ℝᵈ` agrees with the heat
symbol `exp(-4π² t ‖ξ‖²)` at the frequencies of `f ∈ Lᵖ(𝕋ᵈ)`, then `e^{tΔ} f` is a function in
`Lᵖ(𝕋ᵈ)` of norm at most `‖𝓕⁻ σ‖_{L¹(ℝᵈ)} ‖f‖_p`. -/
private theorem exists_mFourierCoeff_eq_heatSemigroup_and_norm_le_of_eq
    (σ : 𝓢(EuclideanSpace ℝ d, ℂ)) {t : ℝ≥0} {f : Lp ℂ p (volume : Measure (UnitAddTorus d))}
    (hσ : ∀ n, mFourierCoeff f n ≠ 0 →
      σ (latticePoint n) = (rexp (-(4 * π ^ 2 * t * ‖latticePoint n‖ ^ 2)) : ℂ)) :
    ∃ g : Lp ℂ p (volume : Measure (UnitAddTorus d)),
      mFourierCoeff g = heatSemigroup d t (mFourierCoeff f) ∧
        ‖g‖ ≤ (∫ x, ‖𝓕⁻ (σ : EuclideanSpace ℝ d → ℂ) x‖) * ‖f‖ := by
  obtain ⟨g, hg, hgn⟩ := σ.exists_mFourierCoeff_eq_mul_and_norm_le f
  refine ⟨g, funext fun n ↦ ?_, hgn⟩
  rw [hg, heatSemigroup_apply]
  rcases eq_or_ne (mFourierCoeff f n) 0 with h | h
  · rw [h, mul_zero, mul_zero]
  · rw [hσ n h]

/-- **The heat semigroup contracts `Lᵖ(𝕋ᵈ)`.** For every `1 ≤ p ≤ ∞`, every `t ≥ 0` and every
`f ∈ Lᵖ(𝕋ᵈ)` there is `g ∈ Lᵖ(𝕋ᵈ)` with the Fourier coefficients of `e^{tΔ} f`, and
`‖g‖_p ≤ ‖f‖_p`. The kernel of `e^{tΔ}` is a probability density. -/
theorem exists_mFourierCoeff_eq_heatSemigroup_and_norm_le (t : ℝ≥0)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus d))) :
    ∃ g : Lp ℂ p (volume : Measure (UnitAddTorus d)),
      mFourierCoeff g = heatSemigroup d t (mFourierCoeff f) ∧ ‖g‖ ≤ ‖f‖ := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact ⟨f, by simp, le_rfl⟩
  have ht' : (0 : ℝ) < t := by positivity
  have hb : 0 < ((4 * π ^ 2 * t : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have hg : (SchwartzMap.gaussian hb : EuclideanSpace ℝ d → ℂ) =
      fun ξ ↦ ((rexp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) :=
    SchwartzMap.coe_gaussian_ofReal hb
  -- The kernel of the Gaussian symbol is the heat kernel, of integral `1`.
  have hI : ∫ x, ‖𝓕⁻ (SchwartzMap.gaussian hb : EuclideanSpace ℝ d → ℂ) x‖ = 1 := by
    rw [hg, fourierInv_exp_neg_mul_norm_sq ht',
      ← integral_heatKernel (E := EuclideanSpace ℝ d) ht']
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (heatKernel_pos ht' x).le]
  simpa only [hI, one_mul] using exists_mFourierCoeff_eq_heatSemigroup_and_norm_le_of_eq
    (SchwartzMap.gaussian hb) (t := t) (f := f) fun n _ ↦ by rw [hg]

variable (d) in
/-- **The heat flow of a function with frequencies in an annulus** (Bahouri–Chemin–Danchin, Lemma
2.4, on the torus). For `r > 0` and `R` there is `C ≥ 0`, depending only on `d`, `r` and `R`, such
that for every `1 ≤ p ≤ ∞`, every scale `ν > 0` and every `t ≥ 0`: if the Fourier coefficients of
`f ∈ Lᵖ(𝕋ᵈ)` vanish outside the annulus `ν r ≤ ‖n‖ ≤ ν R`, and `g ∈ Lᵖ(𝕋ᵈ)` has the Fourier
coefficients of `e^{tΔ} f`, then `‖g‖_p ≤ C exp(-π² r² ν² t / 4) ‖f‖_p`. Such a `g` exists by
`TauCeti.UnitAddTorus.exists_mFourierCoeff_eq_heatSemigroup_and_norm_le`. -/
theorem exists_norm_le_of_mFourierCoeff_eq_heatSemigroup {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] {ν : ℝ}, 0 < ν → ∀ (t : ℝ≥0)
      {f g : Lp ℂ p (volume : Measure (UnitAddTorus d))},
      (∀ n, mFourierCoeff f n ≠ 0 → ν * r ≤ ‖latticePoint n‖ ∧ ‖latticePoint n‖ ≤ ν * R) →
      mFourierCoeff g = heatSemigroup d t (mFourierCoeff f) →
      ‖g‖ ≤ C * rexp (-(π ^ 2 * r ^ 2 / 4 * (ν ^ 2 * t))) * ‖f‖ := by
  obtain ⟨χ, hχ, hχc, hχ0, -, hχ1⟩ :=
    exists_contDiff_cutoff_annulus (E := EuclideanSpace ℝ d) hr R
  obtain ⟨C, hC⟩ := exists_integral_norm_fourierInv_mul_exp_le hχ hχc (half_pos hr) hχ0
  refine ⟨max C 0, le_max_right _ _, fun p _ ν hν t f g hf hg ↦ ?_⟩
  -- On the annulus the heat symbol cut off at scale `ν` is the heat symbol itself.
  obtain ⟨g', hg', hle⟩ := exists_mFourierCoeff_eq_heatSemigroup_and_norm_le_of_eq
    (cutoffHeatSymbol hχ hχc hν.ne' t) (t := t) (f := f) fun n hn ↦ by
      obtain ⟨h₁, h₂⟩ := hf n hn
      have hn' : ‖ν⁻¹ • latticePoint n‖ = ν⁻¹ * ‖latticePoint n‖ := by
        rw [norm_smul, norm_inv, norm_of_nonneg hν.le]
      rw [cutoffHeatSymbol_apply, hχ1 _ (by rwa [hn', le_inv_mul_iff₀ hν])
        (by rwa [hn', inv_mul_le_iff₀ hν]), one_mul]
  have hI := hC ν hν t t.coe_nonneg
  rw [← funext (cutoffHeatSymbol_apply hχ hχc hν.ne' t)] at hI
  rw [eq_of_mFourierCoeff_eq (hg.trans hg'.symm)]
  refine hle.trans (mul_le_mul_of_nonneg_right (hI.trans ?_) (norm_nonneg _))
  rw [show π ^ 2 * (r / 2) ^ 2 = π ^ 2 * r ^ 2 / 4 by ring]
  gcongr
  exact le_max_left _ _

/-! ### The heat flow of the blocks of a dyadic family -/

variable {ψ : ℕ → EuclideanSpace ℝ d → ℝ} (hψ : IsDyadicFamily ψ)

/-- **The heat semigroup commutes with the blocks of a dyadic family:** the Fourier coefficients of
`ψⱼ(D) e^{tΔ} c` are those of `e^{tΔ} ψⱼ(D) c`. -/
theorem mFourierCoeff_dyadicBlockLp_heatSemigroup (j : ℕ) (t : ℝ≥0) (c : (d → ℤ) → ℂ) :
    mFourierCoeff (dyadicBlockLp hψ p j (heatSemigroup d t c)) =
      heatSemigroup d t (mFourierCoeff (dyadicBlockLp hψ p j c)) :=
  funext fun n ↦ by
    simp only [mFourierCoeff_dyadicBlockLp, heatSemigroup_apply]
    exact mul_left_comm _ _ _

/-- **The heat flow contracts every block of a dyadic family:** `‖ψⱼ(D) e^{tΔ} c‖_p ≤ ‖ψⱼ(D) c‖_p`
for every `1 ≤ p ≤ ∞`, every `j`, every `t ≥ 0` and every formal Fourier series `c`. -/
theorem norm_dyadicBlockLp_heatSemigroup_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) (t : ℝ≥0)
    (c : (d → ℤ) → ℂ) :
    ‖dyadicBlockLp hψ p j (heatSemigroup d t c)‖ ≤ ‖dyadicBlockLp hψ p j c‖ := by
  obtain ⟨g, hg, hle⟩ :=
    exists_mFourierCoeff_eq_heatSemigroup_and_norm_le t (dyadicBlockLp hψ p j c)
  rwa [eq_of_mFourierCoeff_eq ((mFourierCoeff_dyadicBlockLp_heatSemigroup hψ j t c).trans hg.symm)]

/-- The frequencies of the block `ψⱼ(D) c` are lattice points at which `ψⱼ` does not vanish. -/
private theorem apply_latticePoint_ne_zero_of_mFourierCoeff_ne_zero {j : ℕ} {c : (d → ℤ) → ℂ}
    {n : d → ℤ} (hn : mFourierCoeff (dyadicBlockLp hψ p j c) n ≠ 0) :
    ψ j (latticePoint n) ≠ 0 := by
  rw [mFourierCoeff_dyadicBlockLp] at hn
  exact Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul hn)

/-- **The heat flow of the blocks of a dyadic family.** There are `C ≥ 0`, `κ > 0` and `N`,
depending only on the family `ψ`, such that for every `1 ≤ p ≤ ∞`, every `j ≥ N`, every `t ≥ 0` and
every formal Fourier series `c`,

`‖ψⱼ(D) e^{tΔ} c‖_p ≤ C exp(-κ 4^j t) ‖ψⱼ(D) c‖_p`.

The first few pieces of a dyadic family may be supported near the origin, where there is no decay;
for those see `TauCeti.UnitAddTorus.norm_dyadicBlockLp_heatSemigroup_le`. -/
theorem exists_norm_dyadicBlockLp_heatSemigroup_le :
    ∃ (C κ : ℝ) (N : ℕ), 0 ≤ C ∧ 0 < κ ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ), N ≤ j →
      ∀ (t : ℝ≥0) (c : (d → ℤ) → ℂ),
        ‖dyadicBlockLp hψ p j (heatSemigroup d t c)‖ ≤
          C * rexp (-(κ * (4 ^ j * t))) * ‖dyadicBlockLp hψ p j c‖ := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_one_add_norm
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_mFourierCoeff_eq_heatSemigroup d (half_pos ha) b
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / a) (one_lt_two (α := ℝ))
  refine ⟨C, π ^ 2 * (a / 2) ^ 2 / 4, N, hC0, by positivity, fun p _ j hj t c ↦ ?_⟩
  rw [show (4 : ℝ) ^ j = (2 ^ j) ^ 2 by rw [pow_right_comm]; norm_num]
  refine hC p (by positivity) t (fun n hn ↦ ?_) (mFourierCoeff_dyadicBlockLp_heatSemigroup hψ j t c)
  obtain ⟨h₁, h₂⟩ := hab j _ (apply_latticePoint_ne_zero_of_mFourierCoeff_ne_zero hψ hn)
  -- For `j ≥ N` the lower support condition `2^j a ≤ 1 + ‖n‖` gives `2^j a / 2 ≤ ‖n‖`.
  have h2 : 2 ≤ 2 ^ j * a :=
    (div_le_iff₀ ha).1 (hN.le.trans (pow_le_pow_right₀ one_le_two hj))
  exact ⟨by linarith, h₁⟩

variable (d) in
/-- **The heat flow of the blocks of a cutoff function.** For `r > 0` and `R` there is `C ≥ 0`,
depending only on `d`, `r` and `R`, such that the following holds for every smooth `χ` which is `1`
on the ball of radius `r` and `0` outside the ball of radius `R`, with its dyadic partition
`ψ₀ = χ`, `ψⱼ = χ(2^{-j} ·) - χ(2^{1-j} ·)`. For every `1 ≤ p ≤ ∞`, every `j`, every `t ≥ 0` and
every formal Fourier series `c`,

`‖ψ_{j+1}(D) e^{tΔ} c‖_p ≤ C exp(-π² r² 4^j t / 4) ‖ψ_{j+1}(D) c‖_p`. -/
theorem exists_norm_dyadicBlockLp_succ_heatSemigroup_le_of_isDyadicTelescope {r : ℝ} (hr : 0 < r)
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {χ : EuclideanSpace ℝ d → ℝ} {ψ : ℕ → EuclideanSpace ℝ d → ℝ}
      (h : IsDyadicTelescope χ r R ψ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) (t : ℝ≥0)
      (c : (d → ℤ) → ℂ),
      ‖dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p (j + 1) (heatSemigroup d t c)‖ ≤
        C * rexp (-(π ^ 2 * r ^ 2 / 4 * (4 ^ j * t))) *
          ‖dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p (j + 1) c‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_mFourierCoeff_eq_heatSemigroup d hr (2 * R)
  refine ⟨C, hC0, fun {χ ψ} h p _ j t c ↦ ?_⟩
  rw [show (4 : ℝ) ^ j = (2 ^ j) ^ 2 by rw [pow_right_comm]; norm_num]
  refine hC p (by positivity) t (fun n hn ↦ ?_) (mFourierCoeff_dyadicBlockLp_heatSemigroup _ _ t c)
  obtain ⟨h₁, h₂⟩ :=
    h.support_succ_subset j (apply_latticePoint_ne_zero_of_mFourierCoeff_ne_zero _ hn)
  rw [mem_closedBall_zero_iff, pow_succ, mul_assoc] at h₁
  rw [mem_ball_zero_iff, not_lt] at h₂
  exact ⟨h₂, h₁⟩

/-- **The gain of smoothness on a block.** For `σ ≥ 0` there is `C ≥ 0`, depending only on the
dyadic family `ψ` and on `σ`, such that
`2^{js'} ‖ψⱼ(D) e^{tΔ} c‖_p ≤ C max 1 (t^{-σ}) 2^{js} ‖ψⱼ(D) c‖_p` for every `1 ≤ p ≤ ∞`, all orders
`s' ≤ s + 2σ`, every `t > 0`, every `j` and every formal Fourier series `c`. -/
theorem exists_two_rpow_mul_norm_dyadicBlockLp_heatSemigroup_le {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] {s s' : ℝ}, s' ≤ s + 2 * σ → ∀ t : ℝ≥0, t ≠ 0 →
      ∀ (j : ℕ) (c : (d → ℤ) → ℂ),
        2 ^ (s' * j) * ‖dyadicBlockLp hψ p j (heatSemigroup d t c)‖ ≤
          C * max 1 ((t : ℝ) ^ (-σ)) * (2 ^ (s * j) * ‖dyadicBlockLp hψ p j c‖) := by
  obtain ⟨C, κ, N, hC0, hκ, hC⟩ := exists_norm_dyadicBlockLp_heatSemigroup_le hψ
  obtain ⟨A, -, hA⟩ := exists_two_rpow_mul_exp_neg_le hσ hκ
  refine ⟨max (C * A) (2 ^ (2 * σ * N)), by positivity, fun p _ s s' hs' t ht j c ↦ ?_⟩
  rcases le_total N j with hj | hj
  · -- At high frequency the decay of the block pays for the weight.
    have he : rexp (-(κ * (4 ^ j * t))) ≤ rexp (-(κ * ((4 ^ j - 1) * t))) := by
      gcongr
      linarith
    calc 2 ^ (s' * j) * ‖dyadicBlockLp hψ p j (heatSemigroup d t c)‖
        ≤ 2 ^ (s' * j) * (C * rexp (-(κ * ((4 ^ j - 1) * t))) * ‖dyadicBlockLp hψ p j c‖) := by
          gcongr
          exact (hC p j hj t c).trans (by gcongr)
      _ = C * (2 ^ (s' * j) * rexp (-(κ * ((4 ^ j - 1) * t)))) * ‖dyadicBlockLp hψ p j c‖ := by
          ring
      _ ≤ C * (A * max 1 ((t : ℝ) ^ (-σ)) * 2 ^ (s * j)) * ‖dyadicBlockLp hψ p j c‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hA hs' j (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))) hC0) (norm_nonneg _)
      _ = C * A * max 1 ((t : ℝ) ^ (-σ)) * (2 ^ (s * j) * ‖dyadicBlockLp hψ p j c‖) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · -- The weights of the finitely many other blocks are comparable.
    have hw : (2 : ℝ) ^ (s' * j) ≤ 2 ^ (2 * σ * N) * 2 ^ (s * j) := by
      rw [← rpow_add two_pos]
      refine rpow_le_rpow_of_exponent_le one_le_two ?_
      have h₁ : s' * j ≤ (s + 2 * σ) * j := by gcongr
      have h₂ : 2 * σ * j ≤ 2 * σ * N := by gcongr
      linarith
    calc 2 ^ (s' * j) * ‖dyadicBlockLp hψ p j (heatSemigroup d t c)‖
        ≤ 2 ^ (2 * σ * N) * 2 ^ (s * j) * ‖dyadicBlockLp hψ p j c‖ := by
          gcongr
          exact norm_dyadicBlockLp_heatSemigroup_le hψ p j t c
      _ = 2 ^ (2 * σ * N) * 1 * (2 ^ (s * j) * ‖dyadicBlockLp hψ p j c‖) := by ring
      _ ≤ _ := by gcongr; exacts [le_max_right _ _, le_max_left _ _]

/-- **The heat flow of a single block tends to the block.** For every `1 ≤ p ≤ ∞` and every `j`
there is a function `a` of time with `a t → 0` as `t → 0` and
`‖ψⱼ(D) (e^{tΔ} c - c)‖_p ≤ a t ‖ψⱼ(D) c‖_p` for every formal Fourier series `c`. The block
`ψⱼ(D) c` is a trigonometric polynomial with frequencies in a finite set independent of `c`, on
which the heat multipliers `exp(-4π² t ‖n‖²)` tend to one, and its Fourier coefficients are bounded
by its `Lᵖ` norm. -/
theorem exists_tendsto_and_norm_dyadicBlockLp_heatSemigroup_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (j : ℕ) :
    ∃ a : ℝ≥0 → ℝ, Tendsto a (𝓝 0) (𝓝 0) ∧ ∀ (t : ℝ≥0) (c : (d → ℤ) → ℂ),
      ‖dyadicBlockLp hψ p j (heatSemigroup d t c - c)‖ ≤ a t * ‖dyadicBlockLp hψ p j c‖ := by
  set S := (hψ.finite_setOf_apply_latticePoint_ne_zero j).toFinset
  have hS : ∀ n ∉ S, ψ j (latticePoint n) = 0 := fun n hn ↦ by simpa [S] using hn
  -- The heat multiplier minus one, at the frequency `n` and the time `t`.
  set e : ℝ≥0 → (d → ℤ) → ℂ := fun t n ↦ (rexp (-(4 * π ^ 2 * t * ‖latticePoint n‖ ^ 2)) : ℂ) - 1
  refine ⟨fun t ↦ ∑ n ∈ S, ‖e t n‖ * ‖mFourierLp p n‖, ?_, fun t c ↦ ?_⟩
  · have h : Continuous fun t : ℝ≥0 ↦ ∑ n ∈ S, ‖e t n‖ * ‖mFourierLp p n‖ := by
      simp only [e]
      fun_prop
    simpa [e] using h.tendsto 0
  have hsum : dyadicBlockLp hψ p j (heatSemigroup d t c - c) =
      ∑ n ∈ S, (e t n * ((ψ j (latticePoint n) : ℂ) * c n)) • mFourierLp p n := by
    rw [dyadicBlockLp_eq_sum hψ hS]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Pi.sub_apply, heatSemigroup_apply]
    congr 1
    simp only [e]
    ring
  rw [hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  -- `ψⱼ(n) c(n)` is the `n`-th Fourier coefficient of `ψⱼ(D) c`, bounded by `‖ψⱼ(D) c‖_p`.
  have hc : ‖(ψ j (latticePoint n) : ℂ) * c n‖ ≤ ‖dyadicBlockLp hψ p j c‖ := by
    rw [← mFourierCoeff_dyadicBlockLp (p := p) hψ]
    exact norm_mFourierCoeff_le_norm _ n
  rw [norm_smul, norm_mul, mul_right_comm]
  gcongr

end TauCeti.UnitAddTorus
