/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Fourier.LittlewoodPaley.BesselPotential
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Bessel-potential norms of series of spectrally localized pieces

Let `V` be a finite-dimensional real inner product space, `F` a complex Hilbert space, `s` real
and `1 < p < ∞`. The Bessel potential `J^s` is the Fourier multiplier with symbol
`(1 + ‖ξ‖ ^ 2) ^ (s / 2)` (`TemperedDistribution.besselPotential`), and `H^{s,p}` is normed by
`‖J^s u‖_p`. This file bounds this norm for a finite sum `u = ∑_{j ∈ t} hⱼ` of `L²` functions
whose Fourier transforms are localized at the dyadic scales `2^j`, by the `Lᵖ` norm of their
weighted square function:

`‖J^s ∑_{j ∈ t} hⱼ‖_p ≤ C ‖(∑_{j ∈ t} 2^{2js} ‖hⱼ‖²)^{1/2}‖_p`,

with `C` independent of `t` and of the pieces. This holds

* for every real `s`, when the spectrum of `hⱼ` lies in the dyadic annulus
  `2^j a ≤ ‖ξ‖ ≤ 2^j b` for `j ≥ 1` and in the ball `‖ξ‖ ≤ b` for `j = 0`
  (`TauCeti.exists_besselPotential_sum_eq_and_eLpNorm_le_of_annulus`);
* for `s > 0`, when the spectrum of `hⱼ` only lies in the dyadic ball `‖ξ‖ ≤ 2^j b`
  (`TauCeti.exists_besselPotential_sum_eq_and_eLpNorm_le_of_ball`).

In both cases `J^s ∑_{j ∈ t} hⱼ` is an `L²` function, and the bound is on its `Lᵖ` norm. These are
the `Lᵖ` counterparts of the reconstruction of Besov norms from series of spectrally localized
pieces (`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_annulus`,
`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_ball`). Unlike the Besov norms, the
square function norm sees `H^{s,p}` exactly also for `p ≠ 2` (see
`ContDiffBump.exists_eLpNorm_fourierMultiplierCLM_le_mul_eLpNorm_tsum_inhomogeneousLittlewoodPaley`
for the norm of a Schwartz function).
The paraproducts `∑ⱼ S_{j-N} f · Δⱼ g` of Bony's decomposition are series of pieces with spectra in
dyadic annuli, and the resonant terms series of pieces with spectra in dyadic balls, so these are
the bounds that estimate products in `H^{s,p}`.

## The argument

By duality. Let `Δₖ` be the Littlewood–Paley blocks of a bump function, the Fourier multipliers
with the pieces `ψₖ` of its inhomogeneous partition. The blocks `Δₖ hⱼ` vanish outside a window
`j - M < k < j + L`, for a width `L` depending on `a` and `b`, with `M = L` for annuli
(`TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus`) and `M`
large for balls (see
`TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_closedBall`).
So `hⱼ = ∑ₖ Δₖ hⱼ` over the window, and `J^s hⱼ = ∑ₖ 2^{ks} Bₖ hⱼ`, where `Bₖ` is the `L²`
multiplier with the weighted symbol
`2^{-ks} (1 + ‖ξ‖ ^ 2) ^ (s / 2) ψₖ` (`ContDiffBump.besselLittlewoodPaley` at the order `-s`),
and `⟪J^s u, g⟫ = ∑ⱼ ∑ₖ 2^{ks} ⟪hⱼ, Bₖ g⟫`. Writing `k = j + L - 1 - e`, Cauchy–Schwarz
(`TauCeti.enorm_sum_inner_le_lintegral_sum_enorm_sq_rpow_mul`) bounds the terms with a fixed shift
`e` by `2^{(L - 1 - e) s} ∫ (∑ⱼ 2^{2js} ‖hⱼ‖²)^{1/2} (∑ₖ ‖Bₖ g‖²)^{1/2}`. The square function of the
`Bₖ` is bounded on the conjugate exponent
(`ContDiffBump.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_besselLittlewoodPaley_sq_rpow_le`),
and the duality step `TauCeti.eLpNorm_le_mul_mul_eLpNorm_of_enorm_inner_le` gives the bound with
`C` a multiple of `∑ₑ 2^{(L - 1 - e) s}`. For annuli this is a finite sum over `e < 2 L - 1`. For
balls the shifts `e` are unbounded, and the sum converges because `s > 0`.

## References

* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 250, Springer,
  2014, Section 1.3 (the Littlewood–Paley characterization of `H^{s,p}`).
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemmas 2.69 and
  2.84 (the Besov versions).
-/

public section

open scoped ENNReal NNReal SchwartzMap InnerProductSpace FourierTransform ComplexConjugate
open MeasureTheory Filter Metric TemperedDistribution Distribution Function

namespace TauCeti

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-! ### Window sums of the Littlewood–Paley partition -/

/-- Reindexing a window sum by the distance `e = j + L - 1 - k` from its top index. -/
private theorem sum_Ico_eq_sum_range_ite {β : Type*} [AddCommMonoid β] (f : ℕ → β)
    (j L M : ℕ) :
    ∑ k ∈ Finset.Ico (j + 1 - M) (j + L), f k =
      ∑ e ∈ Finset.range (L + M - 1), if e < j + L then f (j + L - 1 - e) else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun k ↦ j + L - 1 - k) (fun e ↦ j + L - 1 - e) (fun k hk ↦ ?_)
    (fun e he ↦ ?_) (fun k hk ↦ ?_) (fun e he ↦ ?_) (fun k hk ↦ ?_) <;>
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range] at * <;>
    first | omega | (congr 1; omega)

/-! ### The duality argument -/

/-- Splitting the dyadic weight `2^{(j + L - 1 - e) s} = 2^{js} 2^{(L - 1 - e) s}` for
`e < j + L`. -/
private theorem two_pow_rpow_sub_eq {j L e : ℕ} (he : e < j + L) (s : ℝ) :
    ((2 : ℝ) ^ (j + L - 1 - e)) ^ s = ((2 : ℝ) ^ j) ^ s * 2 ^ (s * ((L : ℝ) - 1 - e)) := by
  have hcast : ((j + L - 1 - e : ℕ) : ℝ) = j + ((L : ℝ) - 1 - e) := by
    have h : j + L - 1 - e + (e + 1) = j + L := by omega
    have h' := congrArg (Nat.cast (R := ℝ)) h
    push_cast at h'
    linarith
  rw [← Real.rpow_natCast_mul zero_le_two, ← Real.rpow_natCast_mul zero_le_two, hcast,
    ← Real.rpow_add two_pos]
  ring_nf

/-- The `L²` multiplier `Bₖ` with the weighted symbol `2^{-ks} (1 + ‖ξ‖ ^ 2) ^ (s / 2) ψₖ`, the
piece of `J^s` at the scale `2^k` normalized by `2^{-ks}`. -/
private noncomputable def besselBlock (φ : ContDiffBump (0 : V)) (s : ℝ) (k : ℕ) :
    Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V) :=
  Lp.fourierMultiplierCLM F ((φ.memLp_besselLittlewoodPaley (-s) k).toLp _)

/-- **The Bessel potential of a block.** `J^s Δₖ f = 2^{ks} Bₖ f` for `f ∈ L²`. -/
private theorem besselPotential_littlewoodPaleyBlock (φ : ContDiffBump (0 : V)) (s : ℝ) (k : ℕ)
    (f : Lp F 2 (volume : Measure V)) :
    besselPotential V F s (littlewoodPaleyBlock F φ k (f : 𝓢'(V, F))) =
      ((((2 : ℝ) ^ k) ^ s : ℝ) : ℂ) • (besselBlock φ s k f : 𝓢'(V, F)) := by
  have hsym : (fun ξ ↦ (φ.besselLittlewoodPaley (-s) k ξ : ℂ)).HasTemperateGrowth :=
    ((φ.hasCompactSupport_besselLittlewoodPaley (-s) k).comp_left
      Complex.ofReal_zero).hasTemperateGrowth
      (Complex.ofRealCLM.contDiff.comp (φ.contDiff_besselLittlewoodPaley (-s) k))
  rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM, besselPotential,
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k) (by fun_prop)]
  have hfun : ((fun ξ ↦ (φ.inhomogeneousLittlewoodPaley k ξ : ℂ)) *
        fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) =
      ((((2 : ℝ) ^ k) ^ s : ℝ) : ℂ) • fun ξ ↦ (φ.besselLittlewoodPaley (-s) k ξ : ℂ) := by
    funext ξ
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    -- The dyadic weights cancel: `2^{ks} 2^{-ks} = 1`.
    have h2 : ((2 : ℝ) ^ k) ^ s * ((2 : ℝ) ^ k) ^ (-s) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    simp only [ContDiffBump.besselLittlewoodPaley_apply, neg_neg]
    linear_combination (-(φ.inhomogeneousLittlewoodPaley k ξ * (1 + ‖ξ‖ ^ 2) ^ (s / 2))) * h2
  rw [hfun, fourierMultiplierCLM_smul hsym, smul_apply,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq f hsym
      (φ.memLp_besselLittlewoodPaley (-s) k), besselBlock]

/-- **The pairing, sorted by shifts.** Writing `k = j + L - 1 - e`,
`⟪∑ⱼ ∑ₖ 2^{ks} Bₖ hⱼ, g⟫ = ∑ₑ 2^{(L - 1 - e) s} ∑ⱼ ⟪2^{js} hⱼ, B_{j + L - 1 - e} g⟫`. -/
private theorem inner_sum_sum_besselBlock_eq (φ : ContDiffBump (0 : V)) (s : ℝ) (L M : ℕ)
    (h : ℕ → Lp F 2 (volume : Measure V)) (t : Finset ℕ) (g : Lp F 2 (volume : Measure V)) :
    ⟪∑ j ∈ t, ∑ k ∈ Finset.Ico (j + 1 - M) (j + L),
        ((((2 : ℝ) ^ k) ^ s : ℝ) : ℂ) • besselBlock φ s k (h j), g⟫_ℂ =
      ∑ e ∈ Finset.range (L + M - 1), (2 ^ (s * ((L : ℝ) - 1 - e)) : ℝ) *
        ∑ j ∈ t.filter (e < · + L),
          ⟪((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) • h j, besselBlock φ s (j + L - 1 - e) g⟫_ℂ := by
  -- Each `Bₖ` is self-adjoint, since its symbol is real.
  have hadj (j k : ℕ) : ⟪besselBlock φ s k (h j), g⟫_ℂ = ⟪h j, besselBlock φ s k g⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, besselBlock,
      (Lp.isSelfAdjoint_fourierMultiplierCLM (Lp.star_eq_self_of_ae_eq_ofReal
        (φ.memLp_besselLittlewoodPaley (-s) k).coeFn_toLp)).adjoint_eq]
  simp only [sum_inner, inner_smul_left, Complex.conj_ofReal, hadj]
  simp only [sum_Ico_eq_sum_range_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with he
  · rw [two_pow_rpow_sub_eq he, Complex.ofReal_mul]
    ring
  · simp

/-- **The pairing bound.** By Cauchy–Schwarz for each shift `e`,
`|⟪∑ⱼ ∑ₖ 2^{ks} Bₖ hⱼ, g⟫|` is at most
`(∑ₑ 2^{(L - 1 - e) s}) ∫ (∑ⱼ ‖2^{js} hⱼ‖²)^{1/2} (∑ₖ ‖Bₖ g‖²)^{1/2}`. -/
private theorem enorm_inner_sum_sum_besselBlock_le (φ : ContDiffBump (0 : V)) (s : ℝ) (L M : ℕ)
    (h : ℕ → Lp F 2 (volume : Measure V)) (t : Finset ℕ) (g : Lp F 2 (volume : Measure V)) :
    ‖⟪∑ j ∈ t, ∑ k ∈ Finset.Ico (j + 1 - M) (j + L),
        ((((2 : ℝ) ^ k) ^ s : ℝ) : ℂ) • besselBlock φ s k (h j), g⟫_ℂ‖ₑ ≤
      (∑ e ∈ Finset.range (L + M - 1), ENNReal.ofReal (2 ^ (s * ((L : ℝ) - 1 - e)))) *
        ∫⁻ x, (∑ j ∈ t, ‖(((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) • h j) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) *
          (∑' k, ‖besselBlock φ s k g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
  rw [inner_sum_sum_besselBlock_eq, Finset.sum_mul]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  rw [eNorm_mul, eNorm_eq_nnNorm, Complex.nnNorm_real, ← eNorm_eq_nnNorm,
    Real.eNorm_of_nonneg (by positivity)]
  gcongr
  refine (enorm_sum_inner_le_lintegral_sum_enorm_sq_rpow_mul _
    (fun j ↦ besselBlock φ s (j + L - 1 - e) g) _).trans (lintegral_mono fun x ↦ ?_)
  gcongr
  · exact Finset.filter_subset _ t
  · -- The shifted indices are distinct, so their squares are part of the full sum.
    have hinj : Set.InjOn (fun j ↦ j + L - 1 - e) (t.filter (e < · + L)) :=
      fun j₁ hj₁ j₂ hj₂ hj ↦ by
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj₁ hj₂ hj
        omega
    rw [← Finset.sum_image (f := fun k ↦ ‖besselBlock φ s k g x‖ₑ ^ 2) hinj]
    exact sum_le_tsum _

/-- **The common duality bound.** Let `hⱼ`, `j ∈ t`, be `L²` functions whose Littlewood–Paley
blocks `Δₖ hⱼ` for the bump function `φ` vanish outside the windows `j + 1 - M ≤ k < j + L`. Then
`J^s ∑_{j ∈ t} hⱼ` is an `L²` function `g` with
`‖g‖_p ≤ (∑_{e < L + M - 1} 2^{(L - 1 - e) s}) C ‖(∑_{j ∈ t} 2^{2js} ‖hⱼ‖²)^{1/2}‖_p`,
where `C` depends only on `φ`, `s`, `p` and `F`. -/
private theorem exists_besselPotential_sum_eq_and_eLpNorm_le (φ : ContDiffBump (0 : V)) (s : ℝ)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ (L M : ℕ) (h : ℕ → Lp F 2 (volume : Measure V)) (t : Finset ℕ),
      (∀ j ∈ t, ∀ k ∉ Finset.Ico (j + 1 - M) (j + L),
        littlewoodPaleyBlock F φ k (h j : 𝓢'(V, F)) = 0) →
      ∃ g : Lp F 2 (volume : Measure V),
        besselPotential V F s (∑ j ∈ t, (h j : 𝓢'(V, F))) = g ∧
        eLpNorm g p volume ≤
          (∑ e ∈ Finset.range (L + M - 1), ENNReal.ofReal (2 ^ (s * ((L : ℝ) - 1 - e)))) * C *
            eLpNorm (fun x ↦ (∑ j ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖h j x‖ₑ) ^ 2) ^
              (2⁻¹ : ℝ)) p volume := by
  -- The conjugate exponent `q = (1 - p⁻¹)⁻¹` also lies in `(1, ∞)`.
  set q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' hp.le
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ (∞ : ℝ≥0∞) := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  -- The square function of the `Bₖ` is bounded on `L^q`.
  obtain ⟨C, hC⟩ :=
    φ.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_besselLittlewoodPaley_sq_rpow_le (F := F)
      (-s) hq hq_top
  refine ⟨C, fun L M h t hblock ↦ ⟨∑ j ∈ t, ∑ k ∈ Finset.Ico (j + 1 - M) (j + L),
    ((((2 : ℝ) ^ k) ^ s : ℝ) : ℂ) • besselBlock φ s k (h j), ?_, ?_⟩⟩
  · -- `J^s hⱼ = ∑ₖ J^s Δₖ hⱼ = ∑ₖ 2^{ks} Bₖ hⱼ`.
    simp only [map_sum, ← Lp.toTemperedDistributionCLM_apply (μ := volume) (p := 2), map_smul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Lp.toTemperedDistributionCLM_apply]
    rw [← sum_littlewoodPaleyBlock_eq_self φ _ (hblock j hj), map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ besselPotential_littlewoodPaleyBlock φ s k (h j)
  · refine (eLpNorm_le_mul_mul_eLpNorm_of_enorm_inner_le (𝕜 := ℂ) (q := q) _
      ((Finset.aemeasurable_fun_sum _ fun j _ ↦
        (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _)
      (fun g ↦ (AEMeasurable.tsum fun k ↦
        (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _)
      (fun g ↦ hC _ (fun k ↦ (φ.memLp_besselLittlewoodPaley (-s) k).coeFn_toLp) g)
      (enorm_inner_sum_sum_besselBlock_le φ s L M h t)).trans_eq
      (congrArg _ (eLpNorm_congr_ae ?_))
    -- `‖2^{js} hⱼ‖ = 2^{js} ‖hⱼ‖` almost everywhere.
    have hu (j : ℕ) : ∀ᵐ x ∂(volume : Measure V),
        ‖(((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) • h j) x‖ₑ =
          ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖h j x‖ₑ := by
      filter_upwards [Lp.coeFn_smul ((((2 : ℝ) ^ j) ^ s : ℝ) : ℂ) (h j)] with x hx
      rw [hx, Pi.smul_apply, eNorm_smul, eNorm_eq_nnNorm, Complex.nnNorm_real, ← eNorm_eq_nnNorm,
        Real.eNorm_of_nonneg (by positivity)]
    filter_upwards [ae_all_iff.2 hu] with x hx
    simp only [hx]

/-! ### Annuli and balls -/

/-- **Bessel-potential norms of series with spectra in dyadic annuli.** Let `s` be real,
`0 < a`, `b` real and `1 < p < ∞`. There is a constant `C` such that for every finite set `t` of
indices and all `L²` functions `hⱼ` whose Fourier transforms vanish outside the closed balls of
radii `2^j b`, and for `j ≥ 1` on the open balls of radii `2^j a`, the Bessel potential
`J^s ∑_{j ∈ t} hⱼ` is an `L²` function `g` with

`‖g‖_p ≤ C ‖(∑_{j ∈ t} 2^{2js} ‖hⱼ‖²)^{1/2}‖_p`. -/
theorem exists_besselPotential_sum_eq_and_eLpNorm_le_of_annulus (s : ℝ) {a : ℝ} (ha : 0 < a)
    (b : ℝ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ (h : ℕ → Lp F 2 (volume : Measure V)) (t : Finset ℕ),
      (∀ j ∈ t, IsVanishingOn (𝓕 (h j : 𝓢'(V, F)) : 𝓢'(V, F)) (closedBall 0 (2 ^ j * b))ᶜ) →
      (∀ j ∈ t, 0 < j → IsVanishingOn (𝓕 (h j : 𝓢'(V, F)) : 𝓢'(V, F)) (ball 0 (2 ^ j * a))) →
      ∃ g : Lp F 2 (volume : Measure V),
        besselPotential V F s (∑ j ∈ t, (h j : 𝓢'(V, F))) = g ∧
        eLpNorm g p volume ≤ C * eLpNorm (fun x ↦
          (∑ j ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖h j x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) p
            volume := by
  set φ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := exists_besselPotential_sum_eq_and_eLpNorm_le (F := F) φ s hp hp_top
  -- The blocks of `hⱼ` vanish outside a window `j - L < k < j + L`.
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus (F := F) φ ha b
  set K : ℝ≥0∞ := ∑ e ∈ Finset.range (L + L - 1), ENNReal.ofReal (2 ^ (s * ((L : ℝ) - 1 - e)))
  have hK : K ≠ ∞ := ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.ofReal_ne_top
  refine ⟨K.toNNReal * C, fun h t hb ha' ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := hC L L h t fun j hj k hk ↦ hL j k _ (hb j hj) (ha' j hj) (by
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
    omega)
  exact ⟨g, hg, hgn.trans_eq (by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hK])⟩

/-- **Bessel-potential norms of series with spectra in dyadic balls.** Let `0 < s`, `b` real and
`1 < p < ∞`. There is a constant `C` such that for every finite set `t` of indices and all `L²`
functions `hⱼ` whose Fourier transforms vanish outside the closed balls of radii `2^j b`, the
Bessel potential `J^s ∑_{j ∈ t} hⱼ` is an `L²` function `g` with

`‖g‖_p ≤ C ‖(∑_{j ∈ t} 2^{2js} ‖hⱼ‖²)^{1/2}‖_p`.

The positivity of `s` is needed: for `s = 0` and `b > 0`, the pieces `hⱼ = h₀` for `j < n`, with
`h₀` a fixed nonzero function whose spectrum lies in the ball of radius `b`, give
`‖∑_{j < n} hⱼ‖_p = n ‖h₀‖_p`, whereas their square function has `Lᵖ` norm `√n ‖h₀‖_p`. -/
theorem exists_besselPotential_sum_eq_and_eLpNorm_le_of_ball {s : ℝ} (hs : 0 < s) (b : ℝ)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ (h : ℕ → Lp F 2 (volume : Measure V)) (t : Finset ℕ),
      (∀ j ∈ t, IsVanishingOn (𝓕 (h j : 𝓢'(V, F)) : 𝓢'(V, F)) (closedBall 0 (2 ^ j * b))ᶜ) →
      ∃ g : Lp F 2 (volume : Measure V),
        besselPotential V F s (∑ j ∈ t, (h j : 𝓢'(V, F))) = g ∧
        eLpNorm g p volume ≤ C * eLpNorm (fun x ↦
          (∑ j ∈ t, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖h j x‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) p
            volume := by
  set φ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := exists_besselPotential_sum_eq_and_eLpNorm_le (F := F) φ s hp hp_top
  -- The blocks of `hⱼ` vanish from `k = j + L` on.
  obtain ⟨L, hL⟩ :=
    exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_closedBall (F := F) φ b
  -- The shifts `e` are unbounded, and their weights `2^{(L - 1 - e) s}` are summable.
  set r : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-s)) with hr_def
  have hr : r < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set K : ℝ≥0∞ := ENNReal.ofReal (2 ^ (s * ((L : ℝ) - 1))) * (1 - r)⁻¹
  have hK : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne')
  have hKM (M : ℕ) : ∑ e ∈ Finset.range (L + M - 1),
      ENNReal.ofReal (2 ^ (s * ((L : ℝ) - 1 - e))) ≤ K := by
    have hterm (e : ℕ) : ENNReal.ofReal (2 ^ (s * ((L : ℝ) - 1 - e))) =
        ENNReal.ofReal (2 ^ (s * ((L : ℝ) - 1))) * r ^ e := by
      rw [hr_def, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos]
      congr 2
      ring
    simp_rw [hterm]
    calc ∑ e ∈ Finset.range (L + M - 1), ENNReal.ofReal (2 ^ (s * ((L : ℝ) - 1))) * r ^ e
        ≤ ∑' e, ENNReal.ofReal (2 ^ (s * ((L : ℝ) - 1))) * r ^ e := sum_le_tsum _
      _ = K := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ⟨K.toNNReal * C, fun h t hb ↦ ?_⟩
  -- Taking `M > max t`, the windows are `0 ≤ k < j + L`.
  obtain ⟨g, hg, hgn⟩ := hC L (t.sup id + 1) h t fun j hj k hk ↦ hL j k _ (hb j hj) (by
    have hj' : j ≤ t.sup id := Finset.le_sup (f := id) hj
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
    omega)
  refine ⟨g, hg, hgn.trans ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hK]
  gcongr
  exact hKM _

end TauCeti
