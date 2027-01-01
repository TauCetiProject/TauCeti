/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.L2Multiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.WeakLimit
import TauCeti.Analysis.PDE.Strichartz.HomogeneousBesov
import TauCeti.Analysis.PDE.Strichartz.HomogeneousSobolev
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Order.Filter.AtTopBot.Interval

/-!
# Strichartz estimates for evolutions of homogeneous Besov and Sobolev classes

Let `T(b)`, `b ∈ β`, be `L²(V, F)` Fourier multipliers with bounded symbols `M(b)`, such as the
propagators of a dispersive equation at the times `b`. They act on the classes of `\dot B^σ_{2,1}`
and `\dot H^σ = \dot B^σ_{2,2}` modulo distributions with spectrum at the origin
(`TauCeti.HomogeneousBesovSpace.fourierMultiplierCLM`). Under the condition
`TauCeti.HomogeneousBesovSpace.RealizationCondition`, `σ < n / 2` in dimension `n`, or `σ = n / 2`
for `\dot B^σ_{2,1}`, each class is realised by one tempered distribution without low-frequency
part (`TauCeti.HomogeneousBesovSpace.realizationQuotientL`), so the evolution `T(b) x` of a class
`x` is a distribution. This file proves that the Strichartz estimates of the family on `L²` make it
a function: for a class `x`, the realisation of `T(b) x` is an `L^r` function `U(b)` for almost
every `b`, with

`‖U‖_{L^q_b L^r_x} ≤ C ‖x‖`.

The hypothesis is the one under which the dyadic series `∑ⱼ T(b) Pⱼ u` is known to converge in
`L^q_b L^r_x`: for `\dot B^σ_{2,1}`, the frequency-localized estimates
`‖T(·) Pⱼ f‖_{L^q_b L^r_x} ≤ C 2^{jσ} ‖f‖₂`, and for `\dot H^σ` the square-sum estimate
`‖T(·) f‖_{L^q_b L^r_x} ≤ C (∑ⱼ 2^{2jσ} ‖Pⱼ f‖₂²)^{1/2}`. If these hold for every `b`, and the
blocks evolve continuously in `L^r`, then the realisation is an `L^r` function for every `b`, which
depends continuously on `b`.

## The argument

The partial sums of the dyadic series over `(-N, N]` converge to the realisation of `T(b) x` in the
tempered distributions, since the blocks of `T(b) x` are `T(b) Pⱼ u`. Along a subsequence they
converge to `U(b)` in `L^r` for almost every `b`, and limits in `L^r` are limits of distributions
(`MeasureTheory.Lp.tendsto_toTemperedDistribution_of_tendsto_eLpNorm_sub`).

## Main declarations

* `TauCeti.HomogeneousBesovSpace.realizationQuotientL_fourierMultiplierCLM_mk_eq_of_tendsto`: a
  limit in `L^r` of partial sums `∑_{a < j ≤ c} T_m Pⱼ u` realises the image of the class of `u`.
* In the `ContDiffBump` namespace, for the bump function `φ` defining the blocks:
  `exists_realizationQuotientL_fourierMultiplierCLM_eq_and_eLpNorm_le` for data in
  `\dot B^σ_{2,1}` and, for data in `\dot H^σ`,
  `exists_realizationQuotientL_fourierMultiplierCLM_eq_and_eLpNorm_le_of_le_tsum_sq_rpow`.
* The versions at every `b`, with continuity:
  `exists_continuous_realizationQuotientL_fourierMultiplierCLM_eq_and_le` and
  `exists_continuous_realizationQuotientL_fourierMultiplierCLM_eq_and_le_of_le_tsum_sq_rpow`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.3.
-/

public section

noncomputable section

open Filter MeasureTheory Topology TemperedDistribution
open scoped ENNReal NNReal SchwartzMap

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace TauCeti.HomogeneousBesovSpace

variable {φ : ContDiffBump (0 : V)} {σ : ℝ} {b : ℝ≥0∞} [Fact (1 ≤ b)] {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **A limit of the dyadic series in `L^r` is the realisation.** If the partial sums
`∑_{a i < j ≤ c i} T_m Pⱼ u`, with `a i → -∞` and `c i → ∞`, converge in `L^r` to `U`, then `U`
realises the image of the class of `u` under the multiplier with symbol `m`. -/
theorem realizationQuotientL_fourierMultiplierCLM_mk_eq_of_tendsto
    (hσ : RealizationCondition V σ 2 b) {m : Lp ℂ ∞ (volume : Measure V)}
    {u : HomogeneousBesovSpace F φ σ 2 b} {U : Lp F r (volume : Measure V)} {ι : Type*}
    {l : Filter ι} [l.NeBot] {a c : ι → ℤ} (ha : Tendsto a l atBot) (hc : Tendsto c l atTop)
    (hU : Tendsto (fun i ↦ eLpNorm (⇑U -
      ⇑(∑ j ∈ Finset.Ioc (a i) (c i), Lp.fourierMultiplierCLM F m (u.block j))) r volume) l (𝓝 0)) :
    realizationQuotientL hσ (fourierMultiplierCLM F φ σ b m (.mk u)) = U := by
  obtain ⟨v, hv, hvb⟩ := exists_fourierMultiplierCLM_mk_eq_mk m u
  rw [hv, realizationQuotientL_mk]
  refine tendsto_nhds_unique ((tendsto_sum_realization hσ v).comp (ha.prodMk hc))
    ((Lp.tendsto_toTemperedDistribution_of_tendsto_eLpNorm_sub hU).congr fun i ↦ ?_)
  simp only [Function.comp_apply, Lp.toTemperedDistribution_sum, ← hvb, coe_block]

end TauCeti.HomogeneousBesovSpace

namespace ContDiffBump

open TauCeti TauCeti.HomogeneousBesovSpace

variable (φ : ContDiffBump (0 : V)) {σ : ℝ}

section MixedNorm

variable {β : Type*} {mβ : MeasurableSpace β} {ρ : Measure β} {q r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **Strichartz estimates for evolutions of classes in `\dot B^σ_{2,1}`.** Let `σ ≤ n / 2`, where
`n` is the dimension of `V`, and let the multipliers `T(b)` with symbols `M(b)` satisfy the
frequency-localized estimates `‖T(·) Pⱼ f‖_{L^q_b L^r_x} ≤ C 2^{jσ} ‖f‖₂`, with `1 ≤ q, r`. Then
there is `C'` such that for every class `x` of `\dot B^σ_{2,1}` the realisation of `T(b) x` is an
`L^r` function `U(b)` for almost every `b`, and `‖U‖_{L^q_b L^r_x} ≤ C' ‖x‖`. -/
theorem exists_realizationQuotientL_fourierMultiplierCLM_eq_and_eLpNorm_le (hq : 1 ≤ q)
    (hσ : RealizationCondition V σ 2 1) (M : β → Lp ℂ ∞ (volume : Measure V))
    (hM : ∀ x, AEStronglyMeasurable (fun b ↦ Lp.fourierMultiplierCLM F (M b) x) ρ)
    (hloc : ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure V)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ f : Lp F 2 (volume : Measure V),
        eLpNorm (fun b ↦ eLpNorm (Lp.fourierMultiplierCLM F (M b) (Lp.fourierMultiplierCLM F m f))
          r volume) q ρ ≤ C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * ‖f‖ₑ) :
    ∃ C : ℝ≥0, ∀ x : SeparationQuotient (HomogeneousBesovSpace F φ σ 2 1),
      ∃ U : β → Lp F r (volume : Measure V),
        (∀ᵐ b ∂ρ, realizationQuotientL hσ (fourierMultiplierCLM F φ σ 1 (M b) x) = U b) ∧
        eLpNorm (fun b ↦ ‖U b‖ₑ) q ρ ≤ C * ‖x‖ₑ := by
  obtain ⟨C, hC⟩ := φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block hq σ
    (fun b ↦ Lp.fourierMultiplierCLM F (M b)) hM hloc
  refine ⟨C, SeparationQuotient.surjective_mk.forall.2 fun u ↦ ?_⟩
  obtain ⟨U, hU, -, hle⟩ := hC u
  refine ⟨U, hU.mono fun b hb ↦ realizationQuotientL_fourierMultiplierCLM_mk_eq_of_tendsto hσ
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
      (hb.comp (Finset.tendsto_Ioc_neg (R := ℤ))), ?_⟩
  rwa [← ofReal_norm, SeparationQuotient.norm_mk, ofReal_norm]

/-- **Strichartz estimates for evolutions of classes in `\dot H^σ`.** Let `σ < n / 2`, where `n` is
the dimension of `V`, and let the multipliers `T(b)` with symbols `M(b)` satisfy the square-sum
estimate `‖T(·) f‖_{L^q_b L^r_x} ≤ C (∑ⱼ 2^{2jσ} ‖Pⱼ f‖₂²)^{1/2}` on `L²`, with `1 ≤ q, r`. Then
there is `C'` such that for every class `x` of `\dot H^σ = \dot B^σ_{2,2}` the realisation of
`T(b) x` is an `L^r` function `U(b)` for almost every `b`, and `‖U‖_{L^q_b L^r_x} ≤ C' ‖x‖`. -/
theorem exists_realizationQuotientL_fourierMultiplierCLM_eq_and_eLpNorm_le_of_le_tsum_sq_rpow
    (hq : 1 ≤ q) (hσ : RealizationCondition V σ 2 2) (M : β → Lp ℂ ∞ (volume : Measure V))
    (hM : ∀ x, AEStronglyMeasurable (fun b ↦ Lp.fourierMultiplierCLM F (M b) x) ρ)
    (hsq : ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure V),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp F 2 (volume : Measure V),
        eLpNorm (fun b ↦ eLpNorm (Lp.fourierMultiplierCLM F (M b) f) r volume) q ρ ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) :
    ∃ C : ℝ≥0, ∀ x : SeparationQuotient (HomogeneousBesovSpace F φ σ 2 2),
      ∃ U : β → Lp F r (volume : Measure V),
        (∀ᵐ b ∂ρ, realizationQuotientL hσ (fourierMultiplierCLM F φ σ 2 (M b) x) = U b) ∧
        eLpNorm (fun b ↦ ‖U b‖ₑ) q ρ ≤ C * ‖x‖ₑ := by
  obtain ⟨C, hC⟩ := φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow hq σ
    (fun b ↦ Lp.fourierMultiplierCLM F (M b)) hM hsq
  refine ⟨C, SeparationQuotient.surjective_mk.forall.2 fun u ↦ ?_⟩
  obtain ⟨U, hU, hle, -⟩ := hC u
  refine ⟨U, ?_, by rwa [← ofReal_norm, SeparationQuotient.norm_mk, ofReal_norm]⟩
  -- The partial sums over `(-N, N]` converge for almost every `b` along a sequence of `N`.
  obtain ⟨N, hN, hae⟩ := exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm
    (zero_lt_one.trans_le hq).ne' (hU.comp (Finset.tendsto_Ioc_neg (R := ℤ)))
  have hN' : Tendsto (fun k ↦ (N k : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  exact hae.mono fun b hb ↦ realizationQuotientL_fourierMultiplierCLM_mk_eq_of_tendsto hσ
    (tendsto_neg_atTop_atBot.comp hN') hN' hb

end MixedNorm

section Continuous

variable {ι : Type*} [TopologicalSpace ι] {r : ℝ≥0∞} [Fact (1 ≤ r)]

omit [TopologicalSpace ι] in
/-- If the dyadic series `∑ⱼ T(i) Pⱼ u` converges to `U(i)` in `L^r` uniformly in `i`, then `U(i)`
realises the image of the class of `u` under `T(i)` for every `i`. -/
private theorem realizationQuotientL_eq_of_tendsto_iSup {b : ℝ≥0∞} [Fact (1 ≤ b)]
    (hσ : RealizationCondition V σ 2 b) (M : ι → Lp ℂ ∞ (volume : Measure V))
    {u : HomogeneousBesovSpace F φ σ 2 b} {U : ι → Lp F r (volume : Measure V)}
    (hU : Tendsto (fun s : Finset ℤ ↦ ⨆ i, eLpNorm
      (⇑(U i) - ⇑(∑ j ∈ s, Lp.fourierMultiplierCLM F (M i) (u.block j))) r volume) atTop (𝓝 0))
    (i : ι) : realizationQuotientL hσ (fourierMultiplierCLM F φ σ b (M i) (.mk u)) = U i :=
  realizationQuotientL_fourierMultiplierCLM_mk_eq_of_tendsto hσ
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hU.comp (Finset.tendsto_Ioc_neg (R := ℤ))) (fun _ ↦ zero_le) fun N ↦
        le_iSup (fun i ↦ eLpNorm (⇑(U i) -
          ⇑(∑ j ∈ Finset.Ioc (-N : ℤ) N, Lp.fourierMultiplierCLM F (M i) (u.block j))) r volume) i)

/-- **Continuous evolutions of classes in `\dot B^σ_{2,1}`.** Let `σ ≤ n / 2`, where `n` is the
dimension of `V`, and let the multipliers `T(i)` with symbols `M(i)` satisfy
`‖T(i) Pⱼ f‖_r ≤ C 2^{jσ} ‖f‖₂` for every `i`, with `i ↦ T(i) Pⱼ f` continuous for the `L^r`
distance. Then there is `C'` such that for every class `x` of `\dot B^σ_{2,1}` the realisation of
`T(i) x` is an `L^r` function `U(i)` for every `i`, continuous in `i`, and `‖U(i)‖_r ≤ C' ‖x‖`. -/
theorem exists_continuous_realizationQuotientL_fourierMultiplierCLM_eq_and_le
    (hσ : RealizationCondition V σ 2 1) (M : ι → Lp ℂ ∞ (volume : Measure V))
    (hloc : ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure V)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
        ∀ (i : ι) (f : Lp F 2 (volume : Measure V)),
          eLpNorm (Lp.fourierMultiplierCLM F (M i) (Lp.fourierMultiplierCLM F m f)) r volume ≤
            C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * ‖f‖ₑ)
    (hcont : ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure V)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
        ∀ (f : Lp F 2 (volume : Measure V)) (i₀ : ι), Tendsto (fun i ↦ eLpNorm
          (⇑(Lp.fourierMultiplierCLM F (M i) (Lp.fourierMultiplierCLM F m f)) -
            ⇑(Lp.fourierMultiplierCLM F (M i₀) (Lp.fourierMultiplierCLM F m f))) r volume)
          (𝓝 i₀) (𝓝 0)) :
    ∃ C : ℝ≥0, ∀ x : SeparationQuotient (HomogeneousBesovSpace F φ σ 2 1),
      ∃ U : ι → Lp F r (volume : Measure V), Continuous U ∧
        (∀ i, realizationQuotientL hσ (fourierMultiplierCLM F φ σ 1 (M i) x) = U i) ∧
        ∀ i, ‖U i‖ₑ ≤ C * ‖x‖ₑ := by
  obtain ⟨C, hC⟩ := φ.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block σ
    (fun i ↦ Lp.fourierMultiplierCLM F (M i)) hloc hcont
  refine ⟨C, SeparationQuotient.surjective_mk.forall.2 fun u ↦ ?_⟩
  obtain ⟨U, hU, hlim, hle⟩ := hC u
  refine ⟨U, hU, φ.realizationQuotientL_eq_of_tendsto_iSup hσ M hlim, ?_⟩
  rwa [← ofReal_norm (SeparationQuotient.mk u), SeparationQuotient.norm_mk, ofReal_norm]

/-- **Continuous evolutions of classes in `\dot H^σ`.** Let `σ < n / 2`, where `n` is the dimension
of `V`, and let the multipliers `T(i)` with symbols `M(i)` satisfy
`‖T(i) f‖_r ≤ C (∑ⱼ 2^{2jσ} ‖Pⱼ f‖₂²)^{1/2}` on `L²` for every `i`, with `i ↦ T(i) Pⱼ f` continuous
for the `L^r` distance. Then there is `C'` such that for every class `x` of
`\dot H^σ = \dot B^σ_{2,2}` the realisation of `T(i) x` is an `L^r` function `U(i)` for every `i`,
continuous in `i`, and `‖U(i)‖_r ≤ C' ‖x‖`. -/
theorem exists_continuous_realizationQuotientL_fourierMultiplierCLM_eq_and_le_of_le_tsum_sq_rpow
    (hσ : RealizationCondition V σ 2 2) (M : ι → Lp ℂ ∞ (volume : Measure V))
    (hsq : ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure V),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ (i : ι) (f : Lp F 2 (volume : Measure V)),
        eLpNorm (Lp.fourierMultiplierCLM F (M i) f) r volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
    (hcont : ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure V)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
        ∀ (f : Lp F 2 (volume : Measure V)) (i₀ : ι), Tendsto (fun i ↦ eLpNorm
          (⇑(Lp.fourierMultiplierCLM F (M i) (Lp.fourierMultiplierCLM F m f)) -
            ⇑(Lp.fourierMultiplierCLM F (M i₀) (Lp.fourierMultiplierCLM F m f))) r volume)
          (𝓝 i₀) (𝓝 0)) :
    ∃ C : ℝ≥0, ∀ x : SeparationQuotient (HomogeneousBesovSpace F φ σ 2 2),
      ∃ U : ι → Lp F r (volume : Measure V), Continuous U ∧
        (∀ i, realizationQuotientL hσ (fourierMultiplierCLM F φ σ 2 (M i) x) = U i) ∧
        ∀ i, ‖U i‖ₑ ≤ C * ‖x‖ₑ := by
  obtain ⟨C, hC⟩ :=
    φ.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow σ
      (fun i ↦ Lp.fourierMultiplierCLM F (M i)) hsq hcont
  refine ⟨C, SeparationQuotient.surjective_mk.forall.2 fun u ↦ ?_⟩
  obtain ⟨U, hU, hlim, hle⟩ := hC u
  refine ⟨U, hU, φ.realizationQuotientL_eq_of_tendsto_iSup hσ M hlim, ?_⟩
  rwa [← ofReal_norm (SeparationQuotient.mk u), SeparationQuotient.norm_mk, ofReal_norm]

end Continuous

end ContDiffBump
