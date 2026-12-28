/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.Fourier.Multiplier.L2
import TauCeti.Analysis.Fourier.Multiplier.OperatorNorm
import TauCeti.Analysis.Fourier.Multiplier.TemperedDistribution

/-!
# The Mihlin–Hörmander operator on `Lᵖ` for symbols singular at the origin

Let `V` be a real inner product space of finite dimension `n ≥ 1`, let `F` be a complex Hilbert
space and let `1 < p < ∞`. Let `m : V → ℂ` be of class `C^N` away from the origin, `2N > n`, and
satisfy Mihlin's condition `‖D^k m ξ‖ ≤ A / ‖ξ‖ ^ k` for `k ≤ N` and `ξ ≠ 0`. The symbol may be
discontinuous at the origin, as `sign ξ` and the symbols `-i ξⱼ / ‖ξ‖` of the Riesz transforms are,
and then `m • 𝓕 f` is not defined for a general tempered distribution `f`. The estimate
`TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le`, that is
`‖T_m f‖_p ≤ C A ‖f‖_p`, concerns the multiplier `T_m` on `L²(V; F)`, for `f ∈ L² ∩ Lᵖ`. This file
constructs the operator on all of `Lᵖ(V; F)` and describes it on every `f ∈ Lᵖ(V; F)`, including
`p > 2`, where the Fourier transform of `f` need not be a function.

* The symbol `m • id_F` has the multiplier bound `C A` on `Lᵖ(V; F)`
  (`TauCeti.exists_fourierMultiplierBound_smul_id_of_norm_iteratedFDeriv_le`). So the results on
  `TauCeti.FourierMultiplierBound` apply to it, such as those on duality, products of symbols and
  transference to the torus.
* The multiplier on tempered distributions maps every `f ∈ Lᵖ(V; F)` to an `Lᵖ` function `g` with
  `‖g‖_p ≤ C A ‖f‖_p`; this has content for symbols of temperate growth
  (`TauCeti.exists_fourierMultiplierCLM_eq_and_norm_le_of_norm_iteratedFDeriv_le`).
* There is a bounded operator `T` on `Lᵖ(V; F)` with `‖T‖ ≤ C A` and `T (𝓕⁻ a) = 𝓕⁻ (m a)` for every
  integrable `a` with `𝓕⁻ a ∈ Lᵖ`. It is the only bounded operator with this property, and it agrees
  with `T_m` on `L² ∩ Lᵖ`
  (`TauCeti.exists_continuousLinearMap_fourierInv_of_norm_iteratedFDeriv_le`).
* If `m` is smooth away from the origin, then for each `f ∈ Lᵖ(V; F)` there is exactly one
  `g ∈ Lᵖ(V; F)` with `𝓕 g = m • 𝓕 f` on `V \ {0}`, in the sense that
  `𝓕⁻ (σ • 𝓕 g) = 𝓕⁻ (σ m • 𝓕 f)` as tempered distributions for every test function `σ` supported
  away from the origin, and `‖g‖_p ≤ C A ‖f‖_p`
  (`TauCeti.exists_forall_fourierMultiplierCLM_eq_iff_of_norm_iteratedFDeriv_le`).

The last three results, apart from the agreement with `T_m`, hold for every scalar symbol with a
multiplier bound on a Banach space
(`TauCeti.FourierMultiplierBound.exists_fourierMultiplierCLM_eq_and_norm_le`,
`TauCeti.FourierMultiplierBound.exists_continuousLinearMap` and
`TauCeti.FourierMultiplierBound.exists_forall_fourierMultiplierCLM_eq_iff`). The agreement with
`T_m` on `L² ∩ Lᵖ` holds when the values lie in a complex Hilbert space
(`ContinuousLinearMap.apply_toLp_ae_eq_fourierMultiplierCLM_of_fourier`). Here these results are
specialized to the Mihlin–Hörmander bound.

The constant `C` depends only on `V`, `F`, `N` and `p`. Symbols that are homogeneous of degree `0`
satisfy Mihlin's condition, so they have a multiplier bound on `Lᵖ(V; F)`
(`TauCeti.exists_fourierMultiplierBound_smul_id_of_smul_eq`).

The class `TauCeti.MihlinBound` is a different one: it is meant for operator-valued symbols between
Banach spaces, and controls mixed coordinate derivatives up to the order `n` by Rademacher bounds.
Here the symbol is scalar, the values are in a Hilbert space, and `⌊n / 2⌋ + 1` derivatives suffice.

## References

* L. Hörmander, *Estimates for translation invariant operators in Lᵖ spaces*, Acta Math. **104**
  (1960), 93–140.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Theorem 6.2.7.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter IV, §3.
-/

public section

noncomputable section

open MeasureTheory Module TemperedDistribution
open scoped ENNReal NNReal FourierTransform SchwartzMap ContDiff

namespace TauCeti

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **The Mihlin–Hörmander theorem as a multiplier bound.** Let `V` be a real inner product space of
finite dimension `n ≥ 1`, let `2N > n` and `1 < p < ∞`. There is a constant `C` such that for every
symbol `m : V → ℂ` of class `C^N` away from the origin with

`‖D^k m ξ‖ ≤ A / ‖ξ‖ ^ k` for every `k ≤ N` and every `ξ ≠ 0`,

the operator-valued symbol `m • id_F` has Fourier multiplier bound `C A` on `Lᵖ(V; F)`, for a
complex Hilbert space `F`. -/
theorem exists_fourierMultiplierBound_smul_id_of_norm_iteratedFDeriv_le [Nontrivial V] {N : ℕ}
    (hN : finrank ℝ V < 2 * N) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ F) (C * A) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le (F := F) hN hp hp_top
  refine ⟨C, fun {m} hm {A} hmA ↦ ?_⟩
  have hmem : MemLp m (∞ : ℝ≥0∞) volume := by
    refine memLp_top_of_bound
      (measurable_of_continuousOn_compl_singleton 0 hm.continuousOn).aestronglyMeasurable A ?_
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    simpa using hmA 0 (Nat.zero_le _) ξ hξ
  refine ((fourierMultiplierBound_smul_id_iff hp_top (hmem.toLp m) (C * A)).2 fun f _ ↦ ?_).congr ?_
  · simpa only [ENNReal.coe_mul] using hC hm hmA (hmem.toLp m) hmem.coeFn_toLp f
  · filter_upwards [hmem.coeFn_toLp] with ξ hξ
    rw [hξ]

/-- **The Mihlin–Hörmander multiplier theorem on `Lᵖ`.** Let `V` be a real inner product space of
finite dimension `n ≥ 1`, let `2N > n` and `1 < p < ∞`. There is a constant `C` such that for
every symbol `m` satisfying Mihlin's condition of order `N` with constant `A`,

`‖D^k m ξ‖ ≤ A / ‖ξ‖ ^ k` for every `k ≤ N` and every `ξ ≠ 0`,

the Fourier multiplier `𝓕⁻ (m • 𝓕 f)` of the tempered distribution of any `f ∈ Lᵖ(V, F)` is an
`Lᵖ` function `g` with `‖g‖_p ≤ C A ‖f‖_p`.

Temperate growth of `m` is not assumed: without it the multiplier on tempered distributions is the
junk value `0` (`TemperedDistribution.fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth`), so
the statement has content only for symbols of temperate growth. -/
theorem exists_fourierMultiplierCLM_eq_and_norm_le_of_norm_iteratedFDeriv_le [Nontrivial V]
    {N : ℕ} (hN : finrank ℝ V < 2 * N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ} {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ f : Lp F p (volume : Measure V), ∃ g : Lp F p (volume : Measure V),
        TemperedDistribution.fourierMultiplierCLM F m (f : 𝓢'(V, F)) = g ∧
          ‖g‖ ≤ C * A * ‖f‖ := by
  obtain ⟨C, hC⟩ :=
    exists_fourierMultiplierBound_smul_id_of_norm_iteratedFDeriv_le (F := F) hN hp hp_top
  refine ⟨C, fun {m} {A} hmA f ↦ ?_⟩
  by_cases hm : m.HasTemperateGrowth
  · simpa only [NNReal.coe_mul] using
      (hC (hm.1.of_le (mod_cast le_top)).contDiffOn hmA).exists_fourierMultiplierCLM_eq_and_norm_le
        hp_top f
  · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
    rw [fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth hm, zero_apply]
    exact (map_zero (Lp.toTemperedDistributionCLM F volume p)).symm

/-- **The Mihlin–Hörmander operator on `Lᵖ`.** Let `V` be a real inner product space of finite
dimension `n ≥ 1`, let `2N > n` and `1 < p < ∞`. There is a constant `C` such that for every symbol
`m : V → ℂ` of class `C^N` away from the origin satisfying Mihlin's condition of order `N` with
constant `A`, there is a bounded operator `T` on `Lᵖ(V; F)` with `‖T‖ ≤ C A` and the following
properties.

* `T (𝓕⁻ a) = 𝓕⁻ (m a)` for every integrable `a` with `𝓕⁻ a ∈ Lᵖ`.
* `T f = T_m f` for every `f ∈ L² ∩ Lᵖ`, where `T_m` is the Fourier multiplier on `L²`, whose symbol
  is any element of `L^∞` almost everywhere equal to `m`.
* `T` is the only bounded operator on `Lᵖ(V; F)` with the first property. -/
theorem exists_continuousLinearMap_fourierInv_of_norm_iteratedFDeriv_le [Nontrivial V] {N : ℕ}
    (hN : finrank ℝ V < 2 * N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∃ T : Lp F p (volume : Measure V) →L[ℂ] Lp F p (volume : Measure V), ‖T‖ ≤ C * A ∧
        (∀ (a : V → F) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
          T (hap.toLp (𝓕⁻ a)) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ • a ξ)) ∧
        (∀ m' : Lp ℂ ∞ (volume : Measure V), m' =ᵐ[volume] m →
          ∀ (f : Lp F 2 (volume : Measure V)) (hf : MemLp f p volume),
            T (hf.toLp f) =ᵐ[volume] Lp.fourierMultiplierCLM F m' f) ∧
        ∀ S : Lp F p (volume : Measure V) →L[ℂ] Lp F p (volume : Measure V),
          (∀ (a : V → F) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
            S (hap.toLp (𝓕⁻ a)) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ • a ξ)) → S = T := by
  obtain ⟨C, hC⟩ :=
    exists_fourierMultiplierBound_smul_id_of_norm_iteratedFDeriv_le (F := F) hN hp hp_top
  refine ⟨C, fun {m} hm {A} hmA ↦ ?_⟩
  obtain ⟨T, hTC, hT, huniq⟩ := (hC hm hmA).exists_continuousLinearMap hp_top
  refine ⟨T, by simpa only [NNReal.coe_mul] using hTC, hT, fun m' hm' f hf ↦ ?_, huniq⟩
  refine T.apply_toLp_ae_eq_fourierMultiplierCLM_of_fourier hp_top (fun a ha hap ↦ ?_) hf
  refine (hT a ha hap).trans (.of_forall (Real.fourierInv_congr_ae ?_))
  filter_upwards [hm'] with ξ hξ
  simp only [hξ, smul_apply, ContinuousLinearMap.id_apply]

/-- **The Mihlin–Hörmander theorem through tempered distributions.** Let `V` be a real inner product
space of finite dimension `n ≥ 1`, let `2N > n` and `1 < p < ∞`. There is a constant `C` with the
following property. Let `m : V → ℂ` be smooth away from the origin and satisfy Mihlin's condition of
order `N` with constant `A`; no condition is imposed at the origin. Then for every `f ∈ Lᵖ(V; F)`
there is a `g ∈ Lᵖ(V; F)` with `‖g‖_p ≤ C A ‖f‖_p` which is the unique solution in `Lᵖ(V; F)` of
`𝓕 g = m • 𝓕 f` on `V \ {0}`: an element `g'` of `Lᵖ(V; F)` satisfies

`𝓕⁻ (σ • 𝓕 g') = 𝓕⁻ (σ m • 𝓕 f)` for every test function `σ` supported away from the origin

if and only if `g' = g`. Both sides are Mathlib's Fourier multipliers on tempered distributions, and
`σ m` is a test function. -/
theorem exists_forall_fourierMultiplierCLM_eq_iff_of_norm_iteratedFDeriv_le [Nontrivial V] {N : ℕ}
    (hN : finrank ℝ V < 2 * N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ}, ContDiffOn ℝ ∞ m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ f : Lp F p (volume : Measure V), ∃ g : Lp F p (volume : Measure V),
        ‖g‖ ≤ C * A * ‖f‖ ∧ ∀ g' : Lp F p (volume : Measure V),
          (∀ σ : V → ℂ, ContDiff ℝ ∞ σ → HasCompactSupport σ → 0 ∉ tsupport σ →
            fourierMultiplierCLM F σ (g' : 𝓢'(V, F)) =
              fourierMultiplierCLM F (fun ξ ↦ σ ξ * m ξ) (f : 𝓢'(V, F))) ↔ g' = g := by
  obtain ⟨C, hC⟩ :=
    exists_fourierMultiplierBound_smul_id_of_norm_iteratedFDeriv_le (F := F) hN hp hp_top
  refine ⟨C, fun {m} hm {A} hmA f ↦ ?_⟩
  simpa only [NNReal.coe_mul] using
    (hC (hm.of_le (mod_cast le_top)) hmA).exists_forall_fourierMultiplierCLM_eq_iff hp_top hm f

/-- **Homogeneous symbols of degree zero are `Lᵖ` multipliers.** Let `m : V → ℂ` be of class `C^N`
away from the origin, `2N > dim V`, and homogeneous of degree `0`, that is `m (t • ξ) = m ξ` for
`t > 0`. Then `m • id_F` has a Fourier multiplier bound on `Lᵖ(V; F)` for every `1 < p < ∞`. The
symbols of the Riesz transforms, and in dimension one every function constant on each half-line, are
of this kind. -/
theorem exists_fourierMultiplierBound_smul_id_of_smul_eq {N : ℕ}
    (hN : finrank ℝ V < 2 * N) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {m : V → ℂ}
    (hm : ContDiffOn ℝ N m {0}ᶜ) (hhom : ∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ) :
    ∃ C : ℝ≥0, FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ F) C := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- On the zero space every symbol is constant.
    have hconst : m = fun _ ↦ m 0 := funext fun ξ ↦ congrArg m (Subsingleton.elim ξ 0)
    rw [hconst]
    exact ⟨_, (m 0 • ContinuousLinearMap.id ℂ F).fourierMultiplierBound_const⟩
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq hm hhom
  obtain ⟨C, hC⟩ :=
    exists_fourierMultiplierBound_smul_id_of_norm_iteratedFDeriv_le (F := F) hN hp hp_top
  exact ⟨C * A, hC hm hA⟩

end TauCeti
