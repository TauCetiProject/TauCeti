/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley.HomogeneousDyadicPartition
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.MixedNorm

/-!
# Comparison of homogeneous dyadic partitions in mixed norms

Let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic partition
(`TauCeti.IsHomogeneousDyadicPartition`) and `ψ'ⱼ` a smooth homogeneous dyadic family
(`TauCeti.IsHomogeneousDyadicFamily`), for instance another partition, of a finite-dimensional real
inner product space `E`, and let `Pⱼ` and `P'ⱼ` be the Fourier multipliers on `L²(E)` with the
symbols `ψⱼ` and `ψ'ⱼ`. This file bounds the mixed norms `L^p_a L^r_x` of the blocks `P'ⱼ x` of a
family `x : α → L²(E)` by those of the blocks `Pⱼ x`, for `1 ≤ p, r ≤ ∞`. Neither side is assumed
finite.

* The blocks `P'ⱼ` are bounded in `L^r` uniformly in `j`, since their kernels are bounded in `L¹`.
* The blocks `P'ⱼ` only see nearby blocks `Pₖ`: `P'ⱼ f = ∑_{j - L ≤ k < j + L} P'ⱼ Pₖ f`.

So `‖P'ⱼ x‖_{L^p_a L^r_x} ≤ K ∑_{j - L ≤ k < j + L} ‖Pₖ x‖_{L^p_a L^r_x}`, and therefore, for every
`σ` and `1 ≤ b < ∞`,

`(∑ⱼ (2^{jσ} ‖P'ⱼ x‖_{L^p_a L^r_x})^b)^{1/b} ≤ C (∑ⱼ (2^{jσ} ‖Pⱼ x‖_{L^p_a L^r_x})^b)^{1/b}`.

An estimate with such a dyadic sum on the right, proved for one partition, thus holds for every
partition. In the theory of Strichartz estimates the parameter `a` is the time and the sums are
those of the blocks of the forcing.

## Main declarations

* `TauCeti.IsHomogeneousDyadicFamily.exists_eLpNorm_fourierMultiplierCLM_le`: the uniform `L^r`
  bound of the blocks of `L²` functions.
* `TauCeti.IsHomogeneousDyadicPartition.exists_fourierMultiplierCLM_apply_eq_sum_Ico`: the blocks of
  a family as finite sums over the blocks of a partition, on `L²`.
* `TauCeti.IsHomogeneousDyadicPartition.exists_eLpNorm_eLpNorm_fourierMultiplierCLM_le_sum_Ico`: the
  mixed norm of a block for a family is at most a window sum of those for a partition.
* `TauCeti.IsHomogeneousDyadicPartition.exists_tsum_eLpNorm_eLpNorm_fourierMultiplierCLM_le` and
  `TauCeti.IsHomogeneousDyadicPartition.exists_tsum_eNorm_fourierMultiplierCLM_le`: the comparison
  of the dyadic sums, in mixed norms and for the `L²` norms of a single function.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.3.
-/

public section

open FourierTransform MeasureTheory
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {ψ ψ' : ℤ → E → ℝ}

/-- **The blocks of a homogeneous dyadic family are bounded in `L^r` on `L²` functions**, uniformly
in `j ∈ ℤ` and `1 ≤ r ≤ ∞`: `‖Pⱼ f‖_r ≤ C ‖f‖_r` for every `f ∈ L²`, where `Pⱼ` is the `L²` Fourier
multiplier with any symbol in `L^∞` almost everywhere equal to `ψⱼ`. Neither side is assumed
finite. -/
theorem IsHomogeneousDyadicFamily.exists_eLpNorm_fourierMultiplierCLM_le
    (hψ : IsHomogeneousDyadicFamily ψ) :
    ∃ C : ℝ≥0, ∀ {j : ℤ} {m : Lp ℂ ∞ (volume : Measure E)},
      m =ᵐ[volume] (fun ξ ↦ (ψ j ξ : ℂ)) →
      ∀ (f : Lp F 2 (volume : Measure E)) {r : ℝ≥0∞}, 1 ≤ r →
        eLpNorm (Lp.fourierMultiplierCLM F m f) r volume ≤ C * eLpNorm f r volume := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_le
  refine ⟨C.toNNReal, fun {j m} hm f r hr ↦ ?_⟩
  -- The symbol `ψⱼ` is a Schwartz function.
  set s : 𝓢(E, ℂ) := ((hψ.hasCompactSupport j).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hψ.contDiff j))
  have hs : ⇑s = fun ξ ↦ (ψ j ξ : ℂ) := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hms : m = s.toLp ∞ := Lp.ext <| hm.trans <| by
    filter_upwards [s.coeFn_toLp ENNReal.top_ne_zero volume] with ξ h
    rw [h, hs]
  rw [hms]
  grw [s.eLpNorm_fourierMultiplierCLM_toLp_le f hr]
  gcongr
  have hint : Integrable (𝓕⁻ (s : E → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ s).integrable
  rw [eLpNorm_one_eq_lintegral_eNorm hint.1, ← ofReal_integral_norm_eq_lintegral_eNorm hint, hs]
  exact ENNReal.ofReal_le_ofReal (hC j)

namespace IsHomogeneousDyadicPartition

/-- **The blocks of a homogeneous dyadic partition and of a homogeneous dyadic family interact only
at nearby indices**, on `L²`: there is `L` with `P'ⱼ f = ∑_{j - L ≤ k < j + L} P'ⱼ Pₖ f` for every
`j ∈ ℤ` and `f ∈ L²`, where `Pⱼ` and `P'ⱼ` are the `L²` Fourier multipliers with any symbols in
`L^∞` almost everywhere equal to `ψⱼ` and `ψ'ⱼ`. -/
theorem exists_fourierMultiplierCLM_apply_eq_sum_Ico (hψ : IsHomogeneousDyadicPartition ψ)
    (hψ' : IsHomogeneousDyadicFamily ψ') :
    ∃ L : ℕ, ∀ {m m' : ℤ → Lp ℂ ∞ (volume : Measure E)},
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) → (∀ j, m' j =ᵐ[volume] fun ξ ↦ (ψ' j ξ : ℂ)) →
      ∀ (j : ℤ) (f : Lp F 2 (volume : Measure E)),
        Lp.fourierMultiplierCLM F (m' j) f = ∑ k ∈ Finset.Ico (j - L) (j + L),
          Lp.fourierMultiplierCLM F (m' j) (Lp.fourierMultiplierCLM F (m k) f) := by
  obtain ⟨L, hL⟩ := hψ'.exists_eq_sum_Ico_mul hψ
  refine ⟨L, fun {m m'} hm hm' j f ↦ ?_⟩
  simp_rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  rw [← Finset.sum_apply, ← FunLike.coe_sum, ← Lp.fourierMultiplierCLM_sum]
  congr 2
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_finsetSum (Finset.Ico (j - L) (j + L))
      fun k ↦ (m' j • m k : Lp ℂ ∞ (volume : Measure E)), hm' j, ae_all_iff.2 hm,
    ae_all_iff.2 fun k ↦ Lp.coeFn_lpSMul (r := ∞) (m' j) (m k)] with ξ h₁ h₂ h₃ h₄
  rw [h₁, Finset.sum_apply, h₂]
  simp_rw [h₄, Pi.smul_apply', h₂, h₃, smul_eq_mul]
  exact_mod_cast hL j ξ

/-- **Comparison of blocks in mixed norms.** The mixed norm of the `j`-th block for a homogeneous
dyadic family `ψ'` is controlled by those of the nearby blocks for a homogeneous dyadic partition
`ψ`: there are `L` and `K`, depending only on `ψ` and `ψ'`, with
`‖P'ⱼ x‖_{L^p_a L^r_x} ≤ K ∑_{j - L ≤ k < j + L} ‖Pₖ x‖_{L^p_a L^r_x}` for all `1 ≤ p, r ≤ ∞` and
every almost everywhere strongly measurable `x : α → L²`. -/
theorem exists_eLpNorm_eLpNorm_fourierMultiplierCLM_le_sum_Ico
    (hψ : IsHomogeneousDyadicPartition ψ) (hψ' : IsHomogeneousDyadicFamily ψ') :
    ∃ (L : ℕ) (K : ℝ≥0), ∀ {m m' : ℤ → Lp ℂ ∞ (volume : Measure E)},
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) → (∀ j, m' j =ᵐ[volume] fun ξ ↦ (ψ' j ξ : ℂ)) →
      ∀ {α : Type*} {mα : MeasurableSpace α} {ρ : Measure α} {p r : ℝ≥0∞}, 1 ≤ p → 1 ≤ r →
      ∀ {x : α → Lp F 2 (volume : Measure E)}, AEStronglyMeasurable x ρ → ∀ j : ℤ,
        eLpNorm (fun a ↦ eLpNorm (Lp.fourierMultiplierCLM F (m' j) (x a)) r volume) p ρ ≤
          K * ∑ k ∈ Finset.Ico (j - L) (j + L),
            eLpNorm (fun a ↦ eLpNorm (Lp.fourierMultiplierCLM F (m k) (x a)) r volume) p ρ := by
  obtain ⟨L, hL⟩ := hψ.exists_fourierMultiplierCLM_apply_eq_sum_Ico (F := F) hψ'
  obtain ⟨K, hK⟩ := hψ'.exists_eLpNorm_fourierMultiplierCLM_le (F := F)
  refine ⟨L, K, fun {m m'} hm hm' α mα ρ p r hp hr x hx j ↦ ?_⟩
  have hmeas (T : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E)) :
      AEStronglyMeasurable (fun a ↦ eLpNorm (T (x a)) r volume) ρ :=
    ((T.continuous.comp_aestronglyMeasurable hx).aemeasurable_eLpNorm_Lp .rfl
      r).aestronglyMeasurable
  calc _ ≤ eLpNorm (∑ k ∈ Finset.Ico (j - L) (j + L), fun a ↦ eLpNorm (Lp.fourierMultiplierCLM F
          (m' j) (Lp.fourierMultiplierCLM F (m k) (x a))) r volume) p ρ := by
        refine eLpNorm_mono_eNorm (hmeas _) fun a ↦ ?_
        rw [eNorm_eq_self, eNorm_eq_self, hL hm hm' j (x a),
          eLpNorm_congr_ae (Lp.coeFn_finsetSum _ _), Finset.sum_apply]
        exact eLpNorm_sum_le hr
    _ ≤ ∑ k ∈ Finset.Ico (j - L) (j + L), eLpNorm (fun a ↦ eLpNorm (Lp.fourierMultiplierCLM F
          (m' j) (Lp.fourierMultiplierCLM F (m k) (x a))) r volume) p ρ := eLpNorm_sum_le hp
    _ ≤ _ := by
        rw [Finset.mul_sum]
        gcongr with k
        exact eLpNorm_eLpNorm_apply_le (Lp.fourierMultiplierCLM F (m' j)).continuous
          (fun f ↦ hK (hm' j) f hr)
          ((Lp.fourierMultiplierCLM F (m k)).continuous.comp_aestronglyMeasurable hx)

/-- **Comparison of dyadic sums in mixed norms.** Let `1 ≤ b < ∞`. For every `σ`, the weighted
dyadic `ℓ^b` sum of the mixed norms of the blocks for a homogeneous dyadic family `ψ'` is
controlled by that for a homogeneous dyadic partition `ψ`:

`(∑ⱼ (2^{jσ} ‖P'ⱼ x‖_{L^p_a L^r_x})^b)^{1/b} ≤ C (∑ⱼ (2^{jσ} ‖Pⱼ x‖_{L^p_a L^r_x})^b)^{1/b}`

for all `1 ≤ p, r ≤ ∞` and every almost everywhere strongly measurable `x : α → L²`, with `C`
depending only on `ψ`, `ψ'`, `σ` and `b`. -/
theorem exists_tsum_eLpNorm_eLpNorm_fourierMultiplierCLM_le
    (hψ : IsHomogeneousDyadicPartition ψ) (hψ' : IsHomogeneousDyadicFamily ψ') (σ : ℝ) {b : ℝ}
    (hb : 1 ≤ b) :
    ∃ C : ℝ≥0, ∀ {m m' : ℤ → Lp ℂ ∞ (volume : Measure E)},
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) → (∀ j, m' j =ᵐ[volume] fun ξ ↦ (ψ' j ξ : ℂ)) →
      ∀ {α : Type*} {mα : MeasurableSpace α} {ρ : Measure α} {p r : ℝ≥0∞}, 1 ≤ p → 1 ≤ r →
      ∀ {x : α → Lp F 2 (volume : Measure E)}, AEStronglyMeasurable x ρ →
        (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * eLpNorm (fun a ↦
          eLpNorm (Lp.fourierMultiplierCLM F (m' j) (x a)) r volume) p ρ) ^ b) ^ b⁻¹ ≤
        C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * eLpNorm (fun a ↦
          eLpNorm (Lp.fourierMultiplierCLM F (m j) (x a)) r volume) p ρ) ^ b) ^ b⁻¹ := by
  obtain ⟨L, K, h⟩ := hψ.exists_eLpNorm_eLpNorm_fourierMultiplierCLM_le_sum_Ico (F := F) hψ'
  obtain ⟨C, hC⟩ := exists_tsum_ofReal_two_zpow_rpow_mul_rpow_le_of_le_sum_Ico σ hb K L
  exact ⟨C, fun hm hm' _ _ _ _ _ hp hr _ hx ↦ hC (h hm hm' hp hr hx)⟩

/-- **Comparison of dyadic sums of `L²` norms.** Let `1 ≤ b < ∞`. For every `σ`,
`(∑ⱼ (2^{jσ} ‖P'ⱼ f‖₂)^b)^{1/b} ≤ C (∑ⱼ (2^{jσ} ‖Pⱼ f‖₂)^b)^{1/b}` for every `f ∈ L²`, where `Pⱼ`
are the blocks for a homogeneous dyadic partition `ψ` and `P'ⱼ` those for a homogeneous dyadic
family `ψ'`, with `C` depending only on `ψ`, `ψ'`, `σ` and `b`. -/
theorem exists_tsum_eNorm_fourierMultiplierCLM_le
    (hψ : IsHomogeneousDyadicPartition ψ) (hψ' : IsHomogeneousDyadicFamily ψ') (σ : ℝ) {b : ℝ}
    (hb : 1 ≤ b) :
    ∃ C : ℝ≥0, ∀ {m m' : ℤ → Lp ℂ ∞ (volume : Measure E)},
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (ψ j ξ : ℂ)) → (∀ j, m' j =ᵐ[volume] fun ξ ↦ (ψ' j ξ : ℂ)) →
      ∀ f : Lp F 2 (volume : Measure E),
        (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          ‖Lp.fourierMultiplierCLM F (m' j) f‖ₑ) ^ b) ^ b⁻¹ ≤
        C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ b) ^ b⁻¹ := by
  obtain ⟨C, hC⟩ := hψ.exists_tsum_eLpNorm_eLpNorm_fourierMultiplierCLM_le (F := F) hψ' σ hb
  refine ⟨C, fun hm hm' f ↦ ?_⟩
  -- A single function is a family over a point of mass one.
  simpa only [eLpNorm_dirac _ _ one_ne_zero, eNorm_eq_self, ← Lp.eNorm_def] using
    hC hm hm' (ρ := Measure.dirac ()) (p := 1) (r := 2) le_rfl one_le_two (x := fun _ ↦ f)
      aestronglyMeasurable_const

end IsHomogeneousDyadicPartition

end TauCeti
