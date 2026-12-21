/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ClassD
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# The two parts of a Doob–Meyer decomposition of a class D process

Let `X = M + A` with `M` a martingale and `A` a process with nondecreasing paths starting at `0`.
If `X` is bounded in `L¹`, then the supremum `⨆ t, ‖A t‖ₑ` is integrable: its integral is the
limit of `E[A t] = E[X t] - E[M ⊥]` as `t` increases. Consequently, if `X` is of class D and `A` is
progressive, then `A` and `M` are of class D; in particular `M` is a uniformly integrable
martingale. This is the uniform integrability part of the Doob–Meyer theorem for class D.

## Main results

* `MeasureTheory.Martingale.integrable_iSup_eNorm_of_ae_eq_add`: `⨆ t, ‖A t‖ₑ` is integrable.
* `TauCeti.IsClassD.isClassD_monotone_of_eq_martingale_add`: `A` is of class D.
* `TauCeti.IsClassD.isClassD_martingale_of_eq_martingale_add`: `M` is of class D.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Theorem 1.4.10.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `BrownianMotion/StochasticIntegral/ClassD.lean`, declaration
`lintegral_iSup_lt_top_of_classD`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X M A : ι → Ω → ℝ}

/-- If a process bounded in `L¹` is the sum `M + A` of a martingale `M` and a process `A` with
nondecreasing paths starting at `0`, then the supremum of `A` over all times is integrable. -/
theorem MeasureTheory.Martingale.integrable_iSup_eNorm_of_ae_eq_add [Preorder ι] [OrderBot ι]
    [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated] {ℱ : Filtration ι mΩ}
    [SigmaFiniteFiltration μ ℱ] (hM : Martingale M ℱ μ) (hX : ⨆ t, eLpNorm (X t) 1 μ < ∞)
    (hXMA : ∀ t, X t =ᵐ[μ] M t + A t) (hA_mono : ∀ᵐ ω ∂μ, Monotone (A · ω))
    (hA_bot : A ⊥ =ᵐ[μ] 0) : Integrable (fun ω ↦ ⨆ t, ‖A t ω‖ₑ) μ := by
  have hX_int (t : ι) : Integrable (X t) μ :=
    memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
      ((le_iSup (fun t ↦ eLpNorm (X t) 1 μ) t).trans_lt hX))
  have hA_eq (t : ι) : A t =ᵐ[μ] X t - M t := by
    filter_upwards [hXMA t] with ω hω
    simp [hω]
  have hA_int (t : ι) : Integrable (A t) μ :=
    ((hX_int t).sub (hM.integrable t)).congr (hA_eq t).symm
  have hA_nonneg : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ A t ω := by
    filter_upwards [hA_mono, hA_bot] with ω hω h0 t
    exact h0.ge.trans (hω bot_le)
  have hA_eNorm : ∀ᵐ ω ∂μ, Monotone fun t ↦ ‖A t ω‖ₑ := by
    filter_upwards [hA_mono, hA_nonneg] with ω hω h0 s t hst
    rw [eNorm_le_iff_norm_le, Real.norm_of_nonneg (h0 s), Real.norm_of_nonneg (h0 t)]
    exact hω hst
  -- The expectations `E[A t] = E[X t] - E[M ⊥]` are bounded uniformly in `t`.
  set K := (⨆ t, eLpNorm (X t) 1 μ).toReal
  have hA_le (t : ι) : ∫⁻ ω, ‖A t ω‖ₑ ∂μ ≤ .ofReal (K + |∫ ω, M ⊥ ω ∂μ|) := by
    have hXK : ‖∫ ω, X t ω ∂μ‖ ≤ K :=
      TauCeti.MeasureTheory.norm_integral_le_of_eLpNorm_one_le ENNReal.toReal_nonneg
        ((le_iSup (fun t ↦ eLpNorm (X t) 1 μ) t).trans_eq (ENNReal.ofReal_toReal hX.ne).symm)
    have hMt : ∫ ω, M ⊥ ω ∂μ = ∫ ω, M t ω ∂μ := by
      simpa only [Measure.restrict_univ] using hM.setIntegral_eq bot_le MeasurableSet.univ
    have hAt : ∫ ω, ‖A t ω‖ ∂μ = ∫ ω, X t ω ∂μ - ∫ ω, M t ω ∂μ := by
      rw [← integral_sub (hX_int t) (hM.integrable t)]
      refine integral_congr_ae ?_
      filter_upwards [hA_eq t, hA_nonneg] with ω hω h0
      rw [Real.norm_of_nonneg (h0 t), hω, Pi.sub_apply]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hA_int t), hAt, ← hMt]
    rw [Real.norm_eq_abs] at hXK
    exact ENNReal.ofReal_le_ofReal
      (by linarith [le_abs_self (∫ ω, X t ω ∂μ), neg_abs_le (∫ ω, M ⊥ ω ∂μ)])
  -- Take the supremum along a sequence of times increasing to infinity.
  obtain ⟨v, hv, hv_top⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have h_sup : (fun ω ↦ ⨆ n, ‖A (v n) ω‖ₑ) =ᵐ[μ] fun ω ↦ ⨆ t, ‖A t ω‖ₑ :=
    hA_eNorm.mono fun ω hω ↦ hω.iSup_comp_tendsto_atTop hv_top
  have h_meas (n : ℕ) : AEMeasurable (fun ω ↦ ‖A (v n) ω‖ₑ) μ :=
    (hA_int (v n)).aestronglyMeasurable.eNorm
  refine Integrable.congr ⟨(AEMeasurable.iSup h_meas).aestronglyMeasurable, ?_⟩ h_sup
  simp only [hasFiniteIntegral_def, eNorm_eq_self]
  rw [lintegral_iSup' h_meas (hA_eNorm.mono fun ω hω ↦ hω.comp hv)]
  exact (iSup_le fun n ↦ hA_le (v n)).trans_lt ENNReal.ofReal_lt_top

namespace TauCeti

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [(atTop : Filter ι).IsCountablyGenerated] {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ]

/-- **Integrability in the Doob–Meyer theorem.** If a process `X` of class D is the sum `M + A` of
a martingale and a progressive process with nondecreasing paths starting at `0`, then `A` is of
class D. -/
theorem IsClassD.isClassD_monotone_of_eq_martingale_add (hX : IsClassD X ℱ μ)
    (hM : Martingale M ℱ μ) (hA : IsStronglyProgressive ℱ A)
    (hXMA : ∀ᵐ ω ∂μ, ∀ t, X t ω = M t ω + A t ω) (hA_mono : ∀ᵐ ω ∂μ, Monotone (A · ω))
    (hA_bot : A ⊥ =ᵐ[μ] 0) : IsClassD A ℱ μ :=
  isClassD_of_integrable_iSup_eNorm hA (hM.integrable_iSup_eNorm_of_ae_eq_add
    hX.uniformIntegrable_self.iSup_eLpNorm_lt (fun t ↦ hXMA.mono fun _ hω ↦ hω t) hA_mono hA_bot)

/-- **Uniform integrability in the Doob–Meyer theorem.** If a process `X` of class D is the sum
`M + A` of a martingale and a progressive process with nondecreasing paths starting at `0`, then
the martingale `M` is of class D; in particular it is uniformly integrable. -/
theorem IsClassD.isClassD_martingale_of_eq_martingale_add (hX : IsClassD X ℱ μ)
    (hM : Martingale M ℱ μ) (hA : IsStronglyProgressive ℱ A)
    (hXMA : ∀ᵐ ω ∂μ, ∀ t, X t ω = M t ω + A t ω) (hA_mono : ∀ᵐ ω ∂μ, Monotone (A · ω))
    (hA_bot : A ⊥ =ᵐ[μ] 0) : IsClassD M ℱ μ :=
  (hX.sub (hX.isClassD_monotone_of_eq_martingale_add hM hA hXMA hA_mono hA_bot)).congr
    (hXMA.mono fun _ hω t ↦ by simp [hω t])

end TauCeti
