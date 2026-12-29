/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.Normed.Lp.Coefficients
import TauCeti.Analysis.Normed.Lp.Supremum
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.SequenceValued
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SequenceValued
import TauCeti.MeasureTheory.Integral.Lebesgue.Tsum
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Integrals of sequence-valued functions

Almost everywhere strongly measurable functions into `lp E p` for finite `p ≥ 1` have
almost everywhere a common countable coordinate support. Consequently Tonelli's theorem
identifies integrated powers of their norms with sums of coordinate integrals. Conversely,
a.e. strongly measurable coordinates with a common countable support and finite integrated
norm power assemble to an `Lᵖ` function. Scalar norm identities require only a.e.
measurability of the summed coordinate energy.

For a countable family `x k` of a.e. strongly measurable functions into `lp E p`, the real
coordinatewise suprema of the norms need not form an element of `ℓᵖ`. The function
`t ↦ lp.ofCoeffs p fun i ↦ ⨆ k, ‖x k t i‖` is zero where they do not, and its Bochner norm is at
most the mixed norm of the suprema computed in `[0, ∞]` (`TauCeti.eLpNorm_ofCoeffs_iSup_norm_le`).

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal lp

namespace TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set ι}

variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ENNReal}

/-- If the sum of coordinate norm powers is a.e. measurable and its lower integral is finite,
the coefficients belong to `ℓᵖ` almost everywhere. -/
theorem ae_memℓp_of_lintegral_tsum_enorm_rpow_lt_top (hpos : 0 < p.toReal)
    {a : α → ∀ i, E i} (hm : AEMeasurable (fun t ↦ ∑' i, ‖a t i‖ₑ ^ p.toReal) μ)
    (henergy : (∫⁻ t, ∑' i, ‖a t i‖ₑ ^ p.toReal ∂μ) < ∞) :
    ∀ᵐ t ∂μ, Memℓp (a t) p := by
  filter_upwards [ae_lt_top' hm henergy.ne] with t ht
  exact (memℓp_iff_tsum_eNorm_rpow_ne_top hpos).2 ht.ne

variable [Fact (1 ≤ p)]

private theorem exponent_ne_zero : p ≠ 0 :=
  ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))

private theorem enorm_rpow_ofCoeffs_ae_eq_tsum (hp : p ≠ ∞) {a : α → ∀ i, E i}
    (hmem : ∀ᵐ t ∂μ, Memℓp (a t) p) :
    (fun t ↦ ‖lp.ofCoeffs p (a t)‖ₑ ^ p.toReal) =ᵐ[μ] (fun t ↦ ∑' i, ‖a t i‖ₑ ^ p.toReal) := by
  filter_upwards [hmem] with t ht
  rw [lp.enorm_rpow_eq_tsum (ENNReal.toReal_pos (exponent_ne_zero (p := p)) hp)]
  simp only [lp.ofCoeffs_apply ht]

/-- Under a.e. membership in `ℓᵖ`, the integrated norm power is the integrated coordinate sum. -/
theorem lintegral_enorm_rpow_ofCoeffs (hp : p ≠ ∞) {a : α → ∀ i, E i}
    (hmem : ∀ᵐ t ∂μ, Memℓp (a t) p) :
    (∫⁻ t, ‖lp.ofCoeffs p (a t)‖ₑ ^ p.toReal ∂μ) = ∫⁻ t, ∑' i, ‖a t i‖ₑ ^ p.toReal ∂μ :=
  lintegral_congr_ae (enorm_rpow_ofCoeffs_ae_eq_tsum hp hmem)

/-- A.e. strongly measurable coordinates with common countable support and finite integrated
norm power assemble to an `Lᵖ` function. -/
theorem memLp_ofCoeffs (hp : p ≠ ∞) (hs : s.Countable) {a : α → ∀ i, E i}
    (hsupp : ∀ᵐ t ∂μ, ∀ i ∉ s, a t i = 0)
    (ha : ∀ i, AEStronglyMeasurable (fun t ↦ a t i) μ)
    (henergy : (∫⁻ t, ∑' i, ‖a t i‖ₑ ^ p.toReal ∂μ) < ∞) :
    MemLp (fun t ↦ lp.ofCoeffs p (a t)) p μ := by
  have hpos := ENNReal.toReal_pos (exponent_ne_zero (p := p)) hp
  have henergy_meas : AEMeasurable (fun t ↦ ∑' i, ‖a t i‖ₑ ^ p.toReal) μ :=
    hs.aemeasurable_tsum_of_ae_support
      (hsupp.mono fun t ht i hi ↦ by rw [ht i hi, eNorm_zero, ENNReal.zero_rpow_of_pos hpos])
      fun i ↦ (ha i).eNorm.pow_const _
  have hm := ae_memℓp_of_lintegral_tsum_enorm_rpow_lt_top hpos henergy_meas henergy
  have hsm := aestronglyMeasurable_ofCoeffs hp hs hsupp ha
  apply (memLp_iff_lintegral_rpow_eNorm_lt_top (exponent_ne_zero (p := p)) hp hsm).mpr
  rwa [lintegral_enorm_rpow_ofCoeffs hp hm]

/-- For an a.e. measurable sum of coordinate norm powers, the integral of the reconstructed norm
power is the real value of the lower integral of that sum. If the lower integral is infinite,
the totalized Bochner integral is zero. -/
theorem integral_norm_rpow_ofCoeffs (hp : p ≠ ∞) {a : α → ∀ i, E i}
    (hm : AEMeasurable (fun t ↦ ∑' i, ‖a t i‖ₑ ^ p.toReal) μ)
    (hmem : ∀ᵐ t ∂μ, Memℓp (a t) p) :
    (∫ t, ‖lp.ofCoeffs p (a t)‖ ^ p.toReal ∂μ) =
      (∫⁻ t, ∑' i, ‖a t i‖ₑ ^ p.toReal ∂μ).toReal := by
  have hnorm := hm.congr (enorm_rpow_ofCoeffs_ae_eq_tsum hp hmem).symm
  rw [← lintegral_enorm_rpow_ofCoeffs hp hmem,
    ← integral_toReal hnorm (.of_forall fun _ ↦
      ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg eNorm_ne_top)]
  simp only [← ENNReal.toReal_rpow, toReal_eNorm]

/-- **The Bochner norm of a coordinatewise supremum.** Let `x k` be a countable family of a.e.
strongly measurable functions with values in `ℓᵖ(E)`, `1 ≤ p < ∞`. For every exponent `r`, the
`Lʳ(ℓᵖ)` norm of `t ↦ lp.ofCoeffs p fun i ↦ ⨆ k, ‖x k t i‖` is at most the `Lʳ` norm of
`t ↦ (∑ᵢ (⨆ k, ‖x k t i‖ₑ) ^ p) ^ (1 / p)`, where the suprema are taken in `[0, ∞]`. On the left
the supremum is real, hence zero in a coordinate where the norms are unbounded, and `lp.ofCoeffs` is
the zero vector where the resulting real sequence does not lie in `ℓᵖ`. -/
theorem eLpNorm_ofCoeffs_iSup_norm_le {κ : Type*} [Countable κ] (hp : p ≠ ∞) {x : κ → α → lp E p}
    (hx : ∀ k, AEStronglyMeasurable (x k) μ) (r : ℝ≥0∞) :
    eLpNorm (fun t ↦ lp.ofCoeffs (E := fun _ ↦ ℝ) p fun i ↦ ⨆ k, ‖x k t i‖) r μ ≤
      eLpNorm (fun t ↦ (∑' i, (⨆ k, ‖x k t i‖ₑ) ^ p.toReal) ^ p.toReal⁻¹) r μ := by
  refine eLpNorm_mono_eNorm (aestronglyMeasurable_ofCoeffs_iSup_norm hp hx) fun t ↦ ?_
  rw [eNorm_eq_self]
  exact lp.eNorm_ofCoeffs_iSup_norm_le (ENNReal.toReal_pos (exponent_ne_zero (p := p)) hp)
    fun k i ↦ x k t i

end TauCeti

namespace MeasureTheory

open TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ENNReal} [Fact (1 ≤ p)]

/-- The extended integral of a sequence norm power is the sum of coordinate integrals. -/
theorem AEStronglyMeasurable.tsum_lintegral_enorm_rpow_eval {F : α → lp E p}
    (hF : AEStronglyMeasurable F μ) (hp : p ≠ ∞) :
    (∑' i, ∫⁻ t, ‖F t i‖ₑ ^ p.toReal ∂μ) = ∫⁻ t, ‖F t‖ₑ ^ p.toReal ∂μ := by
  obtain ⟨s, hs, hsupp⟩ := hF.exists_countable_lp_support hp
  have hpos := ENNReal.toReal_pos (exponent_ne_zero (p := p)) hp
  rw [← hs.lintegral_tsum_of_ae_support
    (hsupp.mono fun t ht i hi ↦ by rw [ht i hi, eNorm_zero, ENNReal.zero_rpow_of_pos hpos])
    (fun i ↦
      ((lp.lipschitzWith_one_eval p i).continuous.comp_aestronglyMeasurable hF).eNorm.pow_const _)]
  exact lintegral_congr fun t ↦ (lp.enorm_rpow_eq_tsum hpos (F t)).symm

/-- Coordinate norm-power integrals sum to the integral of the norm power. -/
theorem MemLp.hasSum_integral_norm_rpow_eval {F : α → lp E p} (hF : MemLp F p μ)
    (hp : p ≠ ∞) : HasSum (fun i ↦ ∫ t, ‖F t i‖ ^ p.toReal ∂μ)
      (∫ t, ‖F t‖ ^ p.toReal ∂μ) := by
  have hfin : (∫⁻ t, ‖F t‖ₑ ^ p.toReal ∂μ) ≠ ∞ :=
    ((memLp_iff_lintegral_rpow_eNorm_lt_top (exponent_ne_zero (p := p)) hp
      hF.aestronglyMeasurable).mp hF).ne
  have hcoord (i : ι) := integral_norm_rpow_eq_toReal_lintegral_enorm
    (hF.eval_lp i).aestronglyMeasurable (r := p.toReal) ENNReal.toReal_nonneg
  simp_rw [hcoord,
    integral_norm_rpow_eq_toReal_lintegral_enorm hF.aestronglyMeasurable ENNReal.toReal_nonneg]
  exact (CompleteLattice.summable.hasSum_iff.mpr
    (hF.aestronglyMeasurable.tsum_lintegral_enorm_rpow_eval hp)).toReal hfin

/-- The integrals of the squared coordinates of a real `ℓ²` function sum to the integral of its
squared norm. -/
theorem MemLp.hasSum_integral_sq_eval {F : α → lp (fun _ : ι ↦ ℝ) 2} (hF : MemLp F 2 μ) :
    HasSum (fun i ↦ ∫ t, F t i ^ 2 ∂μ) (∫ t, ‖F t‖ ^ 2 ∂μ) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    hF.hasSum_integral_norm_rpow_eval (by norm_num)

end MeasureTheory
