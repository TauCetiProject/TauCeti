/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Cocycle.SingularValues
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Dynamics.Cocycle.Oseledets.Pointwise
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Probability.Ergodic.IterateGrowth

/-!
# Oseledets' theorem over a measure-preserving map

Let `T` preserve a finite measure `μ` and let `A` generate a cocycle `A_n(x)` of linear operators of
a finite-dimensional real inner product space `E`, with `A` almost everywhere invertible and
`log⁺ ‖A‖` and `log⁺ ‖A⁻¹‖` integrable. The map `T` need not be invertible. Almost everywhere every
nonzero vector has an exact exponential growth rate, which is a Lyapunov exponent, and the slow
subspace `V_t(x)` has dimension the number of exponents, with multiplicity, that are at most `t`.
The orthogonal projection onto `V_t(x)` depends measurably on `x`, also when the level `t = t(x)`
is a measurable function: it is a limit of the operators `(1 + e^(-2nτ(x)) A_n(x)* A_n(x))⁻¹`, where
`τ(x)` lies strictly between `t(x)` and the next exponent above.

## Main results

* `MeasureTheory.MeasurePreserving.oseledets`: **Oseledets' theorem**, exact growth rates and
  dimensions of the slow subspaces.
* `MeasureTheory.MeasurePreserving.aestronglyMeasurable_starProjection_slowSubspace`: the
  projections onto the slow subspaces `V_{t(x)}(x)` are almost everywhere strongly measurable, for
  every almost everywhere measurable level `t`.

## References

* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, Theorem 10.1.8, pp. 207–208.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Theorem 4.1, pp. 38–39.
-/

public section

open Filter MeasureTheory Module Topology ContinuousLinearMap TauCeti
open scoped Ring

namespace MeasureTheory.MeasurePreserving

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

variable (hT : MeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ)
  (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
  (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ)
include hT hA hinv hA₁ hA₂

/-- **Oseledets' multiplicative ergodic theorem.** Let `T` preserve a finite measure `μ` and let the
generator `A` be almost everywhere strongly measurable and invertible, with `log⁺ ‖A‖` and
`log⁺ ‖A⁻¹‖` integrable. For almost every `x`, every nonzero vector `v` has an exact growth rate
`lim (1 / n) log ‖A_n(x) v‖`, which is one of the Lyapunov exponents at `x`, and for every real `t`
the dimension of the slow subspace `V_t(x)` is the number of indices `i < dim E` whose exponent is
at most `t`. -/
theorem oseledets :
    ∀ᵐ x ∂μ,
      (∀ v : E, v ≠ 0 → ∃ i < finrank ℝ E,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x v‖) atTop
          (𝓝 (lyapunovExponent A T i x))) ∧
      ∀ t : ℝ, finrank ℝ (slowSubspace A T x t) =
        ((Finset.range (finrank ℝ E)).filter fun i ↦ lyapunovExponent A T i x ≤ t).card := by
  filter_upwards [hT.tendsto_log_singularValues_cocycle hA hinv hA₁ hA₂,
    ae_all_iff.2 fun n ↦ (hT.quasiMeasurePreserving.iterate n).ae hinv,
    hT.ae_tendsto_inv_smul_iterate hA₁, hT.ae_tendsto_inv_smul_iterate hA₂] with x hlim hx h₁ h₂
  exact ⟨fun v hv ↦ exists_tendsto_log_norm_cocycle_apply hx hlim h₁ h₂ hv,
    finrank_slowSubspace_eq_of_tendsto hx hlim h₁ h₂⟩

/-- **Measurability of the slow subspaces.** Under the hypotheses of Oseledets' theorem, for every
almost everywhere measurable level `t : Ω → ℝ`, for instance a constant or a Lyapunov exponent, the
orthogonal projection onto the slow subspace `V_{t(x)}(x)` is an almost everywhere strongly
measurable function of `x`. -/
theorem aestronglyMeasurable_starProjection_slowSubspace {t : Ω → ℝ} (ht : AEMeasurable t μ) :
    AEStronglyMeasurable (fun x ↦ (slowSubspace A T x (t x)).starProjection) μ := by
  -- A measurable threshold strictly between `t` and the exponents above `t`.
  set δ : Ω → ℝ := fun x ↦
    1 + ∑ i ∈ Finset.range (finrank ℝ E), (max (lyapunovExponent A T i x - t x) 0)⁻¹
  have hδ1 (x) : 1 ≤ δ x := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ by positivity)
  have hδ (x) (i) (hi : i < finrank ℝ E) (ht : t x < lyapunovExponent A T i x) :
      t x + (δ x)⁻¹ < lyapunovExponent A T i x := by
    have hpos : 0 < lyapunovExponent A T i x - t x := sub_pos.2 ht
    have hle : (lyapunovExponent A T i x - t x)⁻¹ < δ x := by
      have := Finset.single_le_sum (f := fun i ↦ (max (lyapunovExponent A T i x - t x) 0)⁻¹)
        (fun i _ ↦ by positivity) (Finset.mem_range.2 hi)
      exact (max_eq_left hpos.le ▸ this).trans_lt (lt_one_add _)
    linarith [inv_lt_of_inv_lt₀ hpos hle]
  have hδm : AEMeasurable δ μ := by
    refine aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_)
    exact (((hT.integrable_lyapunovExponent hA hinv hA₁ hA₂ i).aemeasurable.sub ht).max
      aemeasurable_const).inv
  have := FiniteDimensional.completeSpace ℝ E
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) x ↦
    (1 + adjoint (Real.exp (-(n * (t x + (δ x)⁻¹))) • cocycle A T n x) ∘L
      (Real.exp (-(n * (t x + (δ x)⁻¹))) • cocycle A T n x))⁻¹ʳ) (fun n ↦ ?_) ?_
  · have he : AEMeasurable (fun x ↦ Real.exp (-(n * (t x + (δ x)⁻¹)))) μ :=
      Real.measurable_exp.comp_aemeasurable ((ht.add hδm.inv).const_mul _).neg
    have hc := he.aestronglyMeasurable.smul (hA.cocycle hT.quasiMeasurePreserving n)
    borelize (E →L[ℝ] E)
    exact (IsOpenUnits.measurable_ringInverse.comp_aemeasurable (aestronglyMeasurable_const.add
      ((adjoint.continuous.comp_aestronglyMeasurable hc).mul hc)).aemeasurable).aestronglyMeasurable
  · filter_upwards [hT.tendsto_log_singularValues_cocycle hA hinv hA₁ hA₂,
      ae_all_iff.2 fun n ↦ (hT.quasiMeasurePreserving.iterate n).ae hinv,
      hT.ae_tendsto_inv_smul_iterate hA₁, hT.ae_tendsto_inv_smul_iterate hA₂] with x hlim hx h₁ h₂
    exact tendsto_ringInverse_starProjection_slowSubspace hx hlim h₁ h₂
      (lt_add_of_pos_right _ (inv_pos.2 (one_pos.trans_le (hδ1 x)))) (hδ x)

end MeasureTheory.MeasurePreserving
