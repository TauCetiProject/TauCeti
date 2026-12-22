/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Dynamics.Entropy.Equicontinuous
import TauCeti.Dynamics.Entropy.Pressure.FullShift
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Bernoulli
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Equicontinuous
import TauCeti.Probability.Ergodic.Bernoulli.Shift
import TauCeti.Probability.Process.PathLaw.Basic

/-!
# Examples of equilibrium states

* `TauCeti.isEquilibriumState_infinitePi`: on the one-sided full shift over a finite alphabet, the
  Bernoulli measure whose letter `a` has mass proportional to `exp (f a)` is an equilibrium state of
  the potential `x ↦ f (x 0)`. In particular the uniform Bernoulli measure has maximal entropy
  (`TauCeti.isMeasureOfMaximalEntropy_infinitePi`).
* `TauCeti.isMeasureOfMaximalEntropy_add_left_iff`: for a translation of a compact metrizable
  abelian group every invariant probability has maximal entropy. A translation with several
  invariant probabilities, such as the identity of a nontrivial group, therefore has several
  measures of maximal entropy.
-/

public section

open Dynamics MeasureTheory Set
open scoped Topology Uniformity

namespace TauCeti

section FullShift

variable {α : Type*} [Fintype α] [Nonempty α] [UniformSpace α] [DiscreteUniformity α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Gibbs' formula for equilibrium states on the full shift.** The Bernoulli measure whose letter
`a` has mass `exp (f a) / ∑ b, exp (f b)` is an equilibrium state of the potential
`x ↦ f (x 0)`. -/
theorem isEquilibriumState_infinitePi (f : α → ℝ) (p : Measure α) [IsProbabilityMeasure p]
    (hp : ∀ a, p.real {a} = Real.exp (f a) / ∑ b, Real.exp (f b)) :
    IsEquilibriumState (SymbolicDynamics.FullShift.shift (1 : ℕ)) (fun x : ℕ → α ↦ f (x 0))
      (⟨Measure.infinitePi fun _ : ℕ ↦ p, inferInstance⟩ : ProbabilityMeasure (ℕ → α)) := by
  have hZ : 0 < ∑ b, Real.exp (f b) :=
    Finset.sum_pos (fun a _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsum : ∑ a, p.real {a} = 1 := by
    simp_rw [hp]
    rw [← Finset.sum_div, div_self hZ.ne']
  have hent : countablePartitionEntropy p id =
      ENNReal.ofReal (∑ a, Real.negMulLog (p.real {a})) := by
    rw [countablePartitionEntropy_def, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun a _ ↦
        Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one]
    simp only [preimage_id]
  have hint : ∫ x : ℕ → α, f (x 0) ∂Measure.infinitePi (fun _ : ℕ ↦ p) =
      ∑ a, p.real {a} * f a := by
    have hm := Measure.infinitePi_map_eval (fun _ : ℕ ↦ p) 0
    calc ∫ x : ℕ → α, f (x 0) ∂Measure.infinitePi (fun _ : ℕ ↦ p)
        = ∫ a, f a ∂(Measure.infinitePi (fun _ : ℕ ↦ p)).map (Function.eval 0) :=
          (integral_map (measurable_pi_apply 0).aemeasurable
            (Measurable.of_discrete (f := f)).aestronglyMeasurable).symm
      _ = ∑ a, p.real {a} * f a := by
          rw [hm, integral_fintype .of_finite]
          rfl
  have hterm (a : α) : Real.negMulLog (p.real {a}) + p.real {a} * f a =
      p.real {a} * Real.log (∑ b, Real.exp (f b)) := by
    rw [Real.negMulLog, hp, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  refine .of_mem_invariantProbabilities (mem_invariantProbabilities.2 ?_) ?_
  · rw [Probability.fullShift_shift_one_eq_shift]
    exact (Measure.ergodic_shift_infinitePi_const p).toMeasurePreserving
  · change (measureEntropy (Measure.infinitePi fun _ : ℕ ↦ p) _ : EReal) +
      (∫ x : ℕ → α, f (x 0) ∂Measure.infinitePi (fun _ : ℕ ↦ p) : ℝ) = _
    rw [topologicalPressure_shift_nat_comp_eval_zero, Probability.fullShift_shift_one_eq_shift,
      measureEntropy_bernoulliShift, hent, hint, EReal.coe_ennreal_ofReal, max_eq_left
        (Finset.sum_nonneg fun a _ ↦ Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one),
      ← EReal.coe_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ ↦ hterm a,
      ← Finset.sum_mul, hsum, one_mul]

/-- The uniform Bernoulli measure on the one-sided full shift has maximal entropy. -/
theorem isMeasureOfMaximalEntropy_infinitePi (p : Measure α) [IsProbabilityMeasure p]
    (hp : ∀ a, p.real {a} = (Fintype.card α : ℝ)⁻¹) :
    IsMeasureOfMaximalEntropy (SymbolicDynamics.FullShift.shift (1 : ℕ))
      (⟨Measure.infinitePi fun _ : ℕ ↦ p, inferInstance⟩ : ProbabilityMeasure (ℕ → α)) :=
  isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero.2
    (isEquilibriumState_infinitePi (fun _ ↦ 0) p fun a ↦ by simp [hp])

end FullShift

variable {G : Type*} [AddCommGroup G] [UniformSpace G] [IsUniformAddGroup G]

/-- The iterates of a translation of an abelian group are uniformly equicontinuous. -/
theorem uniformEquicontinuous_iterate_add_left (g : G) :
    UniformEquicontinuous fun n : ℕ ↦ (g + ·)^[n] := by
  intro U hU
  rw [uniformity_eq_comap_nhds_zero G] at hU ⊢
  obtain ⟨V, hV, hVU⟩ := hU
  refine ⟨V, hV, fun x hx n ↦ hVU ?_⟩
  simpa only [mem_preimage, add_left_iterate, add_sub_add_left_eq_sub] using hx

/-- For a translation of a compact metrizable abelian group, every invariant probability is a
measure of maximal entropy. -/
theorem isMeasureOfMaximalEntropy_add_left_iff [CompactSpace G]
    [TopologicalSpace.PseudoMetrizableSpace G] [MeasurableSpace G] [BorelSpace G] (g : G)
    {ν : ProbabilityMeasure G} :
    IsMeasureOfMaximalEntropy (g + ·) ν ↔ ν ∈ invariantProbabilities (g + ·) := by
  refine ⟨fun h ↦ h.mem_invariantProbabilities, fun h ↦ .of_mem_invariantProbabilities h ?_⟩
  have he := uniformEquicontinuous_iterate_add_left g
  rw [measureEntropy_eq_zero_of_uniformEquicontinuous (mem_invariantProbabilities.1 h) he,
    coverEntropy_eq_zero_of_uniformEquicontinuous he isCompact_univ.totallyBounded univ_nonempty,
    EReal.coe_ennreal_zero]

end TauCeti
