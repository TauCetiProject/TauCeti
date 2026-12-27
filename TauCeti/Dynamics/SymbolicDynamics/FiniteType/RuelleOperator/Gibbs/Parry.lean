/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Parry.TwoSided
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.Gibbs
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import TauCeti.Dynamics.Entropy.FiniteType
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Factor
import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.Gibbs.EquilibriumState
import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.PerronFrobenius

/-!
# The Gibbs measure of the zero potential is the Parry measure

Let the transition matrix of `A` be primitive, with Perron eigenvalue `ρ`, left Perron vector `u`
and right Perron vector `v` (`TauCeti.ParryData A`), and let `(r, h, ν)` be the eigentriple of the
Ruelle operator of the potential `0` on `sftOneSided A`. Then `r = ρ`
(`TauCeti.IsRuelleEigentriple.eigenvalue_eq_root`), which is the spectral radius of the matrix
(`TauCeti.IsRuelleEigentriple.ofReal_eigenvalue_eq_spectralRadius`), and the Gibbs measure `h ν` is
the Parry measure (`TauCeti.IsRuelleEigentriple.ruelleGibbsMeasure_eq_comap_oneSidedLaw`): the
cylinder `[x 0, …, x n]` has mass `u (x 0) v (x n) / (ρ ^ n (u ⬝ᵥ v))`
(`TauCeti.IsRuelleEigentriple.ruelleGibbsMeasure_real_sftCylinder_succ`).

Both measures are measures of maximal entropy, that is, equilibrium states of the potential `0`, and
there is only one.

## References

* W. Parry and M. Pollicott, *Zeta functions and the periodic orbit structure of hyperbolic
  dynamics*, Astérisque 187–188 (1990), Theorem 3.5.
-/

public section

open Dynamics MeasureTheory Set
open scoped Matrix

namespace TauCeti.IsRuelleEigentriple

variable {α : Type*} [Fintype α] [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {A : α → α → Bool} {h : C(sftOneSided A, ℝ)} {r : ℝ}
  {ν : Measure (sftOneSided A)}

/-- The eigenvalue of the Ruelle operator of the zero potential is the Perron eigenvalue of the
transition matrix. -/
theorem eigenvalue_eq_root (H : IsRuelleEigentriple 0 r h ν) (P : ParryData A) : r = P.root := by
  refine (H.eigenvalue_eq_of_forall_pos (f := sftEvalZero A P.left) (fun x ↦ ?_) ?_).symm
  · rw [sftEvalZero_apply]
    exact P.left_pos _
  · rw [ruelleOperator_sftEvalZero (p := 0) (fun _ ↦ by simp), sftWeightMatrix_zero,
      ← Matrix.mulVec_transpose, P.left_eigen, map_smul]

omit [Fintype α] [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α]
  [MeasurableSingletonClass α] in
/-- `sftShift A` is the restriction of the shift of the space of all sequences. -/
private theorem restrict_shift_sftOneSided :
    (mapsTo_shift_sftOneSided A).restrict _ _ _ = sftShift A :=
  funext fun x ↦ Subtype.ext (coe_sftShift x).symm

omit [MeasurableSingletonClass α] in
/-- The eigenvalue of the Ruelle operator of the zero potential is the spectral radius of the
transition matrix. -/
theorem ofReal_eigenvalue_eq_spectralRadius (H : IsRuelleEigentriple 0 r h ν) :
    ENNReal.ofReal r = spectralRadius ℝ (sftTransitionMatrix ℝ A) := by
  -- The pressure needs a uniformity on the alphabet, the discrete one.
  let u : UniformSpace α := (⊥ : UniformSpace α).replaceTopology
    (DiscreteTopology.eq_bot.trans UniformSpace.toTopologicalSpace_bot.symm)
  have : DiscreteUniformity α := ⟨UniformSpace.replaceTopology_eq _ _⟩
  -- Both sides are the exponential of the topological entropy.
  refine ENNReal.log_injective ?_
  rw [ENNReal.log_ofReal_of_pos H.eigenvalue_pos, ← H.topologicalPressure_eq_log,
    FunLike.coe_zero, topologicalPressure_zero, ← restrict_shift_sftOneSided,
    coverEntropy_restrict, coverEntropy_shift_sftOneSided]

variable [DecidableEq α]

/-- **The Gibbs measure of the zero potential is the Parry measure.** If the transition matrix is
primitive, the Gibbs measure of the eigentriple of the zero potential is the one-sided stationary
Parry process, restricted to the subshift of finite type on which it is concentrated. -/
theorem ruelleGibbsMeasure_eq_comap_oneSidedLaw [Nonempty α] (H : IsRuelleEigentriple 0 r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (P : ParryData A) :
    ruelleGibbsMeasure h ν = P.oneSidedLaw.comap Subtype.val := by
  -- The pressure needs a uniformity on the alphabet, the discrete one.
  let u : UniformSpace α := (⊥ : UniformSpace α).replaceTopology
    (DiscreteTopology.eq_bot.trans UniformSpace.toTopologicalSpace_bot.symm)
  have : DiscreteUniformity α := ⟨UniformSpace.replaceTopology_eq _ _⟩
  have hs := measurableSet_sftOneSided (A := A)
  let μ : ProbabilityMeasure (sftOneSided A) := ⟨P.oneSidedLaw.comap Subtype.val,
    (MeasurableEmbedding.subtypeVal hs).isProbabilityMeasure_comap
      (P.ae_mem_sftOneSided.mono fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)⟩
  refine ((H.isEquilibriumState_iff_eq_ruelleGibbsMeasure hA (θ := 0) one_pos (zero_mem _)
    (μ := μ)).1 (.of_mem_invariantProbabilities ?_ ?_)).symm
  · rw [mem_invariantProbabilities, ← restrict_shift_sftOneSided]
    exact measurePreserving_restrict_of_ae_mem P.measurePreserving_shift_oneSidedLaw hs
      P.ae_mem_sftOneSided _
  · have hent : measureEntropy (μ : Measure (sftOneSided A)) (sftShift A) =
        ENNReal.ofReal (Real.log P.root) := by
      rw [← restrict_shift_sftOneSided]
      refine (measureEntropy_restrict_of_ae_mem P.measurePreserving_shift_oneSidedLaw hs
        P.ae_mem_sftOneSided _).trans ?_
      rw [Probability.fullShift_shift_one_eq_shift, P.oneSidedLaw_def,
        P.measureEntropy_markovChainLaw]
    rw [hent, H.topologicalPressure_eq_log, H.eigenvalue_eq_root P, EReal.coe_ennreal_ofReal,
      max_eq_left P.log_root_nonneg]
    simp

/-- **Cylinder masses of the Gibbs measure of the zero potential.** If the transition matrix is
primitive with Perron eigenvalue `ρ`, left Perron vector `u` and right Perron vector `v`, the
cylinder `[x 0, …, x n]` has mass `u (x 0) v (x n) / (ρ ^ n (u ⬝ᵥ v))`. -/
theorem ruelleGibbsMeasure_real_sftCylinder_succ (H : IsRuelleEigentriple 0 r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (P : ParryData A) (x : sftOneSided A) (n : ℕ) :
    (ruelleGibbsMeasure h ν).real (sftCylinder x (n + 1)) =
      P.left (x.val 0) * P.right (x.val n) / (P.root ^ n * (P.left ⬝ᵥ P.right)) := by
  have : Nonempty α := ⟨x.val 0⟩
  have hs := measurableSet_sftOneSided (A := A)
  have himage : Subtype.val '' sftCylinder x (n + 1) =
      {y : ℕ → α | ∀ i : Fin (n + 1), y i = x.val i} ∩ sftOneSided A := by
    rw [sftCylinder_eq_preimage_cylinder, Subtype.image_preimage_val, inter_comm]
    congr 1
    ext y
    rw [PiNat.mem_cylinder_iff, mem_ofPred_eq, Fin.forall_iff]
  have hnull : P.oneSidedLaw (sftOneSided A)ᶜ = 0 := ae_iff.1 P.ae_mem_sftOneSided
  rw [H.ruelleGibbsMeasure_eq_comap_oneSidedLaw hA P, measureReal_def,
    (MeasurableEmbedding.subtypeVal hs).comap_apply, himage, measure_inter_conull hnull,
    P.oneSidedLaw_setOf_forall_eq_of_forall (w := fun i ↦ x.val i)
      fun i ↦ mem_sftOneSided.1 x.property i, ENNReal.toReal_ofReal, ParryData.normalization_def]
  · simp only [Fin.val_zero, Fin.val_last, dotProduct]
  · exact div_nonneg (mul_nonneg (P.left_pos _).le (P.right_pos _).le)
      (mul_pos (pow_pos P.root_pos n) P.normalization_pos).le

end TauCeti.IsRuelleEigentriple
