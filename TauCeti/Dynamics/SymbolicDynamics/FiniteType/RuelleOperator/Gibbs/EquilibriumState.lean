/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Gibbs
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.Gibbs
import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Dynamics.Entropy.Pressure.FiniteType
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.EquilibriumState
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.Unique
import TauCeti.Dynamics.SymbolicDynamics.FiniteType.RuelleOperator.Gibbs.Mixing

/-!
# The Gibbs measure of a Ruelle operator is the unique equilibrium state

Let the transition matrix of `A` be primitive, let the potential `φ` on `sftOneSided A` be Lipschitz
for `d_θ`, `θ < 1`, and let `μ = h ν` be the Gibbs measure of the eigentriple `(r, h, ν)` of its
Ruelle operator (`TauCeti.ruelleGibbsMeasure`). With `P = log r` the topological pressure of `φ`
(`TauCeti.IsRuelleEigentriple.topologicalPressure_eq_log`), this file proves:

* the mass of the cylinder of the first `n` coordinates of `x` is `exp (-n P + S_n φ x)`, up to a
  bounded factor
  (`TauCeti.IsRuelleEigentriple.exists_sftCylinder_div_exp_topologicalPressure_mem_Icc`);
* `μ` is a Gibbs measure in the sense of Bowen balls, `TauCeti.IsGibbsMeasure`, for every metric
  that defines the topology of `sftOneSided A`
  (`TauCeti.IsRuelleEigentriple.isGibbsMeasure_ruelleGibbsMeasure`), and it is the only invariant
  probability with this property (`TauCeti.IsRuelleEigentriple.eq_ruelleGibbsMeasure`);
* `μ` is the unique equilibrium state of `φ`
  (`TauCeti.IsRuelleEigentriple.isEquilibriumState_iff_eq_ruelleGibbsMeasure`).

So every potential that is Lipschitz for some `d_θ`, `θ < 1`, in particular every Hölder potential,
has a unique equilibrium state (`TauCeti.existsUnique_isEquilibriumState_sftShift`).

An invariant Gibbs measure is an equilibrium state. For uniqueness, every equilibrium state is
absolutely continuous with respect to `μ`, by Bowen's argument for positively expansive maps
(`TauCeti.IsPositivelyExpansive.absolutelyContinuous_of_isEquilibriumState`), and `μ` is ergodic.

## References

* W. Parry and M. Pollicott, *Zeta functions and the periodic orbit structure of hyperbolic
  dynamics*, Astérisque 187–188 (1990), Proposition 3.2, Corollary 3.2.1 and Theorem 3.5.
-/

public section

open Dynamics MeasureTheory Set Topology

namespace TauCeti

variable {α : Type*} [Fintype α] [UniformSpace α] [DiscreteUniformity α] [MeasurableSpace α]
  {A : α → α → Bool} {φ h : C(sftOneSided A, ℝ)} {θ r : ℝ}

namespace IsRuelleEigentriple

variable {ν : Measure (sftOneSided A)}

/-- The topological pressure of a potential whose Ruelle operator has the eigentriple `(r, h, ν)` is
`log r`. -/
theorem topologicalPressure_eq_log (H : IsRuelleEigentriple φ r h ν) :
    topologicalPressure (sftShift A) φ = Real.log r :=
  have := H.nonempty
  topologicalPressure_sftShift_eq_log_of_ruelleOperator_eq_smul H.eigenfunction_pos
    H.ruelleOperator_eigenfunction

variable [MeasurableSingletonClass α]

/-- The Gibbs measure of an eigentriple gives positive mass to every nonempty open set. -/
theorem isOpenPosMeasure_ruelleGibbsMeasure [DecidableEq α] (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    (ruelleGibbsMeasure h ν).IsOpenPosMeasure where
  open_pos U hU := fun ⟨x, hx⟩ h0 ↦ by
    obtain ⟨n, hn⟩ := exists_sftCylinder_subset_of_mem_nhds (hU.mem_nhds hx)
    obtain ⟨C, hC, hb⟩ := H.exists_ruelleGibbsMeasure_real_sftCylinder_div_mem_Icc hA hθ₁ hφ
    have h1 := (hb n x).1
    rw [measureReal_def, measure_mono_null hn h0, ENNReal.toReal_zero, zero_div] at h1
    exact h1.not_gt (inv_pos.2 (zero_lt_one.trans_le hC))

variable [DecidableEq α]

/-- **Gibbs bounds in terms of the pressure.** Let the transition matrix be primitive and the
potential Lipschitz for `d_θ`, `θ < 1`. With `P` the topological pressure of `φ`, the mass that the
Gibbs measure gives to the cylinder of the first `n` coordinates of `x` is `exp (-n P + S_n φ x)` up
to a factor in `[C⁻¹, C]`, where `C` depends on neither `n` nor `x`. -/
theorem exists_sftCylinder_div_exp_topologicalPressure_mem_Icc (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ) :
    ∃ C ≥ 1, ∀ (n : ℕ) (x : sftOneSided A), (ruelleGibbsMeasure h ν).real (sftCylinder x n) /
      Real.exp (-(n * (topologicalPressure (sftShift A) φ).toReal) +
        birkhoffSum (sftShift A) φ n x) ∈ Icc C⁻¹ C := by
  simpa only [H.topologicalPressure_eq_log, EReal.toReal_coe] using
    H.exists_ruelleGibbsMeasure_real_sftCylinder_div_mem_Icc hA hθ₁ hφ

/-- **The measure `h ν` is a Gibbs measure.** Let the transition matrix be primitive and the
potential Lipschitz for `d_θ`, `θ < 1`. For every metric that defines the topology of
`sftOneSided A`, the Bowen balls satisfy the Gibbs bounds for `h ν`. -/
theorem isGibbsMeasure_ruelleGibbsMeasure {d : MetricSpace (sftOneSided A)}
    (hd : d.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype)
    (H : IsRuelleEigentriple φ r h ν) (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1)
    (hφ : φ ∈ sftLipschitz A θ) :
    IsGibbsMeasure (sftShift A) φ (ruelleGibbsMeasure h ν) := by
  have := H.isProbabilityMeasure_ruelleGibbsMeasure
  -- The metric defines the uniformity, hence the same pressure.
  have hP : @topologicalPressure _ d.toUniformSpace (sftShift A) φ = Real.log r := by
    rw [uniformSpace_eq_of_topology_eq hd]
    exact H.topologicalPressure_eq_log
  obtain ⟨C, hC, hb⟩ := H.exists_ruelleGibbsMeasure_real_sftCylinder_div_mem_Icc hA hθ₁ hφ
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨ε₀, hε₀, h₀⟩ := exists_forall_dist_lt_imp_apply_zero_eq hd
  refine isGibbsMeasure_iff_le.2 ⟨ε₀, hε₀, fun ε hε hle ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_forall_lt_apply_eq_imp_dist_lt hd hε
  rw [hP, EReal.toReal_coe]
  set E := c * (|Real.log r| + ‖φ‖)
  have hE : 1 ≤ Real.exp E := Real.one_le_exp (by positivity)
  refine ⟨C * Real.exp E, one_le_mul_of_one_le_of_one_le hC hE, fun x n _ ↦ ⟨?_, ?_⟩⟩
  · -- The ball contains the cylinder of length `n + c`.
    refine le_trans ?_ (measureReal_mono
      (sftCylinder_add_subset_ball_dynEntourage (fun x y hxy ↦ hc x y hxy) x n))
    refine le_trans ?_ ((le_div_iff₀ (Real.exp_pos _)).1 (hb (n + c) x).1)
    rw [mul_inv, mul_assoc, ← Real.exp_neg, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_nonneg.2 hC₀.le)
    have h1 := (abs_le.1 (abs_birkhoffSum_le_nsmul φ.norm_coe_le_norm (sftShift A) c
      ((sftShift A)^[n] x))).1
    have h2 : (c : ℝ) * Real.log r ≤ c * |Real.log r| := by
      gcongr
      exact le_abs_self _
    rw [birkhoffSum_add_right_apply]
    rw [nsmul_eq_mul] at h1
    push_cast
    simp only [E]
    linarith
  · have hU (p : sftOneSided A × sftOneSided A) (hp : dist p.1 p.2 < ε) : p.1.val 0 = p.2.val 0 :=
      h₀ p.1 p.2 (hp.trans_le hle)
    refine (measureReal_mono (ball_dynEntourage_subset_sftCylinder hU x n)).trans ?_
    refine ((div_le_iff₀ (Real.exp_pos _)).1 (hb n x).2).trans ?_
    gcongr
    exact le_mul_of_one_le_right hC₀.le hE

/-- **The Gibbs measure is the unique equilibrium state.** Let the transition matrix be primitive
and the potential Lipschitz for `d_θ`, `θ < 1`. Then a probability is an equilibrium state of `φ`
for the shift exactly when it is the Gibbs measure `h ν` of the eigentriple `(r, h, ν)`. -/
theorem isEquilibriumState_iff_eq_ruelleGibbsMeasure (H : IsRuelleEigentriple φ r h ν)
    (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1) (hφ : φ ∈ sftLipschitz A θ)
    {μ : ProbabilityMeasure (sftOneSided A)} :
    IsEquilibriumState (sftShift A) φ μ ↔
      (μ : Measure (sftOneSided A)) = ruelleGibbsMeasure h ν := by
  -- A metric whose uniformity is, by definition, that of `sftOneSided A`.
  have : (uniformity α).IsCountablyGenerated := by
    rw [DiscreteUniformity.eq_principal_setRelId]
    infer_instance
  let d : MetricSpace (sftOneSided A) := UniformSpace.metricSpace (sftOneSided A)
  obtain ⟨δ, hδ, hexp⟩ := exists_isPositivelyExpansive_sftShift (d := d) rfl
  let μ₀ : ProbabilityMeasure (sftOneSided A) :=
    ⟨ruelleGibbsMeasure h ν, H.isProbabilityMeasure_ruelleGibbsMeasure⟩
  have hiff := hexp.isEquilibriumState_iff_eq (φ := φ) (μ := μ₀) (ν := μ)
    (H.isGibbsMeasure_ruelleGibbsMeasure (d := d) rfl hA hθ₁ hφ) hδ continuous_sftShift
    (H.ergodic_ruelleGibbsMeasure hA hθ₁ hφ)
  exact hiff.trans ProbabilityMeasure.toMeasure_injective.eq_iff.symm

/-- **Uniqueness of the invariant Gibbs measure.** Let the transition matrix be primitive and the
potential Lipschitz for `d_θ`, `θ < 1`. An invariant probability that is a Gibbs measure for `φ`,
for some metric that defines the topology, is the Gibbs measure `h ν` of the eigentriple. -/
theorem eq_ruelleGibbsMeasure {d : MetricSpace (sftOneSided A)}
    (hd : d.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype)
    (H : IsRuelleEigentriple φ r h ν) (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1)
    (hφ : φ ∈ sftLipschitz A θ) {μ : ProbabilityMeasure (sftOneSided A)}
    (hμ : μ ∈ invariantProbabilities (sftShift A)) (hG : IsGibbsMeasure (sftShift A) φ μ) :
    (μ : Measure (sftOneSided A)) = ruelleGibbsMeasure h ν := by
  have : @CompactSpace (sftOneSided A) d.toUniformSpace.toTopologicalSpace := by
    rw [hd]
    infer_instance
  have : @BorelSpace (sftOneSided A) d.toUniformSpace.toTopologicalSpace _ := by
    rw [hd]
    infer_instance
  have hT : Continuous[d.toUniformSpace.toTopologicalSpace, d.toUniformSpace.toTopologicalSpace]
      (sftShift A) := by
    rw [hd]
    exact continuous_sftShift
  have hφ' : Continuous[d.toUniformSpace.toTopologicalSpace, _] φ := by
    rw [hd]
    exact φ.continuous
  have hμe := hG.isEquilibriumState hμ hT hφ'
  rw [uniformSpace_eq_of_topology_eq hd] at hμe
  exact (H.isEquilibriumState_iff_eq_ruelleGibbsMeasure hA hθ₁ hφ).1 hμe

end IsRuelleEigentriple

/-- **Uniqueness of the equilibrium state.** Over a finite discrete alphabet, let the transition
matrix of `A` be primitive and let the potential `φ` be Lipschitz for `d_θ`, `θ < 1`. Then `φ` has
exactly one equilibrium state for the shift of `sftOneSided A`. -/
theorem existsUnique_isEquilibriumState_sftShift [MeasurableSingletonClass α] [Nonempty α]
    [DecidableEq α] (hA : (sftTransitionMatrix ℝ A).IsPrimitive) (hθ₁ : θ < 1)
    (hφ : φ ∈ sftLipschitz A θ) : ∃! μ, IsEquilibriumState (sftShift A) φ μ := by
  obtain ⟨r, h, ν, H⟩ := exists_isRuelleEigentriple hA hθ₁ hφ
  have hiff {μ : ProbabilityMeasure (sftOneSided A)} :=
    H.isEquilibriumState_iff_eq_ruelleGibbsMeasure hA hθ₁ hφ (μ := μ)
  exact ⟨⟨_, H.isProbabilityMeasure_ruelleGibbsMeasure⟩, hiff.2 rfl, fun μ hμ ↦
    ProbabilityMeasure.toMeasure_injective (hiff.1 hμ)⟩

end TauCeti
