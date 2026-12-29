/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Dynamics.BirkhoffSum.BowenProperty
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Gibbs
public import TauCeti.Dynamics.Specification.Basic
public import TauCeti.Dynamics.SymbolicDynamics.TwoSidedShift
import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Compact
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.Ergodic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Bernoulli
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Expansive
import TauCeti.Dynamics.LocalProduct.FullShift
import TauCeti.Dynamics.LocalProduct.Specification
import TauCeti.Examples.Dynamics.Specification.Swap
import TauCeti.InformationTheory.LabelEntropy.Weighted
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.Probability.Ergodic.Bernoulli.TwoSided

/-!
# Examples for Bowen's uniqueness theorem

* On the two-sided full shift over a finite alphabet, the Bernoulli measure whose letter `a` has
  mass proportional to `exp (f a)` is the only equilibrium state of the potential `x ↦ f (x 0)`
  (`TauCeti.Examples.BowenUniqueness.isEquilibriumState_shift_iff_eq_infinitePi`). It is a Gibbs
  measure (`TauCeti.Examples.BowenUniqueness.isGibbsMeasure_shift_infinitePi`).
* The swap of two points has exactly one equilibrium state for every potential, and it is ergodic
  (`TauCeti.Examples.BowenUniqueness.exists_ergodic_forall_isEquilibriumState_iff_eq`). The swap has
  weak specification but is not topologically mixing (`TauCeti.not_isTopologicallyMixing_not`), so
  ergodicity is the right conclusion in Bowen's theorem.
-/

public section

open Dynamics MeasureTheory Set SymbolicDynamics.FullShift

namespace TauCeti.Examples.BowenUniqueness

section FullShift

attribute [local instance] twoSidedMetricSpace

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

/-- A potential depending on the coordinate `0` has the Bowen property on the two-sided full
shift, with the constant `0`. -/
theorem hasBowenProperty_shift_comp_eval_zero (f : α → ℝ) :
    HasBowenProperty (shift (1 : ℤ)) fun x : ℤ → α ↦ f (x 0) := by
  refine hasBowenProperty_iff.2 ⟨1 / 2, by norm_num, 0, le_rfl, fun n x y h ↦ ?_⟩
  suffices h' : birkhoffSum (shift (1 : ℤ)) (fun x : ℤ → α ↦ f (x 0)) n x =
      birkhoffSum (shift (1 : ℤ)) (fun x : ℤ → α ↦ f (x 0)) n y by simp [h']
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact congrArg f (dist_twoSided_le_iff.1 ((h j (Finset.mem_range.1 hj)).trans_eq
    (pow_one _).symm) 0 (by simp))

/-- The two-sided full shift over a finite alphabet has weak specification. -/
theorem hasWeakSpecification_shift [Finite α] [Nonempty α] :
    HasWeakSpecification (shift (1 : ℤ) : (ℤ → α) → ℤ → α) := by
  have := (isTopologicallyMixing_shiftHomeomorph (A := α)).isTopologicallyTransitive
  rw [← coe_shiftHomeomorph]
  exact hasHyperbolicLocalProductStructure_shiftHomeomorph.hasWeakSpecification

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- On the two-sided full shift, the free energy of an invariant probability for the potential
`x ↦ f (x 0)` is at most `log (∑ b, exp (f b))`: the entropy is at most that of the zeroth
coordinate, and Gibbs' inequality applies. -/
private theorem measureEntropy_shift_add_integral_le (f : α → ℝ) {η : ProbabilityMeasure (ℤ → α)}
    (hη : η ∈ invariantProbabilities (shift (1 : ℤ))) :
    (measureEntropy (η : Measure (ℤ → α)) (shift (1 : ℤ)) : EReal) +
      (∫ x, f (x 0) ∂(η : Measure (ℤ → α)) : ℝ) ≤ (Real.log (∑ b, Real.exp (f b)) : EReal) := by
  let e : (ℤ → α) ≃ᵐ (ℤ → α) := (shiftHomeomorph (1 : ℤ)).toMeasurableEquiv
  have hcoe : ⇑e = shift (1 : ℤ) := coe_shiftHomeomorph 1
  have hexp : IsExpansive e.toEquiv (1 / 2) := isExpansive_shiftHomeomorph
  rw [← hcoe] at hη ⊢
  have hent : measureEntropy (η : Measure (ℤ → α)) e ≤
      ENNReal.ofReal (labelEntropy (η : Measure (ℤ → α)) fun x ↦ x 0) := by
    rw [← countablePartitionEntropy_eq_ofReal_labelEntropy]
    exact (hexp.measureEntropy_eq_partitionEntropyRate_of_finite
      (mem_invariantProbabilities.1 hη) (measurable_pi_apply 0) fun x y hxy ↦ by
        rw [← pow_one (1 / 2 : ℝ), dist_twoSided_le_iff]
        intro i hi
        obtain rfl : i = 0 := by omega
        exact hxy).trans_le (partitionEntropyRate_le _ _ _)
  have h₁ := labelEntropy_add_integral_le_log_sum_exp (μ := (η : Measure (ℤ → α)))
    (measurable_pi_apply 0) f
  have h₂ := EReal.coe_ennreal_le_coe_ennreal_iff.2 hent
  rw [EReal.coe_ennreal_ofReal, max_eq_left (labelEntropy_nonneg _)] at h₂
  exact (add_le_add_left h₂ _).trans (by exact_mod_cast h₁)

omit [DiscreteTopology α] [TopologicalSpace α] in
/-- The Bernoulli measure whose letter `a` has mass `exp (f a) / ∑ b, exp (f b)` has free energy
`log (∑ b, exp (f b))`. -/
private theorem measureEntropy_shift_add_integral_infinitePi (f : α → ℝ) (p : Measure α)
    [IsProbabilityMeasure p] (hp : ∀ a, p.real {a} = Real.exp (f a) / ∑ b, Real.exp (f b)) :
    (measureEntropy (Measure.infinitePi fun _ : ℤ ↦ p) (shift (1 : ℤ)) : EReal) +
      (∫ x : ℤ → α, f (x 0) ∂(Measure.infinitePi fun _ : ℤ ↦ p) : ℝ) =
        (Real.log (∑ b, Real.exp (f b)) : EReal) := by
  have := nonempty_of_isProbabilityMeasure p
  have hZ : 0 < ∑ b, Real.exp (f b) :=
    Finset.sum_pos (fun a _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hterm (a : α) : Real.negMulLog (p.real {a}) + p.real {a} * f a =
      p.real {a} * Real.log (∑ b, Real.exp (f b)) := by
    rw [Real.negMulLog, hp, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  have hsum : ∑ a, p.real {a} = 1 := by
    simp_rw [hp]
    rw [← Finset.sum_div, div_self hZ.ne']
  have hreal : labelEntropy p id + ∫ a, f a ∂p = Real.log (∑ b, Real.exp (f b)) := by
    rw [labelEntropy_def, integral_fintype .of_finite]
    simp only [preimage_id, smul_eq_mul]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.sum_mul, hsum,
      one_mul]
  have hint : ∫ x : ℤ → α, f (x 0) ∂(Measure.infinitePi fun _ : ℤ ↦ p) = ∫ a, f a ∂p := by
    have h := integral_map (μ := Measure.infinitePi fun _ : ℤ ↦ p) (φ := Function.eval 0)
      (measurable_pi_apply 0).aemeasurable (Measurable.of_discrete (f := f)).aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at h
    exact h.symm
  rw [measureEntropy_bernoulliShift_twoSided p, countablePartitionEntropy_eq_ofReal_labelEntropy,
    EReal.coe_ennreal_ofReal, max_eq_left (labelEntropy_nonneg _), hint, ← EReal.coe_add, hreal]

/-- **Check: Bernoulli measures as equilibrium states.** On the two-sided full shift over a finite
alphabet, the Bernoulli measure whose letter `a` has mass `exp (f a) / ∑ b, exp (f b)` is the only
equilibrium state of the potential `x ↦ f (x 0)`. -/
theorem isEquilibriumState_shift_iff_eq_infinitePi (f : α → ℝ) (p : Measure α)
    [IsProbabilityMeasure p] (hp : ∀ a, p.real {a} = Real.exp (f a) / ∑ b, Real.exp (f b))
    {ν : ProbabilityMeasure (ℤ → α)} :
    IsEquilibriumState (shift (1 : ℤ)) (fun x : ℤ → α ↦ f (x 0)) ν ↔
      ν = ⟨Measure.infinitePi fun _ : ℤ ↦ p, inferInstance⟩ := by
  have := nonempty_of_isProbabilityMeasure p
  let φ : C(ℤ → α, ℝ) := ⟨fun x ↦ f (x 0), by fun_prop⟩
  let T : Equiv.Perm (ℤ → α) := (shiftHomeomorph (1 : ℤ)).toEquiv
  let μ : ProbabilityMeasure (ℤ → α) := ⟨Measure.infinitePi fun _ : ℤ ↦ p, inferInstance⟩
  have hcoe : ⇑T = shift (1 : ℤ) := coe_shiftHomeomorph 1
  have hT : Continuous T := (shiftHomeomorph (1 : ℤ)).continuous
  have hμ : μ ∈ invariantProbabilities (shift (1 : ℤ)) := mem_invariantProbabilities.2
    (Measure.ergodic_shift_one_infinitePi_const p).toMeasurePreserving
  have hμe : IsEquilibriumState (shift (1 : ℤ)) φ μ :=
    (isEquilibriumState_iff_isMaxOn (hcoe ▸ hT) φ.continuous).2 ⟨hμ, isMaxOn_iff.2 fun η hη ↦
      (measureEntropy_shift_add_integral_le f hη).trans_eq
        (measureEntropy_shift_add_integral_infinitePi f p hp).symm⟩
  obtain ⟨μ₀, -, -, -, hμ₀⟩ := IsExpansive.exists_forall_isEquilibriumState_iff_eq (T := T)
    isExpansive_shiftHomeomorph (by norm_num) hT (hcoe ▸ hasWeakSpecification_shift) φ
    (hcoe ▸ hasBowenProperty_shift_comp_eval_zero f)
  rw [hcoe] at hμ₀
  rw [← (hμ₀ μ).1 hμe] at hμ₀
  exact hμ₀ ν

/-- The Bernoulli measure whose letter `a` has mass `exp (f a) / ∑ b, exp (f b)` is a Gibbs measure
for the potential `x ↦ f (x 0)` on the two-sided full shift. -/
theorem isGibbsMeasure_shift_infinitePi (f : α → ℝ) (p : Measure α) [IsProbabilityMeasure p]
    (hp : ∀ a, p.real {a} = Real.exp (f a) / ∑ b, Real.exp (f b)) :
    IsGibbsMeasure (shift (1 : ℤ)) (fun x : ℤ → α ↦ f (x 0))
      (Measure.infinitePi fun _ : ℤ ↦ p) := by
  have := nonempty_of_isProbabilityMeasure p
  have h := (isEquilibriumState_shift_iff_eq_infinitePi f p hp).2 rfl
  have hspec := hasWeakSpecification_shift (α := α)
  have hφ := hasBowenProperty_shift_comp_eval_zero f
  rw [← coe_shiftHomeomorph] at h hspec hφ ⊢
  exact ((isExpansive_shiftHomeomorph.isEquilibriumState_iff_isGibbsMeasure (by norm_num)
    (shiftHomeomorph (1 : ℤ)).continuous hspec ⟨fun x ↦ f (x 0), by fun_prop⟩ hφ).1 h).2

end FullShift

section Swap

variable {X : Type*} [MetricSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]

/-- **Check: the swap of two points.** Let `T` move every point to every other point, so that the
space has at most two points and `T` swaps them. Every potential has exactly one equilibrium state,
and it is ergodic. -/
theorem exists_ergodic_forall_isEquilibriumState_iff_eq {T : X → X}
    (hswap : ∀ z w : X, z = w ∨ T z = w) (φ : X → ℝ) :
    ∃ μ : ProbabilityMeasure X, Ergodic T (μ : Measure X) ∧
      ∀ ν, IsEquilibriumState T φ ν ↔ ν = μ := by
  have hinv : Function.Involutive T :=
    fun z ↦ (hswap (T z) z).elim (fun h ↦ by rw [h, h]) id
  let a := Classical.arbitrary X
  have hX (z : X) : z = a ∨ z = T a := (hswap a z).imp Eq.symm Eq.symm
  have : Finite X := finite_univ_iff.1 ((toFinite {a, T a}).subset fun z _ ↦ hX z)
  -- Distinct points are more than some `δ > 0` apart.
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ x y : X, x ≠ y → δ < dist x y := by
    rcases eq_or_ne a (T a) with h | h
    · refine ⟨1, one_pos, fun x y hxy ↦ (hxy ?_).elim⟩
      rw [(hX x).elim id (·.trans h.symm), (hX y).elim id (·.trans h.symm)]
    · refine ⟨dist a (T a) / 2, half_pos (dist_pos.2 h), fun x y hxy ↦ ?_⟩
      have := dist_pos.2 h
      rcases hX x with rfl | rfl <;> rcases hX y with rfl | rfl <;>
        first | exact (hxy rfl).elim | linarith [dist_comm a (T a)]
  have hexp : IsExpansive (hinv.toPerm T) δ :=
    isExpansive_iff.2 fun x y hxy ↦ ⟨0, by simpa using hsep x y hxy⟩
  have hφ : HasBowenProperty (hinv.toPerm T) φ := by
    refine hasBowenProperty_iff.2 ⟨δ, hδ, 0, le_rfl, fun n x y h ↦ ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · obtain rfl : x = y := by_contra fun hxy ↦ (h 0 hn).not_gt (hsep x y hxy)
      simp
  obtain ⟨μ, hμ, -, -, h⟩ := hexp.exists_forall_isEquilibriumState_iff_eq hδ
    continuous_of_discreteTopology (hasWeakSpecification_of_eq_or_apply_eq hswap)
    ⟨φ, continuous_of_discreteTopology⟩ hφ
  exact ⟨μ, hμ, h⟩

end Swap

end TauCeti.Examples.BowenUniqueness
