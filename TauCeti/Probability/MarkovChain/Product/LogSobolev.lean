/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.Probability.MarkovChain.DirichletForm

import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Entropy.Product

/-!
# Logarithmic Sobolev tensorization for a pair of finite kernels

A coordinate update moves one state while keeping the other fixed. Its Dirichlet form
is the weighted sum of the two section forms. Entropy subadditivity then transports
the section inequalities to the product.

The coordinate decomposition and tensorization follow Colin Defant's
[CycleCutoff proof](https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/LsiTensorization.lean#L97-L212).
The kernel construction uses Mathlib parallel composition on the caller's state spaces.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Independently weighted updates of the first and second coordinates. -/
noncomputable def coordinatePairKernel (a b : ℝ≥0) (κ : Kernel S S) (η : Kernel T T) :
    Kernel (S × T) (S × T) :=
  ⟨fun x =>
    (a : ℝ≥0∞) • (κ ∥ₖ (Kernel.id : Kernel T T)) x +
      (b : ℝ≥0∞) • ((Kernel.id : Kernel S S) ∥ₖ η) x,
    by
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      simp only [add_apply, smul_apply, smul_eq_mul]
      exact (measurable_const.mul ((κ ∥ₖ (Kernel.id : Kernel T T)).measurable_coe hs)).add
        (measurable_const.mul (((Kernel.id : Kernel S S) ∥ₖ η).measurable_coe hs))⟩

theorem coordinatePairKernel_apply (a b : ℝ≥0) (κ : Kernel S S) (η : Kernel T T)
    (x : S × T) :
    coordinatePairKernel a b κ η x =
      (a : ℝ≥0∞) • (κ ∥ₖ (Kernel.id : Kernel T T)) x +
        (b : ℝ≥0∞) • ((Kernel.id : Kernel S S) ∥ₖ η) x :=
  (rfl)

/-- If the weights sum to one, coordinate updates form a Markov kernel. -/
theorem isMarkovKernel_coordinatePairKernel (a b : ℝ≥0) (κ : Kernel S S) (η : Kernel T T)
    [IsMarkovKernel κ] [IsMarkovKernel η] (h : a + b = 1) :
    IsMarkovKernel (coordinatePairKernel a b κ η) := by
  constructor
  intro x
  constructor
  rw [coordinatePairKernel_apply, add_apply, smul_apply, smul_apply]
  simp only [smul_eq_mul, measure_univ, mul_one, ← ENNReal.coe_add, h, ENNReal.coe_one]

variable [Fintype S] [Fintype T]

private theorem dirichletForm_weightedPair (a b : ℝ≥0) (κ η : Kernel S S)
    [IsFiniteKernel κ] [IsFiniteKernel η] (π : Measure S) (f : S → ℝ)
    (K : Kernel S S) (hK : ∀ x, K x = (a : ℝ≥0∞) • κ x + (b : ℝ≥0∞) • η x) :
    K.dirichletForm π f = a * κ.dirichletForm π f + b * η.dirichletForm π f := by
  have he x y : (K x).real {y} =
      (a : ℝ) * (κ x).real {y} + (b : ℝ) * (η x).real {y} := by
    simp only [Measure.real, hK, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul]
    · simp
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  simp only [dirichletForm_def, he, mul_add, Finset.sum_add_distrib, add_div, ← mul_div_assoc,
    Finset.mul_sum]
  congr 1 <;> congr 1 <;>
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

variable [MeasurableSingletonClass S] [MeasurableSingletonClass T]

omit [MeasurableSingletonClass S] in
private theorem dirichletForm_parallelComp_id_left (κ : Kernel S S) [IsSFiniteKernel κ]
    (μ : Measure S) (ν : Measure T) (f : S × T → ℝ) :
    (κ ∥ₖ (Kernel.id : Kernel T T)).dirichletForm (μ.prod ν) f =
      ∑ y, ν.real {y} * κ.dirichletForm μ (fun x => f (x, y)) := by
  classical
  have hstep (x x' : S) (y y' : T) : ((κ ∥ₖ (Kernel.id : Kernel T T)) (x, y)).real {(x', y')} =
      if y' = y then (κ x).real {x'} else 0 := by
    rw [parallelComp_apply, Kernel.id_apply, ← Set.singleton_prod_singleton,
      measureReal_prod_prod]
    simp only [Measure.real, Measure.dirac_apply' _ (MeasurableSet.singleton _),
      Set.indicator_apply, Set.mem_singleton_iff]
    split_ifs <;> simp_all [eq_comm]
  simp only [dirichletForm_def, Fintype.sum_prod_type]
  simp_rw [hstep, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [← Set.singleton_prod_singleton, measureReal_prod_prod, ← mul_div_assoc,
    Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring

omit [MeasurableSingletonClass T] in
private theorem dirichletForm_id_parallelComp_right (η : Kernel T T) [IsSFiniteKernel η]
    (μ : Measure S) (ν : Measure T) (f : S × T → ℝ) :
    ((Kernel.id : Kernel S S) ∥ₖ η).dirichletForm (μ.prod ν) f =
      ∑ x, μ.real {x} * η.dirichletForm ν (fun y => f (x, y)) := by
  classical
  have hstep (x x' : S) (y y' : T) : (((Kernel.id : Kernel S S) ∥ₖ η) (x, y)).real {(x', y')} =
      if x' = x then (η y).real {y'} else 0 := by
    rw [parallelComp_apply, Kernel.id_apply, ← Set.singleton_prod_singleton,
      measureReal_prod_prod]
    simp only [Measure.real, Measure.dirac_apply' _ (MeasurableSet.singleton _),
      Set.indicator_apply, Set.mem_singleton_iff]
    split_ifs <;> simp_all [eq_comm]
  have hs (x : S) (y : T) :
      (∑ x', ∑ y', (f (x, y) - f (x', y')) ^ 2 * (μ.prod ν).real {(x, y)} *
        (((Kernel.id : Kernel S S) ∥ₖ η) (x, y)).real {(x', y')}) =
      ∑ y', (f (x, y) - f (x, y')) ^ 2 * (μ.prod ν).real {(x, y)} * (η y).real {y'} := by
    simp_rw [hstep, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp
  simp only [dirichletForm_def, Fintype.sum_prod_type]
  simp_rw [hs]
  simp only [← Set.singleton_prod_singleton, measureReal_prod_prod, ← mul_div_assoc,
    Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring

/-- The weighted pair update has Dirichlet form equal to the sum of the averaged coordinate
forms, scaled by the respective rates. The rates are arbitrary nonnegative numbers. -/
theorem dirichletForm_coordinatePairKernel (a b : ℝ≥0) (κ : Kernel S S) (η : Kernel T T)
    [IsFiniteKernel κ] [IsFiniteKernel η] (μ : Measure S) (ν : Measure T)
    (f : S × T → ℝ) :
    (coordinatePairKernel a b κ η).dirichletForm (μ.prod ν) f =
      a * (∑ y, ν.real {y} * κ.dirichletForm μ (fun x => f (x, y))) +
        b * (∑ x, μ.real {x} * η.dirichletForm ν (fun y => f (x, y))) := by
  rw [dirichletForm_weightedPair a b (κ ∥ₖ (Kernel.id : Kernel T T)) ((Kernel.id : Kernel S S) ∥ₖ η)
    (μ.prod ν) f _ (coordinatePairKernel_apply a b κ η),
    dirichletForm_parallelComp_id_left, dirichletForm_id_parallelComp_right]

omit [Fintype S] in
private theorem entropy_sq_nonneg_of_mass_le_one [Finite S] (μ : Measure S)
    (hm : μ Set.univ ≤ 1) (f : S → ℝ) :
    0 ≤ μ.entropy (fun x => f x ^ 2) := by
  by_cases h0 : μ Set.univ = 0
  · simp [Measure.measure_univ_eq_zero.mp h0]
  have hfin : μ Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hm
  let ρ := (μ Set.univ)⁻¹ • μ
  have : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 hfin⟩
  have hre : μ Set.univ • ρ = μ := by
    rw [show ρ = (μ Set.univ)⁻¹ • μ from rfl, smul_smul, ENNReal.mul_inv_cancel h0 hfin, one_smul]
  have hn := ρ.entropy_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg (f x))
    Integrable.of_finite Integrable.of_finite
  have hl : Real.log (μ Set.univ).toReal ≤ 0 :=
    Real.log_nonpos ENNReal.toReal_nonneg
      (by simpa using (ENNReal.toReal_le_toReal hfin ENNReal.one_ne_top).mpr hm)
  rw [← hre, ρ.entropy_smul_measure]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hl).trans
    (mul_nonneg ENNReal.toReal_nonneg hn))

omit [Fintype S] [MeasurableSingletonClass S] in
private theorem mass_le_one_of_mul_entropy_one_nonpos (μ : Measure S) [IsFiniteMeasure μ]
    {c : ℝ} (hc : c < 0) (h : c * μ.entropy (fun _ => (1 : ℝ)) ≤ 0) :
    μ Set.univ ≤ 1 := by
  by_contra! hmass
  have hreal : 1 < μ.real Set.univ := by
    simpa [Measure.real] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top
      (measure_ne_top μ Set.univ)).mpr hmass
  have hlog := Real.log_pos hreal
  have hpos : 0 < μ.real Set.univ := by linarith
  simp only [Measure.entropy_const, Real.log_one, mul_one, mul_zero, zero_sub] at h
  exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg hc (neg_lt_zero.mpr (mul_pos hpos hlog)))

/-- A common lower bound on both rate-scaled coordinate entropy constants gives the same
logarithmic Sobolev inequality for the product. -/
theorem mul_entropy_sq_le_dirichletForm_coordinatePairKernel (a b : ℝ≥0)
    (κ : Kernel S S) (η : Kernel T T) [IsFiniteKernel κ] [IsFiniteKernel η]
    (μ : Measure S) (ν : Measure T) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}
    (hκ : ∀ g : S → ℝ, c * μ.entropy (fun x => g x ^ 2) ≤ a * κ.dirichletForm μ g)
    (hη : ∀ g : T → ℝ, c * ν.entropy (fun y => g y ^ 2) ≤ b * η.dirichletForm ν g)
    (f : S × T → ℝ) :
    c * (μ.prod ν).entropy (fun z => f z ^ 2) ≤
      (coordinatePairKernel a b κ η).dirichletForm (μ.prod ν) f := by
  rcases le_or_gt 0 c with hc | hc
  swap
  · have hμ := mass_le_one_of_mul_entropy_one_nonpos μ hc
      (by simpa only [one_pow, dirichletForm_const, mul_zero] using hκ (fun _ => 1))
    have hν := mass_le_one_of_mul_entropy_one_nonpos ν hc
      (by simpa only [one_pow, dirichletForm_const, mul_zero] using hη (fun _ => 1))
    have hmass : (μ.prod ν) Set.univ ≤ 1 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      exact (mul_le_mul' hμ hν).trans (by simp)
    exact (mul_nonpos_of_nonpos_of_nonneg hc.le
      (entropy_sq_nonneg_of_mass_le_one (μ.prod ν) hmass f)).trans (dirichletForm_nonneg _ _ _)
  have h := μ.entropy_prod_le ν (fun z => f z ^ 2)
    (Filter.Eventually.of_forall fun z => sq_nonneg (f z))
    Integrable.of_finite Integrable.of_finite
  apply (mul_le_mul_of_nonneg_left h hc).trans
  rw [dirichletForm_coordinatePairKernel, mul_add, add_comm]
  simp only [integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun y _ => ?_) (Finset.sum_le_sum fun x _ => ?_)
  · calc
      _ = ν.real {y} * (c * μ.entropy (fun x => f (x, y) ^ 2)) := by ring
      _ ≤ ν.real {y} * (a * κ.dirichletForm μ (fun x => f (x, y))) :=
        mul_le_mul_of_nonneg_left (hκ _) measureReal_nonneg
      _ = _ := by ring
  · calc
      _ = μ.real {x} * (c * ν.entropy (fun y => f (x, y) ^ 2)) := by ring
      _ ≤ μ.real {x} * (b * η.dirichletForm ν (fun y => f (x, y))) :=
        mul_le_mul_of_nonneg_left (hη _) measureReal_nonneg
      _ = _ := by ring

/-- For probability marginals, the product entropy inequality holds at a constant exactly
when both coordinate inequalities hold at the same constant after scaling their rates. -/
theorem forall_mul_entropy_sq_le_dirichletForm_coordinatePairKernel_iff (a b : ℝ≥0)
    (κ : Kernel S S) (η : Kernel T T) [IsFiniteKernel κ] [IsFiniteKernel η]
    (μ : Measure S) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ) :
    (∀ f : S × T → ℝ, c * (μ.prod ν).entropy (fun z => f z ^ 2) ≤
      (coordinatePairKernel a b κ η).dirichletForm (μ.prod ν) f) ↔
      (∀ g : S → ℝ, c * μ.entropy (fun x => g x ^ 2) ≤ a * κ.dirichletForm μ g) ∧
      (∀ g : T → ℝ, c * ν.entropy (fun y => g y ^ 2) ≤ b * η.dirichletForm ν g) := by
  constructor
  · intro h
    constructor
    · intro g
      have hw : ∑ y, ν.real {y} = 1 := by simp [sum_measureReal_singleton]
      have he : (μ.prod ν).entropy (fun z => g z.1 ^ 2) = μ.entropy (fun x => g x ^ 2) := by
        rw [Measure.entropy_def, Measure.entropy_def,
          integral_fun_fst (fun x => g x ^ 2 * Real.log (g x ^ 2)),
          integral_fun_fst (fun x => g x ^ 2)]
        simp [Measure.real]
      have hh := h (fun z => g z.1)
      simpa only [he, dirichletForm_coordinatePairKernel, dirichletForm_const, mul_zero,
        sum_const_zero, add_zero, ← Finset.sum_mul, hw, one_mul] using hh
    · intro g
      have hw : ∑ x, μ.real {x} = 1 := by simp [sum_measureReal_singleton]
      have he : (μ.prod ν).entropy (fun z => g z.2 ^ 2) = ν.entropy (fun y => g y ^ 2) := by
        rw [Measure.entropy_def, Measure.entropy_def,
          integral_fun_snd (fun y => g y ^ 2 * Real.log (g y ^ 2)),
          integral_fun_snd (fun y => g y ^ 2)]
        simp [Measure.real]
      have hh := h (fun z => g z.2)
      simpa only [he, dirichletForm_coordinatePairKernel, dirichletForm_const, mul_zero,
        sum_const_zero, zero_add, ← Finset.sum_mul, hw, one_mul] using hh
  · rintro ⟨hκ, hη⟩ f
    exact mul_entropy_sq_le_dirichletForm_coordinatePairKernel a b κ η μ ν hκ hη f

end ProbabilityTheory.Kernel
