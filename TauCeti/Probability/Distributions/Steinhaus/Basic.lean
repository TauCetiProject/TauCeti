/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# The contraction principle for independent unit-circle variables

A family `r : ι → Ω → Circle` is a family of *independent phases* (Steinhaus variables) if the
`r i` are measurable and independent and the law of each `r i` is invariant under every rotation
of the circle. Such a law is a rotation-invariant probability measure on the compact group
`Circle`, hence its Haar probability measure, so the joint law of finitely many independent phases
does not depend on the probability space carrying them. In particular the `Lᵖ` norm of a phase
sum `∑ i, r i • x i` is the same for every model of the phases, and it does not change when the
phases are rotated by fixed points of the circle.

The main result is the contraction principle with constant one: for complex coefficients
`‖c i‖ ≤ 1` and every `1 ≤ p ≤ ∞`,
`‖∑ i, (c i * r i) • x i‖_p ≤ ‖∑ i, r i • x i‖_p` in any complex normed space. Writing one
coefficient at a time as the midpoint of two points of the circle and applying the triangle
inequality in `Lᵖ` reduces it to the rotation invariance. Taking `0`-`1` coefficients shows that
deleting terms of a phase sum does not increase its `Lᵖ` norm.

## Main declarations

* `TauCeti.Probability.IndependentPhases`: independent, rotation-invariant unit-circle variables.
* `TauCeti.Probability.independentPhases_pi`: the coordinates of a finite product of a
  rotation-invariant probability measure on the circle are independent phases.
* `TauCeti.Probability.IndependentPhases.const_mul`: rotated phases are independent phases.
* `TauCeti.Probability.IndependentPhases.isHaarMeasure_map` and
  `TauCeti.Probability.IndependentPhases.map_eq_map`: each phase has the Haar law of the circle,
  so any two phases have the same law.
* `TauCeti.Probability.IndependentPhases.map_pi_eq_map_pi` and
  `TauCeti.Probability.IndependentPhases.identDistrib`: any two finite families of independent
  phases indexed by the same type have the same joint law.
* `TauCeti.Probability.IndependentPhases.eLpNorm_sum_smul_eq`: the `Lᵖ` norm of a phase sum does
  not depend on the model, and `TauCeti.Probability.IndependentPhases.eLpNorm_sum_mul_smul_eq`:
  nor on rotations of the coefficients.
* `TauCeti.Probability.IndependentPhases.eLpNorm_sum_mul_smul_le`: the contraction principle.
* `TauCeti.Probability.IndependentPhases.eLpNorm_sum_subset_smul_le`: deleting terms is
  contractive.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Proposition 3.2.10.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A family of *independent phases* (Steinhaus variables): measurable, independent unit-circle
variables whose individual laws are invariant under every rotation of the circle. On a probability
space each `r i` then has the Haar law of the circle. -/
structure IndependentPhases (μ : Measure Ω) (r : ι → Ω → Circle) : Prop where
  /-- Each phase is measurable. -/
  measurable : ∀ i, Measurable (r i)
  /-- The phases are mutually independent. -/
  iIndepFun : iIndepFun r μ
  /-- The law of each phase is invariant under every rotation of the circle. -/
  map_mul_left : ∀ i (a : Circle), μ.map (fun ω ↦ a * r i ω) = μ.map (r i)

/-- The coordinate projections of a finite product of a rotation-invariant probability measure on
the circle, for instance its Haar probability measure, are independent phases. -/
theorem independentPhases_pi [Fintype ι] (ν : Measure Circle) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] :
    IndependentPhases (Measure.pi fun _ : ι ↦ ν) (fun i ω ↦ ω i) where
  measurable i := measurable_pi_apply i
  iIndepFun := iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  map_mul_left i a := by
    rw [show (fun ω : ι → Circle ↦ a * ω i) = (a * ·) ∘ fun ω ↦ ω i from rfl,
      ← Measure.map_map (measurable_const_mul a) (measurable_pi_apply i),
      (measurePreserving_eval _ i).map_eq, map_mul_left_eq_self]

namespace IndependentPhases

variable {r : ι → Ω → Circle}

/-- Rotating each phase by a fixed point of the circle gives independent phases again. -/
theorem const_mul (h : IndependentPhases μ r) (a : ι → Circle) :
    IndependentPhases μ (fun i ω ↦ a i * r i ω) where
  measurable i := (measurable_const_mul (a i)).comp (h.measurable i)
  iIndepFun := h.iIndepFun.comp (fun i z ↦ a i * z) fun i ↦ measurable_const_mul (a i)
  map_mul_left i b := by
    have h₁ := h.map_mul_left i (b * a i)
    have h₂ := h.map_mul_left i (a i)
    simp only [mul_assoc] at h₁
    rw [h₁, h₂]

/-- The law of each phase is a Haar measure on the circle. -/
theorem isHaarMeasure_map (h : IndependentPhases μ r) (i : ι) : (μ.map (r i)).IsHaarMeasure := by
  have := h.iIndepFun.isProbabilityMeasure
  have : (μ.map (r i)).IsMulLeftInvariant := ⟨fun a ↦ by
    rw [Measure.map_map (measurable_const_mul a) (h.measurable i)]
    exact h.map_mul_left i a⟩
  exact Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ (by simp)
    (by simp) (measure_ne_top _ _)

/-- Rotation invariance determines the law of a phase: any two phases, on possibly different
probability spaces, have the same law, namely the Haar probability measure of the circle. -/
theorem map_eq_map {Ω' ι' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} {r' : ι' → Ω' → Circle}
    (h : IndependentPhases μ r) (h' : IndependentPhases μ' r') (i : ι) (j : ι') :
    μ.map (r i) = μ'.map (r' j) := by
  have := h.iIndepFun.isProbabilityMeasure
  have := h'.iIndepFun.isProbabilityMeasure
  have := h.isHaarMeasure_map i
  have := h'.isHaarMeasure_map j
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Any two finite families of independent phases indexed by the same type, on possibly different
probability spaces, have the same joint law. -/
theorem map_pi_eq_map_pi [Finite ι] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {r' : ι → Ω' → Circle} (h : IndependentPhases μ r) (h' : IndependentPhases μ' r') :
    μ.map (fun ω i ↦ r i ω) = μ'.map (fun ω i ↦ r' i ω) := by
  have := Fintype.ofFinite ι
  have := h.iIndepFun.isProbabilityMeasure
  have := h'.iIndepFun.isProbabilityMeasure
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (h.measurable i).aemeasurable).1 h.iIndepFun,
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (h'.measurable i).aemeasurable).1 h'.iIndepFun]
  congr 1
  funext i
  exact h.map_eq_map h' i i

/-- Any two finite families of independent phases indexed by the same type are identically
distributed. -/
theorem identDistrib [Finite ι] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {r' : ι → Ω' → Circle} (h : IndependentPhases μ r) (h' : IndependentPhases μ' r') :
    IdentDistrib (fun ω i ↦ r i ω) (fun ω i ↦ r' i ω) μ μ' where
  aemeasurable_fst := (Measurable.of_eval h.measurable).aemeasurable
  aemeasurable_snd := (Measurable.of_eval h'.measurable).aemeasurable
  map_eq := h.map_pi_eq_map_pi h'

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A phase sum with scalar coefficients is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_sum_mul_smul [Fintype ι] (h : IndependentPhases μ r) (c : ι → ℂ)
    (x : ι → X) : AEStronglyMeasurable (fun ω ↦ ∑ i, (c i * r i ω) • x i) μ :=
  Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    ((Circle.measurable_coe.comp (h.measurable i)).const_mul (c i)).aestronglyMeasurable.smul_const
      (x i)

/-- The `Lᵖ` norm of a phase sum does not depend on the model of the phases: any two families of
independent phases give the same norm, for every exponent `p`. -/
theorem eLpNorm_sum_smul_eq [Fintype ι] {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {r' : ι → Ω' → Circle} (h : IndependentPhases μ r) (h' : IndependentPhases μ' r') (x : ι → X)
    (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ =
      eLpNorm (fun ω ↦ ∑ i, (r' i ω : ℂ) • x i) p μ' := by
  let F : (ι → Circle) → ℝ := fun z ↦ ‖∑ i, (z i : ℂ) • x i‖
  have hF : Measurable F := by fun_prop
  rw [← eLpNorm_norm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i)
      (by simpa using h.aestronglyMeasurable_sum_mul_smul 1 x),
    ← eLpNorm_norm (fun ω ↦ ∑ i, (r' i ω : ℂ) • x i)
      (by simpa using h'.aestronglyMeasurable_sum_mul_smul 1 x)]
  simpa [F, Function.comp_def] using ((h.identDistrib h').comp hF).eLpNorm_eq p

/-- Rotating every coefficient of a phase sum by a point of the circle does not change its
`Lᵖ` norm, for every exponent `p`. -/
theorem eLpNorm_sum_mul_smul_eq [Fintype ι] (h : IndependentPhases μ r) (a : ι → Circle)
    (x : ι → X) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, ((a i : ℂ) * r i ω) • x i) p μ =
      eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ := by
  simpa using (h.const_mul a).eLpNorm_sum_smul_eq h x p

/-- **Contraction principle for independent phases.** Multiplying the terms of a phase sum by
complex coefficients of modulus at most one does not increase its `Lᵖ` norm, `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_sum_mul_smul_le [Fintype ι] (h : IndependentPhases μ r)
    (x : ι → X) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, (c i * r i ω) • x i) p μ ≤
      eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ := by
  classical
  set B := eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ
  -- Induct on the set of coefficients that are not yet points of the circle.
  suffices H : ∀ s : Finset ι, ∀ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) →
      (∀ i ∉ s, ∃ a : Circle, c i = a) → eLpNorm (fun ω ↦ ∑ i, (c i * r i ω) • x i) p μ ≤ B from
    H univ c hc (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c _ hcirc
    choose a ha using fun i ↦ hcirc i (Finset.notMem_empty i)
    simp_rw [ha]
    exact (h.eLpNorm_sum_mul_smul_eq a x p).le
  | insert i₀ s _ ih =>
    intro c hc hcirc
    obtain ⟨u, v, huv⟩ := Circle.exists_coe_add_coe_eq_two_mul (hc i₀)
    -- Replace the coefficient at `i₀` by each of the two points of the circle `u` and `v`.
    have hupd (w : Circle) :
        eLpNorm (fun ω ↦ ∑ i, (Function.update c i₀ (w : ℂ) i * r i ω) • x i) p μ ≤ B := by
      refine ih _ (fun i ↦ ?_) fun i hi ↦ ?_
      · rcases eq_or_ne i i₀ with rfl | hne
        · simp
        · simpa [Function.update_of_ne hne] using hc i
      · rcases eq_or_ne i i₀ with rfl | hne
        · exact ⟨w, by simp⟩
        · simpa [Function.update_of_ne hne] using hcirc i (by simp [hne, hi])
    -- The phase sum for `c` is the average of the two updated phase sums.
    have hsplit : (fun ω ↦ ∑ i, (c i * r i ω) • x i) = (2⁻¹ : ℂ) •
        ((fun ω ↦ ∑ i, (Function.update c i₀ (u : ℂ) i * r i ω) • x i) +
          fun ω ↦ ∑ i, (Function.update c i₀ (v : ℂ) i * r i ω) • x i) := by
      ext ω
      simp only [Pi.smul_apply, Pi.add_apply, ← Finset.sum_add_distrib, Finset.smul_sum,
        ← add_smul, smul_smul]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • x i) ?_
      rcases eq_or_ne i i₀ with rfl | hne
      · simp only [Function.update_self]
        linear_combination (-(2⁻¹ : ℂ) * r i ω) * huv
      · simp only [Function.update_of_ne hne]
        ring
    rw [hsplit, eLpNorm_const_smul]
    calc ‖(2⁻¹ : ℂ)‖ₑ * eLpNorm (_ + _) p μ
        ≤ ‖(2⁻¹ : ℂ)‖ₑ * (B + B) := by
          gcongr
          exact (eLpNorm_add_le hp).trans (add_le_add (hupd u) (hupd v))
      _ = B := by
          rw [← two_mul, ← mul_assoc, show ‖(2⁻¹ : ℂ)‖ₑ = 2⁻¹ by simp [← ofReal_norm],
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- Deleting terms of a phase sum does not increase its `Lᵖ` norm, `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_sum_subset_smul_le [Fintype ι] (h : IndependentPhases μ r) (x : ι → X)
    (s : Finset ι) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, (r i ω : ℂ) • x i) p μ ≤
      eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ) • x i) p μ := by
  classical
  have hc : ∀ i, ‖(if i ∈ s then 1 else 0 : ℂ)‖ ≤ 1 := fun i ↦ by
    by_cases hi : i ∈ s <;> simp [hi]
  refine le_of_eq_of_le ?_ (h.eLpNorm_sum_mul_smul_le x hc hp)
  congr 1
  ext ω
  simp [ite_mul, ite_smul, Finset.sum_ite_mem]

end IndependentPhases

end TauCeti.Probability
