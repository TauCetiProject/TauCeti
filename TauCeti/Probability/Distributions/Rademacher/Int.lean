/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
public import Mathlib.Probability.Distributions.Uniform
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The fair-sign law on the integers

The integer Rademacher law `signLaw` assigns half the mass to each of `1` and `-1`.
It is invariant under negation, its image in the reals is `rademacherMeasure`, and it has maximal
span `2` on `1 + 2ℤ`.
It is the image of the uniform law on the signs `ℤˣ`, and on a finite product the image of the
uniform law on sign vectors is the product of copies of `signLaw`, or of `rademacherMeasure` in
the reals. So the product of copies of `signLaw` is the uniform law on the integer vectors whose
coordinates are signs (`pi_signLaw_eq_uniformOn`), and expectations under a product of copies of
`rademacherMeasure` are averages over the sign vectors (`integral_pi_rademacherMeasure`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace TauCeti.Probability

/-- The fair-sign law on `ℤ`, given by a Bernoulli measure with parameter `1 / 2`. -/
noncomputable def signLaw : Measure ℤ :=
  Ber((-1 : ℤ), 1, ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩)

/-- The fair-sign law is the equally weighted sum of the Dirac masses at `-1` and `1`. -/
theorem signLaw_eq :
    signLaw =
      (1 / 2 : ℝ≥0) • Measure.dirac (-1 : ℤ) + (1 / 2 : ℝ≥0) • Measure.dirac 1 := by
  rw [signLaw, bernoulliMeasure_def]
  congr 2
  · ext
    norm_num

/-- The mass of a set under `signLaw` is half the number of signs it contains. -/
@[simp low] theorem signLaw_apply {s : Set ℤ} :
    signLaw s = (2 : ℝ≥0∞)⁻¹ * (s.indicator 1 (1 : ℤ) + s.indicator 1 (-1)) := by
  rw [signLaw_eq, mul_add]
  simp only [_root_.add_apply, _root_.smul_apply, Measure.dirac_apply, ENNReal.smul_def]
  rw [add_comm]
  simp [one_div]

/-- The integer fair-sign law is a probability measure. -/
instance isProbabilityMeasure_signLaw : IsProbabilityMeasure signLaw := by
  rw [signLaw]
  infer_instance

/-- A singleton has mass `2⁻¹` at either sign and zero elsewhere. -/
@[simp] theorem signLaw_singleton (x : ℤ) :
    signLaw {x} = if x = 1 ∨ x = -1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  rw [signLaw_apply]
  by_cases hp : x = 1 <;> by_cases hn : x = -1 <;>
    simp_all [eq_comm]

/-- The integer fair-sign law is invariant under reflection in the origin. -/
theorem signLaw_map_neg : signLaw.map (fun x : ℤ ↦ -x) = signLaw := by
  rw [signLaw_eq, Measure.map_add _ _ measurable_neg]
  rw [Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable]
  simp [add_comm]

/-- The integer fair-sign law is invariant under negation. -/
instance : signLaw.IsNegInvariant :=
  ⟨by simpa only [Measure.neg_def] using signLaw_map_neg⟩

/-- The integer fair-sign law has maximal span `2`, carried by the odd integers `1 + 2ℤ`. -/
theorem hasMaximalSpan_signLaw : signLaw.HasMaximalSpan 1 2 := by
  rw [signLaw, Measure.hasMaximalSpan_bernoulliMeasure_iff]
  norm_num

/-- Casting the integer fair-sign law to `ℝ` gives the Rademacher law. -/
@[simp] theorem signLaw_map_intCast : signLaw.map (Int.cast : ℤ → ℝ) = rademacherMeasure := by
  rw [signLaw, map_bernoulliMeasure, Int.cast_neg, Int.cast_one]
  rw [rademacherMeasure_eq, bernoulliMeasure_def]
  congr 2
  ext
  norm_num

/-- An integer variable with the fair-sign law, viewed in `ℝ`, has the Rademacher law. -/
theorem _root_.ProbabilityTheory.HasLaw.intCast_of_signLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℤ} (h : HasLaw X signLaw P) :
    HasLaw (fun ω ↦ (X ω : ℝ)) rademacherMeasure P :=
  HasLaw.fun_comp ⟨Measurable.of_discrete.aemeasurable, signLaw_map_intCast⟩ h

/-- An integer variable with the fair-sign law equals `1` or `-1` almost surely. -/
theorem _root_.ProbabilityTheory.HasLaw.ae_eq_one_or_eq_neg_one_of_signLaw {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℤ} (h : HasLaw X signLaw P) :
    ∀ᵐ ω ∂P, X ω = 1 ∨ X ω = -1 := by
  filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    h.intCast_of_signLaw.map_eq] with ω hω
  exact_mod_cast hω

/-- The uniform law on the signs `ℤˣ`, viewed in `ℤ`, is the fair-sign law. -/
theorem uniformOfFinset_univ_map_val_eq_signLaw :
    (Measure.uniformOfFinset (Finset.univ : Finset ℤˣ)).map Units.val = signLaw := by
  simp only [Measure.uniformOfFinset,
    Measure.map_finset_sum Measurable.of_discrete.aemeasurable,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_dirac' Measurable.of_discrete]
  ext s
  simp [UnitsInt.univ, signLaw_eq, add_comm, ENNReal.smul_def]

/-- The uniform law on sign vectors indexed by a finite type, viewed in `ℤ`, is the product of
copies of the fair-sign law. -/
theorem uniformOfFinset_univ_map_pi_val_eq_pi_signLaw {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Measure.uniformOfFinset (Finset.univ : Finset (ι → ℤˣ))).map (fun ε i ↦ (ε i : ℤ)) =
      Measure.pi fun _ : ι ↦ signLaw := by
  have hpi : Measure.pi (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset ℤˣ)) =
      Measure.uniformOfFinset (Finset.univ : Finset (ι → ℤˣ)) := by
    simpa only [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
      using (uniformOn_univ_pi (Ω := fun _ : ι ↦ ℤˣ)).symm
  rw [← hpi, Measure.pi_map_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)]
  simp only [uniformOfFinset_univ_map_val_eq_signLaw]

/-- The product of copies of the fair-sign law over a finite type is the uniform law on the integer
vectors whose coordinates are signs, that is, units of `ℤ`. -/
theorem pi_signLaw_eq_uniformOn {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι ↦ signLaw) = uniformOn {v : ι → ℤ | ∀ i, IsUnit (v i)} := by
  classical
  have hbij : Set.BijOn (fun (ε : ι → ℤˣ) i ↦ (ε i : ℤ)) Set.univ {v | ∀ i, IsUnit (v i)} :=
    ⟨fun ε _ i ↦ (ε i).isUnit, fun _ _ _ _ h ↦ funext fun i ↦ Units.ext (congrFun h i),
      fun _ hv ↦ ⟨fun i ↦ (hv i).unit, trivial, rfl⟩⟩
  rw [← uniformOfFinset_univ_map_pi_val_eq_pi_signLaw, ← hbij.map_uniformOn, ← Finset.coe_univ,
    Finset.uniformOn_coe_finset_eq_uniformOfFinset]

/-- The uniform law on sign vectors indexed by a finite type, viewed in `ℝ`, is the product of
copies of the Rademacher law. -/
theorem uniformOfFinset_univ_map_pi_val_eq_pi_rademacherMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    (Measure.uniformOfFinset (Finset.univ : Finset (ι → ℤˣ))).map (fun ε i ↦ ((ε i : ℤ) : ℝ)) =
      Measure.pi fun _ : ι ↦ rademacherMeasure := by
  simp_rw [← signLaw_map_intCast]
  rw [← Measure.pi_map_pi fun _ ↦ Measurable.of_discrete.aemeasurable,
    ← uniformOfFinset_univ_map_pi_val_eq_pi_signLaw,
    Measure.map_map (by fun_prop) Measurable.of_discrete, Function.comp_def]

/-- The expectation of `F` under a finite product of copies of the Rademacher law is the average of
`F` over the sign vectors. -/
theorem integral_pi_rademacherMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F : (ι → ℝ) → E) :
    ∫ x, F x ∂Measure.pi (fun _ : ι ↦ rademacherMeasure) =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ • ∑ ε : ι → ℤˣ, F fun i ↦ ((ε i : ℤ) : ℝ) := by
  rw [← uniformOfFinset_univ_map_pi_val_eq_pi_rademacherMeasure,
    ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.integral_map_uniformOn_finset]
  simp

end TauCeti.Probability
