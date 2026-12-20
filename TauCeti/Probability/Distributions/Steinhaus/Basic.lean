/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.MidpointConvex
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Independent unit-circle variables and the contraction principle

A family `r : ι → Ω → Circle` of *independent phases* (Steinhaus variables) consists of
independent measurable random variables with values in the complex unit circle whose individual
laws are invariant under rotations; by uniqueness of Haar measure each law is then the normalized
Haar measure of the circle. They are the complex counterpart of independent random signs.

This file proves the **contraction principle** for phase sums with complex coefficients: for
vectors `xᵢ` of a complex normed space, complex numbers `cᵢ` with `‖cᵢ‖ ≤ 1` and `1 ≤ p ≤ ∞`,
`‖∑ i, (cᵢ rᵢ) • xᵢ‖_{Lᵖ} ≤ ‖∑ i, rᵢ • xᵢ‖_{Lᵖ}`. The constant `1` is attained at `cᵢ = 1`.

If every `cᵢ` lies on the unit circle, multiplying the phases by the `cᵢ` does not change their
joint law, so the two norms agree. Every complex number in the closed unit disc is the midpoint
of two points of the circle (`Complex.exists_circle_eq_add_div_two`), and the `Lᵖ` norm is convex
in each coefficient (`TauCeti.eLpNorm_sum_update_add_div_two_le`), so the general case follows
by replacing the coefficients by unimodular ones one at a time. Both statements hold whenever
the joint law of the phases is invariant under coordinatewise rotations, which is the case for
independent phases (`TauCeti.IndependentPhases.map_mul_eq`).

## Main declarations

* `TauCeti.IndependentPhases`: independent, rotation-invariant unit-circle variables.
* `TauCeti.independentPhases_pi`: the coordinates of a finite product of a left-invariant
  probability measure on the circle are independent phases.
* `TauCeti.independentPhases_addCircle`: the coordinate phases `ω ↦ (ω i).toCircle` on a finite
  torus `ι → AddCircle (1 : ℝ)` with product Haar measure are independent phases.
* `TauCeti.IndependentPhases.map_mul_eq`: rotating independent phases coordinatewise preserves
  their joint law.
* `TauCeti.IndependentPhases.map_units_smul_eq`: so does changing their signs coordinatewise.
* `TauCeti.IndependentPhases.precomp`: independent phases along an injective reindexing.
* `TauCeti.IndependentPhases.integral_re_eq_zero`,
  `TauCeti.IndependentPhases.integral_im_eq_zero`: the real components are centred.
* `TauCeti.IndependentPhases.integral_re_sq`, `TauCeti.IndependentPhases.integral_im_sq`,
  `TauCeti.IndependentPhases.integral_re_mul_im_eq_zero`: their second moments are `1 / 2`,
  and their mixed second moment is zero.
* `TauCeti.eLpNorm_sum_mul_smul_eq_of_map_mul_eq`,
  `TauCeti.IndependentPhases.eLpNorm_sum_mul_smul_eq`: unimodular coefficients preserve the `Lᵖ`
  norm of a phase sum.
* `TauCeti.eLpNorm_sum_mul_smul_le_of_map_mul_eq`,
  `TauCeti.IndependentPhases.eLpNorm_sum_mul_smul_le`: the contraction principle.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.2, pp. 181–186.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {Ω ι X : Type*} [MeasurableSpace Ω]

/-- A family of **independent phases** (Steinhaus variables): independent measurable random
variables with values in the complex unit circle, each of whose laws is invariant under all
rotations. On a probability space every such law is the normalized Haar measure of the
circle. -/
structure IndependentPhases (μ : Measure Ω) (r : ι → Ω → Circle) : Prop where
  /-- Each phase is measurable. -/
  measurable (i : ι) : Measurable (r i)
  /-- The phases are mutually independent. -/
  independent : iIndepFun r μ
  /-- The law of each phase is invariant under rotations. -/
  map_mul (i : ι) (a : Circle) : μ.map (fun ω => a * r i ω) = μ.map (r i)

/-- The coordinates of a finite product of a rotation-invariant probability measure on the circle
are independent phases. -/
theorem independentPhases_pi [Fintype ι] (ν : Measure Circle) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] :
    IndependentPhases (Measure.pi fun _ : ι => ν) (fun i z => z i) where
  measurable i := measurable_pi_apply i
  independent := iIndepFun_pi (X := fun _ (z : Circle) => z) fun _ => aemeasurable_id
  map_mul i a := by
    have he := (measurePreserving_eval (fun _ : ι => ν) i).map_eq
    calc (Measure.pi fun _ : ι => ν).map (fun z => a * z i)
        = ((Measure.pi fun _ : ι => ν).map (Function.eval i)).map (a * ·) :=
          (Measure.map_map (measurable_const_mul a) (measurable_pi_apply i)).symm
      _ = (Measure.pi fun _ : ι => ν).map (Function.eval i) := by
          rw [he, map_mul_left_eq_self]

/-- The coordinate phases `ω ↦ (ω i).toCircle` on a finite torus `ι → AddCircle (1 : ℝ)` with
product Haar measure are independent phases. -/
theorem independentPhases_addCircle [Fintype ι] :
    IndependentPhases (volume : Measure (ι → AddCircle (1 : ℝ)))
      (fun i ω => (ω i).toCircle) where
  measurable i := by fun_prop
  independent :=
    iIndepFun_pi (X := fun _ (z : AddCircle (1 : ℝ)) => z.toCircle) fun _ =>
      (by fun_prop : Measurable _).aemeasurable
  map_mul i a := by
    have hm : Measurable (AddCircle.toCircle : AddCircle (1 : ℝ) → Circle) := by fun_prop
    have he : (volume : Measure (ι → AddCircle (1 : ℝ))).map (Function.eval i) = volume :=
      (measurePreserving_eval (fun _ : ι => (volume : Measure (AddCircle (1 : ℝ)))) i).map_eq
    calc (volume : Measure (ι → AddCircle (1 : ℝ))).map (fun ω => a * (ω i).toCircle)
        = ((volume : Measure (ι → AddCircle (1 : ℝ))).map (Function.eval i)).map
            (fun z => a * z.toCircle) :=
          (Measure.map_map ((measurable_const_mul a).comp hm) (measurable_pi_apply i)).symm
      _ = (volume : Measure (AddCircle (1 : ℝ))).map AddCircle.toCircle := by
          rw [he, UnitAddCircle.map_mul_toCircle]
      _ = (volume : Measure (ι → AddCircle (1 : ℝ))).map (fun ω => (ω i).toCircle) := by
          rw [← he, Measure.map_map hm (measurable_pi_apply i), Function.comp_def]

/-- Rotating independent phases coordinatewise by fixed points of the circle does not change
their joint law. -/
theorem IndependentPhases.map_mul_eq [Finite ι] {μ : Measure Ω} {r : ι → Ω → Circle}
    (hr : IndependentPhases μ r) (a : ι → Circle) :
    μ.map (fun ω i => a i * r i ω) = μ.map (fun ω i => r i ω) := by
  have := Fintype.ofFinite ι
  have := hr.independent.isProbabilityMeasure
  have hmul (i : ι) : Measurable (a i * · : Circle → Circle) := measurable_const_mul (a i)
  have hind : iIndepFun (fun i ω => a i * r i ω) μ := hr.independent.comp _ hmul
  rw [(iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => a i * r i ω)
      fun i => ((hmul i).comp (hr.measurable i)).aemeasurable).1 hind,
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hr.measurable i).aemeasurable).1 hr.independent]
  exact congrArg Measure.pi (funext fun i => hr.map_mul i (a i))

/-- Changing the signs of independent phases coordinatewise does not change their joint law. -/
theorem IndependentPhases.map_units_smul_eq [Finite ι] {μ : Measure Ω} {r : ι → Ω → Circle}
    (hr : IndependentPhases μ r) (ε : ι → ℤˣ) :
    μ.map (fun ω i => ε i • (r i ω : ℂ)) = μ.map (fun ω i => (r i ω : ℂ)) := by
  let a : ι → Circle := fun i => if ε i = 1 then 1 else -1
  have ha (i : ι) (z : Circle) : ((a i * z : Circle) : ℂ) = ε i • (z : ℂ) := by
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [a, h]
  have hcoe : Measurable fun z : ι → Circle => fun i => (z i : ℂ) :=
    Measurable.of_eval fun i => Circle.measurable_coe.comp (measurable_pi_apply i)
  have hmul : Measurable fun ω i => a i * r i ω :=
    Measurable.of_eval fun i => (measurable_const_mul (a i)).comp (hr.measurable i)
  have hr' : Measurable fun ω i => r i ω := Measurable.of_eval hr.measurable
  calc μ.map (fun ω i => ε i • (r i ω : ℂ))
      = (μ.map fun ω i => a i * r i ω).map fun z i => (z i : ℂ) := by
        rw [Measure.map_map hcoe hmul]
        simp_rw [Function.comp_def, ha]
    _ = μ.map (fun ω i => (r i ω : ℂ)) := by
        rw [hr.map_mul_eq a, Measure.map_map hcoe hr', Function.comp_def]

/-- Independent phases stay independent phases along an injective reindexing. -/
theorem IndependentPhases.precomp {κ : Type*} {μ : Measure Ω} {r : ι → Ω → Circle}
    (hr : IndependentPhases μ r) {g : κ → ι} (hg : Function.Injective g) :
    IndependentPhases μ (fun k => r (g k)) where
  measurable k := hr.measurable (g k)
  independent := hr.independent.precomp hg
  map_mul k := hr.map_mul (g k)

/-! ### Real second moments of one phase -/

section OnePhase

variable {κ : Type*} {μ : Measure Ω} {r : κ → Ω → Circle}

/-- The quarter turn of the circle. -/
private theorem coe_quarterTurn_mul (z : Circle) :
    ((Circle.exp (Real.pi / 2) * z : Circle) : ℂ) = Complex.I * z := by
  rw [Circle.coe_mul, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

/-- A continuous real function of one phase is in every `Lᵖ`. -/
theorem IndependentPhases.memLp_comp (hr : IndependentPhases μ r) (k : κ)
    {f : Circle → ℝ} (hf : Continuous f) (q : ℝ≥0∞) : MemLp (fun ω ↦ f (r k ω)) q μ := by
  have := hr.independent.isProbabilityMeasure
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound (hf.measurable.comp (hr.measurable k)).aestronglyMeasurable C
    (.of_forall fun ω ↦ hC _ (Set.mem_univ _))

/-- Rotating one phase by the quarter turn does not change the integral of a continuous real
function of it. -/
theorem IndependentPhases.integral_comp_quarterTurn_mul (hr : IndependentPhases μ r)
    (k : κ) {f : Circle → ℝ} (hf : Continuous f) :
    ∫ ω, f (Circle.exp (Real.pi / 2) * r k ω) ∂μ = ∫ ω, f (r k ω) ∂μ := by
  have hk := hr.measurable k
  have h := congrArg (fun m : Measure Circle ↦ ∫ z, f z ∂m)
    (hr.map_mul k (Circle.exp (Real.pi / 2)))
  rwa [integral_map (hk.const_mul (Circle.exp (Real.pi / 2))).aemeasurable hf.aestronglyMeasurable,
    integral_map hk.aemeasurable hf.aestronglyMeasurable] at h

/-- The real part of a uniform phase has mean zero. -/
theorem IndependentPhases.integral_re_eq_zero (hr : IndependentPhases μ r) (k : κ) :
    ∫ ω, (r k ω : ℂ).re ∂μ = 0 := by
  have h₁ := hr.integral_comp_quarterTurn_mul k (f := fun z : Circle ↦ (z : ℂ).re) (by fun_prop)
  have h₂ := hr.integral_comp_quarterTurn_mul k (f := fun z : Circle ↦ (z : ℂ).im) (by fun_prop)
  simp only [coe_quarterTurn_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add, integral_neg] at h₁ h₂
  linarith

/-- The imaginary part of a uniform phase has mean zero. -/
theorem IndependentPhases.integral_im_eq_zero (hr : IndependentPhases μ r) (k : κ) :
    ∫ ω, (r k ω : ℂ).im ∂μ = 0 := by
  have h := hr.integral_comp_quarterTurn_mul k (f := fun z : Circle ↦ (z : ℂ).im) (by fun_prop)
  simp only [coe_quarterTurn_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add] at h
  rw [← h, hr.integral_re_eq_zero k]

/-- The real and imaginary parts of a uniform phase have zero mixed second moment. -/
theorem IndependentPhases.integral_re_mul_im_eq_zero (hr : IndependentPhases μ r)
    (k : κ) : ∫ ω, (r k ω : ℂ).re * (r k ω : ℂ).im ∂μ = 0 := by
  have h := hr.integral_comp_quarterTurn_mul k
    (f := fun z : Circle ↦ (z : ℂ).re * (z : ℂ).im) (by fun_prop)
  simp only [coe_quarterTurn_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add, neg_mul, integral_neg] at h
  have hc : ∫ ω, (r k ω : ℂ).im * (r k ω : ℂ).re ∂μ = ∫ ω, (r k ω : ℂ).re * (r k ω : ℂ).im ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
  linarith

/-- The real part of a uniform phase has second moment `1 / 2`. -/
theorem IndependentPhases.integral_re_sq (hr : IndependentPhases μ r) (k : κ) :
    ∫ ω, (r k ω : ℂ).re ^ 2 ∂μ = 1 / 2 := by
  have := hr.independent.isProbabilityMeasure
  have h := hr.integral_comp_quarterTurn_mul k (f := fun z : Circle ↦ (z : ℂ).re ^ 2)
    (by fun_prop)
  simp only [coe_quarterTurn_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, neg_sq] at h
  have hsum : ∫ ω, ((r k ω : ℂ).re ^ 2 + (r k ω : ℂ).im ^ 2) ∂μ = 1 := by
    have h1 (ω : Ω) : (r k ω : ℂ).re ^ 2 + (r k ω : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe (r k ω)
      rw [Complex.normSq_apply] at this
      nlinarith
    simp [h1]
  rw [integral_add ((hr.memLp_comp k (f := fun z : Circle ↦ (z : ℂ).re ^ 2) (by fun_prop) 1)
    |>.integrable le_rfl) ((hr.memLp_comp k (f := fun z : Circle ↦ (z : ℂ).im ^ 2)
    (by fun_prop) 1).integrable le_rfl)] at hsum
  linarith

/-- The imaginary part of a uniform phase has second moment `1 / 2`. -/
theorem IndependentPhases.integral_im_sq (hr : IndependentPhases μ r) (k : κ) :
    ∫ ω, (r k ω : ℂ).im ^ 2 ∂μ = 1 / 2 := by
  have h := hr.integral_comp_quarterTurn_mul k (f := fun z : Circle ↦ (z : ℂ).re ^ 2)
    (by fun_prop)
  simp only [coe_quarterTurn_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, neg_sq] at h
  rw [h, hr.integral_re_sq k]

end OnePhase

variable [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If the joint law of the phases is invariant under coordinatewise rotations, multiplying the
coefficients of a phase sum by points of the circle does not change its `Lᵖ` norm. -/
theorem eLpNorm_sum_mul_smul_eq_of_map_mul_eq {μ : Measure Ω} {r : ι → Ω → Circle}
    (hr : ∀ i, AEMeasurable (r i) μ)
    (hrot : ∀ a : ι → Circle, μ.map (fun ω i => a i * r i ω) = μ.map (fun ω i => r i ω))
    (a : ι → Circle) (x : ι → X) (p : ℝ≥0∞) :
    eLpNorm (fun ω => ∑ i, ((a i : ℂ) * r i ω) • x i) p μ =
      eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) p μ := by
  let G : (ι → Circle) → X := fun z => ∑ i, (z i : ℂ) • x i
  have hG : Continuous G := continuous_finsetSum _ fun i _ =>
    (continuous_subtypeVal.comp (continuous_apply i)).smul continuous_const
  have hR (b : ι → Circle) : AEMeasurable (fun ω i => b i * r i ω) μ :=
    AEMeasurable.of_eval fun i => (measurable_const_mul (b i)).comp_aemeasurable (hr i)
  have key (b : ι → Circle) :
      eLpNorm (fun ω => ∑ i, ((b i * r i ω : Circle) : ℂ) • x i) p μ =
        eLpNorm G p (μ.map fun ω i => b i * r i ω) :=
    (eLpNorm_map_measure hG.aestronglyMeasurable (hR b)).symm
  have h₁ := key a
  have h₂ := key 1
  simp only [Pi.one_apply, one_mul, Circle.coe_mul] at h₁ h₂
  rw [h₁, h₂, hrot a, ← hrot 1]

/-- **Contraction principle for phase sums.** If the joint law of the phases is invariant under
coordinatewise rotations, then for complex coefficients in the closed unit disc and `1 ≤ p`,
the `Lᵖ` norm of a phase sum does not increase when its terms are multiplied by the
coefficients. -/
theorem eLpNorm_sum_mul_smul_le_of_map_mul_eq {μ : Measure Ω} {r : ι → Ω → Circle}
    (hr : ∀ i, AEMeasurable (r i) μ)
    (hrot : ∀ a : ι → Circle, μ.map (fun ω i => a i * r i ω) = μ.map (fun ω i => r i ω))
    (x : ι → X) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω => ∑ i, (c i * r i ω) • x i) p μ ≤
      eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) p μ := by
  classical
  set N : (ι → ℂ) → ℝ≥0∞ := fun c => eLpNorm (fun ω => ∑ i, (c i * r i ω) • x i) p μ
  set N₁ := eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) p μ
  -- Replace the coefficients outside a finite set by unimodular ones, then induct on that set.
  have main (s : Finset ι) : ∀ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) →
      (∀ i ∉ s, ∃ a : Circle, c i = a) → N c ≤ N₁ := by
    induction s using Finset.induction_on with
    | empty =>
      intro c _ hcirc
      choose a ha using fun i => hcirc i (Finset.notMem_empty i)
      have hca : c = fun i => (a i : ℂ) := funext ha
      rw [hca]
      exact (eLpNorm_sum_mul_smul_eq_of_map_mul_eq hr hrot a x p).le
    | insert j s hj ih =>
      intro c hc hcirc
      obtain ⟨u, v, huv⟩ := Complex.exists_circle_eq_add_div_two (hc j)
      have hupd (w : Circle) : N (Function.update c j w) ≤ N₁ := by
        refine ih _ (fun i => ?_) fun i hi => ?_
        · rcases eq_or_ne i j with rfl | hij
          · simp
          · simpa [Function.update_of_ne hij] using hc i
        · rcases eq_or_ne i j with rfl | hij
          · exact ⟨w, by simp⟩
          · simpa [Function.update_of_ne hij] using hcirc i (by simp [hij, hi])
      calc N c = N (Function.update c j (((u : ℂ) + v) / 2)) := by
            rw [← huv, Function.update_eq_self]
        _ ≤ 2⁻¹ * (N (Function.update c j u) + N (Function.update c j v)) :=
            eLpNorm_sum_update_add_div_two_le (fun i ω => (r i ω : ℂ)) x c j u v hp
        _ ≤ 2⁻¹ * (N₁ + N₁) := by gcongr <;> exact hupd _
        _ = N₁ := by
            rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
              one_mul]
  exact main Finset.univ c hc fun i hi => absurd (Finset.mem_univ i) hi

/-- Multiplying the coefficients of a sum of independent phases by points of the circle does
not change its `Lᵖ` norm. -/
theorem IndependentPhases.eLpNorm_sum_mul_smul_eq {μ : Measure Ω} {r : ι → Ω → Circle}
    (hr : IndependentPhases μ r) (a : ι → Circle) (x : ι → X) (p : ℝ≥0∞) :
    eLpNorm (fun ω => ∑ i, ((a i : ℂ) * r i ω) • x i) p μ =
      eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) p μ :=
  eLpNorm_sum_mul_smul_eq_of_map_mul_eq (fun i => (hr.measurable i).aemeasurable) hr.map_mul_eq
    a x p

/-- **Contraction principle for independent phases.** For independent phases `rᵢ`, vectors
`xᵢ` of a complex normed space, complex coefficients `cᵢ` in the closed unit disc and
`1 ≤ p ≤ ∞`, `‖∑ i, (cᵢ rᵢ) • xᵢ‖_{Lᵖ} ≤ ‖∑ i, rᵢ • xᵢ‖_{Lᵖ}`. -/
theorem IndependentPhases.eLpNorm_sum_mul_smul_le {μ : Measure Ω} {r : ι → Ω → Circle}
    (hr : IndependentPhases μ r) (x : ι → X) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun ω => ∑ i, (c i * r i ω) • x i) p μ ≤
      eLpNorm (fun ω => ∑ i, (r i ω : ℂ) • x i) p μ :=
  eLpNorm_sum_mul_smul_le_of_map_mul_eq (fun i => (hr.measurable i).aemeasurable) hr.map_mul_eq
    x hc hp

end TauCeti
