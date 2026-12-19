/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.IdentDistribIndep

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Invariance of symmetric laws under sign changes

Independent random variables whose laws are symmetric have a joint law that coordinatewise sign
changes leave unchanged. When the joint law of random scalars `rᵢ` has this invariance, so does the
`Lᵖ` norm of every weighted sum `∑ i, rᵢ • xᵢ`, for every exponent including `∞`.

## Main results

* `ProbabilityTheory.iIndepFun.map_units_smul_eq`: the joint law of independent random
  variables is invariant under sign changes at coordinates with symmetric laws.
* `ProbabilityTheory.iIndepFun.isNegInvariant_map_sum`: a finite sum of independent random
  variables with laws invariant under negation has a law invariant under negation.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_units_smul_eq_of_isNegInvariant_of_ne`:
  sign changes preserve the norm of an independent vector sum when every coordinate
  whose sign differs from a reference coordinate has a law invariant under negation.
* `TauCeti.eLpNorm_sum_units_smul_smul_eq_of_map_units_smul_eq`: if the joint law of random
  scalars is invariant under a sign change, so is the `Lᵖ` norm of a sum of vectors weighted by
  them.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Changing the signs of independent random variables does not change their joint law
provided every coordinate whose sign changes has a law invariant under negation. -/
theorem _root_.ProbabilityTheory.iIndepFun.map_units_smul_eq [Finite ι] {E : Type*}
    [AddCommGroup E] [MeasurableSpace E] [MeasurableNeg E] {μ : Measure Ω} {r : ι → Ω → E}
    (hind : iIndepFun r μ) (hr : ∀ i, AEMeasurable (r i) μ)
    {ε : ι → ℤˣ} (hsymm : ∀ i, ε i ≠ 1 → (μ.map (r i)).IsNegInvariant) :
    μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω) := by
  have := Fintype.ofFinite ι
  have := hind.isProbabilityMeasure
  have hsmul (i : ι) : Measurable (ε i • · : E → E) := by
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp only [h, one_smul, Units.neg_smul]
    exacts [measurable_id, measurable_neg]
  rw [(iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => ε i • r i ω)
      fun i => (hsmul i).comp_aemeasurable (hr i)).1 (hind.comp _ hsmul),
    (iIndepFun_iff_map_fun_eq_pi_map hr).1 hind]
  congr 1
  funext i
  rcases Int.units_eq_one_or (ε i) with h | h
  · simp [h]
  · -- the law of `-rᵢ` is the image of the law of `rᵢ` under negation
    have := hsymm i (by rw [h]; decide)
    simpa [h, Function.comp_def] using
      ((AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable (hr i)).symm.trans
        (Measure.map_neg_eq_self _))

/-- A finite sum of independent random variables whose laws are invariant under negation has a
law invariant under negation. -/
theorem _root_.ProbabilityTheory.iIndepFun.isNegInvariant_map_sum {E : Type*} [AddCommGroup E]
    [MeasurableSpace E] [MeasurableNeg E] [MeasurableAdd₂ E] {μ : Measure Ω} {X : ι → Ω → E}
    (hind : iIndepFun X μ) (s : Finset ι) (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hsymm : ∀ i ∈ s, (μ.map (X i)).IsNegInvariant) :
    (μ.map fun ω ↦ ∑ i ∈ s, X i ω).IsNegInvariant := by
  -- Negating every summand preserves the joint law of `X i`, `i ∈ s`, hence the law of the sum.
  have hJ : AEMeasurable (fun ω (i : s) ↦ X i ω) μ := AEMeasurable.of_eval fun i ↦ hX _ i.property
  have hF : Measurable fun z : s → E ↦ ∑ i, z i :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hneg := (hind.precomp Subtype.val_injective).map_units_smul_eq (fun i ↦ hX _ i.property)
    (ε := fun _ ↦ -1) fun i _ ↦ hsymm _ i.property
  simp only [Units.neg_smul, one_smul] at hneg
  have hJneg : AEMeasurable (fun ω (i : s) ↦ -X i ω) μ :=
    AEMeasurable.of_eval fun i ↦ (hX _ i.property).neg
  have hsum : (fun ω ↦ ∑ i ∈ s, X i ω) = fun ω ↦ ∑ i : s, X i ω :=
    funext fun ω ↦ (Finset.sum_coe_sort s fun i ↦ X i ω).symm
  constructor
  rw [Measure.neg_def, AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable
    (Finset.aemeasurable_fun_sum s hX), hsum]
  have h₁ := AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hJneg
  have h₂ := AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hJ
  rw [hneg, h₂] at h₁
  simpa only [Function.comp_def, Finset.sum_neg_distrib] using h₁.symm

section VectorSum

variable {E : Type*} [Fintype ι] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure Ω} {Z : ι → Ω → E}

/-- Sign changes preserve the extended `Lᵖ` norm of a sum of independent random vectors
when every coordinate whose sign differs from the sign at `j` has a law invariant
under negation. This holds for every exponent, including those below one and infinity,
and does not require finite moments. -/
theorem _root_.ProbabilityTheory.iIndepFun.eLpNorm_sum_units_smul_eq_of_isNegInvariant_of_ne
    (hind : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (j : ι) (ε : ι → ℤˣ)
    (hsymm : ∀ i, ε i ≠ ε j → (μ.map (Z i)).IsNegInvariant) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i, ε i • Z i ω) p μ = eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  have := hind.isProbabilityMeasure
  let δ : ι → ℤˣ := fun i ↦ (ε j)⁻¹ * ε i
  have hidJoint : IdentDistrib (fun ω i ↦ Z i ω) (fun ω i ↦ δ i • Z i ω) μ μ :=
    ⟨AEMeasurable.of_eval (fun i ↦ (hZ i).aemeasurable),
      AEMeasurable.of_eval (fun i ↦ (hZ i).aemeasurable.const_smul (δ i)),
      (hind.map_units_smul_eq (fun i ↦ (hZ i).aemeasurable)
        (ε := δ) (fun i hi ↦ hsymm i (by intro h; simp [δ, h] at hi))).symm⟩
  -- Marginal strong measurability makes summation measurable for this law, even when the
  -- ambient space is not second countable.
  have hsum : AEStronglyMeasurable (fun z : ι → E ↦ ∑ i, z i)
      (μ.map fun ω i ↦ Z i ω) := by
    rw [hind.map_fun_eq_pi_map (fun i ↦ (hZ i).aemeasurable)]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hZ i).aestronglyMeasurable_id_map.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun i ↦ μ.map (Z i)) i).quasiMeasurePreserving
  have heq := (hidJoint.comp_of_aemeasurable hsum.aemeasurable).eLpNorm_eq p
  have hfactor : (fun ω ↦ ∑ i, ε i • Z i ω) =
      ε j • (fun ω ↦ ∑ i, δ i • Z i ω) := by
    ext ω
    simp only [Pi.smul_apply, Finset.smul_sum, smul_smul, δ, ← mul_assoc, mul_inv_cancel,
      one_mul]
  rw [hfactor]
  rcases Int.units_eq_one_or (ε j) with h | h
  · simpa [h, Function.comp_def] using heq.symm
  · simpa [h, Units.neg_smul, Function.comp_def] using heq.symm

end VectorSum

/-- If changing the signs of random scalars `rᵢ` by `εᵢ` does not change their joint law, then it
does not change the `Lᵖ` norm of `∑ i, rᵢ • xᵢ` for any vectors `xᵢ`. -/
theorem eLpNorm_sum_units_smul_smul_eq_of_map_units_smul_eq [Fintype ι] {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω} {r : ι → Ω → 𝕜}
    (hr : ∀ i, AEMeasurable (r i) μ) {ε : ι → ℤˣ}
    (hε : μ.map (fun ω i => ε i • r i ω) = μ.map (fun ω i => r i ω)) (x : ι → E) (p : ℝ≥0∞) :
    eLpNorm (fun ω => ∑ i, (ε i • r i ω) • x i) p μ =
      eLpNorm (fun ω => ∑ i, r i ω • x i) p μ := by
  let F : (ι → 𝕜) → E := fun y => ∑ i, y i • x i
  have hF : Continuous F := by fun_prop
  have key (δ : ι → ℤˣ) :
      eLpNorm (fun ω => ∑ i, (δ i • r i ω) • x i) p μ =
        eLpNorm F p (μ.map fun ω i => δ i • r i ω) :=
    (eLpNorm_map_measure hF.aestronglyMeasurable
      (AEMeasurable.of_eval fun i => (hr i).const_smul (δ i))).symm
  have h₁ := key 1
  simp only [Pi.one_apply, one_smul] at h₁
  rw [key ε, h₁, hε]

end TauCeti
