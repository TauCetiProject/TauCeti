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

public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Probability.Concentration.SubsetSelection

/-!
# Invariance of symmetric laws under sign changes

Independent random variables whose laws are symmetric have a joint law that coordinatewise sign
changes leave unchanged. When the joint law of random scalars `rᵢ` has this invariance, so does the
`Lᵖ` norm of every weighted sum `∑ i, rᵢ • xᵢ`, for every exponent including `∞`.

For countable independent families the sign change preserves the joint distribution. For finite
families, averaging over signs transfers pointwise counting bounds to event probabilities.

## Main results

* `ProbabilityTheory.iIndepFun.map_units_smul_eq`: the joint law of independent random
  variables is invariant under sign changes at coordinates with symmetric laws.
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


open MeasureTheory ProbabilityTheory Finset

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A countable independent family with symmetric marginal laws has the same joint law after
any deterministic choice of coordinatewise signs. -/
theorem iIndepFun.identDistrib_sign_smul {ι E : Type*} [Countable ι] [AddGroup E]
    [MeasurableSpace E] [MeasurableConstSMul ℤ E] {X : ι → Ω → E} (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hs : ∀ i, μ.map (fun ω ↦ -X i ω) = μ.map (X i))
    (ε : ι → ℤˣ) : IdentDistrib (fun ω i ↦ ε i • X i ω) (fun ω i ↦ X i ω) μ μ := by
  let F (i : ι) (x : E) := ε i • x
  have hm (i : ι) : Measurable (F i) := measurable_const_smul (ε i : ℤ)
  refine IdentDistrib.pi (X := fun i ↦ F i ∘ X i) (Y := X) (fun i ↦ ?_) (hind.comp F hm) hind
  refine ⟨(hm i).comp_aemeasurable (hX i), hX i, ?_⟩
  rcases Int.units_eq_one_or (ε i) with hi | hi
  · simp [F, Function.comp_def, hi]
  · simpa [F, Function.comp_def, hi, Units.smul_def] using hs i

end ProbabilityTheory

namespace TauCeti.Probability

variable {ι Ω E : Type*} [Finite ι] [MeasurableSpace Ω] {P : Measure Ω}
  [AddGroup E] [MeasurableSpace E] [MeasurableConstSMul ℤ E] {X : ι → Ω → E}

private theorem ncard_smul_mem_aux (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i))
    (s : Set (ι → E)) (hm : MeasurableSet s) :
    Integrable (fun ω ↦ ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ)) P ∧
    (∫ ω, ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ) ∂P) =
      Nat.card (ι → ℤˣ) * P.real {ω | (fun i ↦ X i ω) ∈ s} := by
  classical
  let := Fintype.ofFinite ι
  have := hind.isProbabilityMeasure
  let A (ε : ι → ℤˣ) := {ω | (fun i ↦ ε i • X i ω) ∈ s}
  let B (ε : ι → ℤˣ) := toMeasurable P (A ε)
  have hB (ε : ι → ℤˣ) : B ε =ᵐ[P] A ε :=
    ((hind.identDistrib_sign_smul hX hs ε).aemeasurable_fst.nullMeasurableSet_preimage hm)
      |>.toMeasurable_ae_eq
  let S (ω : Ω) := univ.filter fun ε ↦ ω ∈ B ε
  have hS (ε : ι → ℤˣ) : MeasurableSet {ω | ε ∈ S ω} := by
    simpa only [S, mem_filter, mem_univ, true_and, Set.ofPred_mem_eq, B] using
      measurableSet_toMeasurable P (A ε)
  have he : (fun ω ↦ ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ)) =ᵐ[P]
      fun ω ↦ ((univ.filter fun ε ↦ ε ∈ S ω).card : ℝ) := by
    filter_upwards [ae_all_iff.2 hB] with ω hω
    have H : {ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s} = (S ω : Set _) := by
      ext ε
      simpa [S, A] using (hω ε).symm
    simp [H]
  constructor
  · apply Integrable.congr _ he.symm
    simp only [Finset.natCast_card_filter]
    apply integrable_finsetSum _ fun ε _ ↦ ?_
    convert (integrable_const (μ := P) (1 : ℝ)).indicator (hS ε) using 1
    funext ω
    simp [Set.indicator_apply]
  rw [integral_congr_ae he, TauCeti.integral_card_filter_mem S univ (fun ε _ ↦ hS ε)]
  have heq (ε : ι → ℤˣ) : P.real {ω | ε ∈ S ω} = P.real {ω | (fun i ↦ X i ω) ∈ s} := by
    simp only [S, mem_filter, mem_univ, true_and]
    exact congrArg ENNReal.toReal ((measure_congr (hB ε)).trans
      ((hind.identDistrib_sign_smul hX hs ε).measure_mem_eq hm))
  simp [heq, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- The number of sign choices sending the family into a measurable event is integrable. -/
theorem integrable_ncard_smul_mem (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i))
    (s : Set (ι → E)) (hm : MeasurableSet s) :
    Integrable (fun ω ↦ ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ)) P :=
  (ncard_smul_mem_aux hX hind hs s hm).1

/-- The expected number of admissible signs is the sign cube size times the event probability. -/
theorem integral_ncard_smul_mem_eq (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i))
    (s : Set (ι → E)) (hm : MeasurableSet s) :
    (∫ ω, ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ) ∂P) =
      Nat.card (ι → ℤˣ) * P.real {ω | (fun i ↦ X i ω) ∈ s} :=
  (ncard_smul_mem_aux hX hind hs s hm).2

/-- A pointwise sign-count inequality for two measurable events gives the corresponding
probability inequality for every finite independent symmetric family. -/
theorem measureReal_le_of_ncard_smul_mem_le (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i))
    {A B : Set (ι → E)} (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℕ}
    (h : ∀ x : ι → E, {ε : ι → ℤˣ | (fun i ↦ ε i • x i) ∈ A}.ncard ≤
      c * {ε : ι → ℤˣ | (fun i ↦ ε i • x i) ∈ B}.ncard) :
    P.real {ω | (fun i ↦ X i ω) ∈ A} ≤ c * P.real {ω | (fun i ↦ X i ω) ∈ B} := by
  have hh := integral_mono (integrable_ncard_smul_mem hX hind hs A hA)
    ((integrable_ncard_smul_mem hX hind hs B hB).const_mul (c : ℝ)) (fun ω ↦ by
    exact_mod_cast h (fun i ↦ X i ω))
  rw [integral_ncard_smul_mem_eq hX hind hs A hA, integral_const_mul,
    integral_ncard_smul_mem_eq hX hind hs B hB, mul_left_comm (c : ℝ)] at hh
  have hc : (0 : ℝ) < Nat.card (ι → ℤˣ) := by exact_mod_cast Nat.card_pos
  exact (mul_le_mul_iff_right₀ hc).mp hh

end TauCeti.Probability
