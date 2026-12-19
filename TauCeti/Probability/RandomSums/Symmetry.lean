/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.IdentDistribIndep
public import TauCeti.Probability.Independence.Randomization

/-!
# Randomization of field-symmetric summands

A field-symmetric random vector has a law invariant under multiplication by every scalar
of norm one. A countable independent family of such vectors retains its joint law after
multiplication by random unit scalars independent of the entire family. The multipliers
may depend on one another, so this includes a single common random phase.

`ProbabilityTheory.iIndepFun.randomize_joint` gives equality in distribution, and
`ProbabilityTheory.iIndepFun.randomize_joint_with_multipliers` also retains the multipliers
in the joint law. Both statements allow almost everywhere measurable representatives and
measurable vector spaces with measurable scalar multiplication. For sign symmetry,
`ProbabilityTheory.iIndepFun.identDistrib_neg_finsetSum` shows that finite subsums of an
independent family stay symmetric. The joint-law statement
`ProbabilityTheory.iIndepFun.identDistrib_pi_neg_ite` allows any fixed selection of sign flips.

The product-law argument generalizes the sign-randomization construction in
`ProbabilityTheory.IndepFun.map_fun_mul_sub_eq_of_identDistrib` and its fixed-sign
counterpart `ProbabilityTheory.iIndepFun.map_fun_mul_sub_eq_of_identDistrib` in
`TauCeti.Probability.Independence.Symmetrization`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–8.
-/

public section

open MeasureTheory ProbabilityTheory

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [MeasurableSpace E]
  {P : Measure Ω} {X : ι → Ω → E} {U : ι → Ω → 𝕜}

namespace TauCeti

/-- A random vector is field-symmetric if every scalar of norm one preserves its law.
Over `ℝ` this is sign symmetry; over `ℂ` it requires all rotations. Measurability up to
null sets is included through `IdentDistrib`. -/
def SymmetricLaw (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] [MeasurableSpace E] (Z : Ω → E) (P : Measure Ω) : Prop :=
  ∀ a : 𝕜, ‖a‖ = 1 → IdentDistrib (fun ω ↦ a • Z ω) Z P P

/-- Characterization of field symmetry by invariance under unit scalars. -/
theorem symmetricLaw_iff {Z : Ω → E} :
    SymmetricLaw 𝕜 Z P ↔
      ∀ a : 𝕜, ‖a‖ = 1 → IdentDistrib (fun ω ↦ a • Z ω) Z P P := Iff.rfl

/-- Field-symmetric vectors are almost everywhere measurable. -/
theorem SymmetricLaw.aemeasurable {Z : Ω → E} (h : SymmetricLaw 𝕜 Z P) :
    AEMeasurable Z P :=
  (h 1 norm_one).aemeasurable_snd

/-- Real field symmetry is precisely measurability up to null sets and invariance of the
law under negation. This also applies to complex vectors with their real scalar action. -/
@[simp] theorem symmetricLaw_real_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableNeg E] {Z : Ω → E} :
    SymmetricLaw ℝ Z P ↔ AEMeasurable Z P ∧ (P.map Z).IsNegInvariant := by
  constructor
  · intro h
    refine ⟨h.aemeasurable, ⟨?_⟩⟩
    rw [Measure.neg_def, measurable_neg.aemeasurable.map_map_of_aemeasurable h.aemeasurable]
    simpa only [Function.comp_def, neg_one_smul] using (h (-1) (by simp)).map_eq
  · rintro ⟨hZ, hneg⟩ a ha
    rcases eq_or_eq_neg_of_abs_eq (Real.norm_eq_abs a ▸ ha) with rfl | rfl
    · simpa only [one_smul] using IdentDistrib.refl hZ
    · have := hneg
      simpa only [neg_one_smul] using
        ((Measure.measurePreserving_neg (P.map Z)).fun_comp_hasLaw
          (hasLaw_map hZ)).identDistrib (hasLaw_map hZ)

end TauCeti

namespace ProbabilityTheory.iIndepFun

open TauCeti

/-- A fixed tuple of unit scalars preserves the joint law of independent field-symmetric
vectors, including for countably infinite families. -/
theorem identDistrib_smul_of_symmetricLaw [Countable ι] [MeasurableConstSMul 𝕜 E]
    (hind : iIndepFun X P)
    (hsym : ∀ i, SymmetricLaw 𝕜 (X i) P) (a : ι → 𝕜) (ha : ∀ i, ‖a i‖ = 1) :
    IdentDistrib (fun ω i ↦ a i • X i ω) (fun ω i ↦ X i ω) P P := by
  exact IdentDistrib.pi (fun i ↦ hsym i (a i) (ha i))
    (hind.comp _ fun i ↦ measurable_const_smul (a i)) hind

/-- Negating any fixed selection of coordinates preserves the joint law of a countable
independent family of sign-symmetric random vectors. -/
theorem identDistrib_pi_neg_ite {E : Type*} [MeasurableSpace E] [Neg E] [MeasurableNeg E]
    {X : ι → Ω → E} [Countable ι] (hind : iIndepFun X P)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -X i ω) (X i) P P)
    (p : ι → Prop) [DecidablePred p] :
    IdentDistrib (fun ω i ↦ if p i then -X i ω else X i ω) (fun ω i ↦ X i ω) P P := by
  refine IdentDistrib.pi (fun i ↦ ?_)
    (hind.comp (fun i x ↦ if p i then -x else x) fun i ↦ ?_) hind
  · split_ifs
    · exact hs i
    · exact .refl (hs i).aemeasurable_snd
  · split_ifs <;> fun_prop

/-- A finite subsum of independent random vectors is sign-symmetric if each summand in the
subsum is sign-symmetric. No countability of the full index type is needed. -/
theorem identDistrib_neg_finsetSum [MeasurableAdd₂ E] [MeasurableNeg E]
    (hind : iIndepFun X P) (s : Finset ι)
    (hs : ∀ i ∈ s, IdentDistrib (fun ω ↦ -X i ω) (X i) P P) :
    IdentDistrib (fun ω ↦ -∑ i ∈ s, X i ω) (fun ω ↦ ∑ i ∈ s, X i ω) P P := by
  classical
  have hid := (hind.precomp (ι' := s) Subtype.val_injective).identDistrib_pi_neg_ite
    (fun i ↦ hs i i.property) (fun _ ↦ True)
  simpa only [Function.comp_def, ite_true, Finset.sum_neg_distrib, ← Finset.sum_coe_sort s] using
    hid.comp (by fun_prop : Measurable fun z : s → E ↦ ∑ i, z i)

/-- Random unit multipliers independent of a countable independent family of field-symmetric
vectors preserve its joint law even when the multipliers themselves are retained.
The multipliers need not be mutually independent. -/
theorem randomize_joint_with_multipliers [Countable ι] [MeasurableSMul₂ 𝕜 E]
    (hind : iIndepFun X P)
    (hsym : ∀ i, SymmetricLaw 𝕜 (X i) P)
    (hindU : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ X i ω) P)
    (hU : ∀ i, AEMeasurable (U i) P) (hunit : ∀ i, ∀ᵐ ω ∂P, ‖U i ω‖ = 1) :
    IdentDistrib (fun ω ↦ ((fun i ↦ U i ω), fun i ↦ U i ω • X i ω))
      (fun ω ↦ ((fun i ↦ U i ω), fun i ↦ X i ω)) P P := by
  have := hind.isProbabilityMeasure
  have hUm : AEMeasurable (fun ω i ↦ U i ω) P := .of_eval hU
  have hXm : AEMeasurable (fun ω i ↦ X i ω) P :=
    .of_eval fun i ↦ (hsym i).aemeasurable
  have hT : Measurable (fun p : (ι → 𝕜) × (ι → E) ↦ fun i ↦ p.1 i • p.2 i) := by
    exact Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).smul
        ((measurable_pi_apply i).comp measurable_snd)
  apply hindU.identDistrib_prodMk_of_map_eq hUm hXm
    (T := fun a x i ↦ a i • x i) hT
  have hset : MeasurableSet {a : ι → 𝕜 | ∀ i, ‖a i‖ = 1} :=
    MeasurableSet.univ_pi' (t := fun _ : ι ↦ {z : 𝕜 | ‖z‖ = 1})
      fun _ ↦ measurableSet_eq_fun measurable_norm measurable_const
  have hu : ∀ᵐ a ∂P.map (fun ω i ↦ U i ω), ∀ i, ‖a i‖ = 1 :=
    (ae_map_iff hUm hset).2 (ae_all_iff.2 hunit)
  filter_upwards [hu] with a ha
  have hrot : Measurable (fun x : ι → E ↦ fun i ↦ a i • x i) :=
    hT.comp (measurable_prodMk_left (x := a))
  rw [hrot.aemeasurable.map_map_of_aemeasurable hXm]
  exact (hind.identDistrib_smul_of_symmetricLaw hsym a ha).map_eq

/-- Multiplication by independent random units preserves the joint law of a countable
independent family of field-symmetric vectors. Independence is between the two whole
vectors, rather than only between corresponding coordinates. -/
theorem randomize_joint [Countable ι] [MeasurableSMul₂ 𝕜 E] (hind : iIndepFun X P)
    (hsym : ∀ i, SymmetricLaw 𝕜 (X i) P)
    (hindU : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ X i ω) P)
    (hU : ∀ i, AEMeasurable (U i) P) (hunit : ∀ i, ∀ᵐ ω ∂P, ‖U i ω‖ = 1) :
    IdentDistrib (fun ω i ↦ U i ω • X i ω) (fun ω i ↦ X i ω) P P :=
  (randomize_joint_with_multipliers hind hsym hindU hU hunit).comp measurable_snd

end ProbabilityTheory.iIndepFun
