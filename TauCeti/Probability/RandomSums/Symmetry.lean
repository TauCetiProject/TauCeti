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
import TauCeti.Probability.IdentDistrib.Basic

/-!
# Randomization of field-symmetric summands

A field-symmetric random vector has a law invariant under multiplication by every scalar
of norm one. A countable independent family of such vectors retains its joint law after
multiplication by random unit scalars independent of the entire family. The multipliers
may depend on one another, so this includes a single common random phase.

`ProbabilityTheory.iIndepFun.randomize_joint` gives equality in distribution, and
`ProbabilityTheory.iIndepFun.randomize_joint_with_multipliers` also retains the multipliers
in the joint law. Both statements allow almost everywhere measurable representatives and
measurable vector spaces with measurable scalar multiplication.

Field symmetry passes to the coordinates of a product law (`TauCeti.SymmetricLaw.eval_pi`) and
from a random scalar to its multiples of a fixed vector (`TauCeti.SymmetricLaw.smul_const`). Hence
the summands of a random sum `∑ i, z i • x i` with field-symmetric coefficients are field-symmetric.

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

/-- Independent random unit scalars preserve a field-symmetric law. -/
theorem SymmetricLaw.map_prod_smul [MeasurableSpace 𝕜] [MeasurableSMul₂ 𝕜 E]
    {μ : Measure 𝕜} {ν : Measure E} [IsProbabilityMeasure μ] [SFinite ν]
    (hν : SymmetricLaw 𝕜 (id : E → E) ν) (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) :
    (μ.prod ν).map (fun p ↦ p.1 • p.2) = ν := by
  have hp := (MeasurePreserving.id μ).skew_product measurable_smul
    (hμ.mono fun a ha ↦ by simpa using (hν a ha).map_eq)
  simpa [Function.comp_def] using (measurePreserving_snd.comp hp).map_eq

/-- For a field-symmetric law `ν` of vectors, multiplying the coordinates by scalars of modulus one
preserves the product law of independent vectors with law `ν`. -/
theorem SymmetricLaw.measurePreserving_smul_pi [Fintype ι] [MeasurableConstSMul 𝕜 E]
    {ν : Measure E} [SigmaFinite ν] (hν : SymmetricLaw 𝕜 (id : E → E) ν) {a : ι → 𝕜}
    (ha : ∀ i, ‖a i‖ = 1) :
    MeasurePreserving (fun z : ι → E ↦ a • z) (Measure.pi fun _ : ι ↦ ν)
      (Measure.pi fun _ : ι ↦ ν) :=
  measurePreserving_pi _ _ (f := fun i z ↦ a i • z) fun i ↦
    ⟨measurable_const_smul (a i), by
      simpa using (hν (a i) (ha i)).map_eq⟩

/-- Field symmetry depends only on the law: a random vector identically distributed with a
field-symmetric one is field-symmetric. -/
theorem SymmetricLaw.of_identDistrib [MeasurableConstSMul 𝕜 E] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {Z : Ω → E} {Z' : Ω' → E} (h : IdentDistrib Z Z' P P')
    (h' : SymmetricLaw 𝕜 Z' P') : SymmetricLaw 𝕜 Z P := fun a ha ↦
  ((h.comp (measurable_const_smul a)).trans (h' a ha)).trans h.symm

/-- The coordinates are field-symmetric under the product of copies of a field-symmetric law. -/
theorem SymmetricLaw.eval_pi [Fintype ι] {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : SymmetricLaw 𝕜 (id : E → E) ν) (i : ι) :
    SymmetricLaw 𝕜 (fun z : ι → E ↦ z i) (Measure.pi fun _ : ι ↦ ν) := fun a ha ↦
  have h := (measurePreserving_eval (fun _ : ι ↦ ν) i).hasLaw
  (((hν a ha).symm.hasLaw (MeasurePreserving.id ν).hasLaw).comp h).identDistrib h

/-- The multiples of a fixed vector by a field-symmetric random scalar are field-symmetric. -/
theorem SymmetricLaw.smul_const [MeasurableSMul 𝕜 E] {Z : Ω → 𝕜} (hZ : SymmetricLaw 𝕜 Z P)
    (x : E) : SymmetricLaw 𝕜 (fun ω ↦ Z ω • x) P := fun a ha ↦ by
  simpa only [Function.comp_def, smul_assoc] using (hZ a ha).comp (measurable_smul_const x)

/-- A field-symmetric law, such as a unit law or a standard Gaussian law on the scalars, is
invariant under negation. -/
theorem SymmetricLaw.isNegInvariant {ν : Measure E} (hν : SymmetricLaw 𝕜 (id : E → E) ν) :
    ν.IsNegInvariant :=
  ⟨by simpa [Measure.neg_def, neg_one_smul] using (hν (-1 : 𝕜) (by simp)).map_eq⟩

/-- Real field symmetry is precisely measurability up to null sets and invariance of the
law under negation. This also applies to complex vectors with their real scalar action. -/
@[simp] theorem symmetricLaw_real_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableNeg E] {Z : Ω → E} :
    SymmetricLaw ℝ Z P ↔ AEMeasurable Z P ∧ (P.map Z).IsNegInvariant := by
  constructor
  · intro h
    have hneg : IdentDistrib (fun ω ↦ -Z ω) Z P P := by
      simpa only [neg_one_smul] using h (-1) (by simp)
    exact ⟨h.aemeasurable, hneg.isNegInvariant_map⟩
  · rintro ⟨hZ, hneg⟩ a ha
    rcases eq_or_eq_neg_of_abs_eq (Real.norm_eq_abs a ▸ ha) with rfl | rfl
    · simpa only [one_smul] using IdentDistrib.refl hZ
    · have := hneg
      simpa only [neg_one_smul] using
        ((Measure.measurePreserving_neg (P.map Z)).fun_comp_hasLaw
          (hasLaw_map hZ)).identDistrib (hasLaw_map hZ)

/-- Field symmetry over `𝕜` implies field symmetry over `ℝ`, that is sign symmetry, for the
real scalar action restricted from `𝕜`. -/
theorem SymmetricLaw.restrictScalars [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {Z : Ω → E}
    (h : SymmetricLaw 𝕜 Z P) : SymmetricLaw ℝ Z P := fun a ha ↦ by
  simpa only [← RCLike.real_smul_eq_coe_smul] using h (a : 𝕜) (by simpa using ha)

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
