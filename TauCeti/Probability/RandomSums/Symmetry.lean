/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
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
measurable vector spaces with measurable scalar multiplication.

For finite products of copies of one symmetric scalar law, coordinatewise multiplication by
unimodular scalars is measure preserving (`TauCeti.SymmetricLaw.measurePreserving_mul_pi`), also
when the multipliers are random and independent of the coefficients
(`TauCeti.SymmetricLaw.measurePreserving_mul_prod_pi`).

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

/-- Multiplying the coordinates by fixed scalars of modulus one preserves a finite product of
copies of a field-symmetric law. -/
theorem SymmetricLaw.measurePreserving_mul_pi {ν : Measure 𝕜} [SigmaFinite ν] [Fintype ι]
    (hν : SymmetricLaw 𝕜 id ν) {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ = 1) :
    MeasurePreserving (fun z : ι → 𝕜 ↦ a * z) (Measure.pi fun _ : ι ↦ ν)
      (Measure.pi fun _ : ι ↦ ν) :=
  measurePreserving_pi _ _ (f := fun i (c : 𝕜) ↦ a i * c) fun i ↦
    ⟨measurable_const_mul (a i), by simpa [smul_eq_mul] using (hν (a i) (ha i)).map_eq⟩

/-- Coordinatewise multiplication by an independent tuple of unimodular scalars preserves a finite
product of copies of a field-symmetric law. The unimodular coordinates need not be symmetric. -/
theorem SymmetricLaw.measurePreserving_mul_prod_pi {μ ν : Measure 𝕜} [IsProbabilityMeasure μ]
    [SigmaFinite ν] [Fintype ι] (hν : SymmetricLaw 𝕜 id ν) (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) :
    MeasurePreserving (fun w : (ι → 𝕜) × (ι → 𝕜) ↦ w.1 * w.2)
      ((Measure.pi fun _ : ι ↦ μ).prod (Measure.pi fun _ : ι ↦ ν))
      (Measure.pi fun _ : ι ↦ ν) := by
  have hunit : ∀ᵐ a ∂Measure.pi (fun _ : ι ↦ μ), ∀ i, ‖a i‖ = 1 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : ι ↦ μ) i).quasiMeasurePreserving.ae hμ
  have hp := (MeasurePreserving.id (Measure.pi fun _ : ι ↦ μ)).skew_product
    (g := fun a z ↦ a * z) (by fun_prop)
    (hunit.mono fun a ha ↦ (hν.measurePreserving_mul_pi ha).map_eq)
  exact measurePreserving_snd.comp hp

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
