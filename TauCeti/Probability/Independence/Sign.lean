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
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LpSeminorm.Reflection

/-!
# Invariance of symmetric laws under sign changes

Independent random variables whose laws are symmetric have a joint law that coordinatewise sign
changes leave unchanged. When the joint law of random scalars `rᵢ` has this invariance, so does the
`Lᵖ` norm of every weighted sum `∑ i, rᵢ • xᵢ`, for every exponent including `∞`.

Deleting independent sign-symmetric noise cannot increase the `Lᵖ` norm for `1 ≤ p ≤ ∞`,
even when neither summand is known to belong to `Lᵖ`. The reflection law holds for
pseudometrizable topological additive groups, and the inequality allows real seminormed spaces.
Neither completeness nor second countability is required.

## Main results

* `ProbabilityTheory.IndepFun.identDistrib_add_sub`: reflecting an independent sign-symmetric
  summand preserves the law of the sum.
* `ProbabilityTheory.IndepFun.eLpNorm_le_eLpNorm_add`: deleting independent sign-symmetric noise
  does not increase the extended `Lᵖ` norm for `1 ≤ p ≤ ∞`.
* `ProbabilityTheory.iIndepFun.identDistrib_pi_neg_ite`: a fixed selection of sign flips
  preserves the joint law of a countable independent sign-symmetric family.
* `ProbabilityTheory.iIndepFun.identDistrib_neg_finsetSum`: finite subsums of an independent
  sign-symmetric family remain sign-symmetric.
* `ProbabilityTheory.iIndepFun.map_units_smul_eq`: the joint law of independent random
  variables is invariant under sign changes at coordinates with symmetric laws.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_units_smul_eq_of_isNegInvariant_of_ne`:
  sign changes preserve the norm of an independent vector sum when every coordinate
  whose sign differs from a reference coordinate has a law invariant under negation.
* `TauCeti.eLpNorm_sum_units_smul_smul_eq_of_map_units_smul_eq`: if the joint law of random
  scalars is invariant under a sign change, so is the `Lᵖ` norm of a sum of vectors weighted by
  them.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis,
  *Analysis in Banach Spaces II: Probabilistic Methods and Operator Theory*,
  §6.1, pp. 5–10.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.IndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Reflecting independent symmetric noise preserves the law of a sum. -/
theorem identDistrib_add_sub [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {Y Z : Ω → E} (h : IndepFun Y Z μ)
    (hY : AEStronglyMeasurable Y μ) (hZ : AEStronglyMeasurable Z μ)
    (hsymm : (μ.map Z).IsNegInvariant) : IdentDistrib (Y + Z) (Y - Z) μ μ := by
  have := hsymm
  have hZ' := hasLaw_map hZ.aemeasurable
  have hneg : IdentDistrib Z (-Z) μ μ := by
    simpa only [Function.comp_def, Pi.neg_def] using
      hZ'.identDistrib ((Measure.measurePreserving_neg _).comp_hasLaw hZ')
  have hadd := hY.aestronglyMeasurable_id_map.comp_fst.add
    hZ.aestronglyMeasurable_id_map.comp_snd
  rw [← h.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable] at hadd
  simpa only [Function.comp_def, id_eq, Pi.add_def, Pi.sub_def, Pi.neg_def, sub_eq_add_neg] using
    ((IdentDistrib.refl hY.aemeasurable).prodMk hneg h h.neg_right).comp_of_aemeasurable
      hadd.aemeasurable

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Y Z : Ω → E}

/-- Deleting independent symmetric noise does not increase any `Lᵖ` norm with `1 ≤ p ≤ ∞`.
Neither summand is assumed to belong to `Lᵖ`. This is the two-summand counterpart of
`ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_le_of_subset`, allowing seminormed targets. -/
theorem eLpNorm_le_eLpNorm_add (h : IndepFun Y Z μ)
    (hY : AEStronglyMeasurable Y μ) (hZ : AEStronglyMeasurable Z μ)
    (hsymm : (μ.map Z).IsNegInvariant) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm Y p μ ≤ eLpNorm (Y + Z) p μ := by
  have := hsymm
  have hfst := hY.aestronglyMeasurable_id_map.comp_fst (ν := μ.map Z)
  have hadd := hfst.add hZ.aestronglyMeasurable_id_map.comp_snd
  have hle := TauCeti.eLpNorm_le_eLpNorm_add_of_measurePreserving
    (f := Prod.fst) (g := Prod.snd) hp
    ((MeasurePreserving.id (μ.map Y)).prod (Measure.measurePreserving_neg (μ.map Z)))
    (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  rw [← h.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable] at hfst hadd hle
  simpa only [Function.comp_def, id_eq, Pi.add_def] using
    (eLpNorm_map_measure hfst (hY.aemeasurable.prodMk hZ.aemeasurable)).symm.trans_le
      (hle.trans_eq (eLpNorm_map_measure hadd (hY.aemeasurable.prodMk hZ.aemeasurable)))

end ProbabilityTheory.IndepFun

namespace ProbabilityTheory.iIndepFun

variable {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} {X : ι → Ω → E}

/-- Negating any fixed selection of coordinates preserves the joint law of a countable
independent family of sign-symmetric random vectors. -/
theorem identDistrib_pi_neg_ite [Neg E] [MeasurableNeg E] [Countable ι] (hind : iIndepFun X P)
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
theorem identDistrib_neg_finsetSum [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableNeg E]
    (hind : iIndepFun X P) (s : Finset ι)
    (hs : ∀ i ∈ s, IdentDistrib (fun ω ↦ -X i ω) (X i) P P) :
    IdentDistrib (fun ω ↦ -∑ i ∈ s, X i ω) (fun ω ↦ ∑ i ∈ s, X i ω) P P := by
  classical
  have hid := (hind.precomp (ι' := s) Subtype.val_injective).identDistrib_pi_neg_ite
    (fun i ↦ hs i i.property) (fun _ ↦ True)
  simpa only [Function.comp_def, ite_true, Finset.sum_neg_distrib, ← Finset.sum_coe_sort s] using
    hid.comp (by fun_prop : Measurable fun z : s → E ↦ ∑ i, z i)

end ProbabilityTheory.iIndepFun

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
