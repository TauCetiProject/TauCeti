/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry

import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.Probability.Independence.PhaseContraction

/-!
# Random norms after multiplication by independent units

Let `g` be a field-symmetric coefficient law, that is, a law on `𝕜` invariant under
multiplication by every scalar of norm one, and let `u` be a law of scalars of norm one.
Multiplying independent `g`-distributed coefficients `zᵢ` by independent `u`-distributed
coefficients `wᵢ` does not change their joint law
(`ProbabilityTheory.iIndepFun.randomize_joint`). Conditioning on the `zᵢ` then expresses the
random norm with law `g` as an iterated norm:
`lawNorm g p y` is the `Lᵖ(g)` norm of `z ↦ lawNorm u p (fun i ↦ zᵢ • yᵢ)`
(`MeasureTheory.Measure.lawNorm_eq_eLpNorm_lawNorm_smul`). This holds at every exponent,
including `p = ∞`, and for every finite family of vectors in a normed space. The integrand
depends measurably on the coefficients (`MeasureTheory.Measure.measurable_lawNorm_smul`).

Typical choices are a standard real or complex Gaussian law for `g` and the law of a uniform
sign or a uniform phase for `u`. The identity lets estimates for unit coefficients, applied for
each fixed value of the `zᵢ`, be integrated into estimates for Gaussian coefficients.

The same conditioning identity holds for independent field-symmetric vector summands with
different laws, with one arbitrary reference summand
(`ProbabilityTheory.iIndepFun.eLpNorm_lawNorm_eq_eLpNorm_sum_of_ne`). It transfers
deterministic unit-coefficient estimates to sums of independent symmetric vectors.

For an array indexed by `ι × κ`, multiplying each row by a fresh independent unit instead
expresses the random norm of the array as the iterated norm of its row sums
(`MeasureTheory.Measure.lawNorm_prod_eq_eLpNorm_lawNorm_sum`). This rests on the invariance of
the random norm under fixed unit multipliers
(`MeasureTheory.Measure.lawNorm_smul_of_norm_eq_one`), and supplies the block argument for
finite type and cotype estimates.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–8, §7.1, pp. 66–68, §7.3, pp. 100–102,
  and §8.1.a, pp. 165–167.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {g u : Measure 𝕜} [IsProbabilityMeasure g] [IsProbabilityMeasure u] {p : ℝ≥0∞}

/-- Conditioning on field-symmetric coefficients: the random norm with a field-symmetric law
`g` is the `Lᵖ(g)` norm of the random norms, with an almost surely unimodular law `u`, of the
tuples rescaled by the `g`-coefficients. -/
theorem lawNorm_eq_eLpNorm_lawNorm_smul (hg : TauCeti.SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (y : ι → E) :
    lawNorm g p y = eLpNorm (fun z : ι → 𝕜 ↦ lawNorm u p (fun i ↦ z i • y i)) p
      (Measure.pi fun _ : ι ↦ g) := by
  set P := (Measure.pi fun _ : ι ↦ g).prod (Measure.pi fun _ : ι ↦ u)
  have hfst (i : ι) : MeasurePreserving (fun ω : (ι → 𝕜) × (ι → 𝕜) ↦ ω.1 i) P g :=
    (measurePreserving_eval _ i).comp measurePreserving_fst
  have hsnd (i : ι) : MeasurePreserving (fun ω : (ι → 𝕜) × (ι → 𝕜) ↦ ω.2 i) P u :=
    (measurePreserving_eval _ i).comp measurePreserving_snd
  -- The `g`-coordinates on the product space are independent and field-symmetric.
  have hind : iIndepFun (fun i (ω : (ι → 𝕜) × (ι → 𝕜)) ↦ ω.1 i) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hfst i).measurable.aemeasurable]
    simp only [(hfst _).map_eq]
    exact measurePreserving_fst.map_eq
  have hsym (i : ι) : TauCeti.SymmetricLaw 𝕜 (fun ω : (ι → 𝕜) × (ι → 𝕜) ↦ ω.1 i) P :=
    hg.of_identDistrib ((hfst i).hasLaw.identDistrib (MeasurePreserving.id g).hasLaw)
  -- The unit coordinates are independent of the `g`-coordinates.
  have hindU : IndepFun (fun ω : (ι → 𝕜) × (ι → 𝕜) ↦ ω.2) (fun ω ↦ ω.1) P :=
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).symm
  have hrand := hind.randomize_joint (U := fun i ω ↦ ω.2 i) hsym hindU
    (fun i ↦ (hsnd i).measurable.aemeasurable) fun i ↦ (hsnd i).quasiMeasurePreserving.ae hu
  -- Compare the norms of the two random sums through their common law.
  have hΦ : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • y i := by fun_prop
  have hlaw := (hrand.comp hΦ.norm.measurable).eLpNorm_eq p
  simp only [Function.comp_def] at hlaw
  rw [eLpNorm_norm _ (by fun_prop), eLpNorm_norm _ (by fun_prop)] at hlaw
  rw [lawNorm_def, ← eLpNorm_comp_measurePreserving hΦ.aestronglyMeasurable
    (measurePreserving_fst (μ := Measure.pi fun _ : ι ↦ g) (ν := Measure.pi fun _ : ι ↦ u)),
    Function.comp_def, ← hlaw,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (by fun_prop)]
  simp only [lawNorm_def, smul_eq_mul, mul_smul]

omit [IsProbabilityMeasure u] in
/-- The `u`-random norms of a tuple rescaled by scalar coefficients depend measurably on
those coefficients. -/
theorem measurable_lawNorm_smul [SigmaFinite u] (y : ι → E) :
    Measurable fun z : ι → 𝕜 ↦ lawNorm u p (fun i ↦ z i • y i) := by
  have hf : Measurable fun zw : (ι → 𝕜) × (ι → 𝕜) ↦ ‖∑ i, zw.2 i • zw.1 i • y i‖ₑ :=
    (by fun_prop : Continuous fun zw : (ι → 𝕜) × (ι → 𝕜) ↦ ‖∑ i, zw.2 i • zw.1 i • y i‖ₑ).measurable
  convert hf.eLpNorm_prod_right (p := p) (ν := Measure.pi fun _ : ι ↦ u) using 1
  funext z
  rw [lawNorm_def, eLpNorm_eNorm _ (by fun_prop)]

section RowRandomization

variable {κ : Type*} [Fintype κ] {ν : Measure 𝕜}

/-- Multiplying the coefficients of a random sum by fixed unit scalars preserves its
random norm whenever the coefficient law is field-symmetric. -/
@[simp]
theorem lawNorm_smul_of_norm_eq_one [SigmaFinite ν] (hν : TauCeti.SymmetricLaw 𝕜 id ν)
    (a : ι → 𝕜) (ha : ∀ i, ‖a i‖ = 1) (x : ι → E) :
    lawNorm ν p (fun i ↦ a i • x i) = lawNorm ν p x := by
  have hmp := measurePreserving_pi (fun _ : ι ↦ ν) (fun _ : ι ↦ ν)
    (f := fun i z ↦ a i * z) fun i ↦
      ⟨by fun_prop, by
        simpa [smul_eq_mul] using
          ((TauCeti.symmetricLaw_iff.mp hν) (a i) (ha i)).map_eq⟩
  have hsum : (fun z : ι → 𝕜 ↦ ∑ i, z i • a i • x i) =
      (fun z : ι → 𝕜 ↦ ∑ i, (a i * z i) • x i) := by
    funext z
    congr 1
    funext i
    rw [← mul_smul, mul_comm]
  rw [lawNorm_def, hsum, lawNorm_def]
  exact eLpNorm_comp_measurePreserving
    (by fun_prop : Continuous (fun z : ι → 𝕜 ↦ ∑ i, z i • x i)).aestronglyMeasurable hmp

/-- Fresh row units preserve the random norm of an array with independent
field-symmetric entries. The unit multipliers are shared within each row, and the
identity holds at every moment, including the essential supremum. -/
theorem lawNorm_prod_eq_eLpNorm_lawNorm_sum [SigmaFinite ν]
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) (hu : ∀ᵐ a ∂u, ‖a‖ = 1) (x : ι × κ → E) :
    lawNorm ν p x =
      eLpNorm (fun z : ι × κ → 𝕜 ↦ lawNorm u p (fun i ↦ ∑ j, z (i, j) • x (i, j))) p
        (Measure.pi fun _ : ι × κ ↦ ν) := by
  have hm : Continuous (fun w : (ι → 𝕜) × (ι × κ → 𝕜) ↦
      ∑ i, w.1 i • ∑ j, w.2 (i, j) • x (i, j)) := by fun_prop
  have heq : ∀ᵐ a ∂Measure.pi (fun _ : ι ↦ u),
      eLpNorm (fun z : ι × κ → 𝕜 ↦ ∑ i, a i • ∑ j, z (i, j) • x (i, j)) p
        (Measure.pi fun _ : ι × κ ↦ ν) = lawNorm ν p x := by
    have hall : ∀ᵐ a ∂Measure.pi (fun _ : ι ↦ u), ∀ i, ‖a i‖ = 1 :=
      ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : ι ↦ u) i).quasiMeasurePreserving.ae hu
    filter_upwards [hall] with a ha
    have h := lawNorm_smul_of_norm_eq_one (p := p) hν (fun ij : ι × κ ↦ a ij.1)
      (fun ij ↦ ha ij.1) x
    rw [lawNorm_def] at h
    convert h using 2
    funext z
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.smul_sum]
    congr 1
    funext i
    congr 1
    funext j
    exact smul_comm _ _ _
  by_cases hp : p = 0
  · subst p
    rw [lawNorm_def, eLpNorm_exponent_zero
      (by fun_prop : Continuous (fun z : ι × κ → 𝕜 ↦ ∑ i, z i • x i)).aestronglyMeasurable]
    have hmeas : AEStronglyMeasurable (fun z : ι × κ → 𝕜 ↦
        lawNorm u 0 (fun i ↦ ∑ j, z (i, j) • x (i, j)))
        (Measure.pi fun _ : ι × κ ↦ ν) := by
      simpa only [lawNorm_def] using
        (hm.aestronglyMeasurable (μ := (Measure.pi fun _ : ι ↦ u).prod
          (Measure.pi fun _ : ι × κ ↦ ν))).eLpNorm_prod_left (p := 0)
    exact (eLpNorm_exponent_zero hmeas).symm
  calc
    lawNorm ν p x = eLpNorm (fun _ : ι → 𝕜 ↦ lawNorm ν p x) p
        (Measure.pi fun _ : ι ↦ u) := by
      simp only [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero _), measure_univ,
        ENNReal.one_rpow, mul_one, eNorm_eq_self]
    _ = eLpNorm (fun a : ι → 𝕜 ↦
        eLpNorm (fun z : ι × κ → 𝕜 ↦ ∑ i, a i • ∑ j, z (i, j) • x (i, j)) p
          (Measure.pi fun _ : ι × κ ↦ ν)) p (Measure.pi fun _ : ι ↦ u) :=
      eLpNorm_congr_ae (heq.mono fun _ h ↦ h.symm)
    _ = _ := by
      rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hm.aestronglyMeasurable,
        TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hm.aestronglyMeasurable]
      simp only [lawNorm_def]

end RowRandomization

end MeasureTheory.Measure

namespace ProbabilityTheory.iIndepFun

variable {𝕜 Ω E ι : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] {μ : Measure Ω} {Z : ι → Ω → E}
  {u : Measure 𝕜} [IsProbabilityMeasure u] {p : ℝ≥0∞}

/-- Independent summands, field-symmetric except possibly at `j`, have the same extended
seminorm after inserting fresh unimodular coefficients and conditioning on the summands.
This includes the essential supremum; the coefficient law need not be symmetric. -/
theorem eLpNorm_lawNorm_eq_eLpNorm_sum_of_ne (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ) (j : ι)
    (hs : ∀ i, i ≠ j → TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1) :
    eLpNorm (fun ω ↦ u.lawNorm p (fun i ↦ Z i ω)) p μ =
      eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  have := hi.isProbabilityMeasure
  have hF := TauCeti.aestronglyMeasurable_sum_smul_prod
    (fun i (a : ι → 𝕜) ↦ a i) Z
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) hZ
    (μ := Measure.pi fun _ : ι ↦ u)
  have hsum := Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ ↦ hZ i)
  by_cases hp : p = 0
  · simp only [hp, Measure.lawNorm_def]
    rw [eLpNorm_exponent_zero hF.eLpNorm_prod_left, eLpNorm_exponent_zero hsum]
  have hunit : ∀ᵐ a ∂Measure.pi (fun _ : ι ↦ u), ∀ i, ‖a i‖ = 1 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : ι ↦ u) i).quasiMeasurePreserving.ae hu
  simp_rw [Measure.lawNorm_def]
  rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF]
  have heq : (fun a : ι → 𝕜 ↦ eLpNorm (fun ω ↦ ∑ i, a i • Z i ω) p μ) =ᵐ[
      Measure.pi fun _ : ι ↦ u] fun _ ↦ eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
    filter_upwards [hunit] with a ha
    exact hi.eLpNorm_sum_smul_eq_of_phase_invariant_except_one hZ j
      (fun i hij ↦ TauCeti.symmetricLaw_iff.mp (hs i hij)) ha p
  rw [eLpNorm_congr_ae heq]
  simpa using eLpNorm_const (eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ) hp
    (IsProbabilityMeasure.ne_zero (Measure.pi fun _ : ι ↦ u))

/-- Independent field-symmetric summands have the same extended seminorm after inserting
fresh unimodular coefficients and conditioning on the summands. This includes the essential
supremum and empty families; the coefficient law need not be symmetric. -/
theorem eLpNorm_lawNorm_eq_eLpNorm_sum (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, TauCeti.SymmetricLaw 𝕜 (Z i) μ) (hu : ∀ᵐ a ∂u, ‖a‖ = 1) :
    eLpNorm (fun ω ↦ u.lawNorm p (fun i ↦ Z i ω)) p μ =
      eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · obtain ⟨j⟩ := hι
    exact hi.eLpNorm_lawNorm_eq_eLpNorm_sum_of_ne hZ j (fun i _ ↦ hs i) hu

end ProbabilityTheory.iIndepFun
