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
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction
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

For fixed scalars of norm one, multiplying the vectors of a tuple coordinatewise does not change
its random norm with a field-symmetric law (`MeasureTheory.Measure.lawNorm_unit_smul`). If the
whole sum has finite random norm at a positive exponent, each summand belongs to `Lᵖ`, even
for a σ-finite law without a finite scalar moment
(`MeasureTheory.Measure.memLp_eval_smul_of_lawNorm_ne_top`). For exponents at least one,
coordinatewise multiplication by scalars of norm at most one decreases the random norm
(`MeasureTheory.Measure.lawNorm_smul_le_of_forall_norm_le_one`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–8, §7.1, pp. 66–68, and §8.1.a, pp. 165–167.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]

/-- Multiplying the vectors of a tuple by fixed scalars of norm one does not change its random
norm for a field-symmetric law, at every exponent. -/
@[simp]
theorem lawNorm_unit_smul {ν : Measure 𝕜} [SigmaFinite ν] (hν : TauCeti.SymmetricLaw 𝕜 id ν)
    {p : ℝ≥0∞} (a : ι → 𝕜) (ha : ∀ i, ‖a i‖ = 1) (x : ι → E) :
    lawNorm ν p (fun i ↦ a i • x i) = lawNorm ν p x := by
  have hmp : MeasurePreserving (fun (z : ι → 𝕜) i ↦ a i * z i) (Measure.pi fun _ ↦ ν)
      (Measure.pi fun _ ↦ ν) :=
    measurePreserving_pi _ _ fun i ↦ ⟨(continuous_const.mul continuous_id).measurable, by
      simpa [smul_eq_mul, Measure.map_id] using (TauCeti.symmetricLaw_iff.1 hν (a i) (ha i)).map_eq⟩
  have hcomp := eLpNorm_comp_measurePreserving (p := p)
    (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i).aestronglyMeasurable hmp
  rw [lawNorm_def, lawNorm_def, ← hcomp]
  simp only [Function.comp_def, mul_comm (a _), mul_smul]

/-- If a tuple has finite random norm for a field-symmetric σ-finite law, each individual
summand in its random sum belongs to `Lᵖ`, at every positive exponent.
No scalar moment is assumed. -/
theorem memLp_eval_smul_of_lawNorm_ne_top {ν : Measure 𝕜} [SigmaFinite ν]
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) {p : ℝ≥0∞} (hp : 0 < p) (x : ι → E)
    (hx : lawNorm ν p x ≠ ∞) (i : ι) :
    MemLp (fun z : ι → 𝕜 ↦ z i • x i) p (Measure.pi fun _ ↦ ν) := by
  classical
  -- A tuple of finite random norm has an `Lᵖ` random sum.
  have hmem (y : ι → E) (hy : lawNorm ν p y ≠ ∞) :
      MemLp (fun z : ι → 𝕜 ↦ ∑ k, z k • y k) p (Measure.pi fun _ ↦ ν) :=
    (memLp_iff_eLpNorm_of_pos hp).2 (by rw [lawNorm_def] at hy; exact lt_top_iff_ne_top.mpr hy)
  -- Isolate a summand by reversing its sign.
  let ε : ι → 𝕜 := Function.update (fun _ ↦ 1) i (-1)
  have hε : ∀ k, ‖ε k‖ = 1 := by
    intro k
    by_cases h : k = i <;> simp [ε, h]
  have hreflect : MemLp (fun z : ι → 𝕜 ↦ ∑ k, ε k • z k • x k) p (Measure.pi fun _ ↦ ν) := by
    simpa only [smul_comm (ε _) (_ : 𝕜)] using
      hmem (fun k ↦ ε k • x k) (by rwa [lawNorm_unit_smul hν ε hε])
  exact MemLp.of_sum_of_sum_update_neg_one (f := fun k (z : ι → 𝕜) ↦ z k • x k) i
    (hmem x hx) hreflect

/-- For a field-symmetric σ-finite law and `1 ≤ p`, multiplying the vectors of a tuple by
scalars of norm at most one does not increase its random norm. -/
theorem lawNorm_smul_le_of_forall_norm_le_one {ν : Measure 𝕜} [SigmaFinite ν]
    (hs : TauCeti.SymmetricLaw 𝕜 id ν) {p : ℝ≥0∞} (hp : 1 ≤ p) (a : ι → 𝕜)
    (ha : ∀ i, ‖a i‖ ≤ 1) (v : ι → E) :
    lawNorm ν p (fun i ↦ a i • v i) ≤ lawNorm ν p v := by
  rcases eq_or_ne (lawNorm ν p v) ∞ with hv | hv
  · exact hv ▸ le_top
  -- The random sum of the rescaled tuple is the rescaled sum of the summand functions.
  have hsum (b : ι → 𝕜) : eLpNorm (∑ i, b i • fun z : ι → 𝕜 ↦ z i • v i) p
      (Measure.pi fun _ ↦ ν) = lawNorm ν p (fun i ↦ b i • v i) := by
    rw [lawNorm_def]
    congr 1
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_comm (b _) (z _)]
  have h := eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp (s := Finset.univ)
    (fun i _ ↦ memLp_eval_smul_of_lawNorm_ne_top hs (zero_lt_one.trans_le hp) v hv i)
    (fun u hu ↦ (hsum u).trans_le (lawNorm_unit_smul hs u hu v).le)
    (t := 1) (a := a) (fun i _ ↦ by simpa using ha i)
  rwa [hsum, ENNReal.coe_one, one_mul] at h

variable {g u : Measure 𝕜} [IsProbabilityMeasure g] [IsProbabilityMeasure u] {p : ℝ≥0∞}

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
