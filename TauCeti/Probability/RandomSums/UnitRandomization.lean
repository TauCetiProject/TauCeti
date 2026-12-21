/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry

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
including `p = ∞`, and for every finite family of vectors in a normed space.

Typical choices are a standard real or complex Gaussian law for `g` and the law of a uniform
sign or a uniform phase for `u`. The identity lets estimates for unit coefficients, applied for
each fixed value of the `zᵢ`, be integrated into estimates for Gaussian coefficients.

For fixed scalars of norm one, multiplying the vectors of a tuple coordinatewise does not change
its random norm with a field-symmetric law (`MeasureTheory.Measure.lawNorm_unit_smul`). If the
whole sum has finite random norm at a positive exponent, each summand belongs to `Lᵖ`, even
for a σ-finite law without a finite scalar moment
(`MeasureTheory.Measure.memLp_eval_smul_of_lawNorm_ne_top`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–8, and §8.1.a, pp. 165–167.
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
  have hsum : MemLp (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) p (Measure.pi fun _ ↦ ν) :=
    (memLp_iff_eLpNorm_of_pos hp).2
      (by simpa only [lawNorm_def] using lt_top_iff_ne_top.mpr hx)
  -- Isolate a summand by reflection, following
  -- ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_le_of_phase_invariant_except_one.
  let ε : ι → 𝕜 := Function.update (fun _ ↦ 1) i (-1)
  have hε : ∀ k, ‖ε k‖ = 1 := by
    intro k
    by_cases h : k = i <;> simp [ε, h]
  have hreflect : MemLp (fun z : ι → 𝕜 ↦ ∑ k, ε k • (z k • x k)) p
      (Measure.pi fun _ ↦ ν) := by
    rw [memLp_iff_eLpNorm_of_pos hp]
    simpa only [lawNorm_def, smul_comm (ε _) (_ : 𝕜)] using
      (lawNorm_unit_smul hν ε hε x).trans_lt (lt_top_iff_ne_top.mpr hx)
  have hid : (fun z : ι → 𝕜 ↦ z i • x i) = (2⁻¹ : 𝕜) •
      ((fun z ↦ ∑ k, z k • x k) - fun z ↦ ∑ k, ε k • (z k • x k)) := by
    ext z
    simp only [Pi.smul_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [ε, ← two_smul 𝕜, smul_smul]
    · intro k _ hki
      simp [ε, hki]
    · simp
  rw [hid]
  exact (hsum.sub hreflect).const_smul _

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

end MeasureTheory.Measure
