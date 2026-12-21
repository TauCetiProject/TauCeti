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

More generally, one unit may be shared by all coordinates in a fiber of a map `σ : ι → κ`.
Then the inner random norm is that of the tuple of fiber sums `∑ i with σ i = j, zᵢ • yᵢ`
(`MeasureTheory.Measure.lawNorm_eq_eLpNorm_lawNorm_sum_fiber`). This lets estimates for sums
with distinct terms absorb tuples with repeated terms, such as repeated operators.

Typical choices are a standard real or complex Gaussian law for `g` and the law of a uniform
sign or a uniform phase for `u`. The identity lets estimates for unit coefficients, applied for
each fixed value of the `zᵢ`, be integrated into estimates for Gaussian coefficients.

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
  {g u : Measure 𝕜} [IsProbabilityMeasure g] [IsProbabilityMeasure u] {p : ℝ≥0∞}

/-- Conditioning on field-symmetric coefficients, with one unit for each fiber of a map
`σ : ι → κ`: the random norm with a field-symmetric law `g` is the `Lᵖ(g)` norm of the random
norms, with an almost surely unimodular law `u`, of the tuples indexed by `κ` whose `j`-th entry
is the sum of the rescaled vectors `zᵢ • yᵢ` over the fiber `σ i = j`. -/
theorem lawNorm_eq_eLpNorm_lawNorm_sum_fiber {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hg : TauCeti.SymmetricLaw 𝕜 id g) (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (σ : ι → κ) (y : ι → E) :
    lawNorm g p y = eLpNorm (fun z : ι → 𝕜 ↦ lawNorm u p (fun j ↦ ∑ i with σ i = j, z i • y i))
      p (Measure.pi fun _ : ι ↦ g) := by
  set P := (Measure.pi fun _ : ι ↦ g).prod (Measure.pi fun _ : κ ↦ u)
  have hfst (i : ι) : MeasurePreserving (fun ω : (ι → 𝕜) × (κ → 𝕜) ↦ ω.1 i) P g :=
    (measurePreserving_eval _ i).comp measurePreserving_fst
  have hsnd (j : κ) : MeasurePreserving (fun ω : (ι → 𝕜) × (κ → 𝕜) ↦ ω.2 j) P u :=
    (measurePreserving_eval _ j).comp measurePreserving_snd
  -- The `g`-coordinates on the product space are independent and field-symmetric.
  have hind : iIndepFun (fun i (ω : (ι → 𝕜) × (κ → 𝕜)) ↦ ω.1 i) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hfst i).measurable.aemeasurable]
    simp only [(hfst _).map_eq]
    exact measurePreserving_fst.map_eq
  have hsym (i : ι) : TauCeti.SymmetricLaw 𝕜 (fun ω : (ι → 𝕜) × (κ → 𝕜) ↦ ω.1 i) P :=
    hg.of_identDistrib ((hfst i).hasLaw.identDistrib (MeasurePreserving.id g).hasLaw)
  -- The units attached to the fibers are independent of the `g`-coordinates.
  have hindU : IndepFun (fun (ω : (ι → 𝕜) × (κ → 𝕜)) (i : ι) ↦ ω.2 (σ i)) (fun ω ↦ ω.1) P :=
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).symm.comp
      (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)) measurable_id
  have hrand := hind.randomize_joint (U := fun i ω ↦ ω.2 (σ i)) hsym hindU
    (fun i ↦ (hsnd (σ i)).measurable.aemeasurable)
    fun i ↦ (hsnd (σ i)).quasiMeasurePreserving.ae hu
  -- Compare the norms of the two random sums through their common law.
  have hΦ : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • y i := by fun_prop
  have hlaw := (hrand.comp hΦ.norm.measurable).eLpNorm_eq p
  simp only [Function.comp_def] at hlaw
  rw [eLpNorm_norm _ (by fun_prop), eLpNorm_norm _ (by fun_prop)] at hlaw
  rw [lawNorm_def, ← eLpNorm_comp_measurePreserving hΦ.aestronglyMeasurable
    (measurePreserving_fst (μ := Measure.pi fun _ : ι ↦ g) (ν := Measure.pi fun _ : κ ↦ u)),
    Function.comp_def, ← hlaw,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (by fun_prop)]
  -- Collect the summands of each fiber under the unit of that fiber.
  have hsum (z : ι → 𝕜) (w : κ → 𝕜) :
      ∑ i, (w (σ i) * z i) • y i = ∑ j, w j • ∑ i with σ i = j, z i • y i := by
    rw [← Finset.sum_fiberwise Finset.univ σ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.1 hi).2, mul_smul]
  simp only [lawNorm_def, smul_eq_mul, hsum]

/-- Conditioning on field-symmetric coefficients: the random norm with a field-symmetric law
`g` is the `Lᵖ(g)` norm of the random norms, with an almost surely unimodular law `u`, of the
tuples rescaled by the `g`-coefficients. -/
theorem lawNorm_eq_eLpNorm_lawNorm_smul (hg : TauCeti.SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (y : ι → E) :
    lawNorm g p y = eLpNorm (fun z : ι → 𝕜 ↦ lawNorm u p (fun i ↦ z i • y i)) p
      (Measure.pi fun _ : ι ↦ g) := by
  classical
  simpa [Finset.sum_filter] using lawNorm_eq_eLpNorm_lawNorm_sum_fiber (p := p) hg hu id y

end MeasureTheory.Measure
