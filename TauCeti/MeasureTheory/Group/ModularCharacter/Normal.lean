/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.Topology.Algebra.Group.Conjugacy
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Right translations by a normal subgroup

Let a closed normal subgroup act on a group by left multiplication.
Right multiplication by a subgroup element scales each s-finite measure
invariant under left multiplication by the subgroup. The factor is the
modular character of that element. An orbit cutoff reduces
the formula to the same one for Haar measure on the subgroup. For a Haar measure of the whole group
it says that the modular character of the subgroup is the restriction of that of the group
(`Subgroup.modularCharacter_coe_of_normal`).
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Subgroup G} [N.Normal]

omit [LocallyCompactSpace G] in
private theorem lintegral_smul_mul_right [LocallyCompactSpace N] (ν : Measure N)
    [ν.IsHaarMeasure] (b : N) (x : G) (f : G → ℝ≥0∞) :
    ∫⁻ n : N, f ((n • x) * b.val) ∂ν =
      (Measure.modularCharacter b : ℝ≥0∞) * ∫⁻ n : N, f (n • x) ∂ν := by
  let g : Subgroup.normalizer (N : Set G) := ⟨x, by simp [Subgroup.normalizer_eq_top]⟩
  let e := N.normalizerConj g
  rw [← e.modularCharacter_apply b,
    ← TauCeti.lintegral_mul_right_eq_modularCharacter_mul_of_regular (fun n : N ↦ f (n • x))]
  refine lintegral_congr fun n ↦ ?_
  simp only [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul, e,
    Subgroup.coe_normalizerConj_apply, g, Subgroup.coe_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- Right translation by an element of the normal subgroup scales
an s-finite measure invariant under left multiplication by the subgroup.
The factor is the modular character of the subgroup. -/
theorem Measure.map_right_mul_eq_modularCharacter_smul_of_normal [LocallyCompactSpace N]
    (μ : Measure G) [SFinite μ] [SMulInvariantMeasure N G μ] (b : N) :
    μ.map (· * b.val) = Measure.modularCharacter b • μ := by
  let ν : Measure N := Measure.haar
  have := N.isClosed_of_weaklyLocallyCompactSpace
  have := Subgroup.hasOrbitCutoff_of_isClosed ν.inv
  have hβ := Measure.isOrbitCutoff_orbitCutoff (X := G) ν.inv
  have hp := measurePreserving_smul_prod_withDensity (ν := ν) (μ := μ) hβ.measurable
  have he : (fun x : G ↦ ∫⁻ n : N, ν.inv.orbitCutoff (n • x) ∂ν.inv) = 1 :=
    funext hβ.lintegral_smul
  rw [he, withDensity_one] at hp
  apply Measure.ext_of_lintegral
  intro f hf
  have hfb : Measurable (fun x : G ↦ f (x * b.val)) := hf.comp (measurable_mul_const _)
  have htranslate := hp.lintegral_comp hfb
  have horiginal := hp.lintegral_comp hf
  rw [lintegral_map hf (measurable_mul_const _), ENNReal.smul_def,
    lintegral_smul_measure, smul_eq_mul]
  rw [← htranslate, ← horiginal]
  rw [lintegral_prod (fun p : G × N ↦ f (p.2 • p.1 * b.val))
      (hfb.comp hp.measurable).aemeasurable,
    lintegral_prod (fun p : G × N ↦ f (p.2 • p.1)) (hf.comp hp.measurable).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_congr fun x ↦ lintegral_smul_mul_right ν b x f

omit [MeasurableSpace G] [BorelSpace G] in
variable (N) in
/-- **The modular character of a closed normal subgroup** `N` is the restriction of that of `G`. -/
theorem _root_.Subgroup.modularCharacter_coe_of_normal [LocallyCompactSpace N] (n : N) :
    Measure.modularCharacter (n : G) = Measure.modularCharacter n := by
  borelize G
  have h := Measure.map_right_mul_eq_modularCharacter_smul_of_normal (Measure.haar : Measure G) n
  rw [Measure.map_right_mul_eq_modularCharacter_smul_of_sigmaCompactSpace] at h
  -- Evaluate at a compact neighbourhood of the identity, and cancel its measure.
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (1 : G)
  have hK' := congrArg (fun μ : Measure G ↦ μ K) h
  simp only [Measure.coe_nnreal_smul_apply] at hK'
  exact ENNReal.coe_inj.1 <| (ENNReal.mul_left_inj (Measure.measure_pos_of_mem_nhds _ hK).ne'
    hKc.measure_ne_top).1 hK'

end MeasureTheory
