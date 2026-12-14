/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Right translations by a normal subgroup

Let a closed normal subgroup act on a group by left multiplication.
Right multiplication by an element of the subgroup scales each invariant
measure by the modular character of that element. An orbit cutoff reduces
the formula to the same one for Haar measure on the subgroup.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] in
/-- Topological group isomorphisms preserve the modular character. -/
theorem modularCharacter_apply_equiv {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] (e : G ≃ₜ* H) (b : G) :
    Measure.modularCharacter (e b) = Measure.modularCharacter b := by
  borelize G
  borelize H
  let ν : Measure G := Measure.haar
  obtain ⟨f, hs, hn, h1⟩ := exists_continuous_nonneg_pos (1 : H)
  have hf : ∫ x, f x ∂(ν.map e) ≠ 0 :=
    (f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs hn h1).ne'
  have he : Continuous (e : G → H) := e.continuous
  have hg : ∫ x, f (e x) ∂ν ≠ 0 := by
    rwa [integral_map he.aemeasurable f.continuous.aestronglyMeasurable] at hf
  apply NNReal.eq
  rw [TauCeti.modularCharacter_eq_integral_div f.continuous hs hf,
    TauCeti.modularCharacter_eq_integral_div (f.continuous.comp e.continuous)
      (hs.comp_homeomorph e.toHomeomorph) hg,
    integral_map he.aemeasurable
      (show Continuous (fun x : H ↦ f (x * e b)) by fun_prop).aestronglyMeasurable,
    integral_map he.aemeasurable f.continuous.aestronglyMeasurable]
  change _ = (∫ x, f (e (x * b)) ∂ν) / ∫ x, f (e x) ∂ν
  simp only [map_mul]

variable {N : Subgroup G} [N.Normal]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
private theorem exists_conj_equiv (x : G) :
    ∃ e : N ≃ₜ* N, ∀ b, (e b : G) = x * b * x⁻¹ := by
  let a : MulAut N := N.normalizerMonoidHom ⟨x, by simp [Subgroup.normalizer_eq_top]⟩
  have ha : Continuous (a : N → N) := by
    apply Continuous.subtype_mk
    change Continuous (fun b : N ↦ x * b.val * x⁻¹)
    fun_prop
  have hai : Continuous (a.symm : N → N) := by
    apply Continuous.subtype_mk
    change Continuous (fun b : N ↦ x⁻¹ * b.val * x⁻¹⁻¹)
    fun_prop
  exact ⟨⟨a, ha, hai⟩, fun _ ↦ rfl⟩

omit [LocallyCompactSpace G] in
private theorem lintegral_smul_mul_right [LocallyCompactSpace N] (ν : Measure N)
    [ν.IsHaarMeasure] (b : N) (x : G) (f : G → ℝ≥0∞) :
    ∫⁻ n : N, f ((n • x) * b.val) ∂ν =
      (Measure.modularCharacter b : ℝ≥0∞) * ∫⁻ n : N, f (n • x) ∂ν := by
  have : SecondCountableTopology N := inferInstanceAs (SecondCountableTopology (N : Set G))
  obtain ⟨e, he⟩ := exists_conj_equiv (N := N) x
  rw [← modularCharacter_apply_equiv e b,
    ← TauCeti.lintegral_mul_right_eq_modularCharacter_mul_of_regular (fun n : N ↦ f (n • x))]
  refine lintegral_congr fun n ↦ ?_
  change f (n.val * x * b.val) = f ((n.val * (e b).val) * x)
  rw [he, mul_assoc, mul_assoc n.val _ x, inv_mul_cancel_right]

/-- Right translation by an element of the normal subgroup scales
a left invariant measure by the modular character of the subgroup. -/
theorem map_mul_right_of_normal [LocallyCompactSpace N]
    (μ : Measure G) [SFinite μ] [SMulInvariantMeasure N G μ] (b : N) :
    μ.map (· * b.val) = (Measure.modularCharacter b : ℝ≥0∞) • μ := by
  have : SecondCountableTopology N := inferInstanceAs (SecondCountableTopology (N : Set G))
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
  rw [lintegral_map hf (measurable_mul_const _), lintegral_smul_measure, smul_eq_mul,
    ← hp.lintegral_comp hfb, ← hp.lintegral_comp hf,
    lintegral_prod (fun p : G × N ↦ f (p.2 • p.1 * b.val))
      (hfb.comp hp.measurable).aemeasurable,
    lintegral_prod (fun p : G × N ↦ f (p.2 • p.1)) (hf.comp hp.measurable).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_congr fun x ↦ lintegral_smul_mul_right ν b x f

end MeasureTheory
