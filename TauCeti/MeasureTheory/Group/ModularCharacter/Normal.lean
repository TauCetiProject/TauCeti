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
(`Subgroup.modularCharacter_coe_of_normal`). When the subgroup is the whole group, it gives the
translation formulas for s-finite invariant measures, which need not be finite on compact sets
(`MeasureTheory.Measure.map_right_mul_eq_modularCharacter_smul_of_sFinite`,
`MeasureTheory.Measure.map_left_mul_eq_modularCharacter_inv_smul_of_sFinite`). So an s-finite right
invariant measure is invariant under left multiplication by each subgroup on which the modular
character is trivial (`Subgroup.smulInvariantMeasure_of_le_ker_modularCharacter`).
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
  rw [TauCeti.modularCharacter_apply,
    Measure.modularCharacterFun_eq_haarScalarFactor (Measure.haar : Measure G)]
  simp [Measure.map_right_mul_eq_modularCharacter_smul_of_normal]

/-- Right translation scales every s-finite left invariant measure by the modular character. -/
theorem Measure.map_right_mul_eq_modularCharacter_smul_of_sFinite (μ : Measure G) [SFinite μ]
    [μ.IsMulLeftInvariant] (a : G) : μ.map (· * a) = Measure.modularCharacter a • μ := by
  have h_closed : IsClosed ((⊤ : Subgroup G) : Set G) := by simp
  have : LocallyCompactSpace (⊤ : Subgroup G) := h_closed.locallyCompactSpace
  have h := μ.map_right_mul_eq_modularCharacter_smul_of_normal
    (⟨a, Subgroup.mem_top a⟩ : (⊤ : Subgroup G))
  rwa [← Subgroup.modularCharacter_coe_of_normal] at h

/-- Left translation scales every s-finite right invariant measure by the modular character of the
inverse. -/
theorem Measure.map_left_mul_eq_modularCharacter_inv_smul_of_sFinite (μ : Measure G) [SFinite μ]
    [μ.IsMulRightInvariant] (a : G) : μ.map (a * ·) = Measure.modularCharacter a⁻¹ • μ :=
  μ.map_left_mul_eq_modularCharacter_inv_smul_of_inv a <|
    μ.inv.map_right_mul_eq_modularCharacter_smul_of_sFinite a⁻¹

/-- If the modular character is trivial, every s-finite left invariant measure is right invariant.
For Haar measures on a σ-compact group see
`MeasureTheory.Measure.isMulRightInvariant_of_modularCharacter_eq_one`. -/
theorem Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_sFinite (μ : Measure G)
    [SFinite μ] [μ.IsMulLeftInvariant] (h : ∀ g : G, Measure.modularCharacter g = 1) :
    μ.IsMulRightInvariant :=
  ⟨fun g ↦ by rw [μ.map_right_mul_eq_modularCharacter_smul_of_sFinite, h, one_smul]⟩

/-- If the modular character is trivial, every s-finite right invariant measure is left
invariant. -/
theorem Measure.isMulLeftInvariant_of_modularCharacter_eq_one_of_sFinite (μ : Measure G)
    [SFinite μ] [μ.IsMulRightInvariant] (h : ∀ g : G, Measure.modularCharacter g = 1) :
    μ.IsMulLeftInvariant :=
  ⟨fun g ↦ by rw [μ.map_left_mul_eq_modularCharacter_inv_smul_of_sFinite, h, one_smul]⟩

/-- Every s-finite right invariant measure, for instance a right Haar measure, is invariant under
left multiplication by each subgroup on which the modular character is trivial. -/
theorem _root_.Subgroup.smulInvariantMeasure_of_le_ker_modularCharacter (H : Subgroup G)
    (hH : H ≤ (Measure.modularCharacter (G := G)).ker) (μ : Measure G) [SFinite μ]
    [μ.IsMulRightInvariant] : SMulInvariantMeasure H G μ := by
  refine ((smulInvariantMeasure_tfae H μ).out 1 6).2 fun h ↦ ?_
  simpa [Subgroup.smul_def, MonoidHom.mem_ker.1 (hH h.property)] using
    μ.map_left_mul_eq_modularCharacter_inv_smul_of_sFinite (h : G)

end MeasureTheory
