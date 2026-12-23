/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Measure.Count.Basic

/-!
# Quotients by conjugate subgroups

Let `Γ` be a countable subgroup of a group `G` and `k ∈ G`. Left translation by `k` carries the
conjugate subgroup `k⁻¹ Γ k` to `Γ`, so it identifies `k⁻¹ Γ k \ G` with `Γ \ G`. For a left
invariant measure `μ` on `G` and a measurable left `Γ`-invariant `F`, the function `g ↦ F (k g)`
over `k⁻¹ Γ k \ G` has the same distribution as `F` over `Γ \ G`
(`Subgroup.identDistrib_cutoffMeasure_map_conj`). The orbit cutoff of the conjugate subgroup is
transported from that of `Γ` (`MeasureTheory.IsOrbitCutoff.comp_inv_mul_left`).
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- **Translation of an orbit cutoff.** If `β` is an orbit cutoff on `G` for the counting measure of
the subgroup `Γ`, then `x ↦ β (k⁻¹ x)` is an orbit cutoff for the counting measure of `k Γ k⁻¹`. -/
theorem IsOrbitCutoff.comp_inv_mul_left [MeasurableMul G] (k : G) {Γ : Subgroup G}
    {β : G → ℝ≥0∞} (hβ : IsOrbitCutoff (count : Measure Γ) β) :
    IsOrbitCutoff (count : Measure (Γ.map (MulAut.conj k).toMonoidHom)) fun x ↦ β (k⁻¹ * x) := by
  refine isOrbitCutoff_count_iff.2 ⟨hβ.measurable.comp (measurable_const_mul _), fun x ↦ ?_⟩
  rw [← (isOrbitCutoff_count_iff.1 hβ).2 (k⁻¹ * x)]
  simp only [Subgroup.smul_def, smul_eq_mul]
  refine (tsum_image (fun t ↦ β (k⁻¹ * (t * x))) (MulAut.conj k).injective.injOn).trans ?_
  simp [mul_assoc]

end MeasureTheory

namespace Subgroup

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G]

/-- **Integration over `k⁻¹ Γ k \ G` and `Γ \ G`.** For a countable subgroup `Γ` of `G` whose
action has an orbit cutoff, `k ∈ G`, a left invariant s-finite measure `μ` on `G` and a measurable
`F` on `G` invariant under left multiplication by `Γ`, the function `g ↦ F (k g)` for the cutoff
measure of the conjugate subgroup `k⁻¹ Γ k` has the same distribution as `F` for the cutoff measure
of `Γ`. -/
theorem identDistrib_cutoffMeasure_map_conj (Γ : Subgroup G) [Countable Γ]
    [HasOrbitCutoff (count : Measure Γ) G] (k : G) {μ : Measure G} [SFinite μ]
    [μ.IsMulLeftInvariant] {Z : Type*} [MeasurableSpace Z] {F : G → Z} (hF : Measurable F)
    (hF_inv : ∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) :
    IdentDistrib (fun g ↦ F (k * g)) F
      ((Γ.map (MulAut.conj k⁻¹).toMonoidHom).cutoffMeasure μ) (Γ.cutoffMeasure μ) := by
  -- Conjugation by `k` is a bijection `k⁻¹ Γ k ≃ Γ`, so it carries counting measure to counting
  -- measure.
  let σ : Γ.map (MulAut.conj k⁻¹).toMonoidHom ≃ Γ :=
    (MulAut.conj k).toEquiv.subtypeEquiv fun g ↦ by
      simp only [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv,
        MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
  have : Countable (Γ.map (MulAut.conj k⁻¹).toMonoidHom) := σ.injective.countable
  let σm : Γ.map (MulAut.conj k⁻¹).toMonoidHom ≃ᵐ Γ :=
    ⟨σ, measurable_of_countable _, measurable_of_countable _⟩
  have hσ : MeasurePreserving σm (count : Measure (Γ.map (MulAut.conj k⁻¹).toMonoidHom)) count :=
    σ.measurePreserving_count
  let L : G ≃ᵐ G := MeasurableEquiv.mulLeft k
  have hL (γ : Γ.map (MulAut.conj k⁻¹).toMonoidHom) (g : G) : L (γ • g) = σm γ • L g := by
    simp only [L, σm, σ, MeasurableEquiv.coe_mulLeft, MeasurableEquiv.coe_mk,
      Equiv.subtypeEquiv_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply,
      Subgroup.smul_def, smul_eq_mul, mul_assoc, inv_mul_cancel_left]
  have : HasOrbitCutoff (count : Measure (Γ.map (MulAut.conj k⁻¹).toMonoidHom)) G :=
    ((isOrbitCutoff_orbitCutoff _).comp_inv_mul_left k⁻¹).hasOrbitCutoff
  exact identDistrib_cutoffMeasure_comp hσ (measurePreserving_mul_left μ k) hL hF
    fun γ g ↦ hF_inv γ γ.property g

end Subgroup
