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
# Quotients by conjugate and isomorphic subgroups

Let `φ : G → G'` be a homomorphism and `Γ` a countable subgroup of `G`. A measure preserving
equivalence `T : G ≃ G'`, measurable in both directions, with `T (γ g) = φ(γ) T(g)` for `γ ∈ Γ`
identifies `Γ \ G` with `φ(Γ) \ G'`, so a measurable function `F` on `G'` that is invariant under
`φ(Γ)` has the same distribution as `F ∘ T` (`Subgroup.identDistrib_cutoffMeasure_map`). In
particular, an isomorphism of groups that is measurable in both directions preserves the volumes of
such quotients (`Subgroup.cutoffMeasure_map_univ`).

Let `Γ` be a countable subgroup of a group `G` and `k ∈ G`. Left translation by `k` carries the
conjugate subgroup `k⁻¹ Γ k` to `Γ`, so it identifies `k⁻¹ Γ k \ G` with `Γ \ G`. For a left
invariant measure `μ` on `G` and a measurable left `Γ`-invariant `F`, the function `g ↦ F (k g)`
over `k⁻¹ Γ k \ G` has the same distribution as `F` over `Γ \ G`
(`Subgroup.identDistrib_cutoffMeasure_map_conj`). An orbit cutoff for `Γ` gives one for a conjugate
subgroup (`MeasureTheory.IsOrbitCutoff.comp_inv_mul_left`).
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

section Map

variable {G G' : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableSingletonClass G] [Group G'] [MeasurableSpace G'] (Γ : Subgroup G) [Countable Γ]
  [HasOrbitCutoff (count : Measure Γ) G] {μ : Measure G} [SFinite μ] [SMulInvariantMeasure Γ G μ]

/-- **Integration over `Γ \ G` and `φ(Γ) \ G'`.** Let `φ : G → G'` be a homomorphism and `Γ` a
countable subgroup of `G` whose action has an orbit cutoff. Let `T : G → G'` be a measure
preserving equivalence with `T (γ g) = φ(γ) T(g)` for `γ ∈ Γ`. For a measurable `F` on `G'`
invariant under left multiplication by `φ(Γ)`, the function `F ∘ T` for the cutoff measure of `Γ`
has the same distribution as `F` for the cutoff measure of `φ(Γ)`. -/
theorem identDistrib_cutoffMeasure_map {φ : G →* G'} (T : G ≃ᵐ G')
    (hT : ∀ γ ∈ Γ, ∀ g, T (γ * g) = φ γ * T g) {μ' : Measure G'} (hμ : MeasurePreserving T μ μ')
    {Z : Type*} [MeasurableSpace Z] {F : G' → Z} (hF : Measurable F)
    (hF_inv : ∀ γ ∈ Γ, ∀ g, F (φ γ * g) = F g) :
    IdentDistrib (F ∘ T) F (Γ.cutoffMeasure μ) ((Γ.map φ).cutoffMeasure μ') := by
  -- As `T` is injective, so is `φ` on `Γ`.
  have hinj : Function.Injective (φ.subgroupMap Γ) := fun γ γ' h ↦ by
    have h' : φ γ = φ γ' := by simpa using congrArg Subtype.val h
    exact Subtype.ext <| mul_right_cancel (b := 1) <| T.injective <| by
      rw [hT _ γ.property, hT _ γ'.property, h']
  let σ : Γ ≃ Γ.map φ := .ofBijective (φ.subgroupMap Γ) ⟨hinj, φ.subgroupMap_surjective Γ⟩
  have hσ_apply (γ : Γ) : σ γ = φ.subgroupMap Γ γ := Equiv.ofBijective_apply _ _ γ
  have hσ_smul (γ : Γ) (x : G') : σ γ • x = φ γ * x := by
    rw [Subgroup.smul_def, hσ_apply, MonoidHom.subgroupMap_apply_coe, smul_eq_mul]
  have : Countable (Γ.map φ) := σ.symm.injective.countable
  have : MeasurableSingletonClass G' :=
    ⟨fun x ↦ (by ext; simp : T.symm ⁻¹' {T.symm x} = {x}) ▸
      T.symm.measurable (measurableSet_singleton (T.symm x))⟩
  have : MeasurableSMul₂ (Γ.map φ) G' := ⟨measurable_from_prod_countable_right fun δ ↦ by
    obtain ⟨γ, rfl⟩ := σ.surjective δ
    convert T.measurable.comp ((measurable_const_mul (γ : G)).comp T.symm.measurable) using 2 with x
    simp [hσ_smul, hT γ γ.property]⟩
  let σm : Γ ≃ᵐ Γ.map φ := ⟨σ, measurable_of_countable _, measurable_of_countable _⟩
  have hσ : MeasurePreserving σm (count : Measure Γ) count := σ.measurePreserving_count
  have hT' (γ : Γ) (g : G) : T (γ • g) = σm γ • T g := by
    simp [σm, hσ_smul, Subgroup.smul_def, hT γ γ.property]
  have : HasOrbitCutoff (count : Measure (Γ.map φ)) G' :=
    hσ.map_eq ▸ ((isOrbitCutoff_orbitCutoff (count : Measure Γ)).map σm.measurable T
      hT').hasOrbitCutoff
  refine identDistrib_cutoffMeasure_comp hσ hμ hT' hF ?_
  rintro ⟨_, γ, hγ, rfl⟩ g
  simpa [Subgroup.smul_def] using hF_inv γ hγ g

/-- **An isomorphism of groups preserves the volume of a quotient**: for an isomorphism
`e : G ≃ G'`, measurable in both directions, the volume of `e(Γ) \ G'` for the image of the measure
`μ` is that of `Γ \ G` for `μ`. -/
theorem cutoffMeasure_map_univ (e : G ≃* G') (he : Measurable e) (he' : Measurable e.symm) :
    (Γ.map e.toMonoidHom).cutoffMeasure (μ.map e) Set.univ = Γ.cutoffMeasure μ Set.univ := by
  simpa using ((Γ.identDistrib_cutoffMeasure_map (φ := e.toMonoidHom)
    ⟨e.toEquiv, he, he'⟩ (fun γ _ g ↦ map_mul e γ g) (he.measurePreserving μ) (F := fun _ ↦ ())
    measurable_const fun _ _ _ ↦ rfl).measure_mem_eq (s := Set.univ) .univ).symm

end Map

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
  -- Left translation by `k⁻¹` is equivariant along conjugation by `k⁻¹`.
  have h := Γ.identDistrib_cutoffMeasure_map (φ := (MulAut.conj k⁻¹).toMonoidHom)
    (MeasurableEquiv.mulLeft k⁻¹) (fun γ _ g ↦ by simp [mul_assoc])
    (measurePreserving_mul_left μ k⁻¹) (F := fun g ↦ F (k * g)) (hF.comp (measurable_const_mul k))
    fun γ hγ g ↦ by simpa [mul_assoc] using hF_inv γ hγ (k * g)
  simpa [Function.comp_def] using h.symm

end Subgroup
