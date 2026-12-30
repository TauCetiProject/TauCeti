/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic

import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Analysis.Normed.Field.Dense
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The separable closure of the completed unramified extension

Let `E` be a nonarchimedean local field with separable closure `Eˢ` and maximal unramified
extension `E^{ur}`, and let `L = Breve E` be the completion of `E^{ur}`, with separable closure
`Lˢ`. This file embeds `Eˢ` into `Lˢ` over `E^{ur}` and identifies the absolute Galois group of `L`
with the inertia group of `E`. Two facts are used.

* `L` and `Eˢ` generate `Lˢ`, by Krasner's lemma, because `E^{ur}` is dense in `L`.
* The elements of `Eˢ` that lie in `L` are those of `E^{ur}`, because an element of `L` that is
  algebraic over `E` lies in `E^{ur}`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.separableClosureToBreve`: an embedding `Eˢ → Lˢ` over
  `E^{ur}`.
* `TauCeti.MaxUnramifiedCompletion.absoluteGaloisGroupBreveEquiv`: the isomorphism from the
  absolute Galois group of `L` to the inertia group of `E`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.adjoin_range_separableClosureToBreve`: `L` and `Eˢ` generate
  `Lˢ`.
* `TauCeti.MaxUnramifiedCompletion.separableClosureToBreve_mem_range_algebraMap_iff`: an element
  of `Eˢ` lies in `L` exactly when it lies in `E^{ur}`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 1.
-/

public section

noncomputable section

open ValuativeRel UniformSpace IntermediateField

namespace TauCeti.MaxUnramifiedCompletion

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-! ### The embedding of separable closures -/

/-- The map `E^{ur} → Breve E` extends to the algebraic closures. -/
private theorem exists_algebraicClosureEmbedding :
    ∃ φ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (Breve E),
      ∀ x : Unramified E, φ x = algebraMap (Breve E) _ (x : Breve E) := by
  obtain ⟨φ, hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := E)
    (L := Unramified E) (M := AlgebraicClosure (Breve E)) (E := AlgebraicClosure E)
    ((IsScalarTower.toAlgHom E (Breve E) (AlgebraicClosure (Breve E))).comp
      (IsScalarTower.toAlgHom E (Unramified E) (Breve E)))
  refine ⟨φ, fun x ↦ (DFunLike.congr_fun hφ x).trans ?_⟩
  rw [AlgHom.comp_apply, coe_toAlgHom, IsScalarTower.coe_toAlgHom']

/-- **An embedding of the separable closure of `E` into that of `Breve E`** over `E^{ur}`. It is
chosen, and `separableClosureToBreve_of_mem` gives its values on `E^{ur}`. -/
def separableClosureToBreve : SeparableClosure E →ₐ[E] SeparableClosure (Breve E) :=
  (exists_algebraicClosureEmbedding E).choose.restrictSeparableClosure

variable {E}

/-- The embedding is the map `E^{ur} → Breve E` into the completion on `E^{ur}`. -/
theorem separableClosureToBreve_of_mem {x : SeparableClosure E}
    (hx : (x : AlgebraicClosure E) ∈ Unramified E) :
    separableClosureToBreve E x =
      algebraMap (Breve E) (SeparableClosure (Breve E)) ((⟨x, hx⟩ : Unramified E) : Breve E) :=
  Subtype.ext <| (AlgHom.coe_restrictSeparableClosure_apply _ x).trans
    ((exists_algebraicClosureEmbedding E).choose_spec ⟨x, hx⟩)

/-- **The elements of `Eˢ` that lie in `Breve E` are the elements of `E^{ur}`.** -/
theorem separableClosureToBreve_mem_range_algebraMap_iff {x : SeparableClosure E} :
    separableClosureToBreve E x ∈
        Set.range (algebraMap (Breve E) (SeparableClosure (Breve E))) ↔
      (x : AlgebraicClosure E) ∈ Unramified E := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨_, (separableClosureToBreve_of_mem hx).symm⟩⟩
  -- `y` is algebraic over `E`, so it is an element `z` of `E^{ur}`.
  have hy' : IsAlgebraic E y := by
    have h : IsAlgebraic E (separableClosureToBreve E x) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := E) x).algHom _
    rw [← hy] at h
    exact (isAlgebraic_algebraMap_iff (algebraMap (Breve E) _).injective).1 h
  obtain ⟨z, rfl⟩ := isAlgebraic_iff_mem_range_coe.1 hy'
  let z' : SeparableClosure E := ⟨z, le_separableClosure E _ _ z.property⟩
  have hz : separableClosureToBreve E z' = separableClosureToBreve E x :=
    (separableClosureToBreve_of_mem z.property).trans hy
  exact (separableClosureToBreve E).injective hz ▸ z.property

variable (E) in
/-- **`Breve E` and `Eˢ` generate the separable closure of `Breve E`.** -/
theorem adjoin_range_separableClosureToBreve :
    adjoin (Breve E) (Set.range (separableClosureToBreve E)) = ⊤ := by
  let : Algebra (Unramified E) (SeparableClosure (Breve E)) :=
    ((algebraMap (Breve E) (SeparableClosure (Breve E))).comp
      (algebraMap (Unramified E) (Breve E))).toAlgebra
  have : IsScalarTower (Unramified E) (Breve E) (SeparableClosure (Breve E)) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower E (Unramified E) (SeparableClosure (Breve E)) := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply E (Breve E) (SeparableClosure (Breve E)),
      IsScalarTower.algebraMap_apply E (Unramified E) (Breve E)]
    rfl
  -- `E^{ur}` is dense in `Breve E`, so the elements separable over `E^{ur}` generate.
  refine top_unique <| (TauCeti.IntermediateField.adjoin_separableClosure_eq_top_of_denseRange
    (K := Unramified E) (L := Breve E) Completion.denseRange_coe).ge.trans <|
      adjoin.mono _ _ _ fun y hy ↦ ?_
  exact AlgHom.mem_fieldRange.1 <| (separableClosureToBreve E).separableClosure_le_fieldRange <|
    separableClosure.eq_restrictScalars_of_isSeparable E (Unramified E)
      (SeparableClosure (Breve E)) ▸ hy

/-! ### The Galois group of `Breve E` is inertia -/

/-- An automorphism of `Eˢ` is the restriction of an element of the absolute Galois group of
`Breve E` exactly when it lies in the inertia group of `E`. -/
theorem absoluteGaloisGroupRestrictEquiv_mem_range_iff {σ : Field.absoluteGaloisGroup E} :
    absoluteGaloisGroupRestrictEquiv E σ ∈
        Set.range (absoluteGaloisGroupMap (separableClosureToBreve E)) ↔
      σ ∈ inertiaSubgroup E := by
  rw [AlgHom.mem_range_absoluteGaloisGroupMap_iff, mem_inertiaSubgroup_iff]
  simp only [separableClosureToBreve_mem_range_algebraMap_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ Subtype.ext ?_⟩
  · have := h ⟨x, le_separableClosure E _ _ hx⟩ hx
    exact (coe_absoluteGaloisGroupRestrictEquiv_apply E σ _).symm.trans (congrArg Subtype.val this)
  · exact (coe_absoluteGaloisGroupRestrictEquiv_apply E σ x).trans (h x hx)

variable (E) in
/-- **The absolute Galois group of `Breve E` is the inertia group of `E`**, through restriction
along the embedding `separableClosureToBreve E`. -/
def absoluteGaloisGroupBreveEquiv : AbsoluteGaloisGroup (Breve E) ≃ₜ* inertiaSubgroup E :=
  let e := absoluteGaloisGroupRestrictEquiv E
  let f := absoluteGaloisGroupMap (separableClosureToBreve E)
  .ofBijectiveOfCompact
    ((e.symm.toMonoidHom.comp (f : _ →* _)).codRestrict (inertiaSubgroup E) fun g ↦
      absoluteGaloisGroupRestrictEquiv_mem_range_iff.1 ⟨g, (e.apply_symm_apply (f g)).symm⟩)
    ((e.symm.continuous.comp f.continuous).subtype_mk _)
    ⟨fun _ _ h ↦ (separableClosureToBreve E).absoluteGaloisGroupMap_injective_of_adjoin_range_eq_top
        (adjoin_range_separableClosureToBreve E) (e.symm.injective (congrArg Subtype.val h)),
      fun σ ↦ (absoluteGaloisGroupRestrictEquiv_mem_range_iff.2 σ.property).imp fun _ hg ↦
        Subtype.ext ((congrArg e.symm hg).trans (e.symm_apply_apply σ))⟩

/-- The inertia element that corresponds to `g` acts on `Eˢ` as the restriction of `g`. -/
@[simp]
theorem absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupBreveEquiv
    (g : AbsoluteGaloisGroup (Breve E)) :
    absoluteGaloisGroupRestrictEquiv E (absoluteGaloisGroupBreveEquiv E g) =
      absoluteGaloisGroupMap (separableClosureToBreve E) g := by
  simp [absoluteGaloisGroupBreveEquiv, ContinuousMulEquiv.coe_ofBijectiveOfCompact]

end TauCeti.MaxUnramifiedCompletion
