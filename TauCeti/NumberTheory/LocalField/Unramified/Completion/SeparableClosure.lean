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
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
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

* `TauCeti.MaxUnramifiedCompletion.separableClosureMap`: an embedding `Eˢ → Lˢ` over
  `E^{ur}`.
* `TauCeti.MaxUnramifiedCompletion.absoluteGaloisGroupBreveEquivInertiaSubgroup`: the
  isomorphism from the absolute Galois group of `L` to the inertia group of `E`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.adjoin_range_separableClosureMap_eq_top`: `L` and `Eˢ`
  generate `Lˢ`.
* `TauCeti.MaxUnramifiedCompletion.separableClosureMap_mem_range_algebraMap_iff`: an element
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

/-- `Eˢ` is an algebra over `E^{ur}` through the inclusion. -/
private local instance : Algebra (Unramified E) (SeparableClosure E) :=
  (inclusion (le_separableClosure E _ (Unramified E))).toAlgebra

private local instance : IsScalarTower E (Unramified E) (SeparableClosure E) :=
  .of_algebraMap_eq fun x ↦ ((inclusion (le_separableClosure E _ (Unramified E))).commutes x).symm

/-- The inclusion of `E^{ur}` into `Eˢ` does not change the underlying element. -/
private theorem algebraMap_mk {x : SeparableClosure E}
    (hx : (x : AlgebraicClosure E) ∈ Unramified E) :
    algebraMap (Unramified E) (SeparableClosure E) ⟨x, hx⟩ = x :=
  Subtype.ext (coe_inclusion (le_separableClosure E _ (Unramified E)) ⟨x, hx⟩)

/-- The embedding of `Eˢ` into the separable closure of `Breve E`, as a map over `E^{ur}`. -/
private def separableClosureLift :
    SeparableClosure E →ₐ[Unramified E] SeparableClosure (Breve E) :=
  have : Algebra.IsSeparable (Unramified E) (SeparableClosure E) :=
    Algebra.isSeparable_tower_top_of_isSeparable E _ _
  IsSepClosed.lift

/-- **An embedding of the separable closure of `E` into that of `Breve E`** over `E^{ur}`. It is
chosen, and `separableClosureMap_of_mem` gives its values on `E^{ur}`. -/
def separableClosureMap : SeparableClosure E →ₐ[E] SeparableClosure (Breve E) :=
  (separableClosureLift E).restrictScalars E

variable {E}

/-- The embedding is the map `E^{ur} → Breve E` into the completion on `E^{ur}`. -/
theorem separableClosureMap_of_mem {x : SeparableClosure E}
    (hx : (x : AlgebraicClosure E) ∈ Unramified E) :
    separableClosureMap E x =
      algebraMap (Breve E) (SeparableClosure (Breve E)) ((⟨x, hx⟩ : Unramified E) : Breve E) := by
  rw [separableClosureMap, AlgHom.restrictScalars_apply]
  conv_lhs => rw [← algebraMap_mk E hx]
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply (Unramified E) (Breve E),
    Completion.algebraMap_def, Algebra.algebraMap_self_apply]

/-- **The elements of `Eˢ` that lie in `Breve E` are the elements of `E^{ur}`.** -/
theorem separableClosureMap_mem_range_algebraMap_iff {x : SeparableClosure E} :
    separableClosureMap E x ∈
        Set.range (algebraMap (Breve E) (SeparableClosure (Breve E))) ↔
      (x : AlgebraicClosure E) ∈ Unramified E := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨_, (separableClosureMap_of_mem hx).symm⟩⟩
  -- `y` is algebraic over `E`, so it is an element `z` of `E^{ur}`.
  have hy' : IsAlgebraic E y := by
    have h : IsAlgebraic E (separableClosureMap E x) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := E) x).algHom _
    rw [← hy] at h
    exact (isAlgebraic_algebraMap_iff (algebraMap (Breve E) _).injective).1 h
  obtain ⟨z, rfl⟩ := isAlgebraic_iff_mem_range_coe.1 hy'
  let z' : SeparableClosure E := ⟨z, le_separableClosure E _ _ z.property⟩
  have hz : separableClosureMap E z' = separableClosureMap E x :=
    (separableClosureMap_of_mem z.property).trans hy
  exact (separableClosureMap E).injective hz ▸ z.property

variable (E) in
/-- **`Breve E` and `Eˢ` generate the separable closure of `Breve E`.** -/
theorem adjoin_range_separableClosureMap_eq_top :
    adjoin (Breve E) (Set.range (separableClosureMap E)) = ⊤ := by
  rw [separableClosureMap, AlgHom.coe_restrictScalars']
  exact TauCeti.IntermediateField.adjoin_range_eq_top_of_denseRange (K := Unramified E)
    (L := Breve E) Completion.denseRange_coe (separableClosureLift E)

/-! ### The Galois group of `Breve E` is inertia -/

/-- An automorphism of `Eˢ` is the restriction of an element of the absolute Galois group of
`Breve E` exactly when it lies in the inertia group of `E`. -/
theorem absoluteGaloisGroupRestrictEquiv_mem_range_iff {σ : Field.absoluteGaloisGroup E} :
    absoluteGaloisGroupRestrictEquiv E σ ∈
        Set.range (absoluteGaloisGroupMap (separableClosureMap E)) ↔
      σ ∈ inertiaSubgroup E := by
  rw [AlgHom.mem_range_absoluteGaloisGroupMap_iff, mem_inertiaSubgroup_iff]
  simp only [separableClosureMap_mem_range_algebraMap_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ Subtype.ext ?_⟩
  · have := h ⟨x, le_separableClosure E _ _ hx⟩ hx
    exact (coe_absoluteGaloisGroupRestrictEquiv_apply E σ _).symm.trans (congrArg Subtype.val this)
  · exact (coe_absoluteGaloisGroupRestrictEquiv_apply E σ x).trans (h x hx)

variable (E) in
/-- **The absolute Galois group of `Breve E` is the inertia group of `E`**, through restriction
along the embedding `separableClosureMap E`. -/
def absoluteGaloisGroupBreveEquivInertiaSubgroup :
    AbsoluteGaloisGroup (Breve E) ≃ₜ* inertiaSubgroup E :=
  let f := absoluteGaloisGroupMap (separableClosureMap E)
  (f.equivRangeOfIsEmbedding (f.continuous.isClosedEmbedding <|
    (separableClosureMap E).absoluteGaloisGroupMap_injective_of_adjoin_range_eq_top
      (adjoin_range_separableClosureMap_eq_top E)).isEmbedding).trans <|
    (absoluteGaloisGroupRestrictEquiv E).symm.ofSubgroups _ _ <| by
      ext σ
      exact Subgroup.mem_map_equiv.trans absoluteGaloisGroupRestrictEquiv_mem_range_iff

/-- The inertia element that corresponds to `g` acts on `Eˢ` as the restriction of `g`. -/
@[simp]
theorem absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupBreveEquivInertiaSubgroup
    (g : AbsoluteGaloisGroup (Breve E)) :
    absoluteGaloisGroupRestrictEquiv E (absoluteGaloisGroupBreveEquivInertiaSubgroup E g) =
      absoluteGaloisGroupMap (separableClosureMap E) g := by
  simp [absoluteGaloisGroupBreveEquivInertiaSubgroup]

end TauCeti.MaxUnramifiedCompletion
