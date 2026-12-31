/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.NumberTheory.LocalField.Unramified.Completion.SeparableClosure

import TauCeti.FieldTheory.Galois.CommonExtension
import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# The action of the Weil group on the separable closure of the completed unramified extension

Let `E` be a nonarchimedean local field with separable closure `Eˢ` and maximal unramified
extension `E^{ur}`, and let `L = Breve E` be the completion of `E^{ur}`, with separable closure
`Lˢ`. An element of the Weil group `W_E` acts on `L` by the power of the arithmetic Frobenius given
by its degree, and it acts on `Eˢ` as an element of the absolute Galois group. This file shows that
the two actions have a unique common extension to an action of `W_E` on `Lˢ`.

We embed `Eˢ` into `Lˢ` over `E^{ur}`, see
`TauCeti.NumberTheory.LocalField.Unramified.Completion.SeparableClosure`. Then `L` and `Eˢ` generate
`Lˢ`, and the elements of `Eˢ` that lie in `L` are those of `E^{ur}`. The two actions agree on
`E^{ur}`, where both are given by powers of Frobenius, and therefore they extend to `Lˢ`. Inertia
acts on `Lˢ` as the Galois group of `Lˢ` over `L`. It follows that the elements of `Lˢ` fixed by
inertia are those of `L`, and that each element of `Lˢ` has an open stabilizer in `W_E`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.weilAction`: the action of `W_E` on `Lˢ`.
* `TauCeti.MaxUnramifiedCompletion.absoluteGaloisGroupBreveEquivKerWeilDegree`: the
  isomorphism from the absolute Galois group of `L` to the kernel of the degree in `W_E`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.weilAction_algebraMap`,
  `TauCeti.MaxUnramifiedCompletion.weilAction_separableClosureMap` and
  `TauCeti.MaxUnramifiedCompletion.eq_weilAction`: the action extends those on `L` and on `Eˢ`, and
  it is the only one that does.
* `TauCeti.MaxUnramifiedCompletion.weilAction_inertiaToWeil`: inertia acts as the Galois group of
  `Lˢ` over `L`.
* `TauCeti.MaxUnramifiedCompletion.weilAction_injective`: the action is faithful.
* `TauCeti.MaxUnramifiedCompletion.forall_weilDegree_eq_one_weilAction_eq_self_iff`: the elements
  fixed by inertia are those of `L`.
* `SeparableClosure.isOpen_setOf_weilAction_eq_self`: stabilizers are open.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 1.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section III.2.
-/

public section

noncomputable section

namespace TauCeti.MaxUnramifiedCompletion

open ClassFieldTheory

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- The actions on `Eˢ` and on `Breve E` agree on the elements that lie in both fields. -/
private theorem separableClosureMap_weilToAbsolute_eq (w : WeilGroup E) (x : SeparableClosure E)
    (y : Breve E) (hxy : separableClosureMap E x = algebraMap (Breve E) _ y) :
    separableClosureMap E (absoluteGaloisGroupRestrictEquiv E (weilToAbsolute E w) x) =
      algebraMap (Breve E) _ ((frobenius E ^ (weilDegree E w).toAdd) y) := by
  -- `x` lies in `E^{ur}`, on which `w` acts as a power of the arithmetic Frobenius.
  have hx := separableClosureMap_mem_range_algebraMap_iff.1 ⟨y, hxy.symm⟩
  obtain rfl : ((⟨x, hx⟩ : Unramified E) : Breve E) = y :=
    (algebraMap (Breve E) (SeparableClosure (Breve E))).injective <|
      (separableClosureMap_of_mem hx).symm.trans hxy
  have hw : (absoluteGaloisGroupRestrictEquiv E (weilToAbsolute E w) x : AlgebraicClosure E) =
      (unramifiedFrobenius E ^ (weilDegree E w).toAdd) ⟨x, hx⟩ := by
    rw [← restrictMaximalUnramifiedHom_weilToAbsolute, restrictMaximalUnramifiedHom_coe_apply]
    exact coe_absoluteGaloisGroupRestrictEquiv_apply E _ x
  rw [separableClosureMap_of_mem (hw ▸ Subtype.property _), frobenius_zpow_coe]
  exact congrArg (fun z : Unramified E ↦ algebraMap (Breve E) _ (z : Breve E)) (Subtype.ext hw)

variable (E) in
/-- **The action of the Weil group of `E` on the separable closure of `Breve E`.** It extends the
action on `Breve E` by powers of Frobenius (`weilAction_algebraMap`) and the Galois action on `Eˢ`
(`weilAction_separableClosureMap`), and `eq_weilAction` shows that these two properties
determine it. -/
def weilAction : WeilGroup E →* (SeparableClosure (Breve E) ≃ₐ[E] SeparableClosure (Breve E)) :=
  (separableClosureMap E).compositumAction (adjoin_range_separableClosureMap_eq_top E)
    (GaloisRep.weilUnramifiedHom E (frobenius E))
    ((absoluteGaloisGroupRestrictEquiv E).toMulEquiv.toMonoidHom.comp (weilToAbsolute E))
    fun w x y hxy ↦ by simp [separableClosureMap_weilToAbsolute_eq w x y hxy]

/-- The Weil group acts on `Breve E` by powers of Frobenius. -/
@[simp]
theorem weilAction_algebraMap (w : WeilGroup E) (y : Breve E) :
    weilAction E w (algebraMap (Breve E) _ y) =
      algebraMap (Breve E) _ ((frobenius E ^ (weilDegree E w).toAdd) y) := by
  rw [weilAction, AlgHom.compositumAction_algebraMap, GaloisRep.weilUnramifiedHom_apply]

/-- The Weil group acts on `Eˢ` through the absolute Galois group of `E`. -/
@[simp]
theorem weilAction_separableClosureMap (w : WeilGroup E) (x : SeparableClosure E) :
    weilAction E w (separableClosureMap E x) = separableClosureMap E
      (absoluteGaloisGroupRestrictEquiv E (weilToAbsolute E w) x) := by
  rw [weilAction, AlgHom.compositumAction_commutes]
  simp

/-- An automorphism of the separable closure of `Breve E` that acts on `Breve E` and on `Eˢ` as `w`
is the action of `w`. -/
theorem eq_weilAction {w : WeilGroup E}
    {g : SeparableClosure (Breve E) ≃ₐ[E] SeparableClosure (Breve E)}
    (hg : ∀ y, g (algebraMap (Breve E) _ y) =
      algebraMap (Breve E) _ ((frobenius E ^ (weilDegree E w).toAdd) y))
    (hg' : ∀ x, g (separableClosureMap E x) = separableClosureMap E
      (absoluteGaloisGroupRestrictEquiv E (weilToAbsolute E w) x)) : g = weilAction E w :=
  (separableClosureMap E).eq_compositumAction _ _ _ _
    (by simpa only [GaloisRep.weilUnramifiedHom_apply] using hg)
    (by simpa using hg')

variable (E) in
/-- **The absolute Galois group of `Breve E` is the kernel of the degree** in the Weil group of `E`,
through its identification with the inertia group of `E`. -/
def absoluteGaloisGroupBreveEquivKerWeilDegree :
    AbsoluteGaloisGroup (Breve E) ≃ₜ* (weilDegree E).ker :=
  let f : inertiaSubgroup E →ₜ* WeilGroup E :=
    ⟨inertiaToWeil E, (isOpenEmbedding_inertiaToWeil E).continuous⟩
  (absoluteGaloisGroupBreveEquivInertiaSubgroup E).trans <|
    (f.equivRangeOfIsEmbedding (isOpenEmbedding_inertiaToWeil E).isEmbedding).trans <|
      (ContinuousMulEquiv.refl _).ofSubgroups _ _ <| by
        rw [ker_weilDegree, ← range_inertiaToWeil]
        exact (congrArg (Subgroup.map · _) ContinuousMulEquiv.toMonoidHom_refl).trans
          (Subgroup.map_id _)

/-- The element of the Weil group that corresponds to `g` is the image of an inertia element. -/
@[simp]
theorem coe_absoluteGaloisGroupBreveEquivKerWeilDegree (g : AbsoluteGaloisGroup (Breve E)) :
    (absoluteGaloisGroupBreveEquivKerWeilDegree E g : WeilGroup E) =
      inertiaToWeil E (absoluteGaloisGroupBreveEquivInertiaSubgroup E g) := by
  simp [absoluteGaloisGroupBreveEquivKerWeilDegree, ContinuousMulEquiv.coe_ofSubgroups_apply]

/-- **Inertia acts as the absolute Galois group of `Breve E`.** -/
@[simp]
theorem weilAction_inertiaToWeil (g : AbsoluteGaloisGroup (Breve E)) :
    weilAction E (inertiaToWeil E (absoluteGaloisGroupBreveEquivInertiaSubgroup E g)) =
      g.restrictScalars E := by
  refine (eq_weilAction (fun y ↦ ?_) fun x ↦ ?_).symm
  · simp
  · rw [weilToAbsolute_inertiaToWeil,
      absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupBreveEquivInertiaSubgroup,
      absoluteGaloisGroupMap_commutes, AlgEquiv.restrictScalars_apply]

/-- The Weil group acts faithfully, already on `Eˢ`. -/
theorem weilAction_injective : Function.Injective (weilAction E) := by
  refine fun w w' h ↦ injective_weilToAbsolute E <|
    (absoluteGaloisGroupRestrictEquiv E).injective <| AlgEquiv.ext fun x ↦
      (separableClosureMap E).injective ?_
  exact (weilAction_separableClosureMap w x).symm.trans
    ((DFunLike.congr_fun h _).trans (weilAction_separableClosureMap w' x))

/-- **The elements fixed by inertia**, the kernel of the degree, are those of `Breve E`. -/
theorem forall_weilDegree_eq_one_weilAction_eq_self_iff {x : SeparableClosure (Breve E)} :
    (∀ w, weilDegree E w = 1 → weilAction E w x = x) ↔
      x ∈ Set.range (algebraMap (Breve E) (SeparableClosure (Breve E))) := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ w hw ↦ by simp [← hy, hw]⟩
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := Breve E) _).2 fun g ↦ ?_
  simpa using h _ (absoluteGaloisGroupBreveEquivKerWeilDegree E g).property

/-- **The action is smooth**: each element has an open stabilizer in the Weil group. -/
theorem _root_.SeparableClosure.isOpen_setOf_weilAction_eq_self (x : SeparableClosure (Breve E)) :
    IsOpen {w | weilAction E w x = x} := by
  let _ : TopologicalSpace (SeparableClosure (Breve E)) := ⊥
  have : DiscreteTopology (SeparableClosure (Breve E)) := ⟨rfl⟩
  let _ : MulAction (WeilGroup E) (SeparableClosure (Breve E)) := .compHom _ (weilAction E)
  have hsmul (w : WeilGroup E) (y : SeparableClosure (Breve E)) : w • y = weilAction E w y := by
    rw [MulAction.compHom_smul_def, AlgEquiv.smul_def]
  have : ContinuousSMul (AbsoluteGaloisGroup (Breve E)) (SeparableClosure (Breve E)) :=
    continuousSMul_iff_stabilizer_isOpen.2 stabilizer_isOpen_of_isIntegral
  -- The absolute Galois group of `Breve E` acts continuously, and it is open in the Weil group.
  have hf : IsOpenMap ((weilDegree E).ker.subtype.comp
      (absoluteGaloisGroupBreveEquivKerWeilDegree E).toMonoidHom) :=
    (ker_weilDegree E ▸ isOpen_inertia_weil E).isOpenMap_subtypeVal.comp
      (absoluteGaloisGroupBreveEquivKerWeilDegree E).toHomeomorph.isOpenMap
  have : ContinuousSMul (WeilGroup E) (SeparableClosure (Breve E)) :=
    continuousSMul_of_isOpenMap hf fun g y ↦ by simp [hsmul]
  convert stabilizer_isOpen (WeilGroup E) x using 1
  ext w
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, hsmul, Set.mem_ofPred_eq]

end TauCeti.MaxUnramifiedCompletion
