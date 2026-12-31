/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.NumberTheory.LocalField.Unramified.Completion.SeparableClosure

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Compositum
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.Topology.Algebra.ContinuousMulEquiv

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
* `TauCeti.MaxUnramifiedCompletion.absoluteGaloisGroupBreveEquivKer`: the isomorphism from the
  absolute Galois group of `L` to the kernel of the degree in `W_E`.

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

variable (E) in
/-- The Weil group acts on `Breve E` by powers of Frobenius. -/
private def weilToBreve : WeilGroup E →* (Breve E ≃ₐ[E] Breve E) :=
  (zpowersHom _ (frobenius E)).comp (weilDegree E)

private theorem weilToBreve_apply (w : WeilGroup E) :
    weilToBreve E w = frobenius E ^ (weilDegree E w).toAdd := by
  rw [weilToBreve, MonoidHom.comp_apply, zpowersHom_apply]

variable (E) in
/-- The Weil group acts on `Eˢ` through the absolute Galois group. -/
private def weilToSeparableClosure : WeilGroup E →* AbsoluteGaloisGroup E :=
  ((absoluteGaloisGroupRestrictEquiv E).toMulEquiv : _ →* _).comp (weilToAbsolute E)

private theorem weilToSeparableClosure_apply (w : WeilGroup E) :
    weilToSeparableClosure E w = absoluteGaloisGroupRestrictEquiv E (weilToAbsolute E w) := by
  simp [weilToSeparableClosure]

/-- The actions on `Eˢ` and on `Breve E` agree on the elements that lie in both fields. -/
private theorem weilToSeparableClosure_compatible (w : WeilGroup E) (x : SeparableClosure E)
    (y : Breve E) (hxy : separableClosureMap E x = algebraMap (Breve E) _ y) :
    separableClosureMap E (weilToSeparableClosure E w x) =
      algebraMap (Breve E) _ (weilToBreve E w y) := by
  rw [weilToSeparableClosure_apply, weilToBreve_apply]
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
  (separableClosureMap E).separableClosureAction (adjoin_range_separableClosureMap E)
    (weilToBreve E) (weilToSeparableClosure E) weilToSeparableClosure_compatible

/-- The Weil group acts on `Breve E` by powers of Frobenius. -/
@[simp]
theorem weilAction_algebraMap (w : WeilGroup E) (y : Breve E) :
    weilAction E w (algebraMap (Breve E) _ y) =
      algebraMap (Breve E) _ ((frobenius E ^ (weilDegree E w).toAdd) y) := by
  rw [weilAction, AlgHom.separableClosureAction_algebraMap, weilToBreve_apply]

/-- The Weil group acts on `Eˢ` through the absolute Galois group of `E`. -/
@[simp]
theorem weilAction_separableClosureMap (w : WeilGroup E) (x : SeparableClosure E) :
    weilAction E w (separableClosureMap E x) = separableClosureMap E
      (absoluteGaloisGroupRestrictEquiv E (weilToAbsolute E w) x) := by
  rw [weilAction, AlgHom.separableClosureAction_commutes, weilToSeparableClosure_apply]

/-- An automorphism of the separable closure of `Breve E` that acts on `Breve E` and on `Eˢ` as `w`
is the action of `w`. -/
theorem eq_weilAction {w : WeilGroup E}
    {g : SeparableClosure (Breve E) ≃ₐ[E] SeparableClosure (Breve E)}
    (hg : ∀ y, g (algebraMap (Breve E) _ y) =
      algebraMap (Breve E) _ ((frobenius E ^ (weilDegree E w).toAdd) y))
    (hg' : ∀ x, g (separableClosureMap E x) = separableClosureMap E
      (absoluteGaloisGroupRestrictEquiv E (weilToAbsolute E w) x)) : g = weilAction E w :=
  (separableClosureMap E).eq_separableClosureAction _ _ _ _
    (by simpa only [weilToBreve_apply] using hg)
    (by simpa only [weilToSeparableClosure_apply] using hg')

variable (E) in
/-- **The absolute Galois group of `Breve E` is the kernel of the degree** in the Weil group of `E`,
through its identification with the inertia group of `E`. -/
def absoluteGaloisGroupBreveEquivKer :
    AbsoluteGaloisGroup (Breve E) ≃ₜ* (weilDegree E).ker :=
  .ofBijectiveOfCompact
    (((inertiaToWeil E).comp (absoluteGaloisGroupBreveEquiv E).toMonoidHom).codRestrict _
      fun _ ↦ weilDegree_inertiaToWeil _)
    (((isOpenEmbedding_inertiaToWeil E).continuous.comp
      (absoluteGaloisGroupBreveEquiv E).continuous).subtype_mk _)
    ⟨fun _ _ h ↦ (absoluteGaloisGroupBreveEquiv E).injective <|
        (isOpenEmbedding_inertiaToWeil E).injective (congrArg Subtype.val h),
      fun ⟨w, hw⟩ ↦ by
        rw [ker_weilDegree, ← range_inertiaToWeil] at hw
        obtain ⟨v, rfl⟩ := hw
        exact ((absoluteGaloisGroupBreveEquiv E).surjective v).imp fun _ hg ↦
          Subtype.ext (congrArg (inertiaToWeil E) hg)⟩

/-- The element of the Weil group that corresponds to `g` is the image of an inertia element. -/
@[simp]
theorem coe_absoluteGaloisGroupBreveEquivKer (g : AbsoluteGaloisGroup (Breve E)) :
    (absoluteGaloisGroupBreveEquivKer E g : WeilGroup E) =
      inertiaToWeil E (absoluteGaloisGroupBreveEquiv E g) := by
  simp [absoluteGaloisGroupBreveEquivKer, ContinuousMulEquiv.coe_ofBijectiveOfCompact]

/-- **Inertia acts as the absolute Galois group of `Breve E`.** -/
@[simp]
theorem weilAction_inertiaToWeil (g : AbsoluteGaloisGroup (Breve E)) :
    weilAction E (inertiaToWeil E (absoluteGaloisGroupBreveEquiv E g)) = g.restrictScalars E := by
  refine (eq_weilAction (fun y ↦ ?_) fun x ↦ ?_).symm
  · simp
  · rw [weilToAbsolute_inertiaToWeil,
      absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupBreveEquiv,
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
  simpa using h _ (absoluteGaloisGroupBreveEquivKer E g).property

/-- **The action is smooth**: each element has an open stabilizer in the Weil group. -/
theorem _root_.SeparableClosure.isOpen_setOf_weilAction_eq_self (x : SeparableClosure (Breve E)) :
    IsOpen {w | weilAction E w x = x} := by
  let S : Subgroup (WeilGroup E) := (MulAction.stabilizer _ x).comap (weilAction E)
  let T : Subgroup (AbsoluteGaloisGroup (Breve E)) := MulAction.stabilizer _ x
  let f := (weilDegree E).ker.subtype.comp (absoluteGaloisGroupBreveEquivKer E).toMonoidHom
  -- The stabilizer in the open subgroup `Gal(Lˢ/L)` is open, and it is contained in `S`.
  have hf : IsOpenMap f := (ker_weilDegree E ▸ isOpen_inertia_weil E).isOpenMap_subtypeVal.comp
    (absoluteGaloisGroupBreveEquivKer E).toHomeomorph.isOpenMap
  have hT : IsOpen (T.map f : Set (WeilGroup E)) := by
    rw [Subgroup.coe_map]
    exact hf _ (stabilizer_isOpen_of_isIntegral x)
  have hS : {w | weilAction E w x = x} = (S : Set (WeilGroup E)) := by
    ext w
    simp [S, MulAction.mem_stabilizer_iff]
  rw [hS]
  refine Subgroup.isOpen_mono (H₁ := T.map f) (H₂ := S) ?_ hT
  rintro _ ⟨g, hg, rfl⟩
  simpa [S, T, f, MulAction.mem_stabilizer_iff] using hg

end TauCeti.MaxUnramifiedCompletion
