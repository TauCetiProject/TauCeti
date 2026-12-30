/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
public import TauCeti.NumberTheory.LocalField.Unramified.Completion

import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Analysis.Normed.Field.Dense
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Congr
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The action of the Weil group on the separable closure of the completed unramified extension

Let `E` be a nonarchimedean local field with separable closure `Eˢ` and maximal unramified
extension `E^{ur}`, and let `L = Breve E` be the completion of `E^{ur}`, with separable closure
`Lˢ`. An element of the Weil group `W_E` acts on `L` by the power of the arithmetic Frobenius given
by its degree, and it acts on `Eˢ` as an element of the absolute Galois group. This file shows that
the two actions have a unique common extension to an action of `W_E` on `Lˢ`.

We embed `Eˢ` into `Lˢ` over `E^{ur}`. Two facts are used.

* `L` and `Eˢ` generate `Lˢ`, by Krasner's lemma, because `E^{ur}` is dense in `L`.
* The elements of `Eˢ` that lie in `L` are those of `E^{ur}`, because an element of `L` that is
  algebraic over `E` lies in `E^{ur}`.

So restriction to `Eˢ` identifies the absolute Galois group of `L` with the inertia group of `E`.
The two actions agree on `E^{ur}`, where both are given by powers of Frobenius, and therefore they
extend to `Lˢ`. Inertia acts on `Lˢ` as the Galois group of `Lˢ` over `L`. It follows that the
elements of `Lˢ` fixed by inertia are those of `L`, and that each element of `Lˢ` has an open
stabilizer in `W_E`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.separableClosureToBreve`: an embedding `Eˢ → Lˢ` over
  `E^{ur}`.
* `TauCeti.MaxUnramifiedCompletion.absoluteGaloisGroupBreveEquiv`: the isomorphism from the
  absolute Galois group of `L` to the inertia group of `E`.
* `TauCeti.MaxUnramifiedCompletion.weilAction`: the action of `W_E` on `Lˢ`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.adjoin_range_separableClosureToBreve`: `L` and `Eˢ` generate
  `Lˢ`.
* `TauCeti.MaxUnramifiedCompletion.separableClosureToBreve_mem_range_algebraMap_iff`: an element
  of `Eˢ` lies in `L` exactly when it lies in `E^{ur}`.
* `TauCeti.MaxUnramifiedCompletion.weilAction_algebraMap`,
  `TauCeti.MaxUnramifiedCompletion.weilAction_separableClosureToBreve` and
  `TauCeti.MaxUnramifiedCompletion.eq_weilAction`: the action extends those on `L` and on `Eˢ`, and
  it is the only one that does.
* `TauCeti.MaxUnramifiedCompletion.weilAction_inertiaToWeil`: inertia acts as the Galois group of
  `Lˢ` over `L`.
* `TauCeti.MaxUnramifiedCompletion.weilAction_injective`: the action is faithful.
* `TauCeti.MaxUnramifiedCompletion.forall_weilAction_eq_self_iff`: the elements fixed by inertia are
  those of `L`.
* `TauCeti.MaxUnramifiedCompletion.isOpen_setOf_weilAction_eq_self`: stabilizers are open.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 1.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section III.2.
-/

public section

noncomputable section

open ValuativeRel UniformSpace IntermediateField

namespace TauCeti.MaxUnramifiedCompletion

open ClassFieldTheory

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
  rw [mem_range_absoluteGaloisGroupMap_iff, mem_inertiaSubgroup_iff]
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
    ⟨fun _ _ h ↦ absoluteGaloisGroupMap_injective_of_adjoin_range_eq_top _
        (adjoin_range_separableClosureToBreve E) (e.symm.injective (congrArg Subtype.val h)),
      fun σ ↦ (absoluteGaloisGroupRestrictEquiv_mem_range_iff.2 σ.property).imp fun _ hg ↦
        Subtype.ext ((congrArg e.symm hg).trans (e.symm_apply_apply σ))⟩

/-- The inertia element that corresponds to `g` acts on `Eˢ` as the restriction of `g`. -/
@[simp]
theorem absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupBreveEquiv
    (g : AbsoluteGaloisGroup (Breve E)) :
    absoluteGaloisGroupRestrictEquiv E (absoluteGaloisGroupBreveEquiv E g) =
      absoluteGaloisGroupMap (separableClosureToBreve E) g :=
  (congrArg (fun f : _ → inertiaSubgroup E ↦ absoluteGaloisGroupRestrictEquiv E (f g))
    (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _)).trans
      ((absoluteGaloisGroupRestrictEquiv E).apply_symm_apply _)

/-! ### The action of the Weil group -/

variable (E) in
/-- The Weil group acts on `Breve E` by powers of Frobenius. -/
private abbrev weilToBreve : WeilGroup E →* (Breve E ≃ₐ[E] Breve E) :=
  (zpowersHom _ (frobenius E)).comp (weilDegree E)

variable (E) in
/-- The Weil group acts on `Eˢ` through the absolute Galois group. -/
private abbrev weilToSeparableClosure : WeilGroup E →* AbsoluteGaloisGroup E :=
  (absoluteGaloisGroupRestrictEquiv E).toMonoidHom.comp (weilToAbsolute E)

/-- The actions on `Eˢ` and on `Breve E` agree on the elements that lie in both fields. -/
private theorem weilToSeparableClosure_compatible (w : WeilGroup E) (x : SeparableClosure E)
    (y : Breve E) (hxy : separableClosureToBreve E x = algebraMap (Breve E) _ y) :
    separableClosureToBreve E (weilToSeparableClosure E w x) =
      algebraMap (Breve E) _ (weilToBreve E w y) := by
  -- Unfold the two homomorphisms, which are compositions.
  change separableClosureToBreve E
      (absoluteGaloisGroupRestrictEquiv E (weilToAbsolute E w) x) =
    algebraMap (Breve E) _ ((frobenius E ^ (weilDegree E w).toAdd) y)
  -- `x` lies in `E^{ur}`, on which `w` acts as a power of the arithmetic Frobenius.
  have hx := separableClosureToBreve_mem_range_algebraMap_iff.1 ⟨y, hxy.symm⟩
  obtain rfl : ((⟨x, hx⟩ : Unramified E) : Breve E) = y :=
    (algebraMap (Breve E) (SeparableClosure (Breve E))).injective <|
      (separableClosureToBreve_of_mem hx).symm.trans hxy
  have hw : (absoluteGaloisGroupRestrictEquiv E (weilToAbsolute E w) x : AlgebraicClosure E) =
      (unramifiedFrobenius E ^ (weilDegree E w).toAdd) ⟨x, hx⟩ := by
    rw [← restrictMaximalUnramifiedHom_weilToAbsolute, restrictMaximalUnramifiedHom_coe_apply]
    exact coe_absoluteGaloisGroupRestrictEquiv_apply E _ x
  rw [separableClosureToBreve_of_mem (hw ▸ Subtype.property _), frobenius_zpow_coe]
  exact congrArg (fun z : Unramified E ↦ algebraMap (Breve E) _ (z : Breve E)) (Subtype.ext hw)

variable (E) in
/-- **The action of the Weil group of `E` on the separable closure of `Breve E`.** It extends the
action on `Breve E` by powers of Frobenius (`weilAction_algebraMap`) and the Galois action on `Eˢ`
(`weilAction_separableClosureToBreve`), and `eq_weilAction` shows that these two properties
determine it. -/
def weilAction : WeilGroup E →* (SeparableClosure (Breve E) ≃ₐ[E] SeparableClosure (Breve E)) :=
  (separableClosureToBreve E).separableClosureAction (adjoin_range_separableClosureToBreve E)
    (weilToBreve E) (weilToSeparableClosure E) weilToSeparableClosure_compatible

/-- The Weil group acts on `Breve E` by powers of Frobenius. -/
@[simp]
theorem weilAction_algebraMap (w : WeilGroup E) (y : Breve E) :
    weilAction E w (algebraMap (Breve E) _ y) =
      algebraMap (Breve E) _ ((frobenius E ^ (weilDegree E w).toAdd) y) :=
  (separableClosureToBreve E).separableClosureAction_algebraMap
    (adjoin_range_separableClosureToBreve E)
    (weilToBreve E) (weilToSeparableClosure E) weilToSeparableClosure_compatible w y

/-- The Weil group acts on `Eˢ` through the absolute Galois group of `E`. -/
@[simp]
theorem weilAction_separableClosureToBreve (w : WeilGroup E) (x : SeparableClosure E) :
    weilAction E w (separableClosureToBreve E x) = separableClosureToBreve E
      (absoluteGaloisGroupRestrictEquiv E (weilToAbsolute E w) x) :=
  (separableClosureToBreve E).separableClosureAction_apply
    (adjoin_range_separableClosureToBreve E)
    (weilToBreve E) (weilToSeparableClosure E) weilToSeparableClosure_compatible w x

/-- An automorphism of the separable closure of `Breve E` that acts on `Breve E` and on `Eˢ` as `w`
is the action of `w`. -/
theorem eq_weilAction {w : WeilGroup E}
    {g : SeparableClosure (Breve E) ≃ₐ[E] SeparableClosure (Breve E)}
    (hg : ∀ y, g (algebraMap (Breve E) _ y) =
      algebraMap (Breve E) _ ((frobenius E ^ (weilDegree E w).toAdd) y))
    (hg' : ∀ x, g (separableClosureToBreve E x) = separableClosureToBreve E
      (absoluteGaloisGroupRestrictEquiv E (weilToAbsolute E w) x)) : g = weilAction E w :=
  (separableClosureToBreve E).eq_separableClosureAction
    (adjoin_range_separableClosureToBreve E)
    (weilToBreve E) (weilToSeparableClosure E) weilToSeparableClosure_compatible hg hg'

/-- **Inertia acts as the absolute Galois group of `Breve E`.** -/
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
      (separableClosureToBreve E).injective ?_
  exact (weilAction_separableClosureToBreve w x).symm.trans
    ((DFunLike.congr_fun h _).trans (weilAction_separableClosureToBreve w' x))

/-- **The elements fixed by inertia**, the kernel of the degree, are those of `Breve E`. -/
theorem forall_weilAction_eq_self_iff {x : SeparableClosure (Breve E)} :
    (∀ w, weilDegree E w = 1 → weilAction E w x = x) ↔
      x ∈ Set.range (algebraMap (Breve E) (SeparableClosure (Breve E))) := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ w hw ↦ by simp [← hy, hw]⟩
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := Breve E) _).2 fun g ↦ ?_
  have := h (inertiaToWeil E (absoluteGaloisGroupBreveEquiv E g)) (weilDegree_inertiaToWeil _)
  rwa [weilAction_inertiaToWeil] at this

/-- **The action is smooth**: each element has an open stabilizer in the Weil group. -/
theorem isOpen_setOf_weilAction_eq_self (x : SeparableClosure (Breve E)) :
    IsOpen {w | weilAction E w x = x} := by
  let S : Subgroup (WeilGroup E) := (MulAction.stabilizer _ x).comap (weilAction E)
  let T : Subgroup (AbsoluteGaloisGroup (Breve E)) := MulAction.stabilizer _ x
  let f := (inertiaToWeil E).comp (absoluteGaloisGroupBreveEquiv E).toMonoidHom
  -- The stabilizer in the open subgroup `Gal(Lˢ/L)` is open, and it is contained in `S`.
  have hf : IsOpenMap f := (isOpenEmbedding_inertiaToWeil E).isOpenMap.comp
    (absoluteGaloisGroupBreveEquiv E).toHomeomorph.isOpenMap
  refine Subgroup.isOpen_mono (H₁ := T.map f) (H₂ := S) ?_
    (hf _ (stabilizer_isOpen_of_isIntegral x))
  rintro _ ⟨g, hg, rfl⟩
  exact (DFunLike.congr_fun (weilAction_inertiaToWeil g) x).trans hg

end TauCeti.MaxUnramifiedCompletion
