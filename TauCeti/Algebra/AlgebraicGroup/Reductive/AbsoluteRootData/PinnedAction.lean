/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Equivariance
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Faithful
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.BaseChange

/-!
# The Galois action on the pinned dual group

Let `G` be a reductive group over a field `k` with an absolute root datum `D`, and let `W` be a
group with a homomorphism `f : W → Γ_k` to the absolute Galois group of `k`, for example `Γ_k` or
the Weil group of `k`. Then `W` acts on the based root datum of `G`. A lift of the dual action to a
pinned group with the dual root datum is the action of `W` on the dual group of `G`
(`TauCeti.SplitMaximalTorus.RootModel.PinnedAction`).

This file shows that this action has the kernel that it should have: an element `w` acts trivially
on the dual group exactly when `f w` acts trivially on the based root datum of `G`. So the kernel
is open if `f` is continuous. The image is finite, by the instance
`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.finite_range_coordinate`. If `W` maps onto the
Galois group of the splitting field of `D`, for example if `f` has dense range, then the action
factors through this finite group. These are the conditions under which the L-group is a topological
group with finite forms. The dual group is taken over a domain of characteristic zero, for example
over `ℤ`.

The action of `W` on the dual based root datum is the dual of
`TauCeti.AbsoluteRootData.basedGaloisAction`, restricted along `f`.

Let `K / k` be a field extension, and let `φ` be an embedding over `k` of the algebraic closure of
`k` in that of `K`. The root datum of `D.baseChange φ` is that of `D`, so `G` and `G_K` have the same
dual group. The absolute Galois group of `K` acts on it through restriction along `φ`.

## Main definitions

* `TauCeti.AbsoluteRootData.descendSplittingField`: the action of the Galois group of the splitting
  field on the dual group, if `W` maps onto this group.
* `TauCeti.AbsoluteRootData.restrictPinnedAction`: the action on the dual group of `G_K` given by
  that for `G`.

## Main results

* `TauCeti.AbsoluteRootData.ker_pinnedAction_coordinate_eq_comap`: the kernel of the action on
  the dual group.
* `TauCeti.AbsoluteRootData.pinnedAction_coordinate_eq_one_iff`: the action on the dual group is
  trivial exactly when the action on the based root datum is.
* `TauCeti.AbsoluteRootData.isOpen_ker_pinnedAction_coordinate`: the action has open kernel.
* `TauCeti.AbsoluteRootData.pinnedAction_baseChange_coordinate`: every lift for `G_K` is the
  restriction of that for `G`.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1.
* A. Borel, *Automorphic L-functions*, §§1–2.
-/

public section

noncomputable section

open CategoryTheory TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.AbsoluteRootData

universe u v

variable {k : Type v} [Field k] {G : FiniteTypeCommHopfAlgCat.{v, v} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y)
  {W : Type*} [Group W] {f : W →* Field.absoluteGaloisGroup k}
  {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ} {p : Pinning R H r}
  {N : p.torus.RootModel p.borel D.base.flip}
  (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp f))

/-- **The kernel of the action on the dual group**: `w` acts trivially on the dual group exactly
when its image in the absolute Galois group acts trivially on the based root datum of `G`. -/
theorem ker_pinnedAction_coordinate_eq_comap : L.coordinate.ker = D.galoisAction.ker.comap f := by
  rw [L.ker_coordinate, ← MonoidHom.comap_ker, D.base.ker_dualGaloisAction, D.ker_basedGaloisAction]

/-- **The action on the dual group is trivial exactly when the action on the based root datum is
trivial**, for example if `G` is split. -/
theorem pinnedAction_coordinate_eq_one_iff : L.coordinate = 1 ↔ D.galoisAction.comp f = 1 := by
  rw [← MonoidHom.ker_eq_top_iff, D.ker_pinnedAction_coordinate_eq_comap L, MonoidHom.comap_ker,
    MonoidHom.ker_eq_top_iff]

/-- **The action on the dual group has open kernel** if `W → Γ_k` is continuous. -/
theorem isOpen_ker_pinnedAction_coordinate [TopologicalSpace W] (hf : Continuous f) :
    IsOpen (L.coordinate.ker : Set W) := by
  rw [D.ker_pinnedAction_coordinate_eq_comap L]
  exact D.isOpen_ker_galoisAction.preimage hf

/-- **The action on the dual group descends to the Galois group of the splitting field** if `W` maps
onto this group. By `restrictSplittingField_comp_surjective` this holds if `W → Γ_k` has dense
range. -/
def descendSplittingField (hf : Function.Surjective (D.restrictSplittingField.comp f)) :
    N.PinnedAction (D.base.dualGaloisAction D.basedSplittingAction) :=
  L.descend hf <| by
    rw [D.basedGaloisAction_factor, D.base.dualGaloisAction_comp, MonoidHom.comp_assoc]

/-- The action of `W` on the dual group is the composite of the descended action with
`W → Gal(k'/k)`, for the splitting field `k'`. This is the input for the finite form of the L-group
with the group `Gal(k'/k)`. -/
@[simp]
theorem descendSplittingField_coordinate_comp
    (hf : Function.Surjective (D.restrictSplittingField.comp f)) :
    (D.descendSplittingField L hf).coordinate.comp (D.restrictSplittingField.comp f) =
      L.coordinate :=
  L.descend_coordinate_comp ..

/-- The descended action at the restriction of `f w` to the splitting field is the original action
at `w`. -/
@[simp]
theorem descendSplittingField_coordinate_apply
    (hf : Function.Surjective (D.restrictSplittingField.comp f)) (w : W) :
    (D.descendSplittingField L hf).coordinate (D.restrictSplittingField (f w)) = L.coordinate w :=
  DFunLike.congr_fun (D.descendSplittingField_coordinate_comp L hf) w

section BaseChange

open Field.absoluteGaloisGroup (toAlgEquiv)

variable {K : Type v} [Field K] [Algebra k K]
  {φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure K}

section Restrict

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ}
  {p : Pinning R H r} {N : p.torus.RootModel p.borel D.base.flip}
  (L : N.PinnedAction (D.base.dualGaloisAction D.basedGaloisAction))

variable (φ) in
/-- **The action on the dual group of `G_K` given by that for `G`**: the absolute Galois group
of `K` acts through its restriction along `φ`. -/
def restrictPinnedAction : N.PinnedAction
    ((D.baseChange φ).base.dualGaloisAction (D.baseChange φ).basedGaloisAction) :=
  .ofIsPinnedIso (L.coordinate.comp
        (toAlgEquiv.symm.toMonoidHom.comp φ.restrictAbsoluteGaloisGroup.toMonoidHom))
    fun σ ↦ by
      rw [D.dualGaloisAction_baseChange]
      exact L.isPinnedIso_coordinate _

@[simp]
theorem restrictPinnedAction_coordinate : (D.restrictPinnedAction φ L).coordinate =
    L.coordinate.comp
        (toAlgEquiv.symm.toMonoidHom.comp φ.restrictAbsoluteGaloisGroup.toMonoidHom) :=
  PinnedAction.ofIsPinnedIso_coordinate _ _

end Restrict

variable {N : p.torus.RootModel p.borel D.base.flip}
  (L : N.PinnedAction (D.base.dualGaloisAction D.basedGaloisAction))
  (L' : N.PinnedAction
    ((D.baseChange φ).base.dualGaloisAction (D.baseChange φ).basedGaloisAction))

/-- **The action on the dual group of `G_K` is the restriction of that for `G`**, for every lift. -/
theorem pinnedAction_baseChange_coordinate : L'.coordinate =
    L.coordinate.comp
        (toAlgEquiv.symm.toMonoidHom.comp φ.restrictAbsoluteGaloisGroup.toMonoidHom) := by
  rw [Subsingleton.elim L' (D.restrictPinnedAction φ L), restrictPinnedAction_coordinate]

end BaseChange

end TauCeti.AbsoluteRootData
