/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Equivariance
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Faithful
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Lift
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.SimpleRootHom
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.BaseChange
import TauCeti.LinearAlgebra.RootSystem.DualAction.Cocharacter

/-!
# The Galois action on the pinned dual group

Let `G` be a reductive group over a field `k` with an absolute root datum `D`, and let `W` be a
group with a homomorphism `f : W → Γ_k` to the absolute Galois group of `k`, for example `Γ_k` or
the Weil group of `k`. Then `W` acts on the based root datum of `G`. A lift of the dual action to a
pinned group with the dual root datum is the action of `W` on the dual group of `G`
(`TauCeti.SplitMaximalTorus.RootModel.PinnedAction`). Over a field of characteristic zero, for
example over `ℂ`, such a lift exists, and it is unique. It is
`TauCeti.AbsoluteRootData.dualGroupAction`.

On the points of the maximal torus of the dual group, which are the homomorphisms `t` from the
coweights to the units, the action is `(w • t) y = t (w⁻¹ • y)`. On the simple root groups it is the
permutation of the simple roots of `G` by the Galois group, with the same parameter.

This file also shows that this action has the kernel that it should have: an element `w` acts
trivially on the dual group exactly when `f w` acts trivially on the based root datum of `G`. So the
kernel is open if `f` is continuous. The image is finite, by the instance
`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.finite_range_coordinate`. If `W` maps onto the
Galois group of the splitting field of `D`, for example if `f` has dense range, then the action
factors through this finite group. These are the conditions under which the L-group is a topological
group with finite forms. The dual group is taken over a domain of characteristic zero, for example
over `ℤ`.

The action of `W` on the dual based root datum is the dual of the restriction of
`TauCeti.AbsoluteRootData.basedGaloisAction` along `f`.

Let `K / k` be a field extension, and let `φ` be an embedding over `k` of the algebraic closure of
`k` in that of `K`. The root datum of `D.baseChange φ` is that of `D`, so `G` and `G_K` have the
same dual group. The absolute Galois group of `K` acts on it through restriction along `φ`. More
generally, let `W' → W` be a homomorphism over this restriction, for instance that of Weil groups
for a completion `K` of a number field `k`. Then `W'` acts through `W' → W`.

## Main definitions

* `TauCeti.AbsoluteRootData.dualGroupAction`: **the action of `W` on the dual group of `G`** over a
  field of characteristic zero.
* `TauCeti.AbsoluteRootData.descendSplittingField`: the action of the Galois group of the splitting
  field on the dual group, if `W` maps onto this group.
* `TauCeti.AbsoluteRootData.restrictPinnedAction`: the action on the dual group of `G_K` given by
  that for `G`.

## Main results

* `TauCeti.AbsoluteRootData.pinnedAction_pointsAction_torusPoints`: the action on the maximal torus
  of the dual group.
* `TauCeti.AbsoluteRootData.pinnedAction_pointsAction_simpleRootHom`: the action on the simple root
  groups of the dual group.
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
  (L : N.PinnedAction (D.base.dualGaloisAction (D.basedGaloisAction.comp f)))

/-- **The kernel of the action on the dual group**: `w` acts trivially on the dual group exactly
when its image in the absolute Galois group acts trivially on the based root datum of `G`. -/
theorem ker_pinnedAction_coordinate_eq_comap : L.coordinate.ker = D.galoisAction.ker.comap f := by
  rw [L.ker_coordinate, D.base.ker_dualGaloisAction, ← MonoidHom.comap_ker, D.ker_basedGaloisAction]

/-- **The action on the dual group is trivial exactly when the action on the based root datum is
trivial**, for example if `G` is split. -/
theorem pinnedAction_coordinate_eq_one_iff {W : Type*} [Monoid W]
    {f : W →* Field.absoluteGaloisGroup k}
    (L : N.PinnedAction (D.base.dualGaloisAction (D.basedGaloisAction.comp f))) :
    L.coordinate = 1 ↔ D.galoisAction.comp f = 1 := by
  have h (w : W) : D.galoisAction (f w) = 1 ↔ D.basedGaloisAction (f w) = 1 := by
    rw [← D.coe_basedGaloisAction_apply, OneMemClass.coe_eq_one]
  simp [MonoidHom.ext_iff, h]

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
    rw [D.basedGaloisAction_factor, MonoidHom.comp_assoc, D.base.dualGaloisAction_comp]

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

/-! ### The action on the maximal torus and on the simple root groups -/

section Connected

variable {W : Type*} [Monoid W] {f : W →* Field.absoluteGaloisGroup k}
  {S : Type u} [CommRing S] [ConnectedSpace (PrimeSpectrum S)]
  {H' : _root_.CommHopfAlgCat.{u} S} [Algebra.FiniteType S H'] [Algebra.Smooth S H']
  {p' : Pinning S H' r} {N' : p'.torus.RootModel p'.borel D.base.flip}

/-- **The action on the maximal torus of the dual group** is the action on homomorphisms out of the
coweights: `(w • t) y = t ((f w)⁻¹ • y)`, where the absolute Galois group acts on the coweights
through the Galois action on the based root datum. -/
theorem pinnedAction_pointsAction_torusPoints
    (L : N'.PinnedAction (D.base.dualGaloisAction (D.basedGaloisAction.comp f))) {A : Type*}
    [CommRing A] [Algebra S A] (w : W) (t : Multiplicative Y →* Aˣ) :
    CommHopfAlgCat.pointsAction L.coordinate A w (N'.torusPoints t) =
      N'.torusPoints ((D.rootDatum.dualGaloisRepresentation D.galoisAction).toMulAut.dualAction Aˣ
        (f w) t) := by
  rw [L.pointsAction_torusPoints, ← RootPairing.weightRepresentation_dualGaloisAction]
  refine congrArg N'.torusPoints (MonoidHom.ext fun y ↦ ?_)
  rw [RootPairing.dualAction_weightRepresentation_apply,
    RootPairing.dualAction_weightRepresentation_apply]
  simp [RootPairing.dualGaloisAction_apply]

/-- **The action on the simple root groups of the dual group** is the Galois action on the simple
roots of `G`: if `f w` takes the `i`-th simple root of `G` to the `j`-th, then
`w • x_i(c) = x_j(c)` for the homomorphisms `x_i` and `x_j` from `𝔾ₐ` to the dual group which belong
to the `i`-th and the `j`-th simple coroot of `G`. -/
theorem pinnedAction_pointsAction_simpleRootHom
    (L : N'.PinnedAction (D.base.dualGaloisAction (D.basedGaloisAction.comp f))) (w : W)
    {i j : D.base.flip.support} (hij : (D.galoisAction (f w)).indexEquiv i = j)
    {x y : H' ⟶ AdditiveGroup.coordinateHopfAlgebra S} (hx : N'.IsSimpleRootHom i x)
    (hy : N'.IsSimpleRootHom j y) {A : Type*} [CommRing A] [Algebra S A]
    (c : WithConv (AdditiveGroup.coordinateHopfAlgebra S →ₐ[S] A)) :
    CommHopfAlgCat.pointsAction L.coordinate A w (x.hom.mapDomain c) = y.hom.mapDomain c := by
  obtain rfl : D.base.flip.basedAutSupportPerm
      (D.base.dualGaloisAction (D.basedGaloisAction.comp f) w) i = j := Subtype.ext (by simpa)
  exact L.pointsAction_simpleRootHom w hx hy c

end Connected

/-! ### Existence of the action -/

section Field

variable {W W' : Type*} [Monoid W] [Monoid W'] {K : Type u} [Field K] [CharZero K]
  {H' : _root_.CommHopfAlgCat.{u} K}
  [Algebra.FiniteType K H'] [Algebra.Smooth K H'] {p' : Pinning K H' r}
  (N' : p'.torus.RootModel p'.borel D.base.flip)

/-- **The action on the dual group of a reductive group.** Let `G` be a reductive group over `k`
with an absolute root datum `D`, and let `N'` realize the dual based root datum on a pinned group
over a field of characteristic zero. A group `W` (or only a monoid) over the absolute Galois group
of `k` acts on this pinned group by the unique lift of its action on the dual based root datum. For
the absolute Galois group itself take `f` to be the identity. -/
def dualGroupAction (f : W →* Field.absoluteGaloisGroup k) :
    N'.PinnedAction (D.base.dualGaloisAction (D.basedGaloisAction.comp f)) :=
  N'.pinnedLift _

/-- The action of `W'` through a homomorphism `g : W' → W` over the absolute Galois group is the
restriction of the action of `W` along `g`. -/
@[simp]
theorem dualGroupAction_comp_coordinate (f : W →* Field.absoluteGaloisGroup k) (g : W' →* W) :
    (D.dualGroupAction N' (f.comp g)).coordinate = (D.dualGroupAction N' f).coordinate.comp g :=
  MonoidHom.ext fun w ↦ by simp only [PinnedAction.coordinate_apply,
    RootPairing.Base.dualGaloisAction_apply, MonoidHom.comp_apply]

end Field

/-! ### Extension of the ground field -/

section BaseChange

open Field.absoluteGaloisGroup (toAlgEquiv)

variable {K : Type v} [Field K] [Algebra k K] {φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure K}
  {W' : Type*} [Group W'] {f' : W' →* Field.absoluteGaloisGroup K} {g : W' →* W}
  (hg : ∀ w, f (g w) = toAlgEquiv.symm (φ.restrictAbsoluteGaloisGroup (f' w)))

section Restrict

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ}
  {p : Pinning R H r} {N : p.torus.RootModel p.borel D.base.flip}
  (L : N.PinnedAction (D.base.dualGaloisAction (D.basedGaloisAction.comp f)))

/-- **The action on the dual group of `G_K` given by that for `G`.** Let `W` act through a
homomorphism to the absolute Galois group of `k`, and `W'` through one to that of `K`, and let
`g : W' → W` lie over the restriction along `φ`. Then `W'` acts on the dual group through `g`. -/
def restrictPinnedAction : N.PinnedAction
    ((D.baseChange φ).base.dualGaloisAction ((D.baseChange φ).basedGaloisAction.comp f')) :=
  .ofIsPinnedIso (L.coordinate.comp g) fun w ↦ by
    simpa [D.dualGaloisAction_baseChange_apply, ← hg] using L.isPinnedIso_coordinate (g w)

@[simp]
theorem restrictPinnedAction_coordinate :
    (D.restrictPinnedAction hg L).coordinate = L.coordinate.comp g :=
  PinnedAction.ofIsPinnedIso_coordinate _ _

end Restrict

include hg in
/-- **The action on the dual group of `G_K` is the restriction of that for `G`**, for every lift. -/
theorem pinnedAction_baseChange_coordinate (L' : N.PinnedAction
      ((D.baseChange φ).base.dualGaloisAction ((D.baseChange φ).basedGaloisAction.comp f'))) :
    L'.coordinate = L.coordinate.comp g := by
  rw [Subsingleton.elim L' (D.restrictPinnedAction hg L), restrictPinnedAction_coordinate]

end BaseChange

end TauCeti.AbsoluteRootData
