/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.Faithful
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
import TauCeti.Algebra.Group.Subgroup.Finite

/-!
# The Galois action on the pinned dual group

Let `G` be a reductive group over a field `k` with an absolute root datum `D`, and let `W` be a
group with a homomorphism `f : W → Γ_k` to the absolute Galois group of `k`, for example `Γ_k` or
the Weil group of `k`. Then `W` acts on the based root datum of `G`. A lift of the dual action to a
pinned group with the dual root datum is the action of `W` on the dual group of `G`
(`TauCeti.SplitMaximalTorus.RootModel.PinnedAction`).

This file shows that this action has the kernel that it should have: an element `w` acts trivially
on the dual group exactly when `f w` acts trivially on the based root datum of `G`. So the action
has finite image, its kernel is open if `f` is continuous, and it factors through the Galois group
of a finite extension of `k` over which `G` splits. These are the conditions under which the L-group
is a topological group with finite forms. The dual group is taken over a domain of characteristic
zero, for example over `ℤ`.

The action of `W` on the based root datum is given as a homomorphism `a : W → Aut(Ψ, Δ)` whose
values are those of `TauCeti.AbsoluteRootData.galoisAction` at `f w`.

## Main definitions

* `TauCeti.AbsoluteRootData.basedSplittingAction`: the action of the Galois group of the splitting
  field, with values in the automorphisms of the based root datum.
* `TauCeti.AbsoluteRootData.descendSplittingField`: the action of the Galois group of the splitting
  field on the dual group, if `W` maps onto this group.

## Main results

* `TauCeti.AbsoluteRootData.ker_coordinate_eq_comap`: the kernel of the action on the dual group.
* `TauCeti.AbsoluteRootData.coordinate_eq_one_iff`: the action on the dual group is trivial exactly
  when the action on the based root datum is.
* `TauCeti.AbsoluteRootData.finite_range_coordinate`: the action has finite image.
* `TauCeti.AbsoluteRootData.isOpen_ker_coordinate`: the action has open kernel.
* `TauCeti.AbsoluteRootData.restrictSplittingField_comp_surjective`: a homomorphism with dense range
  to the absolute Galois group, for example from a Weil group, maps onto the Galois group of the
  splitting field.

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

/-- **The action of the Galois group of the splitting field on the based root datum**, with values
in the automorphisms that preserve the base. -/
def basedSplittingAction : Gal(D.splittingField/k) →* D.base.basedAut :=
  D.splittingAction.codRestrict _ D.splittingAction_mem_basedAut

/-- Forgetting the base, the based action of the Galois group of the splitting field is
`TauCeti.AbsoluteRootData.splittingAction`. -/
@[simp]
theorem coe_basedSplittingAction_apply (τ : Gal(D.splittingField/k)) :
    (D.basedSplittingAction τ : D.rootDatum.Aut) = D.splittingAction τ :=
  (rfl)

variable {W : Type*} [Group W] {f : W →* Field.absoluteGaloisGroup k} {a : W →* D.base.basedAut}

/-- A homomorphism with dense range to the absolute Galois group maps onto the Galois group of the
splitting field. -/
theorem restrictSplittingField_comp_surjective (hf : DenseRange f) :
    Function.Surjective (D.restrictSplittingField.comp f) :=
  denseRange_discrete.mp <| by
    rw [MonoidHom.coe_comp]
    exact D.restrictSplittingField_surjective.denseRange.comp hf D.continuous_restrictSplittingField

section Based

variable (ha : ∀ w, (a w : D.rootDatum.Aut) = D.galoisAction (f w))

include ha

/-- The action of `W` on the based root datum factors through the Galois group of the splitting
field. -/
theorem basedSplittingAction_comp :
    D.basedSplittingAction.comp (D.restrictSplittingField.comp f) = a :=
  MonoidHom.ext fun w ↦ Subtype.ext <| by simp [ha]

/-- The kernel of the action of `W` on the based root datum is the preimage of the kernel of the
Galois action. -/
theorem ker_eq_comap_ker_galoisAction : a.ker = D.galoisAction.ker.comap f :=
  Subgroup.ext fun w ↦ by
    rw [MonoidHom.mem_ker, Subgroup.mem_comap, MonoidHom.mem_ker, ← ha, OneMemClass.coe_eq_one]

/-- The action of `W` on the based root datum has finite image. -/
theorem finite_range_of_coe_eq_galoisAction : Finite a.range := by
  rw [← D.basedSplittingAction_comp ha]
  exact MonoidHom.finite_range_comp _ _

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ} {p : Pinning R H r}
  {N : p.torus.RootModel p.borel D.base.flip} (L : N.PinnedAction (D.base.dualGaloisAction a))

/-- **The kernel of the action on the dual group**: `w` acts trivially on the dual group exactly
when its image in the absolute Galois group acts trivially on the based root datum of `G`. -/
theorem ker_coordinate_eq_comap : L.coordinate.ker = D.galoisAction.ker.comap f := by
  rw [L.ker_coordinate, D.base.ker_dualGaloisAction, D.ker_eq_comap_ker_galoisAction ha]

/-- **The action on the dual group is trivial exactly when the action on the based root datum is
trivial**, for example if `G` is split. -/
theorem coordinate_eq_one_iff : L.coordinate = 1 ↔ D.galoisAction.comp f = 1 := by
  rw [← MonoidHom.ker_eq_top_iff, D.ker_coordinate_eq_comap ha L, MonoidHom.comap_ker,
    MonoidHom.ker_eq_top_iff]

/-- **The action on the dual group has finite image.** -/
theorem finite_range_coordinate : Finite L.coordinate.range :=
  have := D.finite_range_of_coe_eq_galoisAction ha
  inferInstance

/-- **The action on the dual group has open kernel** if `W → Γ_k` is continuous. -/
theorem isOpen_ker_coordinate [TopologicalSpace W] (hf : Continuous f) :
    IsOpen (L.coordinate.ker : Set W) := by
  rw [D.ker_coordinate_eq_comap ha L]
  exact D.isOpen_ker_galoisAction.preimage hf

/-- **The action on the dual group descends to the Galois group of the splitting field** if `W` maps
onto this group. By `restrictSplittingField_comp_surjective` this holds if `W → Γ_k` has dense
range. -/
def descendSplittingField (hf : Function.Surjective (D.restrictSplittingField.comp f)) :
    N.PinnedAction (D.base.dualGaloisAction D.basedSplittingAction) :=
  L.descend hf <| by rw [← D.base.dualGaloisAction_comp, D.basedSplittingAction_comp ha]

/-- The action of `W` on the dual group is the composite of the descended action with
`W → Gal(k'/k)`, for the splitting field `k'`. This is the input for the finite form of the L-group
with the group `Gal(k'/k)`. -/
@[simp]
theorem descendSplittingField_coordinate_comp
    (hf : Function.Surjective (D.restrictSplittingField.comp f)) :
    (D.descendSplittingField ha L hf).coordinate.comp (D.restrictSplittingField.comp f) =
      L.coordinate :=
  L.descend_coordinate_comp ..

end Based

end TauCeti.AbsoluteRootData
