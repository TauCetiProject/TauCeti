/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.PrescribedValues
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Equivariance
import TauCeti.Algebra.Group.Subgroup.Finite
import TauCeti.Algebra.Polynomial.Laurent.Detection

/-!
# The kernel of a pinned action

Let `H` be a pinned group over `k` with a root model `M` for a based root datum `(P, b)`, and let
`L` be a pinned action of `Q` on `H` which lifts `a : Q → Aut(P, b)`
(`TauCeti.SplitMaximalTorus.RootModel.PinnedAction`). This file shows that `L` and `a` have the same
kernel, if `k` is a domain of characteristic zero: two elements of `Q` act on `H` by the same
automorphism exactly when they act on the based root datum by the same automorphism. The same holds
for the action on `H_S`, for a nonzero `k`-algebra `S`, and for the action on `H(R)`, if the unit
group of `R` has exponent zero, for example if `R` is a domain with infinitely many units.

One direction evaluates points of the torus on characters, and needs no hypothesis on `k`. The other
direction is the uniqueness of pinned isomorphisms
(`TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.eq`), and this is where characteristic zero is
used.

It follows that a pinned action descends along a surjection `Q → Q'` as soon as `a` does, and that
it has finite image if `a` has.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.descend`: the pinned action of a quotient of `Q`
  through which `a` factors.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.eq_of_coordinate_eq`,
  `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.eq_of_baseChangeAction_eq`,
  `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.eq_of_pointsAction_eq`: two elements which act
  in the same way on `H`, on `H_S` or on `H(R)` act in the same way on the based root datum, over
  every base ring `k` with connected spectrum.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.coordinate_apply_eq_iff`,
  `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.baseChangeAction_coordinate_apply_eq_iff`,
  `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.pointsAction_coordinate_apply_eq_iff`: two
  elements act in the same way on `H`, on `H_S` or on `H(R)` exactly when they act in the same way
  on the based root datum.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.ker_coordinate`: a pinned action has the kernel
  of the based action which it lifts.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.orderOf_coordinate_apply`: an element acts on
  `H` with the same order as on the based root datum.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.finite_range_coordinate`: a lift of an action
  with finite image has finite image.

## References

* B. Conrad, *Reductive Group Schemes*, Theorem 6.1.17.
* A. Borel, *Automorphic L-functions*, §§1–2.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus.RootModel.PinnedAction

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} {M : p.torus.RootModel p.borel b}

section Monoid

variable {Q : Type*} [Monoid Q] {a : Q →* b.basedAut} (L : M.PinnedAction a) {q q' : Q}

include L

/-- If `q` and `q'` act in the same way on the `R`-points, then their actions on the characters
agree after evaluation at each `R`-point of the torus. -/
private theorem apply_inv_smul_eq {R : Type*} [CommRing R] [Algebra k R]
    (h : CommHopfAlgCat.pointsAction L.coordinate R q =
      CommHopfAlgCat.pointsAction L.coordinate R q')
    (t : Multiplicative X →* Rˣ) (x : X) :
    t (.ofAdd ((a q : P.Aut)⁻¹ • x)) = t (.ofAdd ((a q' : P.Aut)⁻¹ • x)) := by
  have ht := M.torusPoints_injective <| (L.pointsAction_torusPoints R q t).symm.trans <|
    (DFunLike.congr_fun h _).trans (L.pointsAction_torusPoints R q' t)
  simpa using DFunLike.congr_fun ht (.ofAdd x)

/-- If two elements act in the same way on the points over the group algebra `S[X]`, then they act
in the same way on the based root datum. This holds for every nonzero `k`-algebra `S`, without a
hypothesis on the characteristic of `k`. -/
theorem eq_of_pointsAction_monoidAlgebra_eq {S : Type*} [CommRing S] [Nontrivial S] [Algebra k S]
    (h : CommHopfAlgCat.pointsAction L.coordinate (MonoidAlgebra S (Multiplicative X)) q =
      CommHopfAlgCat.pointsAction L.coordinate (MonoidAlgebra S (Multiplicative X)) q') :
    a q = a q' :=
  -- Evaluate at the universal point of the torus, which separates the characters.
  Subtype.ext <| inv_injective <| eq_of_smul_eq_smul fun x : X ↦ Multiplicative.ofAdd.injective <|
    MonoidAlgebra.of_injective (R := S) <| by
      simpa only [MonoidHom.coe_toHomUnits] using congrArg Units.val
        (L.apply_inv_smul_eq h (MonoidAlgebra.of S (Multiplicative X)).toHomUnits x)

/-- If two elements act in the same way on the pinned group, then they act in the same way on the
based root datum. This needs no hypothesis on the characteristic of `k`. -/
theorem eq_of_coordinate_eq (h : L.coordinate q = L.coordinate q') : a q = a q' :=
  have : Nontrivial k := (PrimeSpectrum.nonempty_iff_nontrivial (R := k)).mp inferInstance
  L.eq_of_pointsAction_monoidAlgebra_eq (S := k) (CommHopfAlgCat.pointsAction_congr h _)

/-- If two elements act in the same way on the base change of the pinned group to a nonzero algebra
`S`, then they act in the same way on the based root datum. -/
theorem eq_of_baseChangeAction_eq {S : Type*} [CommRing S] [Nontrivial S] [Algebra k S]
    (h : CommHopfAlgCat.baseChangeAction S L.coordinate q =
      CommHopfAlgCat.baseChangeAction S L.coordinate q') : a q = a q' :=
  L.eq_of_pointsAction_monoidAlgebra_eq (S := S) <| MulEquiv.ext fun x ↦ by
    apply (AlgHom.baseChangePointsMulEquiv (K := S)).injective
    rw [CommHopfAlgCat.algHomBaseChangePointsMulEquiv_pointsAction,
      CommHopfAlgCat.algHomBaseChangePointsMulEquiv_pointsAction,
      CommHopfAlgCat.pointsAction_congr h]

/-- If two elements act in the same way on the `R`-points of the pinned group, and the unit group of
`R` has exponent zero, then they act in the same way on the based root datum. The condition holds
for a domain `R` with infinitely many units (`Units.exponent_eq_zero_iff_infinite`). Over a field
with two elements, for example, a split torus has only one point, so every action on its points is
trivial. -/
theorem eq_of_pointsAction_eq {R : Type*} [CommRing R] (hR : Monoid.exponent Rˣ = 0) [Algebra k R]
    (h : CommHopfAlgCat.pointsAction L.coordinate R q =
      CommHopfAlgCat.pointsAction L.coordinate R q') : a q = a q' := by
  refine Subtype.ext <| inv_injective <| eq_of_smul_eq_smul fun x : X ↦ sub_eq_zero.mp ?_
  have : Module.Free ℤ X := .of_equiv M.characterEquiv.symm
  have : Module.Free ℤ (Additive (Multiplicative X)) :=
    .of_equiv (AddEquiv.additiveMultiplicative X).symm.toIntLinearEquiv
  refine ofAdd_eq_one.mp <|
    DiagonalizableGroup.eq_one_of_forall_monoidHom_units_apply_eq_one hR fun t ↦ ?_
  rw [ofAdd_sub, map_div, div_eq_one]
  exact L.apply_inv_smul_eq h t x

/-- **A pinned action is as faithful as the based action which it lifts**: two elements act on the
pinned group by the same automorphism exactly when they act on the based root datum by the same
automorphism. -/
theorem coordinate_apply_eq_iff [IsDomain k] [CharZero k] :
    L.coordinate q = L.coordinate q' ↔ a q = a q' := by
  refine ⟨L.eq_of_coordinate_eq, fun h ↦ Aut.ext ?_⟩
  have hq := L.isPinnedIso_coordinate q
  rw [h] at hq
  exact hq.eq (L.isPinnedIso_coordinate q')

/-- Two elements act in the same way on the `R`-points of the pinned group exactly when they act in
the same way on the based root datum, if the unit group of `R` has exponent zero. -/
theorem pointsAction_coordinate_apply_eq_iff {R : Type*} [CommRing R]
    (hR : Monoid.exponent Rˣ = 0) [Algebra k R] [IsDomain k] [CharZero k] :
    CommHopfAlgCat.pointsAction L.coordinate R q = CommHopfAlgCat.pointsAction L.coordinate R q' ↔
      a q = a q' :=
  ⟨L.eq_of_pointsAction_eq hR,
    fun h ↦ CommHopfAlgCat.pointsAction_congr (L.coordinate_apply_eq_iff.mpr h) R⟩

/-- Two elements act in the same way on the base change of the pinned group to a nonzero algebra `S`
exactly when they act in the same way on the based root datum. The characteristic of `S` is
arbitrary. -/
theorem baseChangeAction_coordinate_apply_eq_iff (S : Type*) [CommRing S] [Nontrivial S]
    [Algebra k S] [IsDomain k] [CharZero k] :
    CommHopfAlgCat.baseChangeAction S L.coordinate q =
        CommHopfAlgCat.baseChangeAction S L.coordinate q' ↔ a q = a q' := by
  refine ⟨L.eq_of_baseChangeAction_eq, fun h ↦ ?_⟩
  rw [CommHopfAlgCat.baseChangeAction, MonoidHom.comp_apply, MonoidHom.comp_apply,
    L.coordinate_apply_eq_iff.mpr h]

/-- An element acts trivially on the pinned group exactly when it acts trivially on the based root
datum. -/
@[simp]
theorem coordinate_apply_eq_one_iff [IsDomain k] [CharZero k] : L.coordinate q = 1 ↔ a q = 1 := by
  simpa only [map_one] using L.coordinate_apply_eq_iff (q' := 1)

/-- An element acts trivially on the base change to a nonzero algebra `S` exactly when it acts
trivially on the based root datum. -/
@[simp]
theorem baseChangeAction_coordinate_apply_eq_one_iff (S : Type*) [CommRing S] [Nontrivial S]
    [Algebra k S] [IsDomain k] [CharZero k] :
    CommHopfAlgCat.baseChangeAction S L.coordinate q = 1 ↔ a q = 1 := by
  simpa only [map_one] using L.baseChangeAction_coordinate_apply_eq_iff S (q' := 1)

/-- An element acts trivially on the `R`-points exactly when it acts trivially on the based root
datum, for a domain `R` with infinitely many units. -/
@[simp]
theorem pointsAction_coordinate_apply_eq_one_iff {R : Type*} [CommRing R] [IsDomain R] [Infinite Rˣ]
    [Algebra k R] [IsDomain k] [CharZero k] :
    CommHopfAlgCat.pointsAction L.coordinate R q = 1 ↔ a q = 1 := by
  simpa only [map_one] using L.pointsAction_coordinate_apply_eq_iff
    ((Units.exponent_eq_zero_iff_infinite R).mpr inferInstance) (q' := 1)

/-- An element acts on the pinned group with the same order as on the based root datum. -/
@[simp]
theorem orderOf_coordinate_apply [IsDomain k] [CharZero k] (q : Q) :
    orderOf (L.coordinate q) = orderOf (a q) :=
  orderOf_eq_orderOf_iff.mpr fun n ↦ by
    rw [← map_pow, ← map_pow, L.coordinate_apply_eq_one_iff]

/-- An element acts on the base change to a nonzero algebra `S` with the same order as on the based
root datum. -/
@[simp]
theorem orderOf_baseChangeAction_coordinate_apply (S : Type*) [CommRing S] [Nontrivial S]
    [Algebra k S] [IsDomain k] [CharZero k] (q : Q) :
    orderOf (CommHopfAlgCat.baseChangeAction S L.coordinate q) = orderOf (a q) :=
  orderOf_eq_orderOf_iff.mpr fun n ↦ by
    rw [← map_pow, ← map_pow, L.baseChangeAction_coordinate_apply_eq_one_iff]

/-- An element acts on the `R`-points with the same order as on the based root datum, for a domain
`R` with infinitely many units. -/
@[simp]
theorem orderOf_pointsAction_coordinate_apply (R : Type*) [CommRing R] [IsDomain R] [Infinite Rˣ]
    [Algebra k R] [IsDomain k] [CharZero k] (q : Q) :
    orderOf (CommHopfAlgCat.pointsAction L.coordinate R q) = orderOf (a q) :=
  orderOf_eq_orderOf_iff.mpr fun n ↦ by
    rw [← map_pow, ← map_pow, L.pointsAction_coordinate_apply_eq_one_iff]

end Monoid

section Group

variable {Q : Type*} [Group Q] {a : Q →* b.basedAut} (L : M.PinnedAction a)
  [IsDomain k] [CharZero k]

/-- **A pinned action has the same kernel as the based action which it lifts.** -/
@[simp]
theorem ker_coordinate : L.coordinate.ker = a.ker :=
  Subgroup.ext fun _ ↦ L.coordinate_apply_eq_one_iff

/-- The base change of a pinned action to a nonzero algebra `S` has the same kernel as the based
action which it lifts. -/
@[simp]
theorem ker_baseChangeAction_coordinate (S : Type*) [CommRing S] [Nontrivial S] [Algebra k S] :
    (CommHopfAlgCat.baseChangeAction S L.coordinate).ker = a.ker :=
  Subgroup.ext fun _ ↦ L.baseChangeAction_coordinate_apply_eq_one_iff S

/-- The action on the `R`-points has the same kernel as the based action, for a domain `R` with
infinitely many units. -/
@[simp]
theorem ker_pointsAction_coordinate (R : Type*) [CommRing R] [IsDomain R] [Infinite Rˣ]
    [Algebra k R] : (CommHopfAlgCat.pointsAction L.coordinate R).ker = a.ker :=
  Subgroup.ext fun _ ↦ L.pointsAction_coordinate_apply_eq_one_iff

variable {Q' : Type*} [Group Q'] {a' : Q' →* b.basedAut} {π : Q →* Q'}

/-- **Descent of a pinned action** along a surjection `π : Q → Q'`: if the based action `a` factors
through `a' : Q' → Aut(P, b)`, then the pinned action lifting `a` factors through a pinned action
lifting `a'`. -/
def descend (hπ : Function.Surjective π) (h : a'.comp π = a) : M.PinnedAction a' :=
  have hker : π.ker ≤ L.coordinate.ker := by
    rw [L.ker_coordinate, ← h, ← MonoidHom.comap_ker]
    exact MonoidHom.ker_le_comap _ _
  .ofIsPinnedIso (MonoidHom.liftOfSurjective π hπ ⟨L.coordinate, hker⟩) fun q' ↦ by
    obtain ⟨q, rfl⟩ := hπ q'
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, h, MonoidHom.liftOfSurjective,
      MonoidHom.liftOfRightInverse_comp]
    exact L.isPinnedIso_coordinate q

/-- The descended action, inflated along `π`, is the original action. -/
@[simp]
theorem descend_coordinate_comp (hπ : Function.Surjective π) (h : a'.comp π = a) :
    (L.descend hπ h).coordinate.comp π = L.coordinate := by
  rw [descend, ofIsPinnedIso_coordinate]
  exact MonoidHom.liftOfRightInverse_comp ..

/-- The descended action at `π q` is the original action at `q`. -/
@[simp]
theorem descend_coordinate_apply (hπ : Function.Surjective π) (h : a'.comp π = a) (q : Q) :
    (L.descend hπ h).coordinate (π q) = L.coordinate q :=
  DFunLike.congr_fun (L.descend_coordinate_comp hπ h) q

/-- **A pinned action has finite image if the based action which it lifts has finite image.** -/
instance finite_range_coordinate [Finite a.range] : Finite L.coordinate.range := by
  rw [← L.descend_coordinate_comp a.rangeRestrict_surjective a.subtype_comp_rangeRestrict]
  exact MonoidHom.finite_range_comp _ _

end Group

end TauCeti.SplitMaximalTorus.RootModel.PinnedAction
