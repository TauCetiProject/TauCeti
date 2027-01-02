/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isomorphism
import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.LinearAlgebra.RootSystem.DualAction.Cocharacter

/-!
# Equivariance of isomorphisms of pinned groups

Let `Q` act on a based root datum, and let `L` be a lift of this action to a pinned group with that
root datum (`TauCeti.SplitMaximalTorus.RootModel.PinnedAction`). Every automorphism in the lift is a
pinned isomorphism over the automorphism of the root datum that it lifts, and a homomorphism from
`Q` to the automorphisms of the group with this property is a lift.

So the uniqueness of pinned isomorphisms has two consequences over a domain of characteristic zero.
There is at most one lift of an action to a pinned group. And an isomorphism of pinned groups over
an equivalence of root data that intertwines two based actions also intertwines their lifts.

If the two pinnings belong to the same group and a rational point `x` conjugates one to the other,
then the two lifts are conjugate by `x`, and the points with this property are the products of `x`
with the central points.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.ofIsPinnedIso`: a lift from a homomorphism to
  the automorphism group with pinned values.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.congr`: transport of a lift along a pinned
  isomorphism.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.isPinnedIso_coordinate` and
  `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.isPinnedIso_coordinate_inv`: the values of a
  lift and their inverses are pinned isomorphisms.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.coordinateMap_comp_coordinate_inv`: the
  restriction of a lift to the torus.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.subsingleton`: uniqueness of the lift.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.conjAut_coordinate` and
  `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.coordinate_hom_comp`: pinned isomorphisms are
  equivariant.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.coordinate_eq_innerAut_mul`: the lifts for two
  conjugate pinnings are conjugate.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.innerAut_iff_isCentralPoint`: the points that
  conjugate one pinning to another form a coset of the group of central points.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} {b : P.Base} {b' : P'.Base}
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)]
  {H H' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  [Algebra.Smooth k H] [Algebra.Smooth k H'] {r : ℕ} {p : Pinning k H r} {p' : Pinning k H' r}
  {M : p.torus.RootModel p.borel b} {M' : p'.torus.RootModel p'.borel b'}
  {g : P.Equiv P'} {e : H ≅ H'} {Q : Type*} [Monoid Q] {a : Q →* b.basedAut} {a' : Q →* b'.basedAut}

/-- **The automorphisms in a lift of a based action are pinned** over the automorphisms of the root
datum that they lift. -/
theorem PinnedAction.isPinnedIso_coordinate (L : M.PinnedAction a) (q : Q) :
    M.IsPinnedIso M (a q : P.Aut) (L.coordinate q).asIso := by
  refine isPinnedIso_iff_forall.mpr ⟨?_, L.coordinate_mem_borel_iff q, fun i j hij ↦ ?_⟩
  · rw [← CommHopfAlgCat.pointsAction_symm_apply, MulEquiv.symm_apply_eq,
      L.pointsAction_torusPoints]
    refine congrArg M.torusPoints ((MulEquiv.symm_apply_eq _).mp ?_)
    exact P.dualAction_weightRepresentation_symm_apply b.basedAut.subtype (a q) _
  · obtain rfl : b.basedAutSupportPerm (a q) i = j :=
      Subtype.ext ((b.coe_basedAutSupportPerm_apply _ _).trans hij)
    rw [← L.dualCotangentMap_simpleRootVector, ← LinearMap.comp_apply,
      ← Derivation.dualCotangentMap_comp, ← _root_.CommHopfAlgCat.hom_comp]
    simp

/-- The automorphism by which `q` acts on points in a lift of a based action is pinned over the
inverse of the automorphism of `q`. -/
theorem PinnedAction.isPinnedIso_coordinate_inv (L : M.PinnedAction a) (q : Q) :
    M.IsPinnedIso M (a q : P.Aut)⁻¹ ((L.coordinate q)⁻¹).asIso := by
  rw [RootPairing.Equiv.inv_eq_symm, CategoryTheory.Aut.inv_asIso]
  exact (L.isPinnedIso_coordinate q).symm

/-- **The automorphism by which `q` acts restricts to the torus as the based action.** The action on
points is composition with the inverse of the coordinate automorphism of `q`, and this acts on the
characters of the torus through the inverse of `a q`. -/
theorem PinnedAction.coordinateMap_comp_coordinate_inv (L : M.PinnedAction a) (q : Q) :
    p.torus.coordinateMap.hom.comp ((L.coordinate q)⁻¹).asIso.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom k
        (M.characterAut (a q : P.Aut)⁻¹).toMonoidHom).comp p.torus.coordinateMap.hom :=
  (L.isPinnedIso_coordinate_inv q).coordinateMap_comp_hom

/-- A lift of a based action acts by automorphisms which are pinned in the sense of
`TauCeti.Pinning.pinnedAut`. -/
theorem PinnedAction.coordinate_mem_pinnedAut (L : M.PinnedAction a) (q : Q) :
    L.coordinate q ∈ p.pinnedAut :=
  p.mem_pinnedAut_iff.mpr ⟨_, isPinnedIso_iff.mp (L.isPinnedIso_coordinate q)⟩

/-- **A lift of a based action** from a homomorphism to the automorphism group of the coordinate
ring whose values are pinned over the automorphisms of the root datum. -/
def PinnedAction.ofIsPinnedIso (c : Q →* Aut H)
    (hc : ∀ q, M.IsPinnedIso M (a q : P.Aut) (c q).asIso) : M.PinnedAction a where
  coordinate := c
  pointsAction_torusPoints_universal q := by
    dsimp only
    rw [← MulEquiv.eq_symm_apply, CommHopfAlgCat.pointsAction_symm_apply,
      (hc q).mapDomain_torusPoints]
    refine congrArg M.torusPoints (Eq.trans ?_
      (P.dualAction_weightRepresentation_symm_apply b.basedAut.subtype (a q) _))
    exact (MulEquiv.symm_apply_apply _ _).symm
  coordinate_mem_borel_iff q := (hc q).hom_mem_borel_iff
  dualCotangentMap_simpleRootVector q i := by
    rw [← Iso.symm_hom]
    refine (hc q).symm.dualCotangentMap_simpleRootVector _ i ?_
    simp

/-- The coordinate automorphisms of the lift are the given ones. -/
@[simp]
theorem PinnedAction.ofIsPinnedIso_coordinate (c : Q →* Aut H)
    (hc : ∀ q, M.IsPinnedIso M (a q : P.Aut) (c q).asIso) :
    (PinnedAction.ofIsPinnedIso c hc).coordinate = c :=
  (rfl)

/-- **Uniqueness of the lift.** Over a domain of characteristic zero a based action has at most one
lift to a given pinned group. -/
instance PinnedAction.subsingleton [IsDomain k] [CharZero k] : Subsingleton (M.PinnedAction a) :=
  ⟨fun L L' ↦ PinnedAction.ext <| MonoidHom.ext fun q ↦
    Aut.ext ((L.isPinnedIso_coordinate q).eq (L'.isPinnedIso_coordinate q))⟩

/-- **Transport of a lift along a pinned isomorphism.** If `e` is pinned over an equivalence `g`
that intertwines the based actions `a` and `a'`, then conjugation by `e` carries a lift of `a` to a
lift of `a'`. -/
def PinnedAction.congr (L : M.PinnedAction a) (h : M.IsPinnedIso M' g e)
    (ha : ∀ q, (a' q : P'.Aut) = g.autCongr (a q : P.Aut)) : M'.PinnedAction a' :=
  .ofIsPinnedIso (e.conjAut.toMonoidHom.comp L.coordinate) fun q ↦ by
    rw [ha, RootPairing.Equiv.autCongr_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      Iso.conjAut_apply]
    exact h.symm.trans ((L.isPinnedIso_coordinate q).trans h)

/-- The coordinate automorphisms of the transported lift are the conjugates by `e`. -/
@[simp]
theorem PinnedAction.congr_coordinate (L : M.PinnedAction a) (h : M.IsPinnedIso M' g e)
    (ha : ∀ q, (a' q : P'.Aut) = g.autCongr (a q : P.Aut)) :
    (L.congr h ha).coordinate = e.conjAut.toMonoidHom.comp L.coordinate :=
  PinnedAction.ofIsPinnedIso_coordinate _ _

section CharZero

variable [IsDomain k] [CharZero k]

/-- **Pinned isomorphisms are equivariant.** Let `e` be pinned over an equivalence of root data that
carries the action of `q` on the first based root datum to its action on the second. Then
conjugation by `e` carries the automorphism of `q` in a lift of the first action to that in a lift
of the second. -/
theorem IsPinnedIso.conjAut_coordinate (h : M.IsPinnedIso M' g e) (L : M.PinnedAction a)
    (L' : M'.PinnedAction a') {q : Q} (ha : (a' q : P'.Aut) = g.autCongr (a q : P.Aut)) :
    e.conjAut (L.coordinate q) = L'.coordinate q := by
  have hq := L'.isPinnedIso_coordinate q
  rw [ha, RootPairing.Equiv.autCongr_apply] at hq
  refine Aut.ext ?_
  rw [Iso.conjAut_apply]
  exact (h.symm.trans ((L.isPinnedIso_coordinate q).trans h)).eq hq

/-- **Pinned isomorphisms are equivariant**, as an equation between homomorphisms of coordinate
rings. -/
@[reassoc]
theorem IsPinnedIso.coordinate_hom_comp (h : M.IsPinnedIso M' g e) (L : M.PinnedAction a)
    (L' : M'.PinnedAction a') {q : Q} (ha : (a' q : P'.Aut) = g.autCongr (a q : P.Aut)) :
    (L.coordinate q).asIso.hom ≫ e.hom = e.hom ≫ (L'.coordinate q).asIso.hom := by
  rw [← h.conjAut_coordinate L L' ha, Iso.conjAut_apply]
  simp

/-! ### Two pinnings of one group -/

section Conjugate

variable {p₂ : Pinning k H r} {M₂ : p₂.torus.RootModel p₂.borel b'} {x : WithConv (H →ₐ[k] k)}

/-- **The lifts for conjugate pinnings are conjugate.** If conjugation by the point `x` is pinned
from one pinning of a group to another over an equivalence that carries the action of `q` on one
based root datum to its action on the other, then the lifts `μ` and `μ'` of the two actions satisfy
`μ' q = Int(x) ∘ μ q ∘ Int(x)⁻¹`. -/
theorem IsPinnedIso.coordinate_eq_innerAut_mul (h : M.IsPinnedIso M₂ g (H.innerAut x).asIso)
    (L : M.PinnedAction a) (L' : M₂.PinnedAction a') {q : Q}
    (ha : (a' q : P'.Aut) = g.autCongr (a q : P.Aut)) :
    L'.coordinate q = H.innerAut x * L.coordinate q * (H.innerAut x)⁻¹ := by
  rw [← h.conjAut_coordinate L L' ha, Aut.asIso_conjAut]

/-- **The points that conjugate one pinning to another form a coset of the central points.** -/
theorem IsPinnedIso.innerAut_iff_isCentralPoint (h : M.IsPinnedIso M₂ g (H.innerAut x).asIso)
    (y : WithConv (H →ₐ[k] k)) :
    M.IsPinnedIso M₂ g (H.innerAut y).asIso ↔ HopfAlgebra.IsCentralPoint (x⁻¹ * y) := by
  rw [← H.innerAut_eq_one_iff, map_mul, map_inv, inv_mul_eq_one]
  exact ⟨fun hy ↦ Aut.ext (h.eq hy), fun hy ↦ hy ▸ h⟩

end Conjugate

end CharZero

end TauCeti.SplitMaximalTorus.RootModel
