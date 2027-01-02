/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding
public import TauCeti.Algebra.Group.Action.End
public import TauCeti.LinearAlgebra.RootSystem.DualAction.Based
public import TauCeti.RepresentationTheory.ToMultiplicative
import TauCeti.LinearAlgebra.RootSystem.DualAction.Cocharacter

/-!
# Lifting a based action to the pinned group

A lift of the dual based action to the pinned dual group recovers the original
action on the weight lattice. More precisely, `PinnedAction.pointsAction_cocharacterPoints`
computes this action on the points of every cocharacter of the dual torus.
For an arbitrary root model, `PinnedAction.pointsAction_cocharacterPoints_eq_coweightEquiv_symm` and
`PinnedAction.cocharacter_comp_coordinate` express the action on cocharacters by the based action.
For the dual torus, `PinnedAction.cocharacter_comp_coordinate_dualGaloisAction` is the form of the
latter with the original action on weights.
In coordinates, `PinnedAction.coordinateMap_comp_coordinate` and
`PinnedAction.coordinateMap_comp_coordinate_inv` describe the restriction of a lift to the torus.
For a trivial based action, `trivialLift` supplies the identity lift.
An isomorphism of based root data transports a lift, without changing the action
on the group (`PinnedAction.map`).
A lift restricts along homomorphisms of the acting monoid (`PinnedAction.comp`).

A lift preserves the Borel, the torus and the chosen simple root vectors.
It suffices to check the torus formula at the universal point because every
point is obtained by a change of coefficients. The action of `q` on points
and on root vectors uses the inverse of the coordinate automorphism of `q`.
This explains the inverse in `dualCotangentMap_simpleRootVector`.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1.
-/

public section

noncomputable section

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} (M : p.torus.RootModel p.borel b)
  {Q : Type*} [Monoid Q]

/-- The simple root vector in the chosen indexing of the root datum. -/
def simpleRootVector (i : b.support) :
    Module.Dual k (Bialgebra.CotangentSpace k H) :=
  p.rootVector ⟨M.characterEquiv (P.root i), (M.isSimpleRoot_root_iff i).mpr i.property⟩

/-- The vector for a node of the base is the vector in the pinning for its character. -/
theorem simpleRootVector_eq_rootVector (i : b.support) :
    M.simpleRootVector i =
      p.rootVector ⟨M.characterEquiv (P.root i), (M.isSimpleRoot_root_iff i).mpr i.property⟩ :=
  (rfl)

/-- The simple root vector of a node lies in the root space of its root. -/
@[simp↓]
theorem simpleRootVector_mem (i : b.support) :
    M.simpleRootVector i ∈ Derivation.adjointWeightSpace p.torus.coordinateMap.hom
      (Multiplicative.ofAdd (M.characterEquiv (P.root i))) := by
  rw [simpleRootVector_eq_rootVector]
  exact p.rootVector_mem ⟨M.characterEquiv (P.root i), (M.isSimpleRoot_root_iff i).mpr i.property⟩

/-- The simple root vectors are nonzero. -/
@[simp]
theorem simpleRootVector_ne_zero (i : b.support) : M.simpleRootVector i ≠ 0 := by
  rw [simpleRootVector_eq_rootVector]
  exact p.rootVector_ne_zero _

/-- A lift of a based action through automorphisms preserving the pinning. -/
@[ext]
structure PinnedAction (M : p.torus.RootModel p.borel b) (a : Q →* b.basedAut) where
  /-- The action by automorphisms of the coordinate Hopf algebra. -/
  coordinate : Q →* CategoryTheory.Aut H
  /-- Compatibility with the based action on the universal point of the torus. -/
  pointsAction_torusPoints_universal : ∀ q : Q,
    let t := (MonoidAlgebra.of k (Multiplicative X)).toHomUnits
    CommHopfAlgCat.pointsAction coordinate _ q (M.torusPoints t) =
      M.torusPoints ((P.weightRepresentation b.basedAut.subtype).toMulAut.dualAction _ (a q) t)
  /-- Every automorphism preserves the chosen Borel subgroup. -/
  coordinate_mem_borel_iff : ∀ q f,
    (coordinate q).asIso.hom.hom f ∈ p.borel ↔ f ∈ p.borel
  /-- Each simple root vector is carried to the one indexed by the transformed root. -/
  dualCotangentMap_simpleRootVector : ∀ q i,
    Derivation.dualCotangentMap (coordinate q).asIso.inv.hom (M.simpleRootVector i) =
      M.simpleRootVector (b.basedAutSupportPerm (a q) i)

attribute [simp] PinnedAction.coordinate_mem_borel_iff
  PinnedAction.dualCotangentMap_simpleRootVector

variable {M} in
/-- The torus embedding is equivariant on points in any algebra. -/
@[simp]
theorem PinnedAction.pointsAction_torusPoints {a : Q →* b.basedAut}
    (L : M.PinnedAction a)
    (R : Type*) [CommRing R] [Algebra k R] (q : Q) (t : Multiplicative X →* Rˣ) :
    CommHopfAlgCat.pointsAction L.coordinate R q (M.torusPoints t) =
      M.torusPoints
        ((P.weightRepresentation b.basedAut.subtype).toMulAut.dualAction Rˣ (a q) t) := by
  let z := (MonoidAlgebra.of k (Multiplicative X)).toHomUnits
  let f := DiagonalizableGroup.point (R := k) t
  -- Evaluating the universal character at the point of t reads off its character.
  have hz : (Units.map f.toMonoidHom).comp z = t :=
    DiagonalizableGroup.charOfPoint_point (R := k) t
  have h := congrArg f.mapValue (L.pointsAction_torusPoints_universal q)
  rw [CommHopfAlgCat.mapValue_pointsAction, M.mapValue_torusPoints,
    M.mapValue_torusPoints, hz] at h
  refine h.trans (congrArg M.torusPoints (MonoidHom.ext fun x ↦ ?_))
  rw [MonoidHom.comp_apply, MonoidHom.dualAction_apply, MonoidHom.dualAction_apply, ← hz,
    MonoidHom.comp_apply]

variable {M} in
/-- **Restriction of a pinned action** along a homomorphism `f`, for example from the Weil group to
the Galois group. It lifts the restricted based action. -/
def PinnedAction.comp {a : Q →* b.basedAut} (L : M.PinnedAction a) {Q' : Type*} [Monoid Q']
    (f : Q' →* Q) : M.PinnedAction (a.comp f) where
  coordinate := L.coordinate.comp f
  pointsAction_torusPoints_universal q := by
    dsimp only
    rw [CommHopfAlgCat.pointsAction_comp, MonoidHom.comp_apply, MonoidHom.comp_apply,
      L.pointsAction_torusPoints]
  coordinate_mem_borel_iff q := L.coordinate_mem_borel_iff (f q)
  dualCotangentMap_simpleRootVector q := L.dualCotangentMap_simpleRootVector (f q)

variable {M} in
/-- The restricted action acts on the coordinate algebra through `f`. -/
@[simp]
theorem PinnedAction.comp_coordinate {a : Q →* b.basedAut} (L : M.PinnedAction a) {Q' : Type*}
    [Monoid Q'] (f : Q' →* Q) : (L.comp f).coordinate = L.coordinate.comp f :=
  (rfl)

variable {M} in
/-- A lift moves the points of a cocharacter of the torus by the inverse of the coweight action. -/
-- Not `@[simp]`: for the dual group, `PinnedAction.pointsAction_cocharacterPoints` below gives the
-- action on weights instead.
theorem PinnedAction.pointsAction_cocharacterPoints_eq_coweightEquiv_symm {a : Q →* b.basedAut}
    (L : M.PinnedAction a) {R : Type*} [CommRing R] [Algebra k R] (q : Q) (y : Y) (u : Rˣ) :
    CommHopfAlgCat.pointsAction L.coordinate R q (M.cocharacterPoints y u) =
      M.cocharacterPoints ((a q : P.Aut).coweightEquiv.symm y) u := by
  rw [M.cocharacterPoints_apply, M.cocharacterPoints_apply, L.pointsAction_torusPoints]
  -- A coweight of `P` is a weight of `P.flip`, and the double flip of `P` is `P` by definition.
  have h := P.flip.dualAction_cocharacterHom (RootPairing.dualGaloisAction b.basedAut.subtype)
    (a q) y u
  rw [← RootPairing.weightRepresentation_dualGaloisAction,
    RootPairing.dualGaloisAction_dualGaloisAction, RootPairing.dualGaloisAction_apply,
    RootPairing.Equiv.autFlip_smul_coweight] at h
  exact congrArg M.torusPoints h

open TauCeti.Cocharacter in
variable {M} in
/-- A lift of a based action moves the cocharacters of the torus by the action on coweights. -/
@[simp]
theorem PinnedAction.cocharacter_comp_coordinate {a : Q →* b.basedAut} (L : M.PinnedAction a)
    (q : Q) (y : Y) :
    (M.cocharacter y).comp (L.coordinate q).asIso.hom.hom =
      M.cocharacter ((a q : P.Aut).coweightEquiv y) := by
  -- Compare the images of the generic unit of `k[T, T⁻¹]`.
  refine genericPoint_injective ?_
  have h := L.pointsAction_cocharacterPoints_eq_coweightEquiv_symm q
    ((a q : P.Aut).coweightEquiv y) (LaurentPolynomial.genericUnit k)
  rw [LinearEquiv.symm_apply_apply, ← pointsHom_cocharacter, ← pointsHom_cocharacter,
    ← genericPoint_eq_pointsHom, ← genericPoint_eq_pointsHom, ← MulEquiv.eq_symm_apply] at h
  rw [h]
  ext x
  simp [BialgHom.genericPoint_self]

variable {M} in
/-- **The automorphism by which `q` acts restricts to the torus as the based action.** The action on
points is composition with the inverse of the coordinate automorphism of `q`, and this acts on the
characters of the torus through the inverse of `a q`. -/
theorem PinnedAction.coordinateMap_comp_coordinate_inv {a : Q →* b.basedAut}
    (L : M.PinnedAction a) (q : Q) :
    p.torus.coordinateMap.hom.comp ((L.coordinate q)⁻¹).asIso.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom k
        (M.characterAut (a q : P.Aut)⁻¹).toMonoidHom).comp p.torus.coordinateMap.hom := by
  -- Compare the two sides on the universal point `t` of the torus.
  let t := M.torusPointsMulEquiv.symm (.toConv (AlgHom.id k _))
  have ht (x : X) : (t (.ofAdd x)).val =
      MonoidAlgebra.single (Multiplicative.ofAdd (M.characterEquiv x)) 1 := by
    have h := M.pointsMulEquiv_torusPointsMulEquiv t (M.characterEquiv x)
    rw [MulEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at h
    rw [← h]
    simp
  have hs : (M.torusPointsMulEquiv ((P.weightRepresentation b.basedAut.subtype).toMulAut.dualAction
      _ (a q) t)).ofConv = (MonoidAlgebra.mapDomainBialgHom k
        (M.characterAut (a q : P.Aut)⁻¹).toMonoidHom : _ →ₐ[k] _) := by
    refine MonoidAlgebra.algHom_ext (fun x ↦ ?_) (by ext)
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    simp [ht, -Multiplicative.ofAdd_smul]
  refine BialgHom.ext fun h ↦ ?_
  have := congr(($(L.pointsAction_torusPoints _ q t)).ofConv h)
  rw [CommHopfAlgCat.pointsAction_apply_apply, M.torusPoints_apply, M.torusPoints_apply, hs,
    MulEquiv.apply_symm_apply] at this
  simpa only [BialgHom.comp_apply, WithConv.ofConv_toConv, AlgHom.id_apply,
    BialgHom.coe_toAlgHom] using this

variable {M} in
/-- **The coordinate automorphism of `q` restricts to the torus as the based action of `q`.** This
is the inverse of `PinnedAction.coordinateMap_comp_coordinate_inv`. -/
theorem PinnedAction.coordinateMap_comp_coordinate {a : Q →* b.basedAut}
    (L : M.PinnedAction a) (q : Q) :
    p.torus.coordinateMap.hom.comp (L.coordinate q).asIso.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom k (M.characterAut (a q : P.Aut)).toMonoidHom).comp
        p.torus.coordinateMap.hom := by
  have hinv : (MonoidAlgebra.mapDomainBialgHom k (M.characterAut (a q : P.Aut)).toMonoidHom).comp
      (MonoidAlgebra.mapDomainBialgHom k (M.characterAut (a q : P.Aut)⁻¹).toMonoidHom) =
        .id k _ := by
    rw [← MonoidAlgebra.mapDomainBialgHom_comp, ← MonoidAlgebra.mapDomainBialgHom_id]
    exact congrArg _ (MonoidHom.ext fun x ↦ by simp)
  refine BialgHom.ext fun x ↦ ?_
  have h := DFunLike.congr_fun (L.coordinateMap_comp_coordinate_inv q)
    ((L.coordinate q).asIso.hom.hom x)
  have hx : ((L.coordinate q)⁻¹).asIso.hom.hom ((L.coordinate q).asIso.hom.hom x) = x :=
    (L.coordinate q).asIso.hom_inv_id_apply x
  rw [BialgHom.comp_apply, hx, BialgHom.comp_apply] at h
  have hinv' := DFunLike.congr_fun hinv
    (p.torus.coordinateMap.hom ((L.coordinate q).asIso.hom.hom x))
  rw [BialgHom.comp_apply, BialgHom.id_apply] at hinv'
  rw [BialgHom.comp_apply, BialgHom.comp_apply, h, hinv']

/-- Lift a trivial based action by the identity in every component.
If the original based action is trivial, as for a split original group,
use `RootPairing.Base.dualGaloisAction_one` to obtain the trivial dual action. -/
def trivialLift
    {a : Q →* b.basedAut} (ha : a = 1) : M.PinnedAction a where
  coordinate := 1
  pointsAction_torusPoints_universal q := by
    rw [ha]
    dsimp only
    rw [CommHopfAlgCat.pointsAction_one, one_apply, MulAut.one_apply, one_apply, map_one,
      MulAut.one_apply]
  coordinate_mem_borel_iff _ _ := by
    simp only [one_apply, CategoryTheory.Aut.one_asIso, CategoryTheory.Iso.refl_hom,
      CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.id_apply]
  dualCotangentMap_simpleRootVector q i := by
    rw [one_apply, CategoryTheory.Aut.one_asIso, CategoryTheory.Iso.refl_inv,
      CommHopfAlgCat.hom_id_eq_bialgHom_id, Derivation.dualCotangentMap_id]
    simp [ha]

/-- The trivial lift acts through the identity on the coordinate algebra. -/
@[simp]
theorem trivialLift_coordinate
    {a : Q →* b.basedAut} (ha : a = 1) : (M.trivialLift ha).coordinate = 1 :=
  (rfl)

section Map

variable {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] {P' : RootDatum ι' X' Y'}
  {c : P'.Base}

/-- The simple root vectors of a transported model are those of the original model. -/
theorem map_simpleRootVector (e : P.Equiv P') (h : b.map e = c) (i : b.support) (j : c.support)
    (hij : e.indexEquiv i = j) :
    (M.map e h).simpleRootVector j = M.simpleRootVector i := by
  rw [simpleRootVector_eq_rootVector, simpleRootVector_eq_rootVector]
  congr 2
  rw [map_characterEquiv, LinearEquiv.trans_apply, ← hij,
    RootPairing.Equiv.weightEquiv_symm_root]

variable {M} in
/-- **Transport of a pinned action along an isomorphism of based root data.** An action on a pinned
group that lifts the based action `a` for a root model also lifts the transported action for the
transported root model `N`. The action on the group does not change. -/
def PinnedAction.map {a : Q →* b.basedAut} (L : M.PinnedAction a) (e : P.Equiv P')
    (h : b.map e = c) {N : p.torus.RootModel p.borel c} (hN : M.map e h = N) {a' : Q →* c.basedAut}
    (ha : ∀ q, (a' q : P'.Aut) = e.autCongr (a q : P.Aut)) : N.PinnedAction a' where
  coordinate := L.coordinate
  pointsAction_torusPoints_universal q := by
    subst hN
    dsimp only
    rw [map_torusPoints, L.pointsAction_torusPoints, map_torusPoints]
    refine congrArg M.torusPoints (MonoidHom.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    -- Both sides evaluate the universal character on weights, where `e` intertwines the actions.
    have hx : ((a' q)⁻¹ : P'.Aut) • e.weightEquiv x =
        e.weightEquiv (((a q)⁻¹ : P.Aut) • x) := by
      rw [ha, ← map_inv, RootPairing.Equiv.autCongr_smul]
    simp only [MonoidHom.comp_apply, RootPairing.dualAction_weightRepresentation_apply,
      AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, Subgroup.subtype_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap, hx]
  coordinate_mem_borel_iff := L.coordinate_mem_borel_iff
  dualCotangentMap_simpleRootVector q j := by
    subst hN
    obtain ⟨i, hi⟩ : ∃ i : b.support, e.indexEquiv i = j := by
      classical
      subst h
      obtain ⟨i, rfl⟩ := (b.supportMapEquiv e).surjective j
      exact ⟨i, (b.supportMapEquiv_apply_coe e i).symm⟩
    rw [M.map_simpleRootVector e h i j hi, L.dualCotangentMap_simpleRootVector]
    refine (M.map_simpleRootVector e h _ _ ?_).symm
    rw [RootPairing.Base.coe_basedAutSupportPerm_apply,
      RootPairing.Base.coe_basedAutSupportPerm_apply, ha, ← hi,
      RootPairing.Equiv.indexEquiv_autCongr_apply, _root_.Equiv.symm_apply_apply]

variable {M} in
/-- Transport along an isomorphism of based root data does not change the action on the group. -/
@[simp]
theorem PinnedAction.map_coordinate {a : Q →* b.basedAut} (L : M.PinnedAction a) (e : P.Equiv P')
    (h : b.map e = c) {N : p.torus.RootModel p.borel c} (hN : M.map e h = N) {a' : Q →* c.basedAut}
    (ha : ∀ q, (a' q : P'.Aut) = e.autCongr (a q : P.Aut)) :
    (L.map e h hN ha).coordinate = L.coordinate :=
  (rfl)

end Map

section Dual

variable {s : ℕ} {d : Pinning k H s} (N : d.torus.RootModel d.borel b.flip) {a : Q →* b.basedAut}

variable {N} in
/-- The action on dual cocharacters is the original action on weights. -/
@[simp]
theorem PinnedAction.pointsAction_cocharacterPoints
    (L : N.PinnedAction (b.dualGaloisAction a))
    {R : Type*} [CommRing R] [Algebra k R] (q : Q) (x : X) (u : Rˣ) :
    CommHopfAlgCat.pointsAction L.coordinate R q (N.cocharacterPoints x u) =
      N.cocharacterPoints (P.weightRepresentation (b.basedAut.subtype.comp a) q x) u := by
  rw [L.pointsAction_cocharacterPoints_eq_coweightEquiv_symm]
  simp [RootPairing.Equiv.coweightEquiv_autFlip, ← RootPairing.Equiv.weightHom_apply_eq_smul]

variable {N} in
/-- The action on dual cocharacters in coordinates is the inverse of the original action on weights:
composing the cocharacter of a weight `x` with `L.coordinate q` gives the cocharacter of
`(a q)⁻¹ • x`. -/
-- Not `@[simp]`: `PinnedAction.cocharacter_comp_coordinate` simplifies the left-hand side.
theorem PinnedAction.cocharacter_comp_coordinate_dualGaloisAction
    (L : N.PinnedAction (b.dualGaloisAction a)) (q : Q) (x : X) :
    (N.cocharacter x).comp (L.coordinate q).asIso.hom.hom =
      N.cocharacter ((a q : P.Aut)⁻¹ • x) := by
  rw [L.cocharacter_comp_coordinate]
  simp [RootPairing.Equiv.coweightEquiv_autFlip, ← RootPairing.Equiv.weightHom_apply_eq_smul]

end Dual

end TauCeti.SplitMaximalTorus.RootModel
