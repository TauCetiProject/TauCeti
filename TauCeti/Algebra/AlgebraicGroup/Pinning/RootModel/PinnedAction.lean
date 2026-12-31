/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.TorusEmbedding
public import TauCeti.Algebra.Group.Action.End
public import TauCeti.LinearAlgebra.RootSystem.DualAction.Based
public import TauCeti.RepresentationTheory.ToMultiplicative
import TauCeti.LinearAlgebra.RootSystem.DualAction.Cocharacter

/-!
# Lifting a based action to the pinned group

A lift of the dual based action to the pinned dual group recovers the original
action on the weight lattice. More precisely, `PinnedAction.pointsAction_cocharacterPoints`
computes this action on the points of every cocharacter of the dual torus.
In coordinates, `PinnedAction.coordinateMap_comp_coordinate_inv` describes the restriction
of a lift to the torus.
For a trivial based action, `trivialLift` supplies the identity lift.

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
    have h := M.pointsMulEquiv_torusPointsMulEquiv
      ((P.weightRepresentation b.basedAut.subtype).toMulAut.dualAction _ (a q) t) x
    rw [MonoidHom.dualAction_apply, Units.ext_iff] at h
    simpa [ht] using h
  refine BialgHom.ext fun h ↦ ?_
  have := congr(($(L.pointsAction_torusPoints _ q t)).ofConv h)
  rw [CommHopfAlgCat.pointsAction_apply_apply, M.torusPoints_apply, M.torusPoints_apply, hs,
    MulEquiv.apply_symm_apply] at this
  simpa only [BialgHom.comp_apply, WithConv.ofConv_toConv, AlgHom.id_apply,
    BialgHom.coe_toAlgHom] using this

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
  rw [N.cocharacterPoints_apply, N.cocharacterPoints_apply,
    L.pointsAction_torusPoints, RootPairing.weightRepresentation_apply]
  refine congrArg N.torusPoints ?_
  refine Eq.trans ?_ (P.dualAction_cocharacterHom b.basedAut.subtype (a q) x u)
  refine MonoidHom.ext fun y ↦ ?_
  simp only [MonoidHom.dualAction_apply, Representation.toMulAut_symm_apply,
    RootPairing.weightRepresentation_apply, RootPairing.dualGaloisRepresentation_apply,
    RootPairing.Base.dualGaloisAction_apply, RootPairing.dualGaloisAction_apply,
    ← map_inv, Subgroup.subtype_apply, RootPairing.Base.coe_basedAutFlip_apply]

end Dual

end TauCeti.SplitMaximalTorus.RootModel
