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

A lift includes the coordinate action, compatibility on the torus,
preservation of the Borel ideal and equivariance of the chosen simple
root vectors. We test the torus condition at the universal point
with values in the group algebra of the character lattice and deduce it
at all points by naturality.
The inverse on functions in the action on points occurs again in
the tangent map.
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
def simpleVector (i : b.support) :
    Module.Dual k (Bialgebra.CotangentSpace k H) :=
  p.rootVector ⟨M.characterEquiv (P.root i), (M.isSimpleRoot_root_iff i).mpr i.property⟩

/-- The vector for a node of the base is the vector in the pinning for its character. -/
theorem simpleVector_eq_rootVector (i : b.support) :
    M.simpleVector i =
      p.rootVector ⟨M.characterEquiv (P.root i), (M.isSimpleRoot_root_iff i).mpr i.property⟩ :=
  (rfl)

/-- A lift of a based action through automorphisms preserving the pinning. -/
@[ext]
structure PinnedAction (M : p.torus.RootModel p.borel b) (a : Q →* b.basedAut) where
  /-- The action by automorphisms of the coordinate Hopf algebra. -/
  coordinate : Q →* CategoryTheory.Aut H
  /-- Compatibility with the based action on the universal point of the torus. -/
  torus_universal : ∀ q : Q,
    let t := (MonoidAlgebra.of k (Multiplicative X)).toHomUnits
    CommHopfAlgCat.pointsAction coordinate _ q (M.torus t) =
      M.torus ((P.weightRepresentation b.basedAut.subtype).toMulAut.dualAction _ (a q) t)
  /-- Every automorphism preserves the chosen Borel subgroup. -/
  borel : ∀ q f, (coordinate q).asIso.hom.hom f ∈ p.borel.toIdeal ↔ f ∈ p.borel.toIdeal
  /-- Each simple root vector is carried to the one indexed by the transformed root. -/
  vectors : ∀ q i, Derivation.dualCotangentMap ((coordinate q)⁻¹).asIso.hom.hom (M.simpleVector i) =
    M.simpleVector (b.basedAutSupportPerm (a q) i)

variable {M} in
/-- The torus embedding is equivariant on points in any algebra. -/
theorem PinnedAction.torus {a : Q →* b.basedAut} (L : M.PinnedAction a)
    (R : Type*) [CommRing R] [Algebra k R] (q : Q) (t : Multiplicative X →* Rˣ) :
    CommHopfAlgCat.pointsAction L.coordinate R q (M.torus t) =
      M.torus ((P.weightRepresentation b.basedAut.subtype).toMulAut.dualAction Rˣ (a q) t) := by
  let z := (MonoidAlgebra.of k (Multiplicative X)).toHomUnits
  let f := DiagonalizableGroup.point (R := k) t
  have hz : (Units.map f.toMonoidHom).comp z = t := by
    refine MonoidHom.ext fun x ↦ Units.ext ?_
    exact DiagonalizableGroup.point_single_one t x
  have h := congrArg f.mapValue (L.torus_universal q)
  rw [CommHopfAlgCat.mapValue_pointsAction, M.torus_map, M.torus_map, hz] at h
  refine h.trans (congrArg M.torus (MonoidHom.ext fun x ↦ ?_))
  rw [MonoidHom.comp_apply, MonoidHom.dualAction_apply, MonoidHom.dualAction_apply, ← hz]
  rfl

/-- Lift a trivial based action by the identity in every component.
For a split dual group use `RootPairing.Base.dualGaloisAction_one`. -/
def trivialLift
    {a : Q →* b.basedAut} (ha : a = 1) : M.PinnedAction a where
  coordinate := 1
  torus_universal q := by
    rw [ha]
    dsimp only
    rw [CommHopfAlgCat.pointsAction_one, one_apply, MulAut.one_apply]
    apply congrArg
    refine MonoidHom.ext fun x ↦ ?_
    rw [MonoidHom.dualAction_apply, Representation.toMulAut_symm_apply,
      RootPairing.weightRepresentation_apply]
    simp
  borel _ _ := Iff.rfl
  vectors q i := by
    change Derivation.dualCotangentMap (BialgHom.id k H) (M.simpleVector i) = _
    simp [ha, Derivation.dualCotangentMap_id]

/-- The trivial lift acts through the identity on the coordinate algebra. -/
@[simp]
theorem trivialLift_coordinate
    {a : Q →* b.basedAut} (ha : a = 1) : (M.trivialLift ha).coordinate = 1 :=
  (rfl)

section Dual

variable {s : ℕ} {d : Pinning k H s} (N : d.torus.RootModel d.borel b.flip) {a : Q →* b.basedAut}

variable {N} in
/-- The action on dual cocharacters is the original action on weights. -/
theorem PinnedAction.cocharacterMap (L : N.PinnedAction (b.dualGaloisAction a))
    {R : Type*} [CommRing R] [Algebra k R] (q : Q) (x : X) (u : Rˣ) :
    CommHopfAlgCat.pointsAction L.coordinate R q (N.cocharacterMap x u) =
      N.cocharacterMap (P.weightRepresentation (b.basedAut.subtype.comp a) q x) u := by
  rw [N.cocharacterMap_apply, N.cocharacterMap_apply, L.torus,
    RootPairing.weightRepresentation_apply]
  refine congrArg N.torus ?_
  refine Eq.trans ?_ (P.dualAction_cocharacterHom b.basedAut.subtype (a q) x u)
  refine MonoidHom.ext fun y ↦ ?_
  simp only [MonoidHom.dualAction_apply, Representation.toMulAut_symm_apply,
    RootPairing.weightRepresentation_apply, RootPairing.dualGaloisRepresentation_apply,
    RootPairing.Base.dualGaloisAction_apply, RootPairing.dualGaloisAction_apply,
    ← map_inv, Subgroup.subtype_apply, RootPairing.Base.coe_basedAutFlip_apply]

end Dual

end TauCeti.SplitMaximalTorus.RootModel
