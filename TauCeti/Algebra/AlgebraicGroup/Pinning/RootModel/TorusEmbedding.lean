/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel
public import TauCeti.LinearAlgebra.RootSystem.Cocharacter

/-!
# The pinned torus on points

This gives the torus maps used both to compare Galois actions and
to evaluate cocharacters of the dual group in Buzzard–Gee §2.1.
Each coweight gives an algebraic cocharacter over the original base ring.
-/

public section

noncomputable section

namespace TauCeti

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Module.Projective k (Bialgebra.CotangentSpace k H)] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)
  {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra k R] [Algebra k S]

namespace SplitMaximalTorus.RootModel

/-- Read a homomorphism from the character lattice to units as a point of the split torus. -/
def torusPoint : (Multiplicative X →* Rˣ) ≃*
    WithConv (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[k] R) :=
  (AddEquiv.toMultiplicative M.characterEquiv.toAddEquiv).monoidHomCongrLeft.trans
    DiagonalizableGroup.pointsMulEquiv.symm

/-- Evaluate the point on a character in the original split coordinates. -/
theorem eval_torusPoint (t : Multiplicative X →* Rˣ) (x : ULift.{u} (Fin r) →₀ ℤ) :
    DiagonalizableGroup.pointsMulEquiv (M.torusPoint t) (.ofAdd x) =
      t (.ofAdd (M.characterEquiv.symm x)) := by
  rw [torusPoint, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

/-- Inclusion of the maximal torus, in the given character coordinates. -/
def torus : (Multiplicative X →* Rˣ) →* WithConv (H →ₐ[k] R) :=
  T.coordinateMap.hom.mapDomain.comp M.torusPoint.toMonoidHom

/-- Evaluate a point of the split maximal torus on a coordinate function of the group. -/
theorem torus_apply (t : Multiplicative X →* Rˣ) (f : H) :
    (M.torus t).ofConv f = (M.torusPoint t).ofConv (T.coordinateMap.hom f) := by
  rw [torus, MonoidHom.comp_apply, BialgHom.mapDomain_apply_apply, MulEquiv.coe_toMonoidHom]

/-- Distinct characters of the lattice define distinct points of the ambient group. -/
theorem torus_injective : Function.Injective (M.torus (R := R)) :=
  (BialgHom.mapDomain_injective_of_surjective _ T.surjective).comp M.torusPoint.injective

/-- The inclusion is natural in the coefficient ring. -/
theorem torus_map (f : R →ₐ[k] S) (t : Multiplicative X →* Rˣ) :
    f.mapValue (M.torus t) = M.torus ((Units.map f.toMonoidHom).comp t) := by
  change f.mapValue (T.coordinateMap.hom.mapDomain (M.torusPoint t)) =
    T.coordinateMap.hom.mapDomain (M.torusPoint _)
  rw [← BialgHom.mapDomain_mapValue_apply]
  apply congrArg
  apply DiagonalizableGroup.pointsMulEquiv.injective
  rw [DiagonalizableGroup.pointsMulEquiv_mapValue]
  refine MonoidHom.ext fun x ↦ ?_
  exact (congrArg (Units.map f.toMonoidHom) (M.eval_torusPoint t x.toAdd)).trans
    (M.eval_torusPoint ((Units.map f.toMonoidHom).comp t) x.toAdd).symm

/-- The cocharacter as a homomorphism to the ambient group on points. -/
def cocharacterMap (y : Y) : Rˣ →* WithConv (H →ₐ[k] R) :=
  M.torus.comp (P.cocharacterHom y)

/-- On a unit, the ambient cocharacter is obtained by evaluating the lattice pairing
and then including the result in the group. -/
theorem cocharacterMap_apply (y : Y) (u : Rˣ) :
    M.cocharacterMap y u = M.torus (P.cocharacterHom y u) :=
  (rfl)

/-- The cocharacter is the algebraic map from the multiplicative group obtained by pairing
the given coweight with characters of the split torus. -/
def cocharacter (y : Y) : H →ₐc[k] LaurentPolynomial k :=
  T.coordinateMap.hom.cocharacter (M.cocharacterEquiv y).toAddMonoidHom.toMultiplicative

/-- Evaluation of the algebraic cocharacter is the lattice formula on points. -/
theorem pointsHom_cocharacter {A : Type*} [CommRing A] [Algebra k A] (y : Y) (u : Aˣ) :
    Cocharacter.pointsHom A (M.cocharacter y) u = M.cocharacterMap y u := by
  rw [cocharacter, BialgHom.pointsHom_cocharacter, cocharacterMap_apply, torus,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  apply congrArg (BialgHom.mapDomain T.coordinateMap.hom)
  apply DiagonalizableGroup.pointsMulEquiv.injective
  refine MonoidHom.ext fun x ↦ ?_
  rw [DiagonalizableGroup.pointsMulEquiv_cocharPoints, MulEquiv.apply_symm_apply]
  have hu : zpowersHom Aˣ u (Multiplicative.ofAdd 1) = u := zpow_one u
  rw [hu]
  refine (congrArg (u ^ ·) (M.cocharacterEquiv_apply y x.toAdd)).trans ?_
  have h := M.eval_torusPoint (P.cocharacterHom y u) x.toAdd
  rw [RootPairing.cocharacterHom_apply] at h
  exact h.symm

end SplitMaximalTorus.RootModel

end TauCeti
