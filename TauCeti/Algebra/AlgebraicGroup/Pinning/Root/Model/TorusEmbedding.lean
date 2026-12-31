/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.LinearAlgebra.RootSystem.Cocharacter

/-!
# The pinned torus on points

This gives the torus maps used both to compare Galois actions and
to evaluate cocharacters of the dual group in Buzzard–Gee §2.1.
Each coweight gives an algebraic cocharacter over the original base ring.
The torus embedding is compatible with transport of the root model along an
isomorphism of based root data (`SplitMaximalTorus.RootModel.map_torusPoints`).

A homomorphism of the weight lattices of two root models gives a homomorphism of their tori
(`TauCeti.SplitMaximalTorus.RootModel.torusHom`).

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
-/

public section

noncomputable section

open CategoryTheory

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
def torusPointsMulEquiv : (Multiplicative X →* Rˣ) ≃*
    WithConv (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[k] R) :=
  (AddEquiv.toMultiplicative M.characterEquiv.toAddEquiv).monoidHomCongrLeft.trans
    DiagonalizableGroup.pointsMulEquiv.symm

/-- Evaluate the point on a character in the original split coordinates. -/
theorem pointsMulEquiv_torusPointsMulEquiv (t : Multiplicative X →* Rˣ)
    (x : ULift.{u} (Fin r) →₀ ℤ) :
    DiagonalizableGroup.pointsMulEquiv (M.torusPointsMulEquiv t) (.ofAdd x) =
      t (.ofAdd (M.characterEquiv.symm x)) := by
  rw [torusPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    MulEquiv.monoidHomCongrLeft_apply, MonoidHom.comp_apply]
  -- The inverse multiplicative equivalence applies the inverse lattice map under `ofAdd`.
  rfl

/-- The value of the point of `t` on a character in the split coordinates. -/
@[simp]
theorem torusPointsMulEquiv_apply_single (t : Multiplicative X →* Rˣ)
    (x : ULift.{u} (Fin r) →₀ ℤ) :
    (M.torusPointsMulEquiv (k := k) t).ofConv (MonoidAlgebra.single (.ofAdd x) 1) =
      t (.ofAdd (M.characterEquiv.symm x)) := by
  rw [← DiagonalizableGroup.charOfPoint_apply_coe, ← DiagonalizableGroup.pointsMulEquiv_apply,
    pointsMulEquiv_torusPointsMulEquiv]

/-- The point of the torus with the weights as coordinates is injective on functions. -/
theorem torusPointsMulEquiv_universal_injective :
    Function.Injective (M.torusPointsMulEquiv (k := k)
      (MonoidAlgebra.of k (Multiplicative X)).toHomUnits).ofConv := by
  let φ := AddEquiv.toMultiplicative M.characterEquiv.symm.toAddEquiv
  suffices h : (M.torusPointsMulEquiv (k := k)
      (MonoidAlgebra.of k (Multiplicative X)).toHomUnits).ofConv =
        (MonoidAlgebra.domCongr k k φ).toAlgHom by
    rw [h]
    exact (MonoidAlgebra.domCongr k k φ).injective
  refine MonoidAlgebra.algHom_ext (fun χ ↦ ?_) (Subsingleton.elim _ _)
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective χ
  simp [φ]

/-- Inclusion of the maximal torus, in the given character coordinates. -/
def torusPoints : (Multiplicative X →* Rˣ) →* WithConv (H →ₐ[k] R) :=
  T.coordinateMap.hom.mapDomain.comp M.torusPointsMulEquiv.toMonoidHom

/-- Evaluate a point of the split maximal torus on a coordinate function of the group. -/
@[simp]
theorem torusPoints_apply (t : Multiplicative X →* Rˣ) (f : H) :
    (M.torusPoints t).ofConv f = (M.torusPointsMulEquiv t).ofConv (T.coordinateMap.hom f) := by
  rw [torusPoints, MonoidHom.comp_apply, BialgHom.mapDomain_apply_apply, MulEquiv.coe_toMonoidHom]

/-- The points of the maximal torus, in the coordinates of the root datum, are its points in the
original split coordinates. -/
theorem range_torusPoints :
    (M.torusPoints (R := R)).range = (T.coordinateMap.hom.mapDomain (A := R)).range := by
  rw [torusPoints, MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr M.torusPointsMulEquiv.surjective, ← MonoidHom.range_eq_map]

/-- The inclusion of the maximal torus is injective on `R`-points. Distinct homomorphisms
from the character lattice to `Rˣ` give distinct points of the ambient group. -/
theorem torusPoints_injective : Function.Injective (M.torusPoints (R := R)) :=
  (BialgHom.mapDomain_injective_of_surjective _ T.surjective).comp M.torusPointsMulEquiv.injective

/-- The inclusion is natural in the coefficient ring. -/
theorem mapValue_torusPoints (f : R →ₐ[k] S) (t : Multiplicative X →* Rˣ) :
    f.mapValue (M.torusPoints t) = M.torusPoints ((Units.map f.toMonoidHom).comp t) := by
  simp only [torusPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← BialgHom.mapDomain_mapValue_apply]
  apply congrArg
  rw [AlgHom.mapValue_apply]
  -- In split coordinates the character is t precomposed with the inverse lattice map.
  exact congrArg WithConv.toConv (DiagonalizableGroup.comp_point f
    (t.comp (AddEquiv.toMultiplicative M.characterEquiv.toAddEquiv).symm.toMonoidHom))

/-- The torus embedding of the model transported along `e : P ≃ Q` sends a homomorphism on the
weights of `Q` to the point of its composite with the map of weights of `e`. -/
@[simp]
theorem map_torusPoints {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {Q : RootDatum ι' X' Y'} (e : P.Equiv Q) {c : Q.Base} (h : b.map e = c)
    (t : Multiplicative X' →* Rˣ) :
    (M.map e h).torusPoints t =
      M.torusPoints (t.comp e.weightEquiv.toAddMonoidHom.toMultiplicative) := by
  have ht : (M.map e h).torusPointsMulEquiv t =
      M.torusPointsMulEquiv (t.comp e.weightEquiv.toAddMonoidHom.toMultiplicative) := by
    apply DiagonalizableGroup.pointsMulEquiv.injective
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [pointsMulEquiv_torusPointsMulEquiv, pointsMulEquiv_torusPointsMulEquiv, map_characterEquiv]
    simp only [LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
      MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap]
  ext f
  rw [torusPoints_apply, torusPoints_apply, ht]

/-- The cocharacter as a homomorphism to the ambient group on points. -/
def cocharacterPoints (y : Y) : Rˣ →* WithConv (H →ₐ[k] R) :=
  M.torusPoints.comp (P.cocharacterHom y)

/-- On a unit, the ambient cocharacter is obtained by evaluating the lattice pairing
and then including the result in the group. -/
theorem cocharacterPoints_apply (y : Y) (u : Rˣ) :
    M.cocharacterPoints y u = M.torusPoints (P.cocharacterHom y u) :=
  (rfl)

/-- The cocharacter is the algebraic map from the multiplicative group obtained by pairing
the given coweight with characters of the split torus. -/
def cocharacter (y : Y) : H →ₐc[k] LaurentPolynomial k :=
  T.coordinateMap.hom.cocharacter (M.cocharacterEquiv y).toAddMonoidHom.toMultiplicative

/-- Express the cocharacter using the torus inclusion and its lattice functional. -/
theorem cocharacter_def (y : Y) :
    M.cocharacter y =
      T.coordinateMap.hom.cocharacter (M.cocharacterEquiv y).toAddMonoidHom.toMultiplicative :=
  (rfl)

/-- The pairing of a weight and a coweight, viewed as a character and a cocharacter of the split
torus, is the pairing of the root datum. -/
-- The priority is high because `SplitTorus.pairing_eq_dotPairing` also matches and would expand the
-- pairing in coordinates.
@[simp high]
theorem pairing_characterEquiv_cocharacterEquiv (x : X) (y : Y) :
    DiagonalizableGroup.pairing (.ofAdd (M.characterEquiv x))
      (M.cocharacterEquiv y).toAddMonoidHom.toMultiplicative = P.toLinearMap x y := by
  rw [DiagonalizableGroup.pairing_def]
  simp [M.cocharacterEquiv_apply]

/-- Evaluation of the algebraic cocharacter is the lattice formula on points. -/
@[simp]
theorem pointsHom_cocharacter {A : Type*} [CommRing A] [Algebra k A] (y : Y) (u : Aˣ) :
    Cocharacter.pointsHom A (M.cocharacter y) u = M.cocharacterPoints y u := by
  rw [cocharacter_def, BialgHom.pointsHom_cocharacter, cocharacterPoints_apply,
    torusPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  apply congrArg (BialgHom.mapDomain T.coordinateMap.hom)
  apply DiagonalizableGroup.pointsMulEquiv.injective
  refine MonoidHom.ext fun x ↦ ?_
  rw [DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom,
    DiagonalizableGroup.pairing_def, AddMonoidHom.toMultiplicative_apply_apply,
    toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, M.cocharacterEquiv_apply]
  have h := M.pointsMulEquiv_torusPointsMulEquiv (P.cocharacterHom y u) x.toAdd
  rw [RootPairing.cocharacterHom_apply] at h
  -- The tags `ofAdd` and `toAdd` cancel on the split character and its lattice coordinate.
  exact h.symm

section TorusHom

variable {ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup X'']
  [AddCommGroup Y''] {P' : RootDatum ι' X' Y'} {P'' : RootDatum ι'' X'' Y''} {b' : P'.Base}
  {b'' : P''.Base} {H' H'' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H']
  [Algebra.FiniteType k H''] [Module.Projective k (Bialgebra.CotangentSpace k H')]
  [Module.Projective k (Bialgebra.CotangentSpace k H'')] {r' r'' : ℕ}
  {T' : SplitMaximalTorus k H' r'} {T'' : SplitMaximalTorus k H'' r''} {B' : HopfIdeal k H'}
  {B'' : HopfIdeal k H''} (M' : T'.RootModel B' b') (M'' : T''.RootModel B'' b'')

/-- **The homomorphism of tori given by a homomorphism of weight lattices.** For root models `M` and
`M'` on tori `T` and `T'`, a homomorphism `p : X → X'` of the weight lattices gives a homomorphism
`T' → T`. This is its map of coordinate rings, which sends the character of a weight `x` to the
character of `p x`. -/
def torusHom (p : X →ₗ[ℤ] X') :
    (DiagonalizableGroup.coordinateRing k (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj ⟶
      (DiagonalizableGroup.coordinateRing k (SplitTorus.characterGroup (ULift.{u} (Fin r')))).obj :=
  _root_.CommHopfAlgCat.ofHom <| MonoidAlgebra.mapDomainBialgHom k (M'.characterEquiv.toLinearMap ∘ₗ
    p ∘ₗ M.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative

/-- The homomorphism of tori given by `p` is the map of group algebras given by the homomorphism of
character lattices. -/
-- Not a `simp` lemma: it would rewrite the left side of `hom_torusHom_single`.
theorem hom_torusHom (p : X →ₗ[ℤ] X') : (M.torusHom M' p).hom =
    MonoidAlgebra.mapDomainBialgHom k (M'.characterEquiv.toLinearMap ∘ₗ
      p ∘ₗ M.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative :=
  (rfl)

/-- The homomorphism of tori given by `p` sends the character of a weight to the character of its
image under `p`. -/
@[simp]
theorem hom_torusHom_single (p : X →ₗ[ℤ] X') (x : ULift.{u} (Fin r) →₀ ℤ) (a : k) :
    (M.torusHom M' p).hom (MonoidAlgebra.single (.ofAdd x) a) =
      MonoidAlgebra.single (.ofAdd (M'.characterEquiv (p (M.characterEquiv.symm x)))) a := by
  rw [hom_torusHom]
  exact MonoidAlgebra.mapDomainBialgHom_single ..

/-- The identity of the weight lattice gives the identity of the torus. -/
@[simp]
theorem torusHom_id : M.torusHom M .id = 𝟙 _ := by
  have h : (M.characterEquiv.toLinearMap ∘ₗ .id ∘ₗ
      M.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative = .id _ := by
    ext
    simp
  refine _root_.CommHopfAlgCat.hom_ext ?_
  rw [hom_torusHom, h]
  -- The identity morphism is `BialgHom.id` by definition: `CommHopfAlgCat.hom_id` is stated only
  -- for its coercion to an algebra homomorphism.
  exact MonoidAlgebra.mapDomainBialgHom_id

/-- The homomorphisms of tori compose. -/
@[reassoc (attr := simp)]
theorem torusHom_comp_torusHom (p : X →ₗ[ℤ] X') (p' : X' →ₗ[ℤ] X'') :
    M.torusHom M' p ≫ M'.torusHom M'' p' = M.torusHom M'' (p' ∘ₗ p) := by
  refine _root_.CommHopfAlgCat.hom_ext ?_
  rw [_root_.CommHopfAlgCat.hom_comp, hom_torusHom, hom_torusHom, hom_torusHom,
    ← MonoidAlgebra.mapDomainBialgHom_comp]
  congr 1
  ext
  simp

/-- An isomorphism of weight lattices gives the isomorphism of tori with the corresponding map of
characters. -/
theorem torusHom_linearEquiv (e : X ≃ₗ[ℤ] X') : M.torusHom M' e.toLinearMap =
    (SplitTorus.characterCoordinateRingIso k
      ((M.characterEquiv.symm.trans e).trans M'.characterEquiv).toAddEquiv).hom := by
  have h : (M'.characterEquiv.toLinearMap ∘ₗ e.toLinearMap ∘ₗ
      M.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative =
        (AddEquiv.toMultiplicative
          ((M.characterEquiv.symm.trans e).trans M'.characterEquiv).toAddEquiv).toMonoidHom := by
    ext
    simp
  refine _root_.CommHopfAlgCat.hom_ext ?_
  rw [hom_torusHom, h, SplitTorus.hom_characterCoordinateRingIso_hom,
    MonoidAlgebra.domCongrBialgEquiv_toBialgHom]

end TorusHom

end SplitMaximalTorus.RootModel

end TauCeti
