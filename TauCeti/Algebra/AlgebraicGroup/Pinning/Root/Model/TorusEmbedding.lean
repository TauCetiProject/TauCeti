/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.LinearAlgebra.RootSystem.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# The pinned torus on points

This gives the torus maps used both to compare Galois actions and
to evaluate cocharacters of the dual group in Buzzard–Gee §2.1.
Each coweight gives an algebraic cocharacter over the original base ring, and distinct coweights
give distinct cocharacters (`SplitMaximalTorus.RootModel.cocharacter_injective`).
The torus embedding is compatible with transport of the root model along an
isomorphism of based root data (`TauCeti.SplitMaximalTorus.RootModel.map_torusPoints`).
Points of the torus in one orbit of the Weyl group are conjugate in the group
(`TauCeti.SplitMaximalTorus.RootModel.isConj_torusPoints_of_weylGroup`).

A sublattice `S` of the weight lattice `X` cuts out the closed subgroup `D(X ⧸ S)` of the torus on
which the characters in `S` are trivial. Its restriction map is
`TauCeti.SplitMaximalTorus.RootModel.quotientCoordinateMap`, and its points are described by
`TauCeti.SplitMaximalTorus.RootModel.quotientPointsMulEquiv`.

A homomorphism of weight lattices, for example that of a morphism of root data, gives a homomorphism
of the character lattices of the tori (`TauCeti.SplitMaximalTorus.RootModel.characterMap`). The
corresponding homomorphism of tori is `TauCeti.SplitMaximalTorus.RootModel.torusHom`. It acts on
points by composition
(`TauCeti.SplitMaximalTorus.RootModel.torusPointsMulEquiv_apply_hom_torusHom`).
A homomorphism of the ambient groups that restricts to it on the tori has the same effect on their
points (`TauCeti.SplitMaximalTorus.RootModel.mapDomain_torusPoints`).

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
-/

public section

noncomputable section

open CategoryTheory WithConv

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

/-- The point of `t` takes the value `t x` at the character of the weight `x`. -/
@[simp]
theorem charOfPoint_torusPointsMulEquiv_characterEquiv (t : Multiplicative X →* Rˣ) (x : X) :
    DiagonalizableGroup.charOfPoint (M.torusPointsMulEquiv t).ofConv
      (.ofAdd (M.characterEquiv x)) = t (.ofAdd x) := by
  rw [← DiagonalizableGroup.pointsMulEquiv_apply, pointsMulEquiv_torusPointsMulEquiv,
    LinearEquiv.symm_apply_apply]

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

/-- The point of the group given by `t` is the image of the corresponding point of the split
torus. -/
theorem torusPoints_eq_mapDomain (t : Multiplicative X →* Rˣ) :
    M.torusPoints t = BialgHom.mapDomain T.coordinateMap.hom (M.torusPointsMulEquiv t) := by
  rw [torusPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- Evaluate a point of the split maximal torus on a coordinate function of the group. -/
@[simp]
theorem torusPoints_apply (t : Multiplicative X →* Rˣ) (f : H) :
    (M.torusPoints t).ofConv f = (M.torusPointsMulEquiv t).ofConv (T.coordinateMap.hom f) := by
  rw [torusPoints_eq_mapDomain, BialgHom.mapDomain_apply_apply]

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

/-- The Weyl group acts on the points of the torus: in the original split coordinates, the point
`x ↦ t (w • x)` is the image of the point `t` under the automorphism of the torus given by `w`. -/
theorem pointsMap_weylGroupEquiv_symm_torusPointsMulEquiv (w : P.weylGroup)
    {t t' : Multiplicative X →* Rˣ} (h : ∀ x, t' (.ofAdd x) = t (.ofAdd (w • x))) :
    DiagonalizableGroup.pointsMap (M.weylGroupEquiv.symm w).val.toMonoidHom
      (M.torusPointsMulEquiv (k := k) t) = M.torusPointsMulEquiv t' := by
  have key (s : Multiplicative X →* Rˣ) (x : X) : DiagonalizableGroup.pointsMulEquiv
      (M.torusPointsMulEquiv (k := k) s) (.ofAdd (M.characterEquiv x)) = s (.ofAdd x) := by
    rw [pointsMulEquiv_torusPointsMulEquiv, LinearEquiv.symm_apply_apply]
  apply DiagonalizableGroup.pointsMulEquiv.injective
  rw [DiagonalizableGroup.pointsMulEquiv_pointsMap]
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := (Multiplicative.ofAdd.surjective.comp M.characterEquiv.surjective) x
  exact ((congrArg (DiagonalizableGroup.pointsMulEquiv _) (M.weylGroupEquiv_symm_apply w x)).trans
    (key t (w • x))).trans ((h x).symm.trans (key t' x).symm)

/-- **Points of the torus in one orbit of the Weyl group are conjugate** in the group: if
`t' x = t (w • x)` for an element `w` of the Weyl group of the root datum, then `t` and `t'` give
conjugate points. -/
theorem isConj_torusPoints_of_weylGroup (w : P.weylGroup) {t t' : Multiplicative X →* Rˣ}
    (h : ∀ x, t' (.ofAdd x) = t (.ofAdd (w • x))) :
    IsConj (M.torusPoints t) (M.torusPoints t') := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff_exists_conjugatesBy _ T.surjective).mp
    (M.weylGroupEquiv.symm w).property
  refine isConj_iff.2 ⟨AlgHom.mapValue (Algebra.ofId k R) g, ?_⟩
  rw [torusPoints_eq_mapDomain, torusPoints_eq_mapDomain, hg.mapValue_mul_mapDomain,
    M.pointsMap_weylGroupEquiv_symm_torusPointsMulEquiv w h, mul_inv_cancel_right]

section Quotient

variable (S : Submodule ℤ X)

/-- The restriction of characters of the maximal torus to the subgroup on which the characters in
`S` are trivial, as the projection of the weight lattice onto its quotient by `S`. -/
def quotientCharacter : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative (X ⧸ S) :=
  (S.mkQ ∘ₗ M.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative

/-- The character of the torus with coordinates `x` restricts to its class modulo `S`. -/
@[simp]
theorem quotientCharacter_ofAdd (x : ULift.{u} (Fin r) →₀ ℤ) :
    M.quotientCharacter S (.ofAdd x) = .ofAdd (Submodule.Quotient.mk (M.characterEquiv.symm x)) :=
  (rfl)

/-- Every character of the subgroup extends to the torus. -/
theorem quotientCharacter_surjective : Function.Surjective (M.quotientCharacter S) := fun y ↦ by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ y.toAdd
  exact ⟨.ofAdd (M.characterEquiv x), by simp [hx]⟩

/-- The characters of the torus which are trivial on the subgroup are those of the weights in
`S`. -/
theorem ker_quotientCharacter : (M.quotientCharacter S).ker =
    S.toAddSubgroup.toSubgroup.map
      (AddEquiv.toMultiplicative M.characterEquiv.toAddEquiv).toMonoidHom := by
  ext x
  rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, ← ofAdd_toAdd x, quotientCharacter_ofAdd,
    ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]
  simp

/-- The restriction of functions on the group to the closed subgroup `D(X ⧸ S)` of the maximal
torus, on which the characters in `S` are trivial. -/
def quotientCoordinateMap : H →ₐc[k] MonoidAlgebra k (Multiplicative (X ⧸ S)) :=
  (MonoidAlgebra.mapDomainBialgHom k (M.quotientCharacter S)).comp T.coordinateMap.hom

/-- The definition of `quotientCoordinateMap`: restrict to the torus, then to the subgroup. -/
theorem quotientCoordinateMap_def : M.quotientCoordinateMap S =
    (MonoidAlgebra.mapDomainBialgHom k (M.quotientCharacter S)).comp T.coordinateMap.hom :=
  (rfl)

/-- `D(X ⧸ S)` is a closed subgroup. -/
theorem quotientCoordinateMap_surjective : Function.Surjective (M.quotientCoordinateMap S) := by
  rw [quotientCoordinateMap, BialgHom.coe_comp]
  exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k
    (M.quotientCharacter_surjective S)).comp T.surjective

/-- A homomorphism `χ : X ⧸ S → Aˣ`, as an `A`-point of `D(X ⧸ S)`, is the point of the torus given
by `χ` on the classes of characters. -/
theorem mapDomain_quotientCoordinateMap {A : Type*} [CommSemiring A] [Algebra k A]
    (χ : Multiplicative (X ⧸ S) →* Aˣ) :
    BialgHom.mapDomain (M.quotientCoordinateMap S) (DiagonalizableGroup.pointsMulEquiv.symm χ) =
      M.torusPoints (χ.comp S.mkQ.toAddMonoidHom.toMultiplicative) := by
  rw [quotientCoordinateMap, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  have h : BialgHom.mapDomain (A := A) (MonoidAlgebra.mapDomainBialgHom k (M.quotientCharacter S))
      (DiagonalizableGroup.pointsMulEquiv.symm χ) = M.torusPointsMulEquiv
        (χ.comp S.mkQ.toAddMonoidHom.toMultiplicative) := by
    rw [torusPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.monoidHomCongrLeft_apply,
      ← DiagonalizableGroup.pointsMap, DiagonalizableGroup.pointsMap_pointsMulEquiv_symm_apply]
    exact congrArg _ (MonoidHom.ext fun x ↦ by rw [← ofAdd_toAdd x]; simp [-ofAdd_toAdd])
  rw [h]
  ext f
  rw [M.torusPoints_apply, BialgHom.mapDomain_apply_apply]

/-- **The points of `D(X ⧸ S)`.** The homomorphisms `X ⧸ S → Aˣ` are the `A`-points of the group
that lie in the closed subgroup `D(X ⧸ S)` of the torus. The point attached to `χ` is computed in
the torus by `coe_quotientPointsMulEquiv_apply`. -/
def quotientPointsMulEquiv (A : Type*) [CommSemiring A] [Algebra k A] :
    (Multiplicative (X ⧸ S) →* Aˣ) ≃*
      -- Unification does not find the group structure of the source on its own.
      MonoidHom.range (G := WithConv (MonoidAlgebra k (Multiplicative (X ⧸ S)) →ₐ[k] A))
        (BialgHom.mapDomain (A := A) (M.quotientCoordinateMap S)) :=
  (DiagonalizableGroup.pointsMulEquiv (R := k)).symm.trans <| MonoidHom.ofInjective <|
    BialgHom.mapDomain_injective_of_surjective _ (M.quotientCoordinateMap_surjective S)

/-- The point attached to `χ : X ⧸ S → Aˣ` is the point of the torus given by `χ` on the classes of
characters. -/
@[simp]
theorem coe_quotientPointsMulEquiv_apply {A : Type*} [CommSemiring A] [Algebra k A]
    (χ : Multiplicative (X ⧸ S) →* Aˣ) :
    (M.quotientPointsMulEquiv S A χ : WithConv (H →ₐ[k] A)) =
      M.torusPoints (χ.comp S.mkQ.toAddMonoidHom.toMultiplicative) := by
  rw [← mapDomain_quotientCoordinateMap, quotientPointsMulEquiv, MulEquiv.trans_apply,
    MonoidHom.ofInjective_apply]

/-- A point of `D(X ⧸ S)` is the point of the torus given by the homomorphism `X ⧸ S → Aˣ` attached
to it. -/
@[simp]
theorem torusPoints_quotientPointsMulEquiv_symm {A : Type*} [CommSemiring A] [Algebra k A]
    (g : MonoidHom.range (G := WithConv (MonoidAlgebra k (Multiplicative (X ⧸ S)) →ₐ[k] A))
      (BialgHom.mapDomain (A := A) (M.quotientCoordinateMap S))) :
    M.torusPoints (((M.quotientPointsMulEquiv S A).symm g).comp
      S.mkQ.toAddMonoidHom.toMultiplicative) = g := by
  rw [← coe_quotientPointsMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- The parametrization of the points of `D(X ⧸ S)` is natural in the `k`-algebra. -/
theorem mapValue_quotientPointsMulEquiv {A A' : Type*} [CommSemiring A] [Algebra k A]
    [CommSemiring A'] [Algebra k A'] (f : A →ₐ[k] A') (χ : Multiplicative (X ⧸ S) →* Aˣ) :
    f.mapValue (M.quotientPointsMulEquiv S A χ : WithConv (H →ₐ[k] A)) =
      M.quotientPointsMulEquiv S A' ((Units.map f.toMonoidHom).comp χ) := by
  rw [coe_quotientPointsMulEquiv_apply, coe_quotientPointsMulEquiv_apply, M.mapValue_torusPoints,
    MonoidHom.comp_assoc]

/-- A point of the torus lies in `D(X ⧸ S)` exactly when the characters in `S` are trivial on it. -/
theorem torusPoints_mem_range_mapDomain_quotientCoordinateMap_iff {A : Type*} [CommSemiring A]
    [Algebra k A] (t : Multiplicative X →* Aˣ) :
    M.torusPoints t ∈ MonoidHom.range
      (G := WithConv (MonoidAlgebra k (Multiplicative (X ⧸ S)) →ₐ[k] A))
      (BialgHom.mapDomain (A := A) (M.quotientCoordinateMap S)) ↔ ∀ x ∈ S, t (.ofAdd x) = 1 := by
  rw [quotientCoordinateMap, BialgHom.mapDomain_comp, ← DiagonalizableGroup.pointsMap,
    torusPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  refine (SetLike.ext_iff.mp (MonoidHom.range_comp T.coordinateMap.hom.mapDomain
      (DiagonalizableGroup.pointsMap (A := A) (M.quotientCharacter S))) _).trans <|
    (Subgroup.mem_map_iff_mem (BialgHom.mapDomain_injective_of_surjective _ T.surjective)).trans <|
    (DiagonalizableGroup.mem_range_pointsMap_iff (M.quotientCharacter_surjective S)).trans ?_
  have key (x : X) : DiagonalizableGroup.charOfPoint (M.torusPointsMulEquiv (k := k) t).ofConv
      (.ofAdd (M.characterEquiv x)) = t (.ofAdd x) := by
    rw [← DiagonalizableGroup.pointsMulEquiv_apply, pointsMulEquiv_torusPointsMulEquiv,
      LinearEquiv.symm_apply_apply]
  rw [ker_quotientCharacter, Subgroup.map_le_iff_le_comap, IsMemLE.le_iff_mem_imp_mem]
  simp [Multiplicative.forall, key]

end Quotient

section CharacterMap

variable {ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup X'']
  [AddCommGroup Y''] {P' : RootDatum ι' X' Y'} {P'' : RootDatum ι'' X'' Y''} {b' : P'.Base}
  {b'' : P''.Base} {H' H'' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H']
  [Algebra.FiniteType k H''] [Module.Projective k (Bialgebra.CotangentSpace k H')]
  [Module.Projective k (Bialgebra.CotangentSpace k H'')] {r' r'' : ℕ}
  {T' : SplitMaximalTorus k H' r'} {T'' : SplitMaximalTorus k H'' r''} {B' : HopfIdeal k H'}
  {B'' : HopfIdeal k H''} (M' : T'.RootModel B' b') (M'' : T''.RootModel B'' b'')

/-- **The homomorphism of the character lattices of the tori** of two root models which is given by
a homomorphism of the weight lattices, for example the map of weights of a morphism of root data. -/
def characterMap (p : X →ₗ[ℤ] X') : (ULift.{u} (Fin r) →₀ ℤ) →+ (ULift.{u} (Fin r') →₀ ℤ) :=
  (M'.characterEquiv.toLinearMap ∘ₗ p ∘ₗ M.characterEquiv.symm.toLinearMap).toAddMonoidHom

/-- `characterMap` in terms of the weights of the characters. -/
theorem characterMap_apply (p : X →ₗ[ℤ] X') (x : ULift.{u} (Fin r) →₀ ℤ) :
    M.characterMap M' p x = M'.characterEquiv (p (M.characterEquiv.symm x)) :=
  (rfl)

/-- The character of a weight goes to the character of its image. -/
@[simp]
theorem characterMap_characterEquiv (p : X →ₗ[ℤ] X') (x : X) :
    M.characterMap M' p (M.characterEquiv x) = M'.characterEquiv (p x) := by
  rw [characterMap_apply, LinearEquiv.symm_apply_apply]

/-- For a morphism `f` of root data, the character of the root `i` goes to the character of the root
`f i`. -/
theorem characterMap_characterEquiv_root (f : P.Hom P') (i : ι) :
    M.characterMap M' f.weightMap (M.characterEquiv (P.root i)) =
      M'.characterEquiv (P'.root (f.indexEquiv i)) := by
  rw [characterMap_characterEquiv, RootPairing.Hom.root_weightMap_apply]

/-- The map of characters given by a morphism of root data maps roots to roots. -/
theorem characterMap_mem_nontrivialAdjointWeights (f : P.Hom P') {α}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    (M.characterMap M' f.weightMap).toMultiplicative α ∈
      Derivation.nontrivialAdjointWeights T'.coordinateMap.hom := by
  obtain ⟨i, rfl⟩ := (M.mem_nontrivialAdjointWeights_iff _).mp hα
  refine (M'.mem_nontrivialAdjointWeights_iff _).mpr ⟨f.indexEquiv i, ?_⟩
  rw [← M.characterMap_characterEquiv_root M', AddMonoidHom.toMultiplicative_apply_apply,
    toAdd_ofAdd]

/-- The identity of the weight lattice gives the identity of the character lattice. -/
@[simp]
theorem characterMap_id : M.characterMap M .id = .id _ := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
  simp

/-- The homomorphisms of character lattices compose. -/
@[simp]
theorem characterMap_comp_characterMap (p' : X' →ₗ[ℤ] X'') (p : X →ₗ[ℤ] X') :
    (M'.characterMap M'' p').comp (M.characterMap M' p) = M.characterMap M'' (p' ∘ₗ p) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
  simp

/-- The homomorphism of character lattices is injective if that of the weight lattices is. -/
theorem characterMap_injective {p : X →ₗ[ℤ] X'} (hp : Function.Injective p) :
    Function.Injective (M.characterMap M' p) := by
  have h : ⇑(M.characterMap M' p) = M'.characterEquiv ∘ p ∘ M.characterEquiv.symm :=
    funext (M.characterMap_apply M' p)
  rw [h]
  exact M'.characterEquiv.injective.comp (hp.comp M.characterEquiv.symm.injective)

/-- The characters in the image are those of the weights in the image. -/
theorem range_characterMap (p : X →ₗ[ℤ] X') : (M.characterMap M' p).toMultiplicative.range =
    (M'.quotientCharacter p.range).ker := by
  rw [ker_quotientCharacter]
  ext x
  rw [Subgroup.mem_map_equiv]
  simp only [Multiplicative.mem_toSubgroup, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨M.characterEquiv.symm y.toAdd, by simp [characterMap_apply]⟩
  · rintro ⟨y, hy⟩
    exact ⟨.ofAdd (M.characterEquiv y), by simp [hy]⟩

/-- The homomorphism of character groups has finite cokernel if that of the weight lattices has. -/
theorem finite_quotient_range_characterMap (p : X →ₗ[ℤ] X') [Finite (X' ⧸ p.range)] :
    Finite (_ ⧸ (M.characterMap M' p).toMultiplicative.range) := by
  rw [range_characterMap]
  exact .of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective _
    (M'.quotientCharacter_surjective p.range)).symm.toEquiv

/-- The homomorphism of tori given by `p` is the map of group algebras given by `characterMap`. -/
theorem hom_torusHom_eq_mapDomainBialgHom_characterMap (p : X →ₗ[ℤ] X') : (M.torusHom M' p).hom =
    MonoidAlgebra.mapDomainBialgHom k (M.characterMap M' p).toMultiplicative :=
  M.hom_torusHom M' p

/-- A homomorphism of groups restricts to the homomorphism of tori given by `p` exactly when it acts
on the characters of the tori as `characterMap`. -/
theorem comp_coordinateMap_eq_iff {p : X →ₗ[ℤ] X'} {φ : H ⟶ H'} :
    φ ≫ T'.coordinateMap = T.coordinateMap ≫ M.torusHom M' p ↔
      T'.coordinateMap.hom.comp φ.hom =
        (MonoidAlgebra.mapDomainBialgHom k (M.characterMap M' p).toMultiplicative).comp
          T.coordinateMap.hom := by
  rw [← hom_torusHom_eq_mapDomainBialgHom_characterMap, ← _root_.CommHopfAlgCat.hom_comp,
    ← _root_.CommHopfAlgCat.hom_comp]
  exact _root_.CommHopfAlgCat.hom_ext_iff

end CharacterMap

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

/-- The copy of a root model for an equal torus and subgroup has the same torus embedding. -/
@[simp]
theorem copy_torusPoints {T' : SplitMaximalTorus k H r} {B' : HopfIdeal k H} (hT : T' = T)
    (hB : B' = B) (t : Multiplicative X →* Rˣ) :
    (M.copy hT hB).torusPoints t = M.torusPoints t := by
  subst hT hB
  exact congrArg (torusPoints · t) (ext (M.copy_characterEquiv rfl rfl))

/-- The cocharacter as a homomorphism to the ambient group on points. -/
def cocharacterPoints (y : Y) : Rˣ →* WithConv (H →ₐ[k] R) :=
  M.torusPoints.comp (P.cocharacterHom y)

/-- On a unit, the ambient cocharacter is obtained by evaluating the lattice pairing
and then including the result in the group. -/
theorem cocharacterPoints_apply (y : Y) (u : Rˣ) :
    M.cocharacterPoints y u = M.torusPoints (P.cocharacterHom y u) :=
  (rfl)

/-- The zero coweight gives the trivial cocharacter. -/
@[simp]
theorem cocharacterPoints_zero : M.cocharacterPoints (R := R) 0 = 1 := by
  ext1 u
  rw [cocharacterPoints_apply, RootPairing.cocharacterHom_zero, one_apply, map_one, one_apply]

/-- The cocharacter on points is natural in the coefficient ring. -/
theorem mapValue_cocharacterPoints (f : R →ₐ[k] S) (y : Y) (u : Rˣ) :
    f.mapValue (M.cocharacterPoints y u) = M.cocharacterPoints y (Units.map f.toMonoidHom u) := by
  rw [cocharacterPoints_apply, cocharacterPoints_apply, mapValue_torusPoints,
    RootPairing.comp_cocharacterHom]

/-- The cocharacter is the algebraic map from the multiplicative group obtained by pairing
the given coweight with characters of the split torus. -/
def cocharacter (y : Y) : H →ₐc[k] LaurentPolynomial k :=
  T.coordinateMap.hom.cocharacter (M.cocharacterEquiv y).toAddMonoidHom.toMultiplicative

/-- Express the cocharacter using the torus inclusion and its lattice functional. -/
theorem cocharacter_def (y : Y) :
    M.cocharacter y =
      T.coordinateMap.hom.cocharacter (M.cocharacterEquiv y).toAddMonoidHom.toMultiplicative :=
  (rfl)

/-- Distinct elements of the cocharacter lattice give distinct cocharacters of the group. -/
theorem cocharacter_injective : Function.Injective M.cocharacter := fun y y' h ↦ by
  have : Nontrivial k := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  rw [cocharacter_def, cocharacter_def] at h
  -- The type ascription spells the character group of the split torus as a lattice.
  have h : (M.cocharacterEquiv y).toAddMonoidHom.toMultiplicative =
      (M.cocharacterEquiv y').toAddMonoidHom.toMultiplicative :=
    BialgHom.cocharacter_injective T.surjective h
  exact M.cocharacterEquiv.injective <| LinearMap.toAddMonoidHom_injective <|
    AddMonoidHom.toMultiplicative.injective h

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
    torusPoints_eq_mapDomain]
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

/-- The cocharacter of `y`, as a point of the group with values in `k[T, T⁻¹]`, is its value at the
unit `T`. -/
theorem toConv_cocharacter (y : Y) :
    toConv (M.cocharacter y).toAlgHom =
      M.cocharacterPoints y (LaurentPolynomial.genericUnit k) := by
  rw [← M.pointsHom_cocharacter, ← Cocharacter.genericPoint_eq_pointsHom,
    BialgHom.genericPoint_self]

section TorusHom

variable {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] {P' : RootDatum ι' X' Y'}
  {b' : P'.Base} {H' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H']
  [Module.Projective k (Bialgebra.CotangentSpace k H')] {r' : ℕ} {T' : SplitMaximalTorus k H' r'}
  {B' : HopfIdeal k H'} (M' : T'.RootModel B' b')

/-- The homomorphism of tori given by a homomorphism `p : X → X'` of weight lattices sends the point
of a homomorphism `t` on `X'` to the point of the composite of `t` with `p`. -/
theorem torusPointsMulEquiv_apply_hom_torusHom (p : X →ₗ[ℤ] X') (t : Multiplicative X' →* Rˣ)
    (f : MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :
    (M'.torusPointsMulEquiv t).ofConv ((M.torusHom M' p).hom f) =
      (M.torusPointsMulEquiv (t.comp p.toAddMonoidHom.toMultiplicative)).ofConv f := by
  -- Both sides are homomorphisms of algebras in `f`, so they can be compared on characters.
  rw [hom_torusHom, ← BialgHom.mapDomain_apply_apply]
  refine DFunLike.congr_fun (MonoidAlgebra.algHom_ext (fun χ ↦ ?_) (Subsingleton.elim _ _)) f
  obtain ⟨x, rfl⟩ := (M.characterEquiv.toEquiv.trans Multiplicative.ofAdd).surjective χ
  simp

/-- **A homomorphism of groups on the points of the tori.** If a homomorphism `Spec H' → Spec H`
restricts to the homomorphism of tori given by `p : X → X'`, it sends the point of a homomorphism
`t` on `X'` to the point of the composite of `t` with `p`. -/
theorem mapDomain_torusPoints {p : X →ₗ[ℤ] X'} {φ : H ⟶ H'}
    (hφ : φ ≫ T'.coordinateMap = T.coordinateMap ≫ M.torusHom M' p) (t : Multiplicative X' →* Rˣ) :
    BialgHom.mapDomain φ.hom (M'.torusPoints t) =
      M.torusPoints (t.comp p.toAddMonoidHom.toMultiplicative) := by
  ext f
  rw [BialgHom.mapDomain_apply_apply, torusPoints_apply, torusPoints_apply,
    ← torusPointsMulEquiv_apply_hom_torusHom M M', ← CommHopfAlgCat.comp_apply,
    ← CommHopfAlgCat.comp_apply, hφ]

end TorusHom

end SplitMaximalTorus.RootModel

end TauCeti
