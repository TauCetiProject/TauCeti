/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.LinearAlgebra.RootSystem.Cocharacter
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter

/-!
# The pinned torus on points

This gives the torus maps used both to compare Galois actions and
to evaluate cocharacters of the dual group in Buzzard–Gee §2.1.
Each coweight gives an algebraic cocharacter over the original base ring, and distinct coweights
give distinct cocharacters (`SplitMaximalTorus.RootModel.cocharacter_injective`).
An automorphism of the root datum that preserves the base fixes a cocharacter of the torus on which
no root vanishes (`SplitMaximalTorus.RootModel.exists_cocharacter_comp_characterAut_eq`).
The torus embedding is compatible with transport of the root model along an
isomorphism of based root data (`SplitMaximalTorus.RootModel.map_torusPoints`).
The homomorphism of tori given by a homomorphism of weight lattices acts on points by composition
(`TauCeti.SplitMaximalTorus.RootModel.mapDomain_torusPoints`).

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

/-- **A based automorphism fixes a regular cocharacter of the torus.** If an automorphism of the
root datum preserves the base, then the torus has a cocharacter that it fixes and on which no root
vanishes. -/
theorem exists_cocharacter_comp_characterAut_eq {g : P.Aut} (hg : g ∈ b.basedAut) :
    ∃ ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      ψ.comp (M.characterAut g).toMonoidHom = ψ ∧
        ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
          DiagonalizableGroup.pairing α ψ ≠ 0 := by
  have := M.finite_index
  -- The sum `2ρ^∨` of the positive coroots has both properties.
  let ψ := (M.cocharacterEquiv (twoWeylVector P.flip b.flip)).toAddMonoidHom.toMultiplicative
  have hψ (x : X) : DiagonalizableGroup.pairing (.ofAdd (M.characterEquiv x)) ψ =
      DiagonalizableGroup.pairing (.ofAdd x) (P.twoWeylCocharacter b) := by
    rw [pairing_characterEquiv_cocharacterEquiv, P.pairing_ofAdd_twoWeylCocharacter]
  refine ⟨ψ, MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective ?_, fun α hα ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨y, rfl⟩ := M.characterEquiv.surjective x
    have h := P.pairing_ofAdd_smul_twoWeylCocharacter_of_mem_basedAut b hg y
    rw [← hψ, ← hψ] at h
    simpa [DiagonalizableGroup.pairing_def] using h
  · obtain ⟨i, rfl⟩ := (M.mem_nontrivialAdjointWeights_iff α).mp hα
    rw [hψ]
    exact P.pairing_ofAdd_root_twoWeylCocharacter_ne_zero b i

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
