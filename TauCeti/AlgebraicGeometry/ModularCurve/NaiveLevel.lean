/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveLevel
public import TauCeti.AlgebraicGeometry.ModularCurve.HomLevel
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.Data.ZMod.MulCastHom.Prod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Module.ZMod.Exponent
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Rigidity
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Locus
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility

/-!
# The naive moduli problems `[Γ₁(N)]` and `[Γ(N)]`

Let `A` be a group. A *naive `A`-structure* on an elliptic curve `E` over a scheme `S` is a
homomorphism `φ : A →* E(S)` to the group of `S`-points of `E` which is injective on every fibre
of `E` over `S` (`EllipticCurveGeom.IsFiberwiseInjective`): for `a ≠ 1` the section `φ a` misses
the zero section everywhere. The condition is pointwise, so it is stable under base change
(`EllipticCurveGeom.IsFiberwiseInjective.pointsPullback`), and the naive `A`-structures form a
moduli problem over `Ell/B` (`ModuliProblem.naiveLevel`), an instance of `ModuliProblem.homLevel`.

For `A = ℤ/Nℤ` this is the naive moduli problem `[Γ₁(N)]` (`ModuliProblem.gammaOneNaive`): for
`N ≠ 0`, a naive `[Γ₁(N)]`-structure is an `S`-point `P` of `E[N]` none of whose multiples
`P, …, (N - 1)P` meets the zero section (`ModuliProblem.gammaOneNaiveEquiv`).
For `A = (ℤ/Nℤ)²` it is the naive moduli problem `[Γ(N)]` (`ModuliProblem.gammaNaive`): a pair
`(P, Q)` of `S`-points of `E[N]` none of whose combinations `aP + bQ` with `(a, b) ≠ 0` meets the
zero section (`ModuliProblem.gammaNaiveEquiv`), which, when `N` is invertible on `S`, is a basis of
the `N`-torsion in every geometric fibre
(`EllipticCurveGeom.isFiberwiseInjective_iff_range_eq_ker`). Restriction along an injective
homomorphism `A' →* A` is a morphism of moduli problems (`ModuliProblem.naiveLevelMap`); keeping
the second component `Q` of a pair `(P, Q)`, that is, restricting along `z ↦ (0, z)`, gives the
point projection `[Γ(N)] ⟶ [Γ₁(N)]` (`ModuliProblem.gammaNaiveToGammaOneNaive`).

The automorphisms of `A` act on the right on naive `A`-structures, `φ ↦ φ ∘ σ`
(`ModuliProblem.naiveLevelAction`), and the action is free over a nonempty base because naive
structures are injective. The right action of `GL₂(ℤ/Nℤ)` on `[Γ(N)]`
(`ModuliProblem.gammaNaiveAction`) is the adjugate right action: a naive `[Γ(N)]`-structure is read
as the column frame `F = (P, Q)ᵀ`, and `g = !![a, b; c, d]` sends it to
`F · g = adj(g) F = (dP - bQ, -cP + aQ)ᵀ`. This is the action of the automorphism of `(ℤ/Nℤ)²`
given by the adjugate transpose `adj(g)ᵀ` (`Matrix.GeneralLinearGroup.adjugateTranspose`) under
`GL₂(ℤ/Nℤ) ≃* Aut((ℤ/Nℤ)²)` (`TauCeti.zmodProdMulAutEquiv`), and `(F · g) · h = F · (g h)` because
`g ↦ adj(g)ᵀ` is multiplicative. The point projection `[Γ(N)] ⟶ [Γ₁(N)]` is invariant under the
matrices with `a = 1` and `c = 0`, the subgroup `TauCeti.GL2Gamma1`, and over a nonempty base these
are the only matrices keeping the point `Q` of a given structure. On the source coordinates, the
row `(Q, -P)`, the action is the right action on row vectors used by Katz and Mazur:
`(Q, -P) g = (aQ - cP, bQ - dP)`.

Naive `[Γ(N)]`-structures rigidify for `N ≥ 3` (Katz–Mazur 2.7.2): an automorphism of an elliptic
curve `E/S` fixing a naive `[Γ(N)]`-structure is the identity (`ModuliProblem.isRigid_gammaNaive`),
with no hypothesis on `S`; such a structure can only exist where `N` is invertible. More generally
the naive `A`-structures are rigid as soon as `A` contains elements `a` and `b` with `a² ≠ 1`,
`b ≠ 1` and `b ≠ a^{±1}` (`ModuliProblem.isRigid_naiveLevel`), since an automorphism fixing `φ a`
and `φ b` is trivial (`EllipticCurveGeom.IsFiberwiseInjective.eq_id_of_isPullback`). The bound
`N ≥ 3` is sharp: for `N = 1, 2`, the automorphism `[-1]` fixes every point killed by `N`. Taking
`a = 1` and `b = 2` in `ℤ/Nℤ` shows that `[Γ₁(N)]` is rigid for `N ≥ 4`
(`ModuliProblem.isRigid_gammaOneNaive`).

The definitions make sense over every base `B`, but they are the naive level structures of Katz and
Mazur only over a base on which `N` is invertible, where `E[N]` is finite étale. Over a general base
the level structures are Drinfeld's (`ModuliProblem.gammaOne` for `[Γ₁(N)]`, `ModuliProblem.gamma`
for `[Γ(N)]`).

**Relative representability.** For a finite group `A`, suppose that the homomorphisms
`A →* E(T)`, for schemes `T` over `S`, are represented by a scheme `H` over `S` with a universal
homomorphism `u : A →* E(H)`. Then the naive `A`-structures on the base changes `E_T` are
represented by the open subscheme of `H` on which `u` is injective on fibres, the naive locus of
`u` (`ModuliProblem.naiveLevelRepresentableBy`): a `T`-point of `E_T` is the same as a point of `E`
with values in `T` (`EllObj.baseChangePointsEquiv`), and such a point meets the zero section of
`E_T` exactly where its image meets the zero section of `E`. For `A = ℤ/Nℤ`, `N ≠ 0`, the
`N`-torsion `E[N]` with its universal point is such an `H`
(`EllipticCurveGeom.existsUnique_comp_torsionPointHom`), so the naive problem `[Γ₁(N)]` is
relatively representable by the open subscheme of `E[N]` of points of exact order `N` in every
fibre (`ModuliProblem.gammaOneNaiveRelRepData`); when `N` is invertible on `B`, `E[N]` is étale,
so `[Γ₁(N)]` is étale over `Ell/B` (`ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData`).
For `A = (ℤ/Nℤ)²`, `N ≠ 0`, the fibre product `E[N] ×_S E[N]` with the universal pair of points
of `E[N]` is such an `H` (`EllipticCurveGeom.existsUnique_comp_torsionPairHom`), so the naive
problem `[Γ(N)]` is relatively representable over every base (`ModuliProblem.gammaNaiveRelRepData`).
Its representing schemes are open subschemes of `E[N] ×_S E[N]`, so they inherit from `E[N]` every
property stable under base change and composition which open immersions have
(`ModuliProblem.hasProperty_gammaNaiveRelRepData`), for instance local finite presentation.
Étaleness is not inherited this way, since `E[N]` need not be étale where `N` is not invertible.
Instead, for `N ≠ 0` the naive full-level locus lies over the open set `D(N)` of the base where
`N` is invertible, because a naive `[Γ(N)]`-structure forces `N` to be nonzero in every residue
field (`EllipticCurveGeom.IsFiberwiseInjective.natCast_residueField_ne_zero`). Over `D(N)` the
scheme `E[N]` is étale, so `[Γ(N)]` is étale over `Ell/B` for every base `B`
(`ModuliProblem.hasProperty_etale_gammaNaiveRelRepData`). Over `D(N)` each representing scheme is
also finite, as a closed subscheme of `E[N] ×_S E[N]`, and the inclusion of `D(N)` is an affine
morphism, so `[Γ(N)]` is affine over `Ell/B` for every base `B`
(`ModuliProblem.hasProperty_isAffineHom_gammaNaiveRelRepData`).

**Finiteness and surjectivity where `N` is invertible.** When `N` is invertible on `B`, the
representing schemes of `[Γ₁(N)]` and `[Γ(N)]` are also closed in `E[N]` and `E[N] ×_S E[N]`, so
both problems are finite over `Ell/B` (`ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData`,
`ModuliProblem.hasProperty_isFinite_gammaNaiveRelRepData`). They are also surjective over `Ell/B`
(`ModuliProblem.hasProperty_surjective_gammaOneNaiveRelRepData`,
`ModuliProblem.hasProperty_surjective_gammaNaiveRelRepData`): over an algebraic closure of a residue
field of the base, the `N`-torsion of an elliptic curve is `(ℤ/Nℤ)²`, so every group embedding in
`(ℤ/Nℤ)²` gives a naive structure there (`ModuliProblem.hasProperty_surjective_naiveLevel`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevel B A`: the moduli problem of naive
  `A`-structures over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv`: the naive `A`-structures on an object
  `(E/S)` of `Ell/B` are the homomorphisms `A →* E(S)` injective on every fibre.
* `TauCeti.AlgebraicGeometry.ModuliProblem.uniqueNaiveLevelObjOfIsEmpty`: over the empty scheme
  there is exactly one naive `A`-structure.
* `TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelRestrictIso`: naive structures over `Ell/B`
  restrict to naive structures over `Ell/B'` along a morphism `B' ⟶ B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelMap`: restriction of naive structures along
  an injective homomorphism of groups.
* `TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelAction`: the right action of `Aut A` on naive
  `A`-structures.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveAction`: the right action of `GL₂(ℤ/Nℤ)` on
  the naive moduli problem `[Γ(N)]`, `F · g = adj(g) F` on column frames `F = (P, Q)ᵀ`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveToGammaOneNaive`: the point projection
  `[Γ(N)] ⟶ [Γ₁(N)]`, keeping the second point `Q`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveMul`: the morphism `[Γ(N)] ⟶ [Γ(d)]`,
  `(P, Q) ↦ (kP, kQ)`, for `N = d * k`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaive B N` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaive B N`: the naive moduli problems `[Γ₁(N)]`
  and `[Γ(N)]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaiveEquiv` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveEquiv`: for `N ≠ 0`, the naive
  `[Γ₁(N)]`-structures are the `S`-points of `E[N]` of exact order `N` in every fibre, and the
  naive `[Γ(N)]`-structures are the pairs of `S`-points of `E[N]` independent in every fibre.
* `TauCeti.AlgebraicGeometry.ModuliProblem.naiveLocusEquiv`: for a universal homomorphism `u`, the
  points of the naive locus of `u` with values in `T` are the naive structures on `E_T`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelRepresentableBy`: the naive locus represents
  the fibre of the problem of naive `A`-structures.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaiveRelRepData` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveRelRepData`: relative-representability data
  for the naive problems `[Γ₁(N)]` and `[Γ(N)]`.

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.Hom.isFiberwiseInjective_pointsPullback`: naive structures
  pull back along arrows of `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv_map`: the pull-back of a naive
  structure along an arrow of `Ell/B` is its composite with base change of points.
* `TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv_map_negIso_hom`: the pull-back along the
  negation automorphism sends a naive structure `φ` to `a ↦ φ a⁻¹`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv_gammaNaiveToGammaOneNaive_app_apply`:
  the point projection `[Γ(N)] ⟶ [Γ₁(N)]` restricts a naive `[Γ(N)]`-structure along
  `z ↦ (0, z)`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.actsFreely_naiveLevelAction` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.actsFreely_gammaNaiveAction`: the actions are free, that
  is, over a nonempty base only the identity fixes a structure.
* `TauCeti.AlgebraicGeometry.ModuliProblem.actsTransitivelyOnGeometricPoints_gammaNaiveAction`: for
  `N ≠ 0`, `GL₂(ℤ/Nℤ)` permutes transitively the naive `[Γ(N)]`-structures on an elliptic curve over
  an algebraically closed field.
* `TauCeti.AlgebraicGeometry.ModuliProblem.naiveLevelEquiv_gammaNaiveAction_hom_app_apply`: the
  structure `(P, Q)ᵀ · g` sends `(x, y)` to `(dx - cy) P + (ay - bx) Q` for `g = !![a, b; c, d]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveEquiv_gammaNaiveAction_hom_app_fst_torsionι`
  and its `snd` analogue: `(P, Q)ᵀ · g = (dP - bQ, -cP + aQ)ᵀ`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveEquiv_gammaNaiveMul_app_fst_torsionι` and its
  `snd` analogue: `gammaNaiveMul` sends `(P, Q)` to `(kP, kQ)`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveAction_hom_comp_gammaNaiveMul`: `gammaNaiveMul`
  is equivariant for the reduction of matrices modulo `d`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_naiveLevel`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_gammaNaive` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_gammaOneNaive`: naive `A`-structures are rigid
  when `A` contains a suitable pair of elements, the naive moduli problem `[Γ(N)]` is rigid for
  `N ≥ 3`, and `[Γ₁(N)]` is rigid for `N ≥ 4`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveAction_hom_comp_gammaNaiveToGammaOneNaive`:
  the point projection, keeping `Q`, is invariant under `TauCeti.GL2Gamma1`, the matrices with
  `a = 1` and `c = 0`.
* `ModuliProblem.gammaNaiveToGammaOneNaive_app_gammaNaiveAction_hom_app_eq_iff`:
  over a nonempty base, a matrix keeps the point `Q` of a structure exactly when it lies in
  `TauCeti.GL2Gamma1`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneNaiveEquiv_map_torsionι` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveEquiv_map_fst_torsionι`: the points of `E[N]`
  of a pulled-back naive structure are the base changes of the original points.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isFiberwiseInjective_baseChange_iff`: injectivity on
  the fibres of a base change `E_T`, read on the points of `E` with values in `T`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_gammaOneNaiveRelRepData` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_gammaNaiveRelRepData`: the representing
  morphisms of `[Γ₁(N)]` and `[Γ(N)]` inherit the properties of `E[N]` stable under base change
  and composition and holding for open immersions.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_gammaNaiveRelRepData_of_basicOpen_ι`:
  let `W` be a property of morphisms which respects isomorphisms, is stable under composition and
  holds for the inclusions of basic open sets. Then `[Γ(N)]` has the property `W` over `Ell/B`, for
  every `B`, if its representing morphisms over the bases on which `N` is invertible have it.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isAffineHom_gammaNaiveRelRepData`: for
  `N ≠ 0`, `[Γ(N)]` is affine over `Ell/B` over every `B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaNaiveRelRepData`: the naive
  problem `[Γ₁(N)]` is étale over `Ell/B` if `N` is invertible on `B`, and, for `N ≠ 0`, `[Γ(N)]` is
  étale over every `B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_flat_gammaNaiveRelRepData`: for `N ≠ 0`,
  the naive problem `[Γ(N)]` is flat over `Ell/B` over every `B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaNaiveRelRepData`: if `N` is
  invertible on `B`, the naive problems `[Γ₁(N)]` and `[Γ(N)]` are finite over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.mem_range_naiveLevel_rep_hom`: the scheme of naive
  structures by a group embedding in `(ℤ/Nℤ)²` meets the fibre over every point of the base at which
  `N` is invertible.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_naiveLevel`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_gammaOneNaiveRelRepData` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_gammaNaiveRelRepData`: if `N` is
  invertible on `B`, naive structures by a group embedding in `(ℤ/Nℤ)²`, in particular the naive
  problems `[Γ₁(N)]` and `[Γ(N)]`, are surjective over `Ell/B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.7 (naive level structures
  where `N` is invertible), 3.7.1 (relative representability of naive full level `N`),
  Chapter 4, and §7.1 (the action of `GL₂(ℤ/Nℤ)` on `[Γ(N)]`).
* D. Loeffler, *Modular curves*, lecture notes, Proposition 3.8.2 (naive level structures are
  relatively representable and étale over `Ell/ℤ[1/N]`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}}

/-- **Naive `A`-structures pull back along arrows of `Ell/B`**: an arrow `f : X ⟶ Y` exhibits `X`
as a base change of `Y`, and a homomorphism `A →* E(S)` injective on every fibre stays so after
composing with base change of points along `f`. -/
theorem EllObj.Hom.isFiberwiseInjective_pointsPullback {X Y : EllObj B} {A : Type*} [Group A]
    {φ : A →* (𝟙_ (Over Y.base) ⟶ Over.mk Y.curve.structureMap)} (f : X ⟶ Y)
    (h : Y.curve.IsFiberwiseInjective φ) :
    X.curve.IsFiberwiseInjective
      ((EllipticCurveGeom.pointsPullback f.isPullback f.zero_total).comp φ) :=
  h.pointsPullback f.isPullback f.zero_total

namespace ModuliProblem

variable (B) (A : Type) [Group A]

/-- **The moduli problem of naive `A`-structures** over `Ell/B`. A naive `A`-structure on an
object `(E/S)` of `Ell/B` is a homomorphism `A →* E(S)` injective on every fibre of `E` over `S`
(`naiveLevelEquiv`), and it pulls back along an arrow of `Ell/B` by base change of points
(`naiveLevelEquiv_map`). The group `A` lies in `Type`, as the groups `(ℤ/Nℤ)ʳ` of level structures
do, so that the naive structures lie in the universe `Type (u + 1)` of moduli problems. -/
noncomputable def naiveLevel : ModuliProblem B :=
  homLevel B A (fun X φ ↦ X.curve.IsFiberwiseInjective φ)
    EllObj.Hom.isFiberwiseInjective_pointsPullback

variable {B A}

/-- The naive `A`-structures on an object `(E/S)` of `Ell/B` are the homomorphisms `A →* E(S)`
injective on every fibre of `E` over `S`. -/
noncomputable def naiveLevelEquiv (X : EllObj B) :
    (naiveLevel B A).obj (op X) ≃
      {φ : A →* (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) //
        X.curve.IsFiberwiseInjective φ} :=
  homLevelEquiv (hp := EllObj.Hom.isFiberwiseInjective_pointsPullback) X

/-- An elliptic curve over the empty scheme has exactly one naive `A`-structure. -/
noncomputable instance uniqueNaiveLevelObjOfIsEmpty (X : (EllObj B)ᵒᵖ) [IsEmpty X.unop.base] :
    Unique ((naiveLevel B A).obj X) where
  default := (naiveLevelEquiv X.unop).symm
    ⟨1, EllipticCurveGeom.isFiberwiseInjective_iff.mpr fun _ _ s ↦ isEmptyElim s⟩
  uniq _ := (naiveLevelEquiv X.unop).injective <| Subtype.ext <| MonoidHom.ext fun _ ↦
    Over.OverMorphism.ext <| (isInitialOfIsEmpty (X := X.unop.base)).hom_ext _ _

/-- The pull-back of a naive `A`-structure along an arrow `φ` of `Ell/B` is its composite with
base change of points along `φ`. -/
@[simp]
theorem naiveLevelEquiv_map {X Y : EllObj B} (φ : X ⟶ Y) (α : (naiveLevel B A).obj (op Y)) :
    (naiveLevelEquiv X ((naiveLevel B A).map φ.op α)).val =
      (EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total).comp (naiveLevelEquiv Y α).val :=
  homLevelEquiv_map φ α

/-- Pulling back along the negation automorphism sends a naive `A`-structure `φ` to `a ↦ φ a⁻¹`. -/
theorem naiveLevelEquiv_map_negIso_hom (X : EllObj B) (α : (naiveLevel B A).obj (op X)) (a : A) :
    (naiveLevelEquiv X ((naiveLevel B A).map X.negIso.hom.op α)).val a =
      (naiveLevelEquiv X α).val a⁻¹ := by
  rw [naiveLevelEquiv_map, MonoidHom.comp_apply]
  exact ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr (by simp)).symm

/-- **Naive structures do not depend on the base scheme.** The restriction to `Ell/B'` of the
problem of naive `A`-structures over `Ell/B`, along a morphism `q : B' ⟶ B`, is the problem of
naive `A`-structures over `Ell/B'`. -/
noncomputable def naiveLevelRestrictIso {B' : Scheme.{u}} (q : B' ⟶ B) :
    (naiveLevel B A).restrict q ≅ naiveLevel B' A :=
  -- the two conditions coincide, since `EllObj.map q` does not change the base and the curve
  -- (`EllObj.map_obj_base` and `EllObj.map_obj_curve`)
  homLevelRestrictIso (hp := EllObj.Hom.isFiberwiseInjective_pointsPullback)
    (hp' := EllObj.Hom.isFiberwiseInjective_pointsPullback) q fun _ _ ↦ Iff.rfl

/-- The comparison `naiveLevelRestrictIso` does not change the underlying homomorphism. -/
@[simp]
theorem naiveLevelEquiv_naiveLevelRestrictIso_hom_app {B' : Scheme.{u}} (q : B' ⟶ B)
    (X : EllObj B') (α : ((naiveLevel B A).restrict q).obj (op X)) :
    (naiveLevelEquiv X ((naiveLevelRestrictIso q).hom.app (op X) α)).val =
      (naiveLevelEquiv ((EllObj.map q).obj X) α).val :=
  homLevelEquiv_homLevelRestrictIso_hom_app q _ X α

/-- The inverse of the comparison `naiveLevelRestrictIso` does not change the underlying
homomorphism. -/
@[simp]
theorem naiveLevelEquiv_naiveLevelRestrictIso_inv_app {B' : Scheme.{u}} (q : B' ⟶ B)
    (X : EllObj B') (α : (naiveLevel B' A).obj (op X)) :
    (naiveLevelEquiv ((EllObj.map q).obj X) ((naiveLevelRestrictIso q).inv.app (op X) α)).val =
      (naiveLevelEquiv X α).val :=
  homLevelEquiv_homLevelRestrictIso_inv_app q _ X α

variable (B) in
/-- **Restriction of naive structures.** An injective homomorphism `ψ : A' →* A` restricts naive
`A`-structures to naive `A'`-structures, `φ ↦ φ ∘ ψ`. -/
noncomputable def naiveLevelMap {A' : Type} [Group A'] (ψ : A' →* A)
    (hψ : Function.Injective ψ) : naiveLevel B A ⟶ naiveLevel B A' :=
  homLevelMap (hp := EllObj.Hom.isFiberwiseInjective_pointsPullback)
    (hp' := EllObj.Hom.isFiberwiseInjective_pointsPullback) B ψ fun _ _ h ↦ h.comp hψ

/-- Restriction along `ψ` composes a naive structure with `ψ`. -/
@[simp]
theorem naiveLevelEquiv_naiveLevelMap_app {A' : Type} [Group A'] (ψ : A' →* A)
    (hψ : Function.Injective ψ) (X : EllObj B) (α : (naiveLevel B A).obj (op X)) :
    (naiveLevelEquiv X ((naiveLevelMap B ψ hψ).app (op X) α)).val = (naiveLevelEquiv X α).val.comp ψ
        :=
  homLevelEquiv_homLevelMap_app (hp := EllObj.Hom.isFiberwiseInjective_pointsPullback)
    (hp' := EllObj.Hom.isFiberwiseInjective_pointsPullback) ψ (fun _ _ h ↦ h.comp hψ) X α

/-- Restriction of naive structures along `ψ : A' →* A` commutes with the comparison
`naiveLevelRestrictIso`. -/
theorem naiveLevelMap_app_naiveLevelRestrictIso_inv_app {A' : Type} [Group A'] (ψ : A' →* A)
    (hψ : Function.Injective ψ) {B' : Scheme.{u}} (q : B' ⟶ B) (X : EllObj B')
    (α : (naiveLevel B' A).obj (op X)) :
    (naiveLevelMap B ψ hψ).app (op ((EllObj.map q).obj X))
        ((naiveLevelRestrictIso q).inv.app (op X) α) =
      (naiveLevelRestrictIso q).inv.app (op X) ((naiveLevelMap B' ψ hψ).app (op X) α) := by
  refine (naiveLevelEquiv ((EllObj.map q).obj X)).injective (Subtype.ext ?_)
  rw [naiveLevelEquiv_naiveLevelMap_app, naiveLevelEquiv_naiveLevelRestrictIso_inv_app]
  exact ((naiveLevelEquiv_naiveLevelRestrictIso_inv_app q X _).trans
    (naiveLevelEquiv_naiveLevelMap_app ψ hψ X α)).symm

/-- Two morphisms of moduli problems into the naive `A`-structures agree once they assign the same
homomorphism `A →* E(S)` to every structure. -/
@[ext]
theorem naiveLevel_hom_ext {P : ModuliProblem B} {f g : P ⟶ naiveLevel B A}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)),
      (naiveLevelEquiv X (f.app (op X) α)).val = (naiveLevelEquiv X (g.app (op X) α)).val) :
    f = g :=
  homLevel_hom_ext h

/-! ### The action of the automorphisms of `A` -/

variable (B A) in
/-- **The right action of the automorphisms of `A` on naive `A`-structures.** An automorphism `σ`
of `A` sends a naive `A`-structure `φ : A →* E(S)` to `φ ∘ σ`
(`naiveLevelEquiv_naiveLevelAction_hom_app`). Since `φ ∘ (σ ∘ τ) = (φ ∘ σ) ∘ τ`, this is a right
action, that is, a homomorphism from the opposite group `(Aut A)ᵐᵒᵖ` to the automorphisms of the
moduli problem. -/
noncomputable def naiveLevelAction : (MulAut A)ᵐᵒᵖ →* Aut (naiveLevel B A) :=
  homLevelAction (hp := EllObj.Hom.isFiberwiseInjective_pointsPullback) B A
    fun _ _ σ h ↦ h.comp σ.injective

/-- An automorphism `σ` of `A` sends a naive `A`-structure `φ` to `φ ∘ σ`. -/
@[simp]
theorem naiveLevelEquiv_naiveLevelAction_hom_app (σ : (MulAut A)ᵐᵒᵖ) (X : EllObj B)
    (α : (naiveLevel B A).obj (op X)) :
    (naiveLevelEquiv X ((naiveLevelAction B A σ).asIso.hom.app (op X) α)).val =
      (naiveLevelEquiv X α).val.comp σ.unop.toMonoidHom :=
  homLevelEquiv_homLevelAction_hom_app _ σ X α

/-- The inverse of the automorphism of the moduli problem given by `σ` sends a naive
`A`-structure `φ` to `φ ∘ σ⁻¹`. -/
@[simp]
theorem naiveLevelEquiv_naiveLevelAction_inv_app (σ : (MulAut A)ᵐᵒᵖ) (X : EllObj B)
    (α : (naiveLevel B A).obj (op X)) :
    (naiveLevelEquiv X ((naiveLevelAction B A σ).asIso.inv.app (op X) α)).val =
      (naiveLevelEquiv X α).val.comp σ.unop.symm.toMonoidHom :=
  homLevelEquiv_homLevelAction_inv_app _ σ X α

/-- **The action of the automorphisms of `A` on naive `A`-structures is free.** Over a nonempty
base, an automorphism of `A` fixing a naive `A`-structure is the identity, because a naive
structure is injective. Over the empty base every automorphism fixes the unique structure. -/
theorem actsFreely_naiveLevelAction : ActsFreely (naiveLevelAction B A) := by
  refine actsFreely_iff.mpr fun X _ σ α h ↦ ?_
  have h' := congrArg (fun α ↦ (naiveLevelEquiv X α).val) h
  simp only [naiveLevelEquiv_naiveLevelAction_hom_app] at h'
  refine MulOpposite.unop_injective (MulEquiv.ext fun a ↦ (naiveLevelEquiv X α).property.injective
      ?_)
  simpa using DFunLike.congr_fun h' a

/-! ### Rigidity -/

variable (B) in
/-- **Naive `A`-structures are rigid when `A` contains a full level pair.** If `A` contains `a` and
`b` with `a² ≠ 1`, `b ≠ 1`, `b ≠ a` and `b ≠ a⁻¹`, then an automorphism of an elliptic curve
`E/S` over the identity of `S` fixing a naive `A`-structure is the identity. No hypothesis is made
on the base. -/
theorem isRigid_naiveLevel {a b : A} (ha : a * a ≠ 1) (hb : b ≠ 1) (hba : b ≠ a)
    (hba' : b ≠ a⁻¹) : (naiveLevel B A).IsRigid := by
  refine (isRigid_iff _).mpr fun X σ hσ α hα ↦ ?_
  have hfix (c : A) :
      ((naiveLevelEquiv X α).val c).left ≫ σ.total = ((naiveLevelEquiv X α).val c).left := by
    have h := DFunLike.congr_fun (naiveLevelEquiv_map σ α) c
    rw [hα, MonoidHom.comp_apply, EllipticCurveGeom.eq_pointsPullback_iff] at h
    rw [h, hσ, Category.id_comp]
  refine EllObj.hom_ext ?_
  rw [EllObj.id_total]
  exact (naiveLevelEquiv X α).property.eq_id_of_isPullback ha hb hba hba' (hσ ▸ σ.isPullback)
    (by rw [σ.zero_total, hσ, Category.id_comp]) (hfix a) (hfix b)

variable (B) (N : ℕ)

/-- **The naive moduli problem `[Γ₁(N)]`** over `Ell/B`: a naive `[Γ₁(N)]`-structure on `(E/S)` is
a homomorphism `ℤ/Nℤ →* E(S)` injective on every fibre, that is, for `N ≠ 0`, an `S`-point `P` of
`E[N]` none of whose multiples `P, …, (N - 1)P` meets the zero section
(`EllipticCurveGeom.isFiberwiseInjective_zmod_iff`). It is the naive level structure of Katz and
Mazur over a base on which `N` is invertible. -/
noncomputable abbrev gammaOneNaive : ModuliProblem B :=
  naiveLevel B (Multiplicative (ZMod N))

/-- **The naive moduli problem `[Γ(N)]`** over `Ell/B`: a naive `[Γ(N)]`-structure on `(E/S)` is a
homomorphism `(ℤ/Nℤ)² →* E(S)` injective on every fibre. Over a base on which `N` is invertible,
it is a pair of `S`-points of `E[N]` forming a basis of the `N`-torsion in every geometric fibre
(`EllipticCurveGeom.isFiberwiseInjective_iff_range_eq_ker`). -/
noncomputable abbrev gammaNaive : ModuliProblem B :=
  naiveLevel B (Multiplicative (ZMod N × ZMod N))

/-- **Full level structures rigidify for `N ≥ 3`** (Katz–Mazur 2.7.2). An automorphism of an
elliptic curve `E/S` over the identity of `S` fixing a naive `[Γ(N)]`-structure `(P, Q)` is the
identity, because it fixes `P`, `Q` and `-P`, which are distinct in every fibre. No hypothesis is
made on the base, which may be nonreduced or non-affine. -/
theorem isRigid_gammaNaive (hN : 3 ≤ N) : (gammaNaive B N).IsRigid := by
  have : Fact (1 < N) := ⟨by omega⟩
  have h2 : (2 : ZMod N) ≠ 0 := fun h ↦
    Nat.not_dvd_of_pos_of_lt two_pos (by omega : 2 < N) ((ZMod.natCast_eq_zero_iff 2 N).mp h)
  refine isRigid_naiveLevel B (a := .ofAdd (1, 0)) (b := .ofAdd (0, 1)) ?_ ?_ ?_ ?_
  · rw [← ofAdd_add, Ne, ofAdd_eq_one, Prod.ext_iff]
    simp [one_add_one_eq_two, h2]
  · simp [Prod.ext_iff]
  · simp [Prod.ext_iff]
  · rw [← ofAdd_neg, Ne, Multiplicative.ofAdd.injective.eq_iff]
    simp [Prod.ext_iff]

/-- **Naive `[Γ₁(N)]`-structures rigidify for `N ≥ 4`.** An automorphism of an elliptic curve
`E/S` over the identity of `S` fixing a naive `[Γ₁(N)]`-structure `P` is the identity, because it
fixes `P`, `2P` and `-P`, which are distinct in every fibre. No hypothesis is made on the base. The
bound is sharp: on `Y² + Y = X³` over a field containing a primitive cube root of unity `ζ`, the
automorphism `(X, Y) ↦ (ζX, Y)` fixes the point `(0, 0)` of order `3`. -/
theorem isRigid_gammaOneNaive (hN : 4 ≤ N) : (gammaOneNaive B N).IsRigid := by
  have h (k : ℕ) (h0 : 0 < k) (hk : k < N) : (k : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h0 hk
  refine isRigid_naiveLevel B (a := .ofAdd 1) (b := .ofAdd 2) ?_ ?_ ?_ ?_
  · rw [← ofAdd_add, Ne, ofAdd_eq_one, one_add_one_eq_two]
    exact_mod_cast h 2 (by omega) (by omega)
  · rw [Ne, ofAdd_eq_one]
    exact_mod_cast h 2 (by omega) (by omega)
  · rw [Ne, Multiplicative.ofAdd.injective.eq_iff, ← sub_eq_zero]
    norm_num
    exact_mod_cast h 1 (by omega) (by omega)
  · rw [← ofAdd_neg, Ne, Multiplicative.ofAdd.injective.eq_iff, ← sub_eq_zero, sub_neg_eq_add]
    exact_mod_cast h 3 (by omega) (by omega)

/-- **The point projection `[Γ(N)] ⟶ [Γ₁(N)]`** of naive moduli problems, which keeps the second
point `Q = φ (0, 1)` of a naive `[Γ(N)]`-structure `φ` with column frame `(P, Q)ᵀ`, that is,
restricts `φ` along `z ↦ (0, z)`, the second-generator projection. It is invariant under the
matrices `!![a, b; c, d]` with `a = 1` and `c = 0` for the adjugate action `gammaNaiveAction`
(`gammaNaiveAction_hom_comp_gammaNaiveToGammaOneNaive`). When `N` is
invertible, `Q` is the second vector of the basis `(P, Q)` of the `N`-torsion. -/
noncomputable def gammaNaiveToGammaOneNaive : gammaNaive B N ⟶ gammaOneNaive B N :=
  naiveLevelMap B (AddMonoidHom.toMultiplicative (AddMonoidHom.inr (ZMod N) (ZMod N)))
    (Multiplicative.ofAdd.injective.comp (Prod.mk_right_injective 0))

/-- The point projection `[Γ(N)] ⟶ [Γ₁(N)]` restricts a naive `[Γ(N)]`-structure along
`z ↦ (0, z)`. -/
@[simp]
theorem naiveLevelEquiv_gammaNaiveToGammaOneNaive_app_apply (X : EllObj B)
    (α : (gammaNaive B N).obj (op X)) (z : Multiplicative (ZMod N)) :
    (naiveLevelEquiv X ((gammaNaiveToGammaOneNaive B N).app (op X) α)).val z =
      (naiveLevelEquiv X α).val (.ofAdd (0, z.toAdd)) :=
  DFunLike.congr_fun (naiveLevelEquiv_naiveLevelMap_app _ _ X α) z

/-- The point projection `[Γ(N)] ⟶ [Γ₁(N)]` commutes with the comparison `naiveLevelRestrictIso`. -/
theorem gammaNaiveToGammaOneNaive_app_naiveLevelRestrictIso_inv_app {B' : Scheme.{u}} (q : B' ⟶ B)
    (X : EllObj B') (α : (gammaNaive B' N).obj (op X)) :
    (gammaNaiveToGammaOneNaive B N).app (op ((EllObj.map q).obj X))
        ((naiveLevelRestrictIso q).inv.app (op X) α) =
      (naiveLevelRestrictIso q).inv.app (op X)
        ((gammaNaiveToGammaOneNaive B' N).app (op X) α) :=
  naiveLevelMap_app_naiveLevelRestrictIso_inv_app _ _ q X α

/-! ### Lowering the level of naive `[Γ(N)]`-structures -/

section Mul

variable {B N} {d k : ℕ}

variable (B) in
/-- **Lowering the full level.** For `N = d * k` with `k ≠ 0`, the morphism `[Γ(N)] ⟶ [Γ(d)]` of
naive moduli problems which sends a basis `(P, Q)` of the `N`-torsion to the basis `(kP, kQ)` of the
`d`-torsion. In terms of homomorphisms it is restriction along the multiplication by `k`,
`(ℤ/dℤ)² →* (ℤ/Nℤ)²`. -/
noncomputable def gammaNaiveMul (h : d * k = N) (hk : k ≠ 0) : gammaNaive B N ⟶ gammaNaive B d :=
  naiveLevelMap B (zmodProdMulCastHom k h) (zmodProdMulCastHom_injective h hk)

/-- The structure `(kP, kQ)` is `(P, Q)` composed with multiplication by `k`. -/
@[simp]
theorem naiveLevelEquiv_gammaNaiveMul_app (h : d * k = N) (hk : k ≠ 0) (X : EllObj B)
    (α : (gammaNaive B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaNaiveMul B h hk).app (op X) α)).val =
      (naiveLevelEquiv X α).val.comp (zmodProdMulCastHom k h) :=
  naiveLevelEquiv_naiveLevelMap_app _ _ X α

/-- The structure `(kP, kQ)` sends `(1, 0)` to `kP`. -/
theorem naiveLevelEquiv_gammaNaiveMul_app_one_zero (h : d * k = N) (hk : k ≠ 0) (X : EllObj B)
    (α : (gammaNaive B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaNaiveMul B h hk).app (op X) α)).val (.ofAdd (1, 0)) =
      (naiveLevelEquiv X α).val (.ofAdd (1, 0)) ^ k := by
  rw [naiveLevelEquiv_gammaNaiveMul_app, MonoidHom.comp_apply, zmodProdMulCastHom_ofAdd_one_zero,
    map_pow]

/-- The structure `(kP, kQ)` sends `(0, 1)` to `kQ`. -/
theorem naiveLevelEquiv_gammaNaiveMul_app_zero_one (h : d * k = N) (hk : k ≠ 0) (X : EllObj B)
    (α : (gammaNaive B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaNaiveMul B h hk).app (op X) α)).val (.ofAdd (0, 1)) =
      (naiveLevelEquiv X α).val (.ofAdd (0, 1)) ^ k := by
  rw [naiveLevelEquiv_gammaNaiveMul_app, MonoidHom.comp_apply, zmodProdMulCastHom_ofAdd_zero_one,
    map_pow]

/-- Multiplication by `1` does not change a naive `[Γ(N)]`-structure. -/
@[simp]
theorem gammaNaiveMul_one : gammaNaiveMul B (mul_one N) one_ne_zero = 𝟙 (gammaNaive B N) :=
  naiveLevel_hom_ext fun X α ↦ by simp

/-- Lowering the full level in two steps, by `k` and then by `k'`, is lowering it by `k' * k`. -/
@[reassoc]
theorem gammaNaiveMul_comp_gammaNaiveMul {d' k' : ℕ} (h : d * k = N) (hk : k ≠ 0)
    (h' : d' * k' = d) (hk' : k' ≠ 0) (h'' : d' * (k' * k) = N) :
    gammaNaiveMul B h hk ≫ gammaNaiveMul B h' hk' =
      gammaNaiveMul B h'' (mul_ne_zero hk' hk) :=
  naiveLevel_hom_ext fun X α ↦ by
    simp [MonoidHom.comp_assoc, zmodProdMulCastHom_comp_zmodProdMulCastHom h' h h'']

/-- Lowering the full level commutes with the comparison `naiveLevelRestrictIso`. -/
theorem gammaNaiveMul_app_naiveLevelRestrictIso_inv_app {B' : Scheme.{u}} (q : B' ⟶ B)
    (h : d * k = N) (hk : k ≠ 0) (X : EllObj B') (α : (gammaNaive B' N).obj (op X)) :
    (gammaNaiveMul B h hk).app (op ((EllObj.map q).obj X))
        ((naiveLevelRestrictIso q).inv.app (op X) α) =
      (naiveLevelRestrictIso q).inv.app (op X) ((gammaNaiveMul B' h hk).app (op X) α) :=
  naiveLevelMap_app_naiveLevelRestrictIso_inv_app _ _ q X α

end Mul

/-! ### Naive level structures as points of `E[N]` -/

section Points

variable {B N} [NeZero N]

/-- **Naive `[Γ₁(N)]`-structures are points of `E[N]`.** For `N ≠ 0`, a naive
`[Γ₁(N)]`-structure `φ` on `(E/S)` is determined by the `S`-point `P = φ 1` of `E[N]`, and the
`S`-points of `E[N]` arising this way are those of exact order `N` in every fibre: none of
`P, 2P, …, (N - 1)P` meets the zero section (`EllipticCurveGeom.isFiberwiseInjective_zmod_iff`). -/
noncomputable def gammaOneNaiveEquiv (X : EllObj B) :
    (gammaOneNaive B N).obj (op X) ≃
      {P : 𝟙_ (Over X.base) ⟶ (X.curve.torsion N).X //
        ∀ k : ℕ, 0 < k → k < N → ∀ s, ((P ≫ X.curve.torsionι N) ^ k).left s ≠ X.curve.zero s} :=
  (naiveLevelEquiv X).trans <|
    ((zmodMonoidHomEquiv N _).trans <| (Equiv.subtypeEquivRight fun _ ↦ by
      rw [zpow_natCast]).trans (X.curve.torsionPointsEquiv N _)).subtypeEquiv fun φ ↦ by
      rw [EllipticCurveGeom.isFiberwiseInjective_zmod_iff]
      simp

/-- The `S`-point of `E[N]` of a naive `[Γ₁(N)]`-structure `φ` is `φ 1`. -/
@[simp]
theorem gammaOneNaiveEquiv_apply_torsionι (X : EllObj B) (α : (gammaOneNaive B N).obj (op X)) :
    (gammaOneNaiveEquiv X α).val ≫ X.curve.torsionι N = (naiveLevelEquiv X α).val (.ofAdd 1) :=
  (X.curve.torsionPointsEquiv_apply_torsionι _ _ _).trans (coe_zmodMonoidHomEquiv_apply _)

/-- The naive `[Γ₁(N)]`-structure of an `S`-point `P` of `E[N]` sends `a` to `aP`. -/
@[simp]
theorem naiveLevelEquiv_gammaOneNaiveEquiv_symm_apply (X : EllObj B)
    (P : {P : 𝟙_ (Over X.base) ⟶ (X.curve.torsion N).X //
      ∀ k : ℕ, 0 < k → k < N → ∀ s, ((P ≫ X.curve.torsionι N) ^ k).left s ≠ X.curve.zero s})
    (a : ZMod N) :
    (naiveLevelEquiv X ((gammaOneNaiveEquiv X).symm P)).val (.ofAdd a) =
      (P.val ≫ X.curve.torsionι N) ^ a.val := by
  simp [gammaOneNaiveEquiv]

/-- The `S`-point of `E[N]` of the pull-back of a naive `[Γ₁(N)]`-structure along an arrow `φ` of
`Ell/B` is the base change along `φ` of its `S`-point of `E[N]`. -/
theorem gammaOneNaiveEquiv_map_torsionι {X Y : EllObj B} (φ : X ⟶ Y)
    (α : (gammaOneNaive B N).obj (op Y)) :
    (gammaOneNaiveEquiv X ((gammaOneNaive B N).map φ.op α)).val ≫ X.curve.torsionι N =
      EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total
        ((gammaOneNaiveEquiv Y α).val ≫ Y.curve.torsionι N) := by
  simp

/-- **Naive `[Γ(N)]`-structures are pairs of points of `E[N]`.** For `N ≠ 0`, a naive
`[Γ(N)]`-structure `φ` on `(E/S)` is determined by the pair `(P, Q) = (φ (1, 0), φ (0, 1))` of
`S`-points of `E[N]`, and the pairs arising this way are those none of whose combinations `aP + bQ`
with `(a, b) ≠ 0` meets the zero section (`EllipticCurveGeom.isFiberwiseInjective_zmod_prod_iff`).
When `N` is invertible on `S`, these are the pairs forming a basis of the `N`-torsion in every
geometric fibre. -/
noncomputable def gammaNaiveEquiv (X : EllObj B) :
    (gammaNaive B N).obj (op X) ≃
      {PQ : (𝟙_ (Over X.base) ⟶ (X.curve.torsion N).X) ×
          (𝟙_ (Over X.base) ⟶ (X.curve.torsion N).X) //
        ∀ a b : ZMod N, (a, b) ≠ 0 → ∀ s, ((PQ.1 ≫ X.curve.torsionι N) ^ a.val *
          (PQ.2 ≫ X.curve.torsionι N) ^ b.val).left s ≠ X.curve.zero s} :=
  (naiveLevelEquiv X).trans <| ((zmodProdMonoidHomEquiv N _).trans <|
    ((Equiv.subtypeEquivRight fun _ ↦ by rw [zpow_natCast]).trans
      (X.curve.torsionPointsEquiv N _)).prodCongr
    ((Equiv.subtypeEquivRight fun _ ↦ by rw [zpow_natCast]).trans
      (X.curve.torsionPointsEquiv N _))).subtypeEquiv fun φ ↦ by
      rw [EllipticCurveGeom.isFiberwiseInjective_zmod_prod_iff]
      simp

/-- The first `S`-point `P` of `E[N]` of a naive `[Γ(N)]`-structure `φ` is `φ (1, 0)`. -/
@[simp]
theorem gammaNaiveEquiv_apply_fst_torsionι (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaNaiveEquiv X α).val.1 ≫ X.curve.torsionι N = (naiveLevelEquiv X α).val (.ofAdd (1, 0)) :=
  (X.curve.torsionPointsEquiv_apply_torsionι _ _ _).trans (coe_zmodProdMonoidHomEquiv_apply_fst _)

/-- The second `S`-point `Q` of `E[N]` of a naive `[Γ(N)]`-structure `φ` is `φ (0, 1)`. -/
@[simp]
theorem gammaNaiveEquiv_apply_snd_torsionι (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaNaiveEquiv X α).val.2 ≫ X.curve.torsionι N = (naiveLevelEquiv X α).val (.ofAdd (0, 1)) :=
  (X.curve.torsionPointsEquiv_apply_torsionι _ _ _).trans (coe_zmodProdMonoidHomEquiv_apply_snd _)

/-- The naive `[Γ(N)]`-structure of a pair `(P, Q)` of `S`-points of `E[N]` sends `(a, b)` to
`aP + bQ`. -/
@[simp]
theorem naiveLevelEquiv_gammaNaiveEquiv_symm_apply (X : EllObj B)
    (PQ : {PQ : (𝟙_ (Over X.base) ⟶ (X.curve.torsion N).X) ×
        (𝟙_ (Over X.base) ⟶ (X.curve.torsion N).X) //
      ∀ a b : ZMod N, (a, b) ≠ 0 → ∀ s, ((PQ.1 ≫ X.curve.torsionι N) ^ a.val *
        (PQ.2 ≫ X.curve.torsionι N) ^ b.val).left s ≠ X.curve.zero s})
    (a b : ZMod N) :
    (naiveLevelEquiv X ((gammaNaiveEquiv X).symm PQ)).val (.ofAdd (a, b)) =
      (PQ.val.1 ≫ X.curve.torsionι N) ^ a.val * (PQ.val.2 ≫ X.curve.torsionι N) ^ b.val := by
  simp [gammaNaiveEquiv]

/-- The first `S`-point of `E[N]` of the pull-back of a naive `[Γ(N)]`-structure along an arrow `φ`
of `Ell/B` is the base change along `φ` of its first `S`-point of `E[N]`. -/
theorem gammaNaiveEquiv_map_fst_torsionι {X Y : EllObj B} (φ : X ⟶ Y)
    (α : (gammaNaive B N).obj (op Y)) :
    (gammaNaiveEquiv X ((gammaNaive B N).map φ.op α)).val.1 ≫ X.curve.torsionι N =
      EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total
        ((gammaNaiveEquiv Y α).val.1 ≫ Y.curve.torsionι N) := by
  simp

/-- The second `S`-point of `E[N]` of the pull-back of a naive `[Γ(N)]`-structure along an arrow
`φ` of `Ell/B` is the base change along `φ` of its second `S`-point of `E[N]`. -/
theorem gammaNaiveEquiv_map_snd_torsionι {X Y : EllObj B} (φ : X ⟶ Y)
    (α : (gammaNaive B N).obj (op Y)) :
    (gammaNaiveEquiv X ((gammaNaive B N).map φ.op α)).val.2 ≫ X.curve.torsionι N =
      EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total
        ((gammaNaiveEquiv Y α).val.2 ≫ Y.curve.torsionι N) := by
  simp

/-- The first `S`-point of `E[d]` of the naive `[Γ(d)]`-structure `(kP, kQ)` is `kP`. -/
theorem gammaNaiveEquiv_gammaNaiveMul_app_fst_torsionι {d k : ℕ} [NeZero d] (h : d * k = N)
    (hk : k ≠ 0) (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaNaiveEquiv X ((gammaNaiveMul B h hk).app (op X) α)).val.1 ≫ X.curve.torsionι d =
      ((gammaNaiveEquiv X α).val.1 ≫ X.curve.torsionι N) ^ k := by
  rw [gammaNaiveEquiv_apply_fst_torsionι, gammaNaiveEquiv_apply_fst_torsionι,
    naiveLevelEquiv_gammaNaiveMul_app_one_zero]

/-- The second `S`-point of `E[d]` of the naive `[Γ(d)]`-structure `(kP, kQ)` is `kQ`. -/
theorem gammaNaiveEquiv_gammaNaiveMul_app_snd_torsionι {d k : ℕ} [NeZero d] (h : d * k = N)
    (hk : k ≠ 0) (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaNaiveEquiv X ((gammaNaiveMul B h hk).app (op X) α)).val.2 ≫ X.curve.torsionι d =
      ((gammaNaiveEquiv X α).val.2 ≫ X.curve.torsionι N) ^ k := by
  rw [gammaNaiveEquiv_apply_snd_torsionι, gammaNaiveEquiv_apply_snd_torsionι,
    naiveLevelEquiv_gammaNaiveMul_app_zero_one]

end Points

/-! ### The action of `GL₂(ℤ/Nℤ)` on naive `[Γ(N)]`-structures -/

section GeneralLinear

open Matrix.GeneralLinearGroup (adjugateTranspose adjugateTranspose_adjugateTranspose)

variable {B N}

variable (B N) in
/-- **The adjugate right action of `GL₂(ℤ/Nℤ)` on the naive moduli problem `[Γ(N)]`.** A naive
`[Γ(N)]`-structure `φ : (ℤ/Nℤ)² →* E(S)` is read as the column frame `F = (P, Q)ᵀ` with
`P = φ (1, 0)` and `Q = φ (0, 1)`, and a matrix `g = !![a, b; c, d]` sends it to `φ ∘ adj(g)ᵀ`,
where `adj(g)ᵀ` (`Matrix.GeneralLinearGroup.adjugateTranspose`) acts on `(ℤ/Nℤ)²` by
multiplication of column vectors (`TauCeti.zmodProdMulAutEquiv`). The new frame is
`F · g = adj(g) F = (dP - bQ, -cP + aQ)ᵀ` (`naiveLevelEquiv_gammaNaiveAction_hom_app_apply`). Since
`adj(g h)ᵀ = adj(g)ᵀ adj(h)ᵀ`, `(F · g) · h = F · (g h)`: this is a right action, a homomorphism
from `(GL₂(ℤ/Nℤ))ᵐᵒᵖ`. The composition and identity laws are `map_mul` and `map_one` of this
homomorphism: as `MulOpposite.op (g * h) = .op h * .op g` and `Aut.mul_asIso`, the automorphism of
`g * h` is that of `g` followed by that of `h`. Each automorphism is a natural transformation, and
its naturality (`CategoryTheory.NatTrans.naturality_apply`) is the compatibility of the action with
pull-back along arrows of `Ell/B`. On the source coordinates, the row `(Q, -P)`, it is the right
action on row vectors used by Katz and Mazur: `(Q, -P) g = (aQ - cP, bQ - dP)`. -/
noncomputable def gammaNaiveAction : (GL (Fin 2) (ZMod N))ᵐᵒᵖ →* Aut (gammaNaive B N) :=
  (naiveLevelAction B _).comp (MonoidHom.op
    ((zmodProdMulAutEquiv N).toMonoidHom.comp adjugateTranspose))

/-- The adjugate action of a matrix `g` is the action of the automorphism `adj(g)ᵀ` of
`(ℤ/Nℤ)²` on naive structures. -/
theorem gammaNaiveAction_apply (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) :
    gammaNaiveAction B N g =
      naiveLevelAction B _ (.op (zmodProdMulAutEquiv N (adjugateTranspose g.unop))) :=
  (rfl)

/-- A matrix `g` sends a naive `[Γ(N)]`-structure `φ : (ℤ/Nℤ)² →* E(S)` to `φ ∘ adj(g)ᵀ`. -/
@[simp]
theorem naiveLevelEquiv_gammaNaiveAction_hom_app (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) (X : EllObj B)
    (α : (gammaNaive B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaNaiveAction B N g).asIso.hom.app (op X) α)).val =
      (naiveLevelEquiv X α).val.comp
        (zmodProdMulAutEquiv N (adjugateTranspose g.unop)).toMonoidHom :=
  naiveLevelEquiv_naiveLevelAction_hom_app _ X α

/-- The inverse of the automorphism of `[Γ(N)]` given by a matrix `g` sends a naive
`[Γ(N)]`-structure `φ : (ℤ/Nℤ)² →* E(S)` to `φ ∘ (adj(g)ᵀ)⁻¹`. -/
@[simp]
theorem naiveLevelEquiv_gammaNaiveAction_inv_app (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) (X : EllObj B)
    (α : (gammaNaive B N).obj (op X)) :
    (naiveLevelEquiv X ((gammaNaiveAction B N g).asIso.inv.app (op X) α)).val =
      (naiveLevelEquiv X α).val.comp
        (zmodProdMulAutEquiv N (adjugateTranspose g.unop)).symm.toMonoidHom :=
  naiveLevelEquiv_naiveLevelAction_inv_app _ X α

/-- **`GL₂(ℤ/Nℤ)` acts freely on naive full level-`N` structures**, by change of basis. -/
theorem actsFreely_gammaNaiveAction : ActsFreely (gammaNaiveAction B N) := by
  -- the adjugate transpose is an involution in size two, hence injective
  have hadj : Function.Injective (adjugateTranspose (n := Fin 2) (R := ZMod N)) :=
    Function.LeftInverse.injective (adjugateTranspose_adjugateTranspose (Fintype.card_fin 2))
  rw [gammaNaiveAction]
  refine actsFreely_naiveLevelAction.comp fun g g' h ↦ MulOpposite.unop_injective (hadj ?_)
  simpa using h

/-- For `N ≠ 0`, the group `GL₂(ℤ/Nℤ)` permutes transitively the naive full level-`N` structures on
an elliptic curve over an algebraically closed field: they are the bases of its `N`-torsion if `N`
is invertible in the field, and there are none otherwise. -/
theorem actsTransitivelyOnGeometricPoints_gammaNaiveAction [NeZero N] :
    ActsTransitivelyOnGeometricPoints (gammaNaiveAction B N) := by
  refine actsTransitivelyOnGeometricPoints_iff.mpr fun K _ _ s E β β' ↦ ?_
  let X : EllObj B := ⟨_, s, E⟩
  have hK : (N : K) ≠ 0 := by
    let z : Spec (.of K) := default
    exact (Spec.natCast_residueField_ne_zero_iff z).mp
      (EllipticCurveGeom.IsFiberwiseInjective.natCast_residueField_ne_zero
        (naiveLevelEquiv X β).property z)
  obtain ⟨g, hg, -⟩ := EllipticCurveGeom.IsFiberwiseInjective.existsUnique_eq_comp E hK
    (naiveLevelEquiv X β).property (naiveLevelEquiv X β').property
  refine ⟨.op (adjugateTranspose g), (naiveLevelEquiv X).injective (Subtype.ext ?_)⟩
  rw [naiveLevelEquiv_gammaNaiveAction_hom_app, MulOpposite.unop_op,
    adjugateTranspose_adjugateTranspose (Fintype.card_fin 2)]
  exact hg.symm

variable (B) in
/-- **The point projection is invariant under `Γ₁`.** A matrix `g = !![a, b; c, d]` of
`TauCeti.GL2Gamma1`, that is, with `a = 1` and `c = 0`, sends the column frame `(P, Q)ᵀ` to
`(dP - bQ, Q)ᵀ`, keeping the second point `Q`, so the point projection `[Γ(N)] ⟶ [Γ₁(N)]` is
invariant under it. -/
theorem gammaNaiveAction_hom_comp_gammaNaiveToGammaOneNaive {g : GL (Fin 2) (ZMod N)}
    (hg : g ∈ GL2Gamma1 (ZMod N)) :
    (gammaNaiveAction B N (.op g)).asIso.hom ≫ gammaNaiveToGammaOneNaive B N =
      gammaNaiveToGammaOneNaive B N := by
  obtain ⟨h₀₀, h₁₀⟩ := GL2Gamma1.mem_iff.mp hg
  ext X α z
  simp [Matrix.adjugate_fin_two, h₀₀, h₁₀]

/-- **The stabiliser of the retained point is `Γ₁`.** Over a nonempty base, the adjugate action of
`g = !![a, b; c, d]` keeps the second point `Q` of a naive `[Γ(N)]`-structure exactly when `g` lies
in `TauCeti.GL2Gamma1`, that is, `a = 1` and `c = 0`: the new second point is `-cP + aQ`, and a
naive structure over a nonempty base is injective. Over the empty base the unique structure is
fixed by every matrix, so the base must be nonempty. -/
theorem gammaNaiveToGammaOneNaive_app_gammaNaiveAction_hom_app_eq_iff {X : EllObj B}
    [Nonempty X.base] {g : GL (Fin 2) (ZMod N)} {α : (gammaNaive B N).obj (op X)} :
    (gammaNaiveToGammaOneNaive B N).app (op X)
        ((gammaNaiveAction B N (.op g)).asIso.hom.app (op X) α) =
      (gammaNaiveToGammaOneNaive B N).app (op X) α ↔ g ∈ GL2Gamma1 (ZMod N) := by
  rw [GL2Gamma1.mem_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h₀₀, h₁₀⟩ ↦ ?_⟩
  · have hQ : (naiveLevelEquiv X α).val (.ofAdd (-g 1 0, g 0 0)) =
        (naiveLevelEquiv X α).val (.ofAdd (0, 1)) := by
      simpa [Matrix.adjugate_fin_two] using
        congrArg (fun β ↦ (naiveLevelEquiv X β).val (.ofAdd 1)) h
    obtain ⟨hc, ha⟩ := Prod.ext_iff.mp
      (Multiplicative.ofAdd.injective ((naiveLevelEquiv X α).property.injective hQ))
    exact ⟨ha, neg_eq_zero.mp hc⟩
  · refine (naiveLevelEquiv X).injective (Subtype.ext (MonoidHom.ext fun z ↦ ?_))
    simp [Matrix.adjugate_fin_two, h₀₀, h₁₀]

/-- **Lowering the full level is equivariant**: a matrix over `ℤ/Nℤ` acts on `(kP, kQ)` through its
reduction modulo `d`. -/
@[reassoc (attr := simp)]
theorem gammaNaiveAction_hom_comp_gammaNaiveMul {d k : ℕ} (h : d * k = N)
    (hk : k ≠ 0) (g : GL (Fin 2) (ZMod N)) :
    (gammaNaiveAction B N (.op g)).asIso.hom ≫ gammaNaiveMul B h hk =
      gammaNaiveMul B h hk ≫ (gammaNaiveAction B d (.op
        (Matrix.GeneralLinearGroup.map (ZMod.castHom (Dvd.intro k h) (ZMod d)) g))).asIso.hom :=
  naiveLevel_hom_ext fun X α ↦ by
    simp [-MulEquiv.toMonoidHom_eq_coe, MonoidHom.comp_assoc,
      zmodProdMulAutEquiv_comp_zmodProdMulCastHom]

variable [NeZero N]

/-- **The adjugate action in coordinates.** Let `P` and `Q` be the two points of `E[N]` of a naive
`[Γ(N)]`-structure `φ`. For `g = !![a, b; c, d]`, the structure `φ · g` sends `(x, y)` to
`(dx - cy) P + (ay - bx) Q`. -/
theorem naiveLevelEquiv_gammaNaiveAction_hom_app_apply (g : GL (Fin 2) (ZMod N)) (X : EllObj B)
    (α : (gammaNaive B N).obj (op X)) (x y : ZMod N) :
    (naiveLevelEquiv X ((gammaNaiveAction B N (.op g)).asIso.hom.app (op X) α)).val
        (.ofAdd (x, y)) =
      ((gammaNaiveEquiv X α).val.1 ≫ X.curve.torsionι N) ^ (g 1 1 * x - g 1 0 * y).val *
        ((gammaNaiveEquiv X α).val.2 ≫ X.curve.torsionι N) ^ (g 0 0 * y - g 0 1 * x).val := by
  rw [← naiveLevelEquiv_gammaNaiveEquiv_symm_apply, Equiv.symm_apply_apply]
  simp [Matrix.adjugate_fin_two, sub_eq_add_neg, add_comm]

/-- **The adjugate action, first point.** The first point of `E[N]` of the naive
`[Γ(N)]`-structure `(P, Q)ᵀ · g` is `dP - bQ`, for `g = !![a, b; c, d]`. -/
theorem gammaNaiveEquiv_gammaNaiveAction_hom_app_fst_torsionι (g : GL (Fin 2) (ZMod N))
    (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaNaiveEquiv X ((gammaNaiveAction B N (.op g)).asIso.hom.app (op X) α)).val.1 ≫
        X.curve.torsionι N =
      ((gammaNaiveEquiv X α).val.1 ≫ X.curve.torsionι N) ^ (g 1 1).val *
        ((gammaNaiveEquiv X α).val.2 ≫ X.curve.torsionι N) ^ (-g 0 1).val := by
  simpa using naiveLevelEquiv_gammaNaiveAction_hom_app_apply g X α 1 0

/-- **The adjugate action, second point.** The second point of `E[N]` of the naive
`[Γ(N)]`-structure `(P, Q)ᵀ · g` is `-cP + aQ`, for `g = !![a, b; c, d]`. -/
theorem gammaNaiveEquiv_gammaNaiveAction_hom_app_snd_torsionι (g : GL (Fin 2) (ZMod N))
    (X : EllObj B) (α : (gammaNaive B N).obj (op X)) :
    (gammaNaiveEquiv X ((gammaNaiveAction B N (.op g)).asIso.hom.app (op X) α)).val.2 ≫
        X.curve.torsionι N =
      ((gammaNaiveEquiv X α).val.1 ≫ X.curve.torsionι N) ^ (-g 1 0).val *
        ((gammaNaiveEquiv X α).val.2 ≫ X.curve.torsionι N) ^ (g 0 0).val := by
  simpa using naiveLevelEquiv_gammaNaiveAction_hom_app_apply g X α 0 1

end GeneralLinear

/-! ### Relative representability -/

section Representable

open EllipticCurveGeom

variable {B} {X : EllObj B}

/-- **Injectivity on fibres of a base change, read on the original curve.** For an object
`X = (E/S)` of `Ell/B` and a scheme `T` over `S`, a homomorphism `φ : A →* E_T(T)` is injective on
every fibre of the base change `E_T` exactly when, for every `a ≠ 1`, the point of `E` with values
in `T` given by `φ a` (`EllObj.baseChangePointsEquiv`) misses the zero section of `E` at every
point of `T`. -/
theorem isFiberwiseInjective_baseChange_iff {A : Type*} [Group A] {T : Over X.base}
    {φ : A →* (𝟙_ (Over (X.baseChangeFunctor.obj T).base) ⟶
      Over.mk (X.baseChangeFunctor.obj T).curve.structureMap)} :
    (X.baseChangeFunctor.obj T).curve.IsFiberwiseInjective φ ↔
      ∀ a, a ≠ 1 → ∀ t, (X.baseChangePointsEquiv T (φ a)).left t ≠ X.curve.zero (T.hom t) := by
  rw [EllipticCurveGeom.isFiberwiseInjective_iff]
  refine forall₂_congr fun a _ ↦ forall_congr' fun t ↦ Iff.not ?_
  refine (EllipticCurveGeom.left_apply_eq_zero_iff_of_isPullback
    (X.baseChangeFunctorHom T).isPullback (X.baseChangeFunctorHom T).zero_total (φ a) t).trans ?_
  rw [← Scheme.Hom.comp_apply, ← EllObj.baseChangePointsEquiv_apply_left,
    EllObj.baseChangeFunctorHom_base]
  -- the two sides differ only in the type of `t`: the base `(X.baseChangeFunctor.obj T).base` of
  -- the base change is `T.left` by definition
  exact Iff.rfl

section NaiveLocusHom

variable {A : Type*} [Group A] {H : Over X.base} (u : A →* (H ⟶ Over.mk X.curve.structureMap))
  [Finite A]

/-- **The naive structure of a point of the naive locus.** For a point `y` of the naive locus of
`u` with values in a scheme `T` over `S`, the homomorphism `A →* E_T(T)` sending `a` to the
`T`-point of the base change `E_T` given by the point `y ≫ u a` of `E` with values in `T`. It is
injective on every fibre (`isFiberwiseInjective_naiveLocusHom`). -/
noncomputable def naiveLocusHom {T : Over X.base} (y : T ⟶ naiveLocusOver u) :
    A →* (𝟙_ (Over (X.baseChangeFunctor.obj T).base) ⟶
      Over.mk (X.baseChangeFunctor.obj T).curve.structureMap) :=
  { toFun a := (X.baseChangePointsEquiv T).symm (y ≫ naiveLocusι u ≫ u a)
    map_one' := by simp
    map_mul' a b := by simp [MonObj.comp_mul] }

/-- Under `baseChangePointsEquiv`, the point `naiveLocusHom u y a` of the base change `E_T` is
the point `y ≫ naiveLocusι u ≫ u a` of `E` with values in `T`. -/
@[simp]
theorem baseChangePointsEquiv_naiveLocusHom {T : Over X.base} (y : T ⟶ naiveLocusOver u) (a : A) :
    X.baseChangePointsEquiv T (naiveLocusHom u y a) = y ≫ naiveLocusι u ≫ u a :=
  MulEquiv.apply_symm_apply _ _

/-- The naive structure of a point of the naive locus is injective on every fibre. -/
theorem isFiberwiseInjective_naiveLocusHom {T : Over X.base} (y : T ⟶ naiveLocusOver u) :
    (X.baseChangeFunctor.obj T).curve.IsFiberwiseInjective (naiveLocusHom u y) := by
  rw [isFiberwiseInjective_baseChange_iff]
  simp_rw [baseChangePointsEquiv_naiveLocusHom, ← Category.assoc]
  refine (range_left_subset_naiveLocus_iff u _).mp ?_
  rintro _ ⟨t, rfl⟩
  rw [Over.comp_left, Scheme.Hom.comp_apply, naiveLocusι_left, ← coe_naiveLocusOpens u,
    ← Scheme.Opens.range_ι]
  exact ⟨_, rfl⟩

end NaiveLocusHom

variable {A : Type} [Group A] {H : Over X.base} (u : A →* (H ⟶ Over.mk X.curve.structureMap))
  [Finite A]

variable (hu : ∀ (T : Over X.base) (φ : A →* (T ⟶ Over.mk X.curve.structureMap)),
  ∃! x : T ⟶ H, ∀ a, x ≫ u a = φ a)

include hu in
private theorem bijective_naiveLocusHom (T : Over X.base) :
    Function.Bijective fun y : T ⟶ naiveLocusOver u ↦ (naiveLevelEquiv _).symm
      ⟨naiveLocusHom u y, isFiberwiseInjective_naiveLocusHom u y⟩ := by
  refine ⟨fun y y' h ↦ ?_, fun α ↦ ?_⟩
  · have h' := congrArg (fun α ↦ (naiveLevelEquiv _ α).val) h
    simp only [Equiv.apply_symm_apply] at h'
    have hyy' : ∀ a, (y' ≫ naiveLocusι u) ≫ u a = (y ≫ naiveLocusι u) ≫ u a := fun a ↦ by
      simpa using (congrArg (X.baseChangePointsEquiv T) (DFunLike.congr_fun h' a)).symm
    rw [← cancel_mono (naiveLocusι u)]
    exact (hu T ((X.baseChangePointsEquiv T).toMonoidHom.comp (naiveLocusHom u y))).unique
      (fun a ↦ by simp) (fun a ↦ by simpa using hyy' a)
  · obtain ⟨⟨ψ, hψ⟩, rfl⟩ := (naiveLevelEquiv _).symm.surjective α
    obtain ⟨x, hx, -⟩ := hu T ((X.baseChangePointsEquiv T).toMonoidHom.comp ψ)
    have hrange : Set.range x.left ⊆ naiveLocus u := by
      rw [range_left_subset_naiveLocus_iff]
      simpa [hx] using isFiberwiseInjective_baseChange_iff.mp hψ
    let y : T ⟶ naiveLocusOver u := Over.homMk (IsOpenImmersion.lift (naiveLocusOpens u).ι
      x.left (by rwa [Scheme.Opens.range_ι, coe_naiveLocusOpens])) (by simp)
    have hy : y ≫ naiveLocusι u = x := by
      ext1
      simp [y]
    refine ⟨y, congrArg _ (Subtype.ext (MonoidHom.ext fun a ↦ ?_))⟩
    apply (X.baseChangePointsEquiv T).injective
    simpa [reassoc_of% hy] using hx a

/-- **The naive structures given by the naive locus.** For a universal homomorphism `u`, the points
of the naive locus of `u` with values in a scheme `T` over `S` correspond to the naive
`A`-structures on the base change `E_T`, a point `y` corresponding to `naiveLocusHom u y`. -/
noncomputable def naiveLocusEquiv (T : Over X.base) :
    (T ⟶ naiveLocusOver u) ≃ (naiveLevel B A).obj (op (X.baseChangeFunctor.obj T)) :=
  Equiv.ofBijective _ (bijective_naiveLocusHom u hu T)

/-- The naive structure corresponding to a point `y` of the naive locus is `naiveLocusHom u y`. -/
@[simp]
theorem naiveLevelEquiv_naiveLocusEquiv {T : Over X.base} (y : T ⟶ naiveLocusOver u) :
    (naiveLevelEquiv _ (naiveLocusEquiv u hu T y)).val = naiveLocusHom u y := by
  simp [naiveLocusEquiv]

/-- The correspondence `naiveLocusEquiv` is natural in the scheme `T` over `S`. -/
theorem naiveLocusEquiv_comp {T' T : Over X.base} (f : T' ⟶ T) (y : T ⟶ naiveLocusOver u) :
    naiveLocusEquiv u hu T' (f ≫ y) =
      (naiveLevel B A).map (X.baseChangeFunctor.map f).op (naiveLocusEquiv u hu T y) := by
  refine (naiveLevelEquiv _).injective (Subtype.ext (MonoidHom.ext fun a ↦ ?_))
  apply (X.baseChangePointsEquiv T').injective
  simp only [naiveLevelEquiv_map, naiveLevelEquiv_naiveLocusEquiv, MonoidHom.coe_comp,
    Function.comp_apply]
  rw [EllObj.baseChangePointsEquiv_pointsPullback]
  simp

/-- **Naive structures are represented by the naive locus.** Let `X = (E/S)` be an object of
`Ell/B`, `A` a finite group, and `u : A →* E(H)` a universal homomorphism to the points of `E` with
values in a scheme `H` over `S`: every homomorphism `φ : A →* E(T)`, for `T` over `S`, is
`a ↦ x ≫ u a` for a unique point `x` of `H` with values in `T`. Then the naive `A`-structures on the
base changes `E_T` are represented by the open subscheme of `H` on which `u` is injective on
fibres (`naiveLocusEquiv`). -/
noncomputable def naiveLevelRepresentableBy :
    ((naiveLevel B A).fibre X).RepresentableBy (naiveLocusOver u) where
  homEquiv {T} := naiveLocusEquiv u hu T
  homEquiv_comp f y := naiveLocusEquiv_comp u hu f y

end Representable

/-! ### Surjectivity where `N` is invertible -/

section Surjective

variable {B} {A : Type} [Group A]

/-- **Naive structures exist over geometric points.** Let `A` be a group embedding in `(ℤ/Nℤ)²`, and
let `𝒫_{E/S}` represent the naive `A`-structures on an elliptic curve `E/S`. Every point `s` of `S`
at which `N` is invertible lies in the image of `𝒫_{E/S}`: over an algebraic closure of the residue
field of `s` the `N`-torsion of `E` is `(ℤ/Nℤ)²` (`EllipticCurveGeom.exists_isFiberwiseInjective`),
so `E` has a naive `A`-structure there. -/
theorem mem_range_naiveLevel_rep_hom (D : (naiveLevel B A).RelRepData) {N : ℕ}
    {ψ : A →* Multiplicative (ZMod N × ZMod N)} (hψ : Function.Injective ψ) (X : EllObj B)
    {s : X.base} (hs : (N : X.base.residueField s) ≠ 0) : s ∈ Set.range (D.rep X).hom := by
  let L := AlgebraicClosure (X.base.residueField s)
  let t : Spec (.of L) ⟶ X.base := X.base.fromSpecAlgebraicClosure s
  have hNL : (N : L) ≠ 0 := hs.isUnit.natCast_ne_zero_of_algebra
  obtain ⟨φ, hφ⟩ := (X.curve.baseChange t).exists_isFiberwiseInjective hNL
  obtain ⟨p⟩ : Nonempty (Spec (.of L)) := inferInstance
  let α : (naiveLevel B A).obj (op (X.baseChangeFunctor.obj (Over.mk t))) :=
    (naiveLevelEquiv _).symm ⟨φ.comp ψ, hφ.comp hψ⟩
  exact Scheme.fromSpecAlgebraicClosure_apply _ s p ▸ D.mem_range_rep_hom α p

/-- Let `A` be a group embedding in `(ℤ/Nℤ)²`, where `N` is invertible in every residue field of
`B`. Then every relatively representable problem of naive `A`-structures is surjective over
`Ell/B`. -/
theorem hasProperty_surjective_naiveLevel (D : (naiveLevel B A).RelRepData) {N : ℕ}
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) {ψ : A →* Multiplicative (ZMod N × ZMod N)}
    (hψ : Function.Injective ψ) : D.HasProperty @Surjective :=
  D.hasProperty_iff.mpr fun X ↦ ⟨fun _ ↦ mem_range_naiveLevel_rep_hom D hψ X
    (X.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _))⟩

end Surjective

/-! ### Relative representability of the naive problem `[Γ₁(N)]` -/

section GammaOneNaive

variable {B N} [NeZero N]

/-- **The naive moduli problem `[Γ₁(N)]` is relatively representable.** For an object
`X = (E/S)` of `Ell/B`, the naive `[Γ₁(N)]`-structures on the base changes `E_T` of `E` are
represented by the open subscheme of `E[N]` of points `P` none of whose multiples `aP` with
`a ≠ 0` meets the zero section, the points of exact order `N` in every fibre: the naive locus of
the universal point of `E[N]` (`EllipticCurveGeom.torsionPointHom`). -/
noncomputable def gammaOneNaiveRelRepData : (gammaOneNaive B N).RelRepData where
  rep X := EllipticCurveGeom.naiveLocusOver (X.curve.torsionPointHom N)
  representableBy X :=
    naiveLevelRepresentableBy _ fun _ ↦ X.curve.existsUnique_comp_torsionPointHom N

/-- The object representing the naive problem `[Γ₁(N)]` over `X = (E/S)` is the naive locus of
the universal point `torsionPointHom` of `E[N]`. -/
@[simp]
theorem gammaOneNaiveRelRepData_rep (X : EllObj B) :
    (gammaOneNaiveRelRepData (B := B) (N := N)).rep X =
      EllipticCurveGeom.naiveLocusOver (X.curve.torsionPointHom N) :=
  (rfl)

/-- The representing morphisms of the naive problem `[Γ₁(N)]` have every property of morphisms of
schemes which is stable under composition, holds for open immersions, and holds for the
`N`-torsion of every elliptic curve: each representing scheme is an open subscheme of `E[N]`. -/
theorem hasProperty_gammaOneNaiveRelRepData {W : MorphismProperty Scheme.{u}}
    [W.IsStableUnderComposition] (hW : @IsOpenImmersion ≤ W)
    (h : ∀ X : EllObj B, W (X.curve.torsion N).X.hom) :
    (gammaOneNaiveRelRepData (B := B) (N := N)).HasProperty W :=
  (RelRepData.hasProperty_iff _).mpr fun X ↦ EllipticCurveGeom.naiveLocusOver_hom_mem _ hW (h X)

/-- **The naive moduli problem `[Γ₁(N)]` is étale over `Ell/B` when `N` is invertible on `B`**:
if `N` is invertible in every residue field of `B`, every representing scheme is étale over its
base, as an open subscheme of the étale `N`-torsion. -/
theorem hasProperty_etale_gammaOneNaiveRelRepData (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaOneNaiveRelRepData (B := B) (N := N)).HasProperty @Etale :=
  hasProperty_gammaOneNaiveRelRepData (fun _ _ _ _ ↦ inferInstance) fun X ↦
    X.curve.etale_torsion_hom_of_forall_intCast_ne_zero (n := N) fun _ ↦ by
      simpa using X.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)

/-- **The naive moduli problem `[Γ₁(N)]` is finite over `Ell/B` when `N` is invertible on `B`**:
if `N` is invertible in every residue field of `B`, every representing scheme is finite over its
base, as a closed subscheme of the finite `N`-torsion. -/
theorem hasProperty_isFinite_gammaOneNaiveRelRepData (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaOneNaiveRelRepData (B := B) (N := N)).HasProperty @IsFinite := by
  refine (RelRepData.hasProperty_iff _).mpr fun X ↦ ?_
  have := X.curve.isFinite_torsion_hom (n := (N : ℤ)) (by exact_mod_cast NeZero.ne N)
  refine EllipticCurveGeom.isFinite_naiveLocusOver_hom _
    (fun s ↦ X.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)) fun a ↦ ?_
  rw [← map_pow, a.pow_eq_one_of_module_zmod, map_one]

/-- **The naive moduli problem `[Γ₁(N)]` is surjective over `Ell/B` when `N` is invertible on
`B`**: every elliptic curve acquires a point of exact order `N` in every fibre over an algebraic
closure of each residue field of its base. -/
theorem hasProperty_surjective_gammaOneNaiveRelRepData
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaOneNaiveRelRepData (B := B) (N := N)).HasProperty @Surjective :=
  hasProperty_surjective_naiveLevel _ hN
    (ψ := (AddMonoidHom.inl (ZMod N) (ZMod N)).toMultiplicative) fun _ _ h ↦
      Multiplicative.toAdd.injective (congrArg Prod.fst (congrArg Multiplicative.toAdd h))

end GammaOneNaive

/-! ### Relative representability of the naive problem `[Γ(N)]` -/

section GammaNaive

variable {B N} [NeZero N]

/-- **The naive moduli problem `[Γ(N)]` is relatively representable.** For an object `X = (E/S)`
of `Ell/B`, the naive `[Γ(N)]`-structures on the base changes `E_T` of `E` are represented by the
open subscheme of `E[N] ×_S E[N]` of pairs `(P, Q)` none of whose combinations `aP + bQ` with
`(a, b) ≠ 0` meets the zero section: the naive locus of the universal pair of points of `E[N]`
(`EllipticCurveGeom.torsionPairHom`). This holds over every base `B`; over a base on which `N` is
invertible these are the naive full level `N` structures of Katz and Mazur. -/
noncomputable def gammaNaiveRelRepData : (gammaNaive B N).RelRepData where
  rep X := EllipticCurveGeom.naiveLocusOver (X.curve.torsionPairHom N)
  representableBy X :=
    naiveLevelRepresentableBy _ fun _ ↦ X.curve.existsUnique_comp_torsionPairHom N

/-- The object representing the naive problem `[Γ(N)]` over `X = (E/S)` is the naive locus of
the universal pair `torsionPairHom` of points of `E[N]`. -/
@[simp]
theorem gammaNaiveRelRepData_rep (X : EllObj B) :
    (gammaNaiveRelRepData (B := B) (N := N)).rep X =
      EllipticCurveGeom.naiveLocusOver (X.curve.torsionPairHom N) :=
  (rfl)

/-- The representing morphisms of the naive problem `[Γ(N)]` have every property of morphisms of
schemes which is stable under base change and composition, holds for open immersions, and holds
for the `N`-torsion of every elliptic curve: each representing scheme is an open subscheme of
`E[N] ×_S E[N]`, whose structure morphism is the composite of that open immersion with the
morphism from `E[N] ×_S E[N]` to the base. -/
theorem hasProperty_gammaNaiveRelRepData {W : MorphismProperty Scheme.{u}}
    [W.IsStableUnderBaseChange] [W.IsStableUnderComposition] (hW : @IsOpenImmersion ≤ W)
    (h : ∀ X : EllObj B, W (X.curve.torsion N).X.hom) :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty W :=
  (RelRepData.hasProperty_iff _).mpr fun X ↦
    EllipticCurveGeom.naiveLocusOver_hom_mem _ hW
      (W.comp_mem _ _ (W.pullback_fst _ _ (h X)) (h X))

/-- The naive problem `[Γ(N)]` is locally of finite presentation over `Ell/B`. -/
theorem hasProperty_locallyOfFinitePresentation_gammaNaiveRelRepData :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty @LocallyOfFinitePresentation :=
  hasProperty_gammaNaiveRelRepData (fun _ _ _ _ ↦ inferInstance) fun _ ↦ inferInstance

/-- Let `W` be a property of morphisms which respects isomorphisms, is stable under composition and
holds for the inclusions of basic open sets. Over every base `B`, the problem `[Γ(N)]` has the
property `W` over `Ell/B` as soon as `W` holds for the representing schemes over those elliptic
curves on whose base `N` is invertible: each representing scheme lies over the open set where `N` is
invertible, by `EllipticCurveGeom.IsFiberwiseInjective.natCast_residueField_ne_zero`. -/
theorem hasProperty_gammaNaiveRelRepData_of_basicOpen_ι {W : MorphismProperty Scheme.{u}}
    [W.IsStableUnderComposition] [W.RespectsIso]
    (hι : ∀ {S : Scheme.{u}} (f : Γ(S, ⊤)), W (S.basicOpen f).ι)
    (h : ∀ X : EllObj B, (∀ s : X.base, (N : X.base.residueField s) ≠ 0) →
      W ((gammaNaiveRelRepData (B := B) (N := N)).rep X).hom) :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty W := by
  refine (RelRepData.hasProperty_iff _).mpr fun X ↦ ?_
  let D := gammaNaiveRelRepData (B := B) (N := N)
  -- the open set `U` of the base where `N` is invertible
  let U : X.base.Opens := X.base.basicOpen (N : Γ(X.base, ⊤))
  let T : Over X.base := Over.mk U.ι
  have hT : W (D.rep (X.baseChangeFunctor.obj T)).hom :=
    h _ fun u ↦ Scheme.natCast_residueField_basicOpen_natCast_ne_zero u
  -- the representing scheme lies over `U`, since its tautological structure forces `N ≠ 0`
  have hrange : Set.range (D.rep X).hom ⊆ Set.range U.ι := by
    rintro _ ⟨r, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.mem_basicOpen_natCast_iff,
      ← (D.rep X).hom.natCast_residueField_ne_zero_iff]
    have hφ := isFiberwiseInjective_naiveLocusHom (X.curve.torsionPairHom N) (𝟙 _)
    exact hφ.natCast_residueField_ne_zero r
  -- so it factors through `U`, by the base change to `U`, which is the representing scheme over `T`
  have hlift : IsPullback (𝟙 _) (IsOpenImmersion.lift U.ι (D.rep X).hom hrange) (D.rep X).hom
      (X.baseChangeFunctorHom T).base := by
    rw [EllObj.baseChangeFunctorHom_base]
    exact (IsOpenImmersion.isPullback_lift_id (D.rep X).hom U.ι hrange).flip
  rw [← IsOpenImmersion.lift_fac U.ι (D.rep X).hom hrange]
  refine W.comp_mem _ _ ?_ (hι _)
  rw [← (D.isPullback (X.baseChangeFunctorHom T)).isoIsPullback_inv_snd _ _ hlift]
  exact (W.cancel_left_of_respectsIso _ _).mpr hT

/-- **The naive moduli problem `[Γ(N)]` is étale over `Ell/B`** for `N ≠ 0`, over every base `B`:
each representing scheme lies over the open set where `N` is invertible, where it is étale as an
open subscheme of `E[N] ×_S E[N]`. -/
theorem hasProperty_etale_gammaNaiveRelRepData :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty @Etale :=
  hasProperty_gammaNaiveRelRepData_of_basicOpen_ι (fun _ ↦ inferInstance) fun X hX ↦ by
    have h : Etale (X.curve.torsion N).X.hom :=
      X.curve.etale_torsion_hom_of_forall_intCast_ne_zero (n := N) fun s ↦ by exact_mod_cast hX s
    exact EllipticCurveGeom.naiveLocusOver_hom_mem _ (fun _ _ _ _ ↦ inferInstance)
      (MorphismProperty.comp_mem _ _ _ (MorphismProperty.pullback_fst _ _ h) h)

/-- For `N ≠ 0`, the representing morphisms of the naive problem `[Γ(N)]` are étale. -/
instance etale_gammaNaiveRelRepData_rep_hom (X : EllObj B) :
    Etale ((gammaNaiveRelRepData (B := B) (N := N)).rep X).hom :=
  (RelRepData.hasProperty_iff _).mp hasProperty_etale_gammaNaiveRelRepData X

/-- For `N ≠ 0`, the naive moduli problem `[Γ(N)]` is flat over `Ell/B` over every base `B`, being
étale. -/
theorem hasProperty_flat_gammaNaiveRelRepData :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty @Flat :=
  (RelRepData.hasProperty_iff _).mpr fun _ ↦ inferInstance

/-- The scheme representing `[Γ(N)]` over an elliptic curve `E/S` is finite over `S` if `N` is
invertible in every residue field of `S`, as a closed subscheme of the finite scheme
`E[N] ×_S E[N]`. -/
theorem isFinite_gammaNaiveRelRepData_rep_hom (X : EllObj B)
    (hN : ∀ s : X.base, (N : X.base.residueField s) ≠ 0) :
    IsFinite ((gammaNaiveRelRepData (B := B) (N := N)).rep X).hom := by
  have := X.curve.isFinite_torsion_hom (n := (N : ℤ)) (by exact_mod_cast NeZero.ne N)
  have : IsFinite ((X.curve.torsion N).X ⊗ (X.curve.torsion N).X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  refine EllipticCurveGeom.isFinite_naiveLocusOver_hom _ hN fun a ↦ ?_
  rw [← map_pow, a.pow_eq_one_of_module_zmod, map_one]

/-- **The naive moduli problem `[Γ(N)]` is finite over `Ell/B` when `N` is invertible on `B`**, that
is, in every residue field of `B`. -/
theorem hasProperty_isFinite_gammaNaiveRelRepData (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty @IsFinite :=
  (RelRepData.hasProperty_iff _).mpr fun X ↦ isFinite_gammaNaiveRelRepData_rep_hom X
    fun _ ↦ X.structureMap.natCast_residueField_ne_zero_iff.mpr (hN _)

/-- **The naive moduli problem `[Γ(N)]` is affine over `Ell/B`** for `N ≠ 0`, over every base `B`:
each representing scheme is finite over the open set where `N` is invertible, whose inclusion is an
affine morphism. -/
theorem hasProperty_isAffineHom_gammaNaiveRelRepData :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty @IsAffineHom :=
  -- Instance search does not reach these consequences of Mathlib's instances for `IsAffineHom`.
  have : MorphismProperty.IsStableUnderComposition @IsAffineHom :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.RespectsIso @IsAffineHom :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  hasProperty_gammaNaiveRelRepData_of_basicOpen_ι (fun _ ↦ inferInstance) fun X hX ↦
    have := isFinite_gammaNaiveRelRepData_rep_hom X hX
    inferInstance

/-- **The naive moduli problem `[Γ(N)]` is surjective over `Ell/B` when `N` is invertible on
`B`**: every elliptic curve acquires a basis of its `N`-torsion over an algebraic closure of each
residue field of its base. -/
theorem hasProperty_surjective_gammaNaiveRelRepData (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaNaiveRelRepData (B := B) (N := N)).HasProperty @Surjective :=
  hasProperty_surjective_naiveLevel _ hN (ψ := MonoidHom.id _) Function.injective_id

end GammaNaive

end ModuliProblem

end TauCeti.AlgebraicGeometry
