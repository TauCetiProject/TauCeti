/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.DualCenter.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Characterization
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Group.Equiv.Pow

/-!
# The fixed points of the centre of the dual group as a group scheme

Let `P` be the based root datum of a reductive group `G`, let a group `W` act on it by based
automorphisms, and let `π₁ = Y ⧸ ℤΦ^∨` be the algebraic fundamental group of `G`, with its action of
`W`. Let `G' = Spec H` be a pinned group over a field `k` with root datum `P.flip`, and lift the
dual action of `W` to `G'` through automorphisms that preserve the pinning. If the maximal torus of
`G'` contains the centre, this file proves that the closed subgroup scheme `Z(G')^W` of `G'` is the
diagonalizable group whose character group is the group of coinvariants `(π₁)_W`:

`X^*(Z(G')^W) = (π₁)_W`.

So `Z(G')^W` is finite exactly when `(π₁)_W` is finite, and it is a torus exactly when `(π₁)_W` is
torsion-free. These are statements about the scheme-theoretic fixed points, which need not be
reduced or connected.

For a subgroup `I` of `W`, for example an inertia group in a Galois group, the statements for `I`
are those for the restricted action `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.comp`. In that
case `(π₁)_I` is the target of the Kottwitz homomorphism.

On points this is `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.range_coinvariantsPoints`. The
scheme-theoretic statement follows, because a closed subgroup scheme is determined by its points in
all `k`-algebras.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.coinvariantsCoordinateMap`: the map `H → k[(π₁)_W]` that
  restricts functions on `G'` to the subgroup of the dual torus with character group `(π₁)_W`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.fixedCenterHopfIdeal`: the Hopf ideal of
  `Z(G')^W`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.fixedCenterBialgEquiv`: the coordinate ring of
  `Z(G')^W` is `k[(π₁)_W]`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.fixedCenterCharacterMulEquiv`: the character
  group of `Z(G')^W` is `(π₁)_W`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.kerOfSurjective_coinvariantsCoordinateMap`:
  `Z(G')^W` is the subgroup of the dual torus with character group `(π₁)_W`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.moduleFinite_fixedCenter_iff`: `Z(G')^W` is
  finite exactly when `(π₁)_W` is.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.torus_fixedCenter_iff`: `Z(G')^W` is a torus
  exactly when `(π₁)_W` is torsion-free.

## References

* R. E. Kottwitz, *Stable trace formula: cuspidal tempered terms*, Duke Math. J. 51 (1984), §1.
* T. Haines and M. Rapoport, *On parahoric subgroups*, appendix to G. Pappas and M. Rapoport,
  *Twisted loop groups and their affine flag varieties*, Adv. Math. 219 (2008).
-/

public section

noncomputable section

open CategoryTheory WithConv TauCeti.CommHopfAlgCat

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u}
  {P : RootDatum ι X Y} {b : P.Base} {r : ℕ}

section CoordinateMap

variable [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Module.Projective k (Bialgebra.CotangentSpace k H)]
  {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (N : T.RootModel B b.flip)
  {W : Type*} [Monoid W] (μ : W →* P.Aut)

/-- The projection from the algebraic fundamental group `π₁ = Y ⧸ ℤΦ^∨` to its coinvariants, written
multiplicatively. The source is stated with the root lattice of `P.flip`, which is the coroot
lattice of `P` by definition, see `RootPairing.rootSpan_flip`. -/
private def coinvariantsCharacter : Multiplicative (Y ⧸ P.flip.rootSpan ℤ) →*
    Multiplicative (Representation.Coinvariants (P.fundamentalGroupRepresentation μ)) :=
  (Representation.Coinvariants.mk
    (P.fundamentalGroupRepresentation μ)).toAddMonoidHom.toMultiplicative

/-- The projection sends the class of a cocharacter `y` to its class `RootPairing.hodgeSharp` in the
coinvariants. -/
private theorem coinvariantsCharacter_comp_mkQ :
    (coinvariantsCharacter μ).comp (P.flip.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative =
      (P.hodgeSharp μ).toAddMonoidHom.toMultiplicative :=
  MonoidHom.ext fun y ↦ congrArg Multiplicative.ofAdd (P.hodgeSharp_apply μ y.toAdd).symm

/-- The restriction of functions on the dual group to the subgroup of the dual torus with character
group `(π₁)_W`, the group of coinvariants of an action of `W` on `π₁ = Y ⧸ ℤΦ^∨` that comes from an
action `μ` on the root datum. Over a field, this subgroup is the group of fixed points of `W` on the
centre: see `PinnedAction.kerOfSurjective_coinvariantsCoordinateMap`. -/
def coinvariantsCoordinateMap : H →ₐc[k] MonoidAlgebra k
    (Multiplicative (Representation.Coinvariants (P.fundamentalGroupRepresentation μ))) :=
  (MonoidAlgebra.mapDomainBialgHom k (coinvariantsCharacter μ)).comp N.centerCoordinateMap

/-- The subgroup of the dual torus with character group `(π₁)_W` is closed in the dual group. -/
theorem coinvariantsCoordinateMap_surjective :
    Function.Surjective (N.coinvariantsCoordinateMap μ) := by
  -- Writing groups multiplicatively does not change the underlying map.
  have hq : Function.Surjective (coinvariantsCharacter μ) :=
    Representation.Coinvariants.mk_surjective (P.fundamentalGroupRepresentation μ)
  rw [coinvariantsCoordinateMap, BialgHom.coe_comp]
  exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k hq).comp
    N.centerCoordinateMap_surjective

/-- A homomorphism `χ : (π₁)_W → Aˣ`, as an `A`-point of the subgroup of the dual torus with
character group `(π₁)_W`, is the point `coinvariantsPoints` of the dual group. -/
theorem mapDomain_coinvariantsCoordinateMap {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (Representation.Coinvariants (P.fundamentalGroupRepresentation μ)) →* Aˣ) :
    BialgHom.mapDomain (N.coinvariantsCoordinateMap μ) (DiagonalizableGroup.pointsMulEquiv.symm χ) =
      N.coinvariantsPoints μ A χ := by
  rw [coinvariantsCoordinateMap, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    ← DiagonalizableGroup.pointsMap, DiagonalizableGroup.pointsMap_pointsMulEquiv_symm_apply]
  rw [N.mapDomain_centerCoordinateMap, MonoidHom.comp_assoc, coinvariantsCharacter_comp_mkQ,
    coinvariantsPoints_apply]

/-- The points of the subgroup of the dual torus with character group `(π₁)_W` are the points
`coinvariantsPoints`. -/
theorem range_mapDomain_coinvariantsCoordinateMap (A : Type*) [CommRing A] [Algebra k A] :
    Set.range (BialgHom.mapDomain (A := A) (N.coinvariantsCoordinateMap μ)) =
      (N.coinvariantsPoints μ A).range := by
  rw [MonoidHom.coe_range, ← DiagonalizableGroup.pointsMulEquiv.symm.surjective.range_comp]
  exact congrArg Set.range (funext fun χ ↦ N.mapDomain_coinvariantsCoordinateMap μ χ)

end CoordinateMap

variable [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H]
  {p : Pinning k H r} {N : p.torus.RootModel p.borel b.flip}
  {W : Type*} [Group W] {a : W →* b.basedAut} (L : N.PinnedAction (b.dualGaloisAction a))

/-- The Hopf ideal of `Z(G')^W`, the closed subgroup scheme of points of the scheme-theoretic centre
of the dual group that are fixed by `W`. -/
def PinnedAction.fixedCenterHopfIdeal : HopfIdeal k H :=
  centerDefiningIdeal H ⊔ fixedPointsHopfIdeal fun w ↦ (L.coordinate w).asIso.hom

/-- `Z(G')^W` is the scheme-theoretic intersection of the centre with the fixed points of `W`. In
Hopf ideal order this is the supremum of the two ideals. -/
theorem PinnedAction.fixedCenterHopfIdeal_eq_sup : L.fixedCenterHopfIdeal =
    centerDefiningIdeal H ⊔ fixedPointsHopfIdeal fun w ↦ (L.coordinate w).asIso.hom :=
  (rfl)

/-- The `A`-points of `Z(G')^W` are the central `A`-points of `G'` fixed by `W`. -/
theorem PinnedAction.quotientPointsSubgroup_fixedCenterHopfIdeal (A : CommAlgCat k) :
    quotientPointsSubgroup H L.fixedCenterHopfIdeal A = HopfAlgebra.center k H A ⊓
      ⨅ w, fixedSubgroup (pointsAction L.coordinate A w : _ →* _) := by
  rw [fixedCenterHopfIdeal_eq_sup, quotientPointsSubgroup_sup,
    ← quotientPointsSubgroup_fixedPointsHopfIdeal_eq_iInf_fixedSubgroup]
  exact congrArg (· ⊓ _) (centerPointsSubgroup_eq_center H A)

variable (hZ : p.torus.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal H)
include hZ

/-- **The fixed points of the centre of the dual group, as a group scheme.** If the maximal torus of
`G'` contains the centre, then `Z(G')^W` is the subgroup of the dual torus with character group
`(π₁)_W`. This is an equality of closed subgroup schemes. -/
theorem PinnedAction.kerOfSurjective_coinvariantsCoordinateMap :
    HopfIdeal.kerOfSurjective (N.coinvariantsCoordinateMap (b.basedAut.subtype.comp a))
        (N.coinvariantsCoordinateMap_surjective _) = L.fixedCenterHopfIdeal :=
  HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ by
    rw [L.quotientPointsSubgroup_fixedCenterHopfIdeal, ← L.range_coinvariantsPoints hZ A]
    refine SetLike.coe_injective (Eq.trans ?_ (N.range_mapDomain_coinvariantsCoordinateMap _ A))
    rw [HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range, MonoidHom.coe_range]

/-- **`Z(G')^W` is diagonalizable with character group `(π₁)_W`**, if the maximal torus of `G'`
contains the centre: its coordinate ring is the group algebra of the coinvariants of `W` on the
algebraic fundamental group `π₁ = Y ⧸ ℤΦ^∨`. -/
def PinnedAction.fixedCenterBialgEquiv : (H ⧸ L.fixedCenterHopfIdeal.toIdeal) ≃ₐc[k]
    MonoidAlgebra k (Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a)))) :=
  DiagonalizableGroup.quotientBialgEquivOfKerOfSurjectiveEq _ _
    (L.kerOfSurjective_coinvariantsCoordinateMap hZ)

/-- The identification of the coordinate ring of `Z(G')^W` sends the restriction of a function to
its image under `coinvariantsCoordinateMap`. -/
@[simp]
theorem PinnedAction.fixedCenterBialgEquiv_mk (f : H) :
    L.fixedCenterBialgEquiv hZ (Ideal.Quotient.mk _ f) =
      N.coinvariantsCoordinateMap (b.basedAut.subtype.comp a) f :=
  DiagonalizableGroup.quotientBialgEquivOfKerOfSurjectiveEq_mk _ _ _ f

/-- The inverse identification sends the image of a function under `coinvariantsCoordinateMap` to
its restriction to `Z(G')^W`. -/
@[simp]
theorem PinnedAction.fixedCenterBialgEquiv_symm_apply (f : H) :
    (L.fixedCenterBialgEquiv hZ).symm (N.coinvariantsCoordinateMap (b.basedAut.subtype.comp a) f) =
      Ideal.Quotient.mk _ f :=
  DiagonalizableGroup.quotientBialgEquivOfKerOfSurjectiveEq_symm_apply _ _ _ f

/-- **The character group of `Z(G')^W` is `(π₁)_W`**, if the maximal torus of `G'` contains the
centre: the characters of the scheme-theoretic fixed points of `W` on the centre of the dual group
are the coinvariants of `W` on the algebraic fundamental group `π₁ = Y ⧸ ℤΦ^∨`. -/
def PinnedAction.fixedCenterCharacterMulEquiv :
    GroupLike k (H ⧸ L.fixedCenterHopfIdeal.toIdeal) ≃*
      Multiplicative (Representation.Coinvariants
        (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) :=
  (L.fixedCenterBialgEquiv hZ).mapGroupLike.trans (MonoidAlgebra.groupLikeEquiv k)

/-- A function on `Z(G')^W` is the character attached to `x` in `(π₁)_W` exactly when
`fixedCenterBialgEquiv` sends it to the basis element `x` of the group algebra. -/
theorem PinnedAction.fixedCenterCharacterMulEquiv_apply_eq_iff
    {χ : GroupLike k (H ⧸ L.fixedCenterHopfIdeal.toIdeal)}
    {x : Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a)))} :
    L.fixedCenterCharacterMulEquiv hZ χ = x ↔
      L.fixedCenterBialgEquiv hZ χ.val = MonoidAlgebra.single x 1 := by
  rw [fixedCenterCharacterMulEquiv, MulEquiv.trans_apply, MonoidAlgebra.groupLikeEquiv_apply_eq_iff,
    BialgEquiv.val_mapGroupLike]

/-- The character of `Z(G')^W` attached to `x` in `(π₁)_W` is the function that
`fixedCenterBialgEquiv` sends to the basis element `x` of the group algebra. -/
@[simp]
theorem PinnedAction.val_fixedCenterCharacterMulEquiv_symm
    (x : Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a)))) :
    ((L.fixedCenterCharacterMulEquiv hZ).symm x).val =
      (L.fixedCenterBialgEquiv hZ).symm (MonoidAlgebra.single x 1) := by
  rw [← (L.fixedCenterCharacterMulEquiv_apply_eq_iff hZ).mp (MulEquiv.apply_symm_apply _ x),
    BialgEquiv.symm_apply_apply]

/-- **`Z(G')^W` is finite exactly when `(π₁)_W` is finite**, if the maximal torus of `G'` contains
the centre. -/
theorem PinnedAction.moduleFinite_fixedCenter_iff :
    Module.Finite k (H ⧸ L.fixedCenterHopfIdeal.toIdeal) ↔ Finite (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) :=
  (DiagonalizableGroup.moduleFinite_quotient_iff_finite _ _
    (L.kerOfSurjective_coinvariantsCoordinateMap hZ)).trans Multiplicative.toAdd.finite_iff

/-- **`Z(G')^W` is a torus exactly when `(π₁)_W` is torsion-free**, if the maximal torus of `G'`
contains the centre. -/
theorem PinnedAction.torus_fixedCenter_iff :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H)
      L.fixedCenterHopfIdeal) ↔ IsAddTorsionFree (Representation.Coinvariants
        (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) :=
  (DiagonalizableGroup.torus_quotient_iff_isMulTorsionFree (H := FiniteTypeCommHopfAlgCat.of k H)
    _ _ (L.kerOfSurjective_coinvariantsCoordinateMap hZ)).trans
      isMulTorsionFree_multiplicative_iff

end TauCeti.SplitMaximalTorus.RootModel
