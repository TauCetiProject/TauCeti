/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Center
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.DualCenter.Basic
public import TauCeti.LinearAlgebra.RootSystem.RootSpan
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
diagonalizable group whose character group is the group of coinvariants `(π₁)_W`. Here `Z(G')^W` is
`TauCeti.CommHopfAlgCat.fixedCenterHopfIdeal`, for the action of `W` on `G'`:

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
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.fixedCenterBialgEquiv`: the coordinate ring of
  `Z(G')^W` is `k[(π₁)_W]`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.fixedCenterCharacterMulEquiv`: the character
  group of `Z(G')^W` is `(π₁)_W`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.kerOfSurjective_coinvariantsCoordinateMap`:
  `Z(G')^W` is the subgroup of the dual torus with character group `(π₁)_W`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.moduleFinite_fixedCenter_iff`: `Z(G')^W` is
  finite exactly when `(π₁)_W` is.
* `RootModel.PinnedAction.torusCommHopfAlgProperty_quotient_fixedCenterHopfIdeal_iff`:
  `Z(G')^W` is a torus exactly when `(π₁)_W` is torsion-free.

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

/-- The restriction of functions on the dual group to the subgroup of the dual torus with character
group `(π₁)_W`, the group of coinvariants of an action of `W` on `π₁ = Y ⧸ ℤΦ^∨` that comes from an
action `μ` on the root datum. Over a field, if the maximal torus contains the centre and `μ` is an
action by based automorphisms whose dual lifts to a pinned action on the dual group, then this
subgroup is `Z(G')^W`: see `PinnedAction.kerOfSurjective_coinvariantsCoordinateMap`.

On characters it is the projection `π₁ → (π₁)_W`, where `π₁` is first written as the quotient by the
root lattice of `P.flip`, as in `quotientCoordinateMap`. -/
def coinvariantsCoordinateMap : H →ₐc[k] MonoidAlgebra k
    (Multiplicative (Representation.Coinvariants (P.fundamentalGroupRepresentation μ))) :=
  (MonoidAlgebra.mapDomainBialgHom k
    (Representation.Coinvariants.mk (P.fundamentalGroupRepresentation μ) ∘ₗ
      (Submodule.quotEquivOfEq _ _
        (P.rootSpan_flip ℤ)).toLinearMap).toAddMonoidHom.toMultiplicative).comp
    (N.quotientCoordinateMap (P.flip.rootSpan ℤ))

/-- The definition of `coinvariantsCoordinateMap`: restrict to the subgroup of the dual torus with
character group `π₁`, then to the one with character group `(π₁)_W`. -/
theorem coinvariantsCoordinateMap_def : N.coinvariantsCoordinateMap μ =
    (MonoidAlgebra.mapDomainBialgHom k
      (Representation.Coinvariants.mk (P.fundamentalGroupRepresentation μ) ∘ₗ
        (Submodule.quotEquivOfEq _ _
          (P.rootSpan_flip ℤ)).toLinearMap).toAddMonoidHom.toMultiplicative).comp
      (N.quotientCoordinateMap (P.flip.rootSpan ℤ)) :=
  (rfl)

/-- The subgroup of the dual torus with character group `(π₁)_W` is closed in the dual group. -/
theorem coinvariantsCoordinateMap_surjective :
    Function.Surjective (N.coinvariantsCoordinateMap μ) := by
  rw [coinvariantsCoordinateMap_def, BialgHom.coe_comp]
  -- Writing groups multiplicatively does not change the underlying map.
  exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k
    ((Representation.Coinvariants.mk_surjective (P.fundamentalGroupRepresentation μ)).comp
      (Submodule.quotEquivOfEq _ _ (P.rootSpan_flip ℤ)).surjective)).comp
        (N.quotientCoordinateMap_surjective _)

/-- A homomorphism `χ : (π₁)_W → Aˣ`, as an `A`-point of the subgroup of the dual torus with
character group `(π₁)_W`, is the point `coinvariantsPoints` of the dual group. -/
theorem mapDomain_coinvariantsCoordinateMap {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (Representation.Coinvariants (P.fundamentalGroupRepresentation μ)) →* Aˣ) :
    BialgHom.mapDomain (N.coinvariantsCoordinateMap μ) (DiagonalizableGroup.pointsMulEquiv.symm χ) =
      N.coinvariantsPoints μ A χ := by
  rw [coinvariantsCoordinateMap_def, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    ← DiagonalizableGroup.pointsMap, DiagonalizableGroup.pointsMap_pointsMulEquiv_symm_apply,
    N.mapDomain_quotientCoordinateMap, coinvariantsPoints_apply]
  congr 1
  ext y
  simp [P.hodgeSharp_apply]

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

variable (hZ : p.torus.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal H)
include hZ

/-- **The fixed points of the centre of the dual group, as a group scheme.** If the maximal torus of
`G'` contains the centre, then `Z(G')^W` is the subgroup of the dual torus with character group
`(π₁)_W`. This is an equality of closed subgroup schemes. -/
theorem PinnedAction.kerOfSurjective_coinvariantsCoordinateMap :
    HopfIdeal.kerOfSurjective (N.coinvariantsCoordinateMap (b.basedAut.subtype.comp a))
        (N.coinvariantsCoordinateMap_surjective _) = fixedCenterHopfIdeal L.coordinate :=
  HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ by
    rw [quotientPointsSubgroup_fixedCenterHopfIdeal, ← L.range_coinvariantsPoints hZ A]
    refine SetLike.coe_injective (Eq.trans ?_ (N.range_mapDomain_coinvariantsCoordinateMap _ A))
    rw [HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range, MonoidHom.coe_range]

/-- **`Z(G')^W` is diagonalizable with character group `(π₁)_W`**, if the maximal torus of `G'`
contains the centre: its coordinate ring is the group algebra of the coinvariants of `W` on the
algebraic fundamental group `π₁ = Y ⧸ ℤΦ^∨`. -/
def PinnedAction.fixedCenterBialgEquiv : (H ⧸ (fixedCenterHopfIdeal L.coordinate).toIdeal) ≃ₐc[k]
    MonoidAlgebra k (Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a)))) :=
  HopfIdeal.kerLiftBialgEquivOfEq _ _
    (L.kerOfSurjective_coinvariantsCoordinateMap hZ)

/-- The identification of the coordinate ring of `Z(G')^W` sends the restriction of a function to
its image under `coinvariantsCoordinateMap`. -/
@[simp]
theorem PinnedAction.fixedCenterBialgEquiv_mk (f : H) :
    L.fixedCenterBialgEquiv hZ (Ideal.Quotient.mk _ f) =
      N.coinvariantsCoordinateMap (b.basedAut.subtype.comp a) f :=
  HopfIdeal.kerLiftBialgEquivOfEq_mk _ _ _ f

/-- The inverse identification sends the image of a function under `coinvariantsCoordinateMap` to
its restriction to `Z(G')^W`. -/
@[simp]
theorem PinnedAction.fixedCenterBialgEquiv_symm_apply (f : H) :
    (L.fixedCenterBialgEquiv hZ).symm (N.coinvariantsCoordinateMap (b.basedAut.subtype.comp a) f) =
      Ideal.Quotient.mk _ f :=
  HopfIdeal.kerLiftBialgEquivOfEq_symm_apply _ _ _ f

/-- **The character group of `Z(G')^W` is `(π₁)_W`**, if the maximal torus of `G'` contains the
centre: the characters of the scheme-theoretic fixed points of `W` on the centre of the dual group
are the coinvariants of `W` on the algebraic fundamental group `π₁ = Y ⧸ ℤΦ^∨`. -/
def PinnedAction.fixedCenterCharacterMulEquiv :
    GroupLike k (H ⧸ (fixedCenterHopfIdeal L.coordinate).toIdeal) ≃*
      Multiplicative (Representation.Coinvariants
        (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) :=
  (L.fixedCenterBialgEquiv hZ).mapGroupLike.trans (MonoidAlgebra.groupLikeEquiv k)

/-- A function on `Z(G')^W` is the character attached to `x` in `(π₁)_W` exactly when
`fixedCenterBialgEquiv` sends it to the basis element `x` of the group algebra. -/
theorem PinnedAction.fixedCenterCharacterMulEquiv_apply_eq_iff
    {χ : GroupLike k (H ⧸ (fixedCenterHopfIdeal L.coordinate).toIdeal)}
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
    Module.Finite k (H ⧸ (fixedCenterHopfIdeal L.coordinate).toIdeal) ↔
      Finite (Representation.Coinvariants
        (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) :=
  (DiagonalizableGroup.moduleFinite_quotient_iff_finite _ _
    (L.kerOfSurjective_coinvariantsCoordinateMap hZ)).trans Multiplicative.toAdd.finite_iff

/-- **`Z(G')^W` is a torus exactly when `(π₁)_W` is torsion-free**, if the maximal torus of `G'`
contains the centre. -/
theorem PinnedAction.torusCommHopfAlgProperty_quotient_fixedCenterHopfIdeal_iff :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H)
      (fixedCenterHopfIdeal L.coordinate)) ↔ IsAddTorsionFree (Representation.Coinvariants
        (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) :=
  (DiagonalizableGroup.torus_quotient_iff_isMulTorsionFree (H := FiniteTypeCommHopfAlgCat.of k H)
    _ _ (L.kerOfSurjective_coinvariantsCoordinateMap hZ)).trans
      isMulTorsionFree_multiplicative_iff

end TauCeti.SplitMaximalTorus.RootModel
