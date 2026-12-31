/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.DualCenter.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.FundamentalGroup
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Semisimple

/-!
# The centre of the dual group of a reductive group

Let `G` be a reductive group over a field `k`, not necessarily split, with an absolute root datum
`D`, and let `π₁(G) = X_*(T) ⧸ ℤΦ^∨` be its algebraic fundamental group with its Galois action. Let
`G'` be a dual group of `G` over a field `C`: a pinned group with a root model for the dual of the
based root datum of `G`. This file relates the scheme-theoretic centre `Z(G')` to `G`.

* `Z(G')` is finite exactly when `G` is semisimple, and then `G'` is semisimple as well.
* `Z(G')` is a torus exactly when `π₁(G)` is torsion-free.
* Let `f : W → Γ_k` be a homomorphism to the absolute Galois group, such as the inclusion of an
  inertia group or the map from a Weil group, and let `W` act on `G'` through automorphisms that
  preserve the pinning and lift the dual of the Galois action. Then the character group of `Z(G')^W`
  is `π₁(G)_W`. The group `Z(G')^W` is finite exactly when `π₁(G)_W` is, and it is a torus
  exactly when `π₁(G)_W` is torsion-free.

The statements on tori and on `Z(G')^W` assume that the maximal torus of `G'` contains the centre.
In characteristic zero this holds by `TauCeti.SplitMaximalTorus.definingIdeal_le_of_isCentral`.

## Main definitions

* `TauCeti.AbsoluteRootData.fixedCenterDualCharacterMulEquiv`: the character group of `Z(G')^W` is
  `π₁(G)_W`.

## Main results

* `TauCeti.AbsoluteRootData.moduleFinite_centerCoordinate_dual_iff`: `Z(G')` is finite exactly when
  `G` is semisimple.
* `TauCeti.AbsoluteRootData.semisimple_dual_iff`: `G'` is semisimple exactly when `G` is.
* `TauCeti.AbsoluteRootData.torus_center_dual_iff`: `Z(G')` is a torus exactly when `π₁(G)` is
  torsion-free.
* `TauCeti.AbsoluteRootData.fundamentalGroupRepresentation_basedGaloisAction_comp`: the action of
  `W` on `π₁(G)` that appears in the description of `Z(G')^W` is the Galois action along `f`.
* `TauCeti.AbsoluteRootData.moduleFinite_fixedCenter_dual_iff` and
  `TauCeti.AbsoluteRootData.torus_fixedCenter_dual_iff`: the criteria for `Z(G')^W`.

## References

* R. E. Kottwitz, *Stable trace formula: cuspidal tempered terms*, Duke Math. J. 51 (1984), §1.
* T. A. Springer, *Reductive groups*, in *Automorphic forms, representations and L-functions*
  (1979), 2.15.
-/

public section

open TauCeti.SplitMaximalTorus

namespace TauCeti.AbsoluteRootData

universe u v

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)

/-- **The Galois action on `π₁(G)` in terms of the based root datum**, restricted along a
homomorphism `f` to the absolute Galois group: the action through based automorphisms, from which
the action on the dual group is constructed, induces the Galois action on `π₁(G)`. -/
theorem fundamentalGroupRepresentation_basedGaloisAction_comp {W : Type*} [Monoid W]
    (f : W →* Field.absoluteGaloisGroup k) :
    D.rootDatum.fundamentalGroupRepresentation
        (D.base.basedAut.subtype.comp (D.basedGaloisAction.comp f)) =
      D.fundamentalGroupRepresentation.comp f := by
  rw [fundamentalGroupRepresentation_eq_galoisAction,
    ← RootPairing.fundamentalGroupRepresentation_comp]
  exact congrArg _ (MonoidHom.ext fun w ↦ D.coe_basedGaloisAction_apply (f w))

variable {C : Type v} [Field C] {A : _root_.CommHopfAlgCat.{v} C} [Algebra.FiniteType C A]
  [Algebra.Smooth C A] {r : ℕ} {p : Pinning C A r} (N : p.torus.RootModel p.borel D.base.flip)
include N

/-- **The dual group is semisimple exactly when the group is.** Here `G' = Spec A` is a pinned group
over a field `C` with a root model for the dual of the based root datum of `G`. The characteristics
of `k` and `C` are arbitrary. -/
theorem semisimple_dual_iff :
    semisimpleCommHopfAlgProperty C (FiniteTypeCommHopfAlgCat.of C A) ↔
      semisimpleCommHopfAlgProperty k H :=
  -- The root lattice of the dual datum is the coroot lattice by definition, see
  -- `RootPairing.rootSpan_flip`.
  (N.semisimple_iff_finite_quotient_rootSpan p.reductive.reductiveCommHopfAlgProperty).trans
    D.semisimple_iff_finite_fundamentalGroup.symm

/-- **The centre of the dual group is finite exactly when the group is semisimple.** The
characteristics of `k` and `C` are arbitrary, and the centre is the scheme-theoretic one. -/
theorem moduleFinite_centerCoordinate_dual_iff :
    Module.Finite C (CommHopfAlgCat.centerCoordinateHopfAlgebra A) ↔
      semisimpleCommHopfAlgProperty k H :=
  -- The root lattice of the dual datum is the coroot lattice by definition, see
  -- `RootPairing.rootSpan_flip`.
  (N.moduleFinite_centerCoordinate_iff_of_reductive
    p.reductive.reductiveCommHopfAlgProperty).trans D.semisimple_iff_finite_fundamentalGroup.symm

variable (hZ : p.torus.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal A)

include hZ in
/-- **The centre of the dual group is a torus exactly when `π₁(G)` is torsion-free**, if the maximal
torus of the dual group contains the centre. -/
theorem torus_center_dual_iff :
    torusCommHopfAlgProperty C (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of C A)
      (CommHopfAlgCat.centerDefiningIdeal A)) ↔ IsAddTorsionFree D.fundamentalGroup :=
  have := p.reductive.reductiveCommHopfAlgProperty.geometricallyConnected.connectedSpace
  -- The root lattice of the dual datum is the coroot lattice by definition, see
  -- `RootPairing.rootSpan_flip`.
  N.torusCommHopfAlgProperty_quotient_centerDefiningIdeal_iff hZ

omit N

variable {N : p.torus.RootModel p.borel D.base.flip} {W : Type*} [Group W]
  {f : W →* Field.absoluteGaloisGroup k}
  (L : N.PinnedAction (D.base.dualGaloisAction (D.basedGaloisAction.comp f)))
include hZ

/-- **The character group of `Z(G')^W` is `π₁(G)_W`**, if the maximal torus of the dual group
contains the centre. Here `W` acts on `π₁(G)` through a homomorphism to the absolute Galois group.
If `W` is the inertia group of a local field, then `π₁(G)_W` is the target of the Kottwitz
homomorphism. This is
`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.fixedCenterCharacterMulEquiv`, for the Galois
action on `π₁(G)`. -/
noncomputable def fixedCenterDualCharacterMulEquiv :
    GroupLike C (A ⧸ L.fixedCenterHopfIdeal.toIdeal) ≃*
      Multiplicative (Representation.Coinvariants (D.fundamentalGroupRepresentation.comp f)) :=
  (L.fixedCenterCharacterMulEquiv hZ).trans <| AddEquiv.toMultiplicative <|
    (Submodule.quotEquivOfEq _ _ <| congrArg Representation.Coinvariants.ker <|
      D.fundamentalGroupRepresentation_basedGaloisAction_comp f).toAddEquiv

/-- The character of `Z(G')^W` attached to the class of `c` in `π₁(G)_W` is the one attached to it
by `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.fixedCenterCharacterMulEquiv`. -/
@[simp]
theorem fixedCenterDualCharacterMulEquiv_symm_ofAdd_mk (c : D.fundamentalGroup) :
    (D.fixedCenterDualCharacterMulEquiv hZ L).symm
        (.ofAdd (Representation.Coinvariants.mk (D.fundamentalGroupRepresentation.comp f) c)) =
      (L.fixedCenterCharacterMulEquiv hZ).symm
        (.ofAdd (Representation.Coinvariants.mk _ c)) := by
  rw [MulEquiv.symm_apply_eq, fixedCenterDualCharacterMulEquiv, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]
  -- The classes in the coinvariants of the two equal representations are classes in quotients by
  -- equal submodules.
  exact congrArg Multiplicative.ofAdd (Submodule.quotEquivOfEq_mk _ _
    (congrArg Representation.Coinvariants.ker <|
      D.fundamentalGroupRepresentation_basedGaloisAction_comp f) c).symm

/-- **`Z(G')^W` is finite exactly when `π₁(G)_W` is finite**, if the maximal torus of the dual group
contains the centre. Here `W` acts on `π₁(G)` through a homomorphism to the absolute Galois group.
-/
theorem moduleFinite_fixedCenter_dual_iff :
    Module.Finite C (A ⧸ L.fixedCenterHopfIdeal.toIdeal) ↔
      Finite (Representation.Coinvariants (D.fundamentalGroupRepresentation.comp f)) := by
  rw [L.moduleFinite_fixedCenter_iff hZ, fundamentalGroupRepresentation_basedGaloisAction_comp]

/-- **`Z(G')^W` is a torus exactly when `π₁(G)_W` is torsion-free**, if the maximal torus of the
dual group contains the centre. Here `W` acts on `π₁(G)` through a homomorphism to the absolute
Galois group. -/
theorem torus_fixedCenter_dual_iff :
    torusCommHopfAlgProperty C (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of C A)
      L.fixedCenterHopfIdeal) ↔
      IsAddTorsionFree (Representation.Coinvariants (D.fundamentalGroupRepresentation.comp f)) := by
  rw [L.torus_fixedCenter_iff hZ, fundamentalGroupRepresentation_basedGaloisAction_comp]

end TauCeti.AbsoluteRootData
