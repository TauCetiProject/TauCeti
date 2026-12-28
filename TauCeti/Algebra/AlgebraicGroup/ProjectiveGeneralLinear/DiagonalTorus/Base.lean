/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Base
public import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Base.PairingInvariance

/-!
# The simple roots of the projective general linear group

The roots `ε_i - ε_(i+1)` form a base of the diagonal root datum of `PGL_{r+1}`, whose Cartan matrix
is that of type `A_r`, and the positive roots are the `ε_a - ε_b` with `a < b`. This is the choice
of positive roots for which the positive root spaces consist of upper triangular matrices.

The diagonal root data of `SL_{r+1}` and `PGL_{r+1}` have the same root indices, the pairs of
distinct matrix indices, and the same Cartan integers, although their lattices differ. The base is
the image of that of `SL_{r+1}` under this identification.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.diagonalRootBase r`: the base of simple roots `ε_i - ε_(i+1)`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.mem_diagonalRootBase_support`: its members.
* `TauCeti.ProjectiveGeneralLinear.diagonalRootBase_isPos_iff`: the positive roots.
* `TauCeti.ProjectiveGeneralLinear.hasCartanType_diagonalRootDatum`: its Cartan type is `A_r`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate I.
* The statements follow those for `SL_{r+1}` in
  `TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Base`.
-/

public section

namespace TauCeti.ProjectiveGeneralLinear

universe u

/-- The diagonal root data of `PGL_{r+1}` and `SL_{r+1}` have the same Cartan integers. -/
private theorem pairingIn_diagonalRootDatum (r : ℕ)
    (p q : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    (diagonalRootDatum.{u} r).pairingIn ℤ (Equiv.refl _ p) (Equiv.refl _ q) =
      (SpecialLinear.diagonalRootDatum.{u} r).pairingIn ℤ p q := by
  apply FaithfulSMul.algebraMap_injective ℤ ℤ
  rw [Equiv.refl_apply, Equiv.refl_apply, RootPairing.algebraMap_pairingIn,
    RootPairing.algebraMap_pairingIn, diagonalRootDatum_pairing_apply,
    SpecialLinear.diagonalRootDatum_pairing_apply]

/-- **The base of the diagonal root datum of `PGL_{r+1}`** consisting of the simple roots
`ε_i - ε_(i+1)`. -/
noncomputable def diagonalRootBase (r : ℕ) : (diagonalRootDatum.{u} r).Base :=
  (SpecialLinear.diagonalRootBase.{u} r).mapOfPairingIn (.refl _) (pairingIn_diagonalRootDatum r)

/-- The base has the same root indices as that of `SL_{r+1}`. -/
theorem diagonalRootBase_support (r : ℕ) :
    (diagonalRootBase.{u} r).support = (SpecialLinear.diagonalRootBase.{u} r).support := by
  rw [diagonalRootBase, RootPairing.Base.support_mapOfPairingIn, Equiv.refl_toEmbedding,
    Finset.map_refl]

/-- The simple roots are the consecutive differences `ε_i - ε_(i+1)`. -/
@[simp]
theorem mem_diagonalRootBase_support (r : ℕ)
    (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    p ∈ (diagonalRootBase.{u} r).support ↔
      ∃ i : Fin r, SpecialLinear.diagonalSimpleRootIndex r i = p := by
  rw [diagonalRootBase_support, SpecialLinear.mem_diagonalRootBase_support]

/-- The base has Cartan type `A_r`. -/
theorem hasCartanType_diagonalRootDatum (r : ℕ) :
    HasCartanType (diagonalRootDatum.{u} r) (diagonalRootBase r) (.A r) :=
  (SpecialLinear.hasCartanType_diagonalRootDatum r).mapOfPairingIn _ _

/-- A root of the diagonal torus of `PGL_{r+1}` is positive exactly when its row index is smaller
than its column index. -/
@[simp]
theorem diagonalRootBase_isPos_iff (r : ℕ)
    (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    (diagonalRootBase.{u} r).IsPos p ↔ p.val.1 < p.val.2 :=
  (RootPairing.Base.isPos_mapOfPairingIn_iff _ (.refl _) _ p).trans
    (SpecialLinear.diagonalRootBase_isPos_iff r p)

end TauCeti.ProjectiveGeneralLinear
