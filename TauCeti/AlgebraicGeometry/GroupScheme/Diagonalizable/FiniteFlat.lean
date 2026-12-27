/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Rank

/-!
# Finite diagonalizable group schemes as finite locally free group schemes

For a finite abelian group `A` and a scheme `S`, the diagonalizable group scheme `D_S(A)` is
commutative and finite locally free over `S`. This file bundles it as a
`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme`, as
`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.constant` does for constant group schemes. Its
rank is the order of `A`, and its formation commutes with base change.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.diagonalizable`: `D_S(A)` for a finite
  abelian group `A`, as a finite locally free commutative group scheme.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.finrank_structureMap_diagonalizable`: its
  rank is the order of `A`.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.diagonalizableBaseChangeIso`: its base
  change along `S' ⟶ S` is `D_{S'}(A)`.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. VIII, 1.1 and 2.1.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable (S : Scheme.{u}) (A : Type u) [AddCommGroup A] [Finite A]

/-- **The diagonalizable group scheme `D_S(A)`** of a finite abelian group `A`, as a finite locally
free commutative group scheme over `S`. The definition is exposed so that its group object is
`GroupScheme.diagonalizable S A` without transport (`grpMk_diagonalizable`). -/
@[expose]
noncomputable def diagonalizable : FiniteFlatCommGroupScheme S :=
  ofGrp (GroupScheme.diagonalizable S A)

/-- The scheme underlying `FiniteFlatCommGroupScheme.diagonalizable S A` is that of `D_S(A)`. -/
@[simp]
theorem diagonalizable_carrier :
    (diagonalizable S A).carrier = (GroupScheme.diagonalizable S A).X.left :=
  (rfl)

/-- The structure morphism of `FiniteFlatCommGroupScheme.diagonalizable S A` is that of
`D_S(A)`. -/
@[simp]
theorem diagonalizable_structureMap :
    (diagonalizable S A).structureMap = (GroupScheme.diagonalizable S A).X.hom :=
  (rfl)

/-- The object of `Over S` underlying `FiniteFlatCommGroupScheme.diagonalizable S A` is that of
`D_S(A)`. -/
@[simp↓]
theorem diagonalizable_toOver :
    (diagonalizable S A).toOver = (GroupScheme.diagonalizable S A).X :=
  (rfl)

/-- The group object underlying `FiniteFlatCommGroupScheme.diagonalizable S A` is `D_S(A)`. -/
@[simp]
theorem grpMk_diagonalizable :
    Grp.mk (diagonalizable S A).toOver = GroupScheme.diagonalizable S A :=
  (rfl)

/-- `FiniteFlatCommGroupScheme.diagonalizable S A` has rank `|A|` over `S`. -/
theorem finrank_structureMap_diagonalizable (s : S) :
    (diagonalizable S A).structureMap.finrank s = Nat.card A :=
  GroupScheme.finrank_diagonalizable S A s

variable {S} in
/-- The base change of `D_S(A)` along `f : S' ⟶ S` is `D_{S'}(A)`, as finite locally free
commutative group schemes. -/
noncomputable def diagonalizableBaseChangeIso {S' : Scheme.{u}} (f : S' ⟶ S) :
    (diagonalizable S A).baseChange f ≅ diagonalizable S' A :=
  isoMk (eqToIso ((diagonalizable S A).grpMk_baseChange f) ≪≫
    GroupScheme.diagonalizableBaseChangeIso A f)

variable {S} in
/-- The group-object morphism underlying `diagonalizableBaseChangeIso` is
`GroupScheme.diagonalizableBaseChangeIso`. -/
@[simp]
theorem diagonalizableBaseChangeIso_hom_hom {S' : Scheme.{u}} (f : S' ⟶ S) :
    (diagonalizableBaseChangeIso A f).hom.hom =
      eqToHom ((diagonalizable S A).grpMk_baseChange f) ≫
        (GroupScheme.diagonalizableBaseChangeIso A f).hom := by
  rw [diagonalizableBaseChangeIso, isoMk_hom, homMk_hom]
  exact Iso.trans_hom _ _

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
