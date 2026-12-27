/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable

/-!
# The rank of a finite diagonalizable group scheme

For a finite abelian group `A` and a scheme `S`, the diagonalizable group scheme `D_S(A)` is finite
locally free over `S`, and its rank is the order of `A` at every point of `S`
(`TauCeti.GroupScheme.finrank_diagonalizable`). Indeed `D_S(A)` is the base change along
`S ⟶ Spec ℤ` of the spectrum of the group algebra `ℤ[A]`, a free `ℤ`-module with basis `A`, and
the rank of a finite locally free morphism is stable under base change.

For instance the group scheme `μ_N = D_S(ℤ/Nℤ)` of `N`-th roots of unity has rank `N`, whether or
not `N` is invertible on `S`.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. VIII, 1.1 and 2.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) (A : Type u) [AddCommGroup A] [Finite A]

/-- **The rank of `D_S(A)` is the order of `A`**, at every point of `S`, for a finite abelian
group `A`. -/
@[simp]
theorem finrank_diagonalizable (s : S) : (diagonalizable S A).X.hom.finrank s = Nat.card A := by
  have : Flat (DiagonalizableGroup.groupScheme (ULift.{u} ℤ)
      (FGCommGrpCat.of (Multiplicative A))).X.hom := by
    rw [DiagonalizableGroup.groupScheme_def, ← moduleFlat_iff_flat_hopfSpec]
    infer_instance
  have : IsFinite (DiagonalizableGroup.groupScheme (ULift.{u} ℤ)
      (FGCommGrpCat.of (Multiplicative A))).X.hom := by
    rw [DiagonalizableGroup.groupScheme_def, ← moduleFinite_iff_isFinite_hopfSpec]
    infer_instance
  -- `D_S(A)` is the base change of `D_ℤ(A) = Spec ℤ[A]` along `S ⟶ Spec ℤ`
  refine (Scheme.Hom.finrank_pullback_snd _ (specULiftZIsTerminal.from S) s).trans ?_
  rw [DiagonalizableGroup.groupScheme_def]
  refine (finrank_hopfSpec (ULift.{u} ℤ) _ ((specULiftZIsTerminal.from S) s)).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis (Multiplicative A) (ULift.{u} ℤ))

end TauCeti.GroupScheme
