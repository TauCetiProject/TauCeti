/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Basic

/-!
# The rank of a constant group scheme

For a finite group `G` and a scheme `S`, the constant group scheme `G_S` is finite locally free over
`S`, and its rank is the order of `G` at every point of `S`
(`TauCeti.GroupScheme.finrank_constant`). Indeed `G_S` is the base change along `S ⟶ Spec ℤ` of
the spectrum of the function algebra `G → ℤ`, a free `ℤ`-module of rank `|G|`, and the rank of a
finite locally free morphism is stable under base change.

For instance the constant group scheme `(ℤ/Nℤ)_S` has rank `N`, the same as its Cartier dual `μ_N`.

The proof follows that of `TauCeti.GroupScheme.finrank_diagonalizable` for diagonalizable group
schemes.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. I, 4.1: constant group
  schemes over a base.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) (G : Type u) [Group G] [Finite G]

/-- **The rank of `G_S` is the order of `G`**, at every point of `S`, for a finite group `G`. -/
@[simp]
theorem finrank_constant (s : S) : (constant S G).X.hom.finrank s = Nat.card G := by
  -- `G_S` is the base change of `G_ℤ = Spec (G → ℤ)` along `S ⟶ Spec ℤ`
  refine (Scheme.Hom.finrank_pullback_snd _ (specULiftZIsTerminal.from S) s).trans ?_
  rw [ConstantGroup.groupScheme_def]
  refine (finrank_hopfSpec (ULift.{u} ℤ) _ ((specULiftZIsTerminal.from S) s)).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact ConstantGroup.finrank_coordinateRing (ULift.{u} ℤ) G

end TauCeti.GroupScheme
