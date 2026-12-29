/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation

/-!
# Rational points of vector groups

Let `M` be a vector space over a field `k`, possibly of infinite dimension. The rational points of
the vector group `Spec (SymmetricAlgebra k M)` are Zariski dense exactly when `k` is infinite or
`M = 0`. Over a field with `q` elements, `m ^ q - m` vanishes at every rational point for every `m`
in `M`.

## Main results

* `TauCeti.AdditiveGroup.vanishingIdeal_top_eq_bot_iff`: the criterion.
* `TauCeti.AdditiveGroup.vanishingIdeal_top`: density over an infinite field.
-/

public section

open TauCeti.HopfIdeal WithConv

namespace TauCeti.AdditiveGroup

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- **The rational points of a vector group over an infinite field are Zariski dense.** -/
@[simp]
theorem vanishingIdeal_top [Infinite k] :
    vanishingIdeal (⊤ : Subgroup (WithConv (SymmetricAlgebra k M →ₐ[k] k))) = ⊥ :=
  vanishingIdeal_top_eq_bot_iff.mpr fun _ hx ↦
    SymmetricAlgebra.eq_of_forall_lift_apply_eq fun _ ↦ (hx _).trans (map_zero _).symm

/-- The rational points of the vector group of `M` are Zariski dense exactly when the base field is
infinite or `M = 0`. -/
theorem vanishingIdeal_top_eq_bot_iff :
    vanishingIdeal (⊤ : Subgroup (WithConv (SymmetricAlgebra k M →ₐ[k] k))) = ⊥ ↔
      Infinite k ∨ Subsingleton M := by
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hk ↦ ?_, ?_⟩
  · have := not_infinite_iff_finite.mp hk
    have := Fintype.ofFinite k
    refine subsingleton_of_forall_eq 0 fun m ↦ by_contra fun hm ↦ ?_
    have hx := HopfIdeal.vanishingIdeal_top_eq_bot_iff.mp h
      (SymmetricAlgebra.ι k M m ^ Fintype.card k - SymmetricAlgebra.ι k M m) fun f ↦ by
        rw [map_sub, map_pow, FiniteField.pow_card, sub_self]
    -- A linear form with value `1` at `m` restricts functions to a line, where `m` becomes `X`.
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hm
    refine Polynomial.X_pow_sub_X_ne_zero (R := k) (Fintype.one_lt_card (α := k)) ?_
    simpa [hφ] using congrArg (SymmetricAlgebra.lift (φ.smulRight (Polynomial.X (R := k)))) hx
  · rintro (_ | _)
    · exact vanishingIdeal_top
    refine HopfIdeal.vanishingIdeal_top_eq_bot_iff.mpr fun x hx ↦ ?_
    -- The coordinate algebra of the trivial group is the base field.
    have h : (Algebra.ofId k _).comp (SymmetricAlgebra.lift 0) =
        AlgHom.id k (SymmetricAlgebra k M) :=
      SymmetricAlgebra.algHom_ext (Subsingleton.elim _ _)
    rw [← AlgHom.id_apply (R := k) x, ← h, AlgHom.comp_apply, hx, map_zero]

end TauCeti.AdditiveGroup
