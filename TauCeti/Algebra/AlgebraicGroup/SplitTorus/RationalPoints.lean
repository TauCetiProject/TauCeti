/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RationalPoints
import TauCeti.Algebra.Group.FreeAbelianCharacter.Separation
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.Polynomial.Laurent.Detection

/-!
# Rational points of split tori

The rational points of a split torus over a field `k` are Zariski dense exactly when `k` is infinite
or the torus is trivial. The rank can be infinite. Over a field with `q` elements, every rational
point satisfies `t ^ (q - 1) = 1`.

## Main results

* `TauCeti.SplitTorus.vanishingIdeal_top_eq_bot_iff`: the criterion.
* `TauCeti.SplitTorus.vanishingIdeal_top`: density over an infinite field.
-/

public section

open TauCeti.HopfIdeal WithConv

namespace TauCeti.SplitTorus

variable {k σ : Type*} [Field k]

/-- The rational points of the split torus with character group `ℤ^(σ)` are Zariski dense exactly
when the base field is infinite or `σ` is empty. -/
theorem vanishingIdeal_top_eq_bot_iff :
    vanishingIdeal (⊤ : Subgroup (WithConv (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[k] k))) =
      ⊥ ↔ Infinite k ∨ IsEmpty σ := by
  have hk : Infinite kˣ ↔ Infinite k :=
    ⟨fun _ ↦ .of_injective _ Units.val_injective, fun _ ↦ inferInstance⟩
  rw [DiagonalizableGroup.vanishingIdeal_top_eq_bot_iff,
    eq_one_of_forall_monoidHom_finsupp_eq_one_iff, Units.exponent_eq_zero_iff_infinite, hk, or_comm]

/-- **The rational points of a split torus over an infinite field are Zariski dense.** -/
@[simp]
theorem vanishingIdeal_top [Infinite k] :
    vanishingIdeal (⊤ : Subgroup (WithConv (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[k] k))) =
      ⊥ :=
  vanishingIdeal_top_eq_bot_iff.mpr (.inl ‹_›)

end TauCeti.SplitTorus
