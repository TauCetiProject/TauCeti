/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.MonoidAlgebra.CharEval.Pairing

/-!
# Rational points of diagonalizable groups

The rational points of the diagonalizable group `D(X) = Spec k[X]` over a field `k` are the
homomorphisms `X → kˣ`. They are Zariski dense in `D(X)` exactly when they detect the trivial
element of `X`.

For instance, the only rational point of `μ₃` over `ℝ` is the trivial one, so the rational points of
`μ₃` are not dense although `ℝ` is infinite. For split tori see
`TauCeti.SplitTorus.vanishingIdeal_top_eq_bot_iff`.

## Main results

* `TauCeti.DiagonalizableGroup.vanishingIdeal_top_eq_bot_iff`: the criterion.
-/

public section

open TauCeti.HopfIdeal WithConv

namespace TauCeti.DiagonalizableGroup

variable {k X : Type*} [Field k] [CommGroup X]

/-- **The rational points of the diagonalizable group `D(X)` are Zariski dense exactly when the
characters `X → kˣ` detect the trivial element of `X`.** -/
theorem vanishingIdeal_top_eq_bot_iff :
    vanishingIdeal (⊤ : Subgroup (WithConv (MonoidAlgebra k X →ₐ[k] k))) = ⊥ ↔
      ∀ x : X, (∀ χ : X →* kˣ, χ x = 1) → x = 1 := by
  rw [HopfIdeal.vanishingIdeal_top_eq_bot_iff]
  refine ⟨fun h x hx ↦ ?_, fun h a ha ↦ ?_⟩
  · have h1 := h (MonoidAlgebra.single x 1 - MonoidAlgebra.single 1 1) fun f ↦ by
      rw [map_sub, ← charOfPoint_apply_coe, ← charOfPoint_apply_coe, hx, map_one, sub_self]
    exact MonoidAlgebra.single_left_injective one_ne_zero (sub_eq_zero.mp h1)
  · refine MonoidAlgebra.eq_of_forall_algHom_apply_eq (A := k) (fun x y hxy ↦ ?_) fun f ↦
      (ha f).trans (map_zero f).symm
    refine div_eq_one.mp (h _ fun χ ↦ ?_)
    rw [map_div, div_eq_one]
    exact Units.ext (hxy ((Units.coeHom k).comp χ))

end TauCeti.DiagonalizableGroup
