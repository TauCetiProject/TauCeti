/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.PrescribedValues
import TauCeti.Algebra.MonoidAlgebra.CharEval.Pairing
import TauCeti.RingTheory.LocalRing.Card

/-!
# Rational points of diagonalizable groups

The rational points of the diagonalizable group `D(X) = Spec k[X]` over a field `k` are the
homomorphisms `X → kˣ`. They are Zariski dense in `D(X)` exactly when they detect the trivial
element of `X`. As in `TauCeti.HopfIdeal.vanishingIdeal_eq_bot_iff`, Zariski dense means that only
the zero function vanishes at all of them. If `D(X)` is not reduced, this is stronger than density
in the underlying topological space: the rational points of `μ_p` in characteristic `p` are not
dense in this sense, although `μ_p` has only one point.

For instance, the only rational point of `μ₃` over `ℝ` is the trivial one, so the rational points of
`μ₃` are not dense although `ℝ` is infinite. For split tori see
`TauCeti.SplitTorus.vanishingIdeal_top_eq_bot_iff`.

## Main results

* `TauCeti.DiagonalizableGroup.vanishingIdeal_top_eq_bot_iff`: the criterion.
* `TauCeti.DiagonalizableGroup.vanishingIdeal_top`: the rational points of a split torus over an
  infinite field are dense.
-/

public section

open TauCeti.HopfIdeal WithConv

namespace TauCeti.DiagonalizableGroup

variable {k X : Type*} [Field k] [CommGroup X]

/-- **The rational points of the diagonalizable group `D(X)` are Zariski dense exactly when the
characters `X → kˣ` detect the trivial element of `X`.** Here dense means that only the zero
function vanishes at all rational points. -/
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

/-- **The rational points of a split torus over an infinite field are Zariski dense.** The character
group `M` is free, of any rank. For `M = ℤ^(σ)` this is `TauCeti.SplitTorus.vanishingIdeal_top`. -/
-- Not a `simp` lemma, because it would subsume the `simp` lemma for `ℤ^(σ)`.
theorem vanishingIdeal_top {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Infinite k] :
    vanishingIdeal (⊤ : Subgroup (WithConv (MonoidAlgebra k (Multiplicative M) →ₐ[k] k))) = ⊥ := by
  have : Module.Free ℤ (Additive (Multiplicative M)) := ‹Module.Free ℤ M›
  exact vanishingIdeal_top_eq_bot_iff.mpr fun x hx ↦
    eq_one_of_forall_monoidHom_units_apply_eq_one hx

end TauCeti.DiagonalizableGroup
