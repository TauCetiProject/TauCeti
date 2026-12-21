/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Basic

import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.SpecialLinear.Killing
import TauCeti.LinearAlgebra.Matrix.Trace.Positive

/-!
# Negative transpose is a Cartan involution of `sl n`

On the special linear Lie algebra `sl n R`, the twisted Killing form of the negative-transpose
involution `LieAlgebra.SpecialLinear.cartanInvolution` is `B_θ(X, Y) = 2 n trace (X * Yᵀ)`
(`LieAlgebra.SpecialLinear.twistedKillingForm_cartanInvolution_apply`) over every commutative ring
`R`.

Over any ordered field `K`, `trace (X * Xᵀ) > 0` for nonzero `X` makes `X ↦ -Xᵀ` a Cartan
involution of `sl n K` (`LieAlgebra.SpecialLinear.isCartanInvolution_cartanInvolution`). Over any
linearly ordered field `K`, `LieEquiv.refl` is a Cartan involution of `sl n K` if and only if
`Fintype.card n ≤ 1` (`LieAlgebra.SpecialLinear.isCartanInvolution_refl_iff`).

## Main results

* `LieAlgebra.SpecialLinear.twistedKillingForm_cartanInvolution_apply`: explicit formula for the
  twisted Killing form `B_θ(X, Y) = 2 n trace (X * Yᵀ)`.
* `LieAlgebra.SpecialLinear.isCartanInvolution_cartanInvolution`: `X ↦ -Xᵀ` is a Cartan
  involution of `sl n K` over every ordered field `K`.
* `LieAlgebra.SpecialLinear.isCartanInvolution_refl_iff`: `LieEquiv.refl` is a Cartan involution
  of `sl n K` if and only if `Fintype.card n ≤ 1`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter VI, §1–2.
-/

public section

namespace LieAlgebra.SpecialLinear

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The twisted Killing form of `X ↦ -Xᵀ` on `sl n R` is `B_θ(X, Y) = 2 n trace (X * Yᵀ)`. -/
theorem twistedKillingForm_cartanInvolution_apply (X Y : sl n R) :
    (cartanInvolution n R).twistedKillingForm X Y =
      2 * Fintype.card n * ((X : Matrix n n R) * (Y : Matrix n n R)ᵀ).trace := by
  rw [LieEquiv.twistedKillingForm_apply, killingForm_apply, coe_cartanInvolution, mul_neg,
    trace_neg, mul_neg, neg_neg]

end CommRing

section Field

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [LinearOrder K]

/-- **`X ↦ -Xᵀ` is a Cartan involution of `sl n K`** over every ordered field `K`. -/
theorem isCartanInvolution_cartanInvolution [IsStrictOrderedRing K] :
    (cartanInvolution n K).IsCartanInvolution := by
  refine ⟨cartanInvolution_cartanInvolution, fun X hX ↦ ?_⟩
  rw [LinearMap.BilinMap.toQuadraticMap_apply, twistedKillingForm_cartanInvolution_apply]
  have : Nonempty n := not_isEmpty_iff.mp fun _ ↦ hX (Subtype.ext (Subsingleton.elim _ _))
  have : (0 : K) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have : 0 < ((X : Matrix n n K) * (X : Matrix n n K)ᵀ).trace :=
    Matrix.trace_mul_transpose_pos fun h ↦ hX (Subtype.ext h)
  positivity

/-- The identity automorphism is a Cartan involution of `sl n K` if and only if
`Fintype.card n ≤ 1` (when `sl n K` is trivial). Whenever `1 < Fintype.card n`, a nonzero
nilpotent matrix unit `E_{ij}` (`i ≠ j`) satisfies `E_{ij}^2 = 0`, so the twisted Killing form
vanishes at `E_{ij}`. -/
theorem isCartanInvolution_refl_iff :
    (LieEquiv.refl : sl n K ≃ₗ⁅K⁆ sl n K).IsCartanInvolution ↔ Fintype.card n ≤ 1 := by
  refine ⟨fun hθ ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hn
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (not_le.mp hn)
    let E : sl n K := single i j hij (1 : K)
    have hE0 : E ≠ 0 := by
      intro h0
      have := congrArg (fun M : sl n K ↦ (M : Matrix n n K) i j) h0
      simp [E] at this
    have hpos := hθ.posDef_twistedKillingForm E hE0
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, LieEquiv.twistedKillingForm_refl,
      LinearMap.neg_apply, killingForm_apply, E, val_single,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, trace_zero, mul_zero, neg_zero,
      lt_self_iff_false] at hpos
  · have := Fintype.card_le_one_iff_subsingleton.mp hn
    refine ⟨fun _ ↦ rfl, fun X hX ↦ absurd (Subtype.ext ?_) hX⟩
    ext i j
    obtain rfl := Subsingleton.elim i j
    have htr := mem_sl_iff.mp X.property
    rw [Matrix.trace, Finset.sum_eq_single i
      (fun b _ hbi ↦ absurd (Subsingleton.elim b i) hbi)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at htr
    simpa using htr

end Field

end LieAlgebra.SpecialLinear
