/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Ring.Invertible

/-!
# Rational algebras

The image of a ring homomorphism `ℚ →+* B` into a semiring is central, because every nonnegative
rational number is a quotient of natural numbers, whose casts commute with everything, and the
additive inverse of a central element is central. Hence such a homomorphism makes `B` a
`ℚ`-algebra, even when `B` is not commutative. This is used, for instance, to view the target of
a ring homomorphism out of a `ℚ`-algebra as a `ℚ`-algebra.

If a `ℚ`-algebra `B` is also an algebra over a commutative ring `k`, then `B` is an algebra over
`k ⊗ ℚ`.

The file also records that `2` is invertible in every `ℚ`-algebra, as a reducible non-instance
for arguments that need to halve.

## Main declarations

* `RingHom.commute_apply_rat`: the image of a rational number commutes with every element.
* `RingHom.toRatAlgebra`: the `ℚ`-algebra structure induced by a ring homomorphism `ℚ →+* B`.
* `RingHom.algebraMap_toRatAlgebra`: its algebra map is the given homomorphism.
* `TauCeti.algebraTensorProductRat`: the `k ⊗ ℚ`-algebra structure on a `ℚ`-algebra over `k`.
* `TauCeti.invertibleTwoOfAlgebraRat`: `2` is invertible in every `ℚ`-algebra.
-/

public section

namespace RingHom

variable {B : Type*} [Semiring B]

/-- The image of a rational number under a ring homomorphism is central. -/
theorem commute_apply_rat (g : ℚ →+* B) (q : ℚ) (y : B) : Commute (g q) y := by
  -- A nonnegative rational is a quotient of natural numbers, whose images are central.
  have key (r : ℚ) (hr : 0 ≤ r) : Commute (g r) y := by
    lift r to ℚ≥0 using hr
    have hd : IsUnit (g (r.den : ℚ)) := (IsUnit.mk0 _ (mod_cast r.den_ne_zero)).map g
    have hc : Commute (g (r.den : ℚ)) y := by simpa using Nat.cast_commute r.den y
    have h : g r * g r.den = (r.num : B) := by
      rw [← map_mul, ← map_natCast g r.num]
      exact congrArg g (mod_cast r.mul_den_eq_num)
    refine hd.mul_left_inj.mp ?_
    rw [mul_assoc, ← hc.eq, ← mul_assoc, h, mul_assoc, h]
    exact Nat.cast_commute _ _
  obtain hq | hq := le_total 0 q
  · exact key q hq
  -- Otherwise `g q` is the additive inverse of the central element `g (-q)`.
  · have h0 : g q + g (-q) = 0 := by simp [← map_add]
    calc g q * y = g q * y + y * (g (-q) + g q) := by simp [add_comm, h0]
      _ = (g q + g (-q)) * y + y * g q := by
        rw [mul_add, add_mul, (key (-q) (neg_nonneg.mpr hq)).eq, add_assoc]
      _ = y * g q := by simp [h0]

/-- A ring homomorphism `ℚ →+* B` makes `B` a `ℚ`-algebra, since its image is central.
See note [reducible non-instances]. -/
abbrev toRatAlgebra (g : ℚ →+* B) : Algebra ℚ B :=
  g.toAlgebra' fun q y ↦ (g.commute_apply_rat q y).eq

/-- The algebra map of `RingHom.toRatAlgebra g` is `g`. -/
theorem algebraMap_toRatAlgebra (g : ℚ →+* B) :
    @algebraMap ℚ B _ _ g.toRatAlgebra = g :=
  rfl

end RingHom

namespace TauCeti

/-- `2` is invertible in a `ℚ`-algebra, being the image of the invertible rational `2`.
See note [reducible non-instances]. -/
noncomputable abbrev invertibleTwoOfAlgebraRat (k : Type*) [Ring k] [Algebra ℚ k] :
    Invertible (2 : k) :=
  letI : Invertible (2 : ℚ) := invertibleOfNonzero (OfNat.ofNat_ne_zero 2)
  invertibleTwoOfRingHom (algebraMap ℚ k)

section TensorProduct

open scoped TensorProduct

variable (k B : Type*) [CommRing k] [Semiring B] [Algebra k B] [Algebra ℚ B]

/-- A `ℚ`-algebra `B`, not necessarily commutative, that is also an algebra over a commutative ring
`k` is an algebra over `k ⊗ ℚ`. See note [reducible non-instances]. -/
noncomputable abbrev algebraTensorProductRat : Algebra (k ⊗[ℤ] ℚ) B :=
  let _ : Ring B := Algebra.semiringToRing k
  let f : k ⊗[ℤ] ℚ →ₐ[k] B := Algebra.TensorProduct.lift (Algebra.ofId k B)
    (algebraMap ℚ B).toIntAlgHom fun r _ ↦ Algebra.commutes r _
  have hf (x : k ⊗[ℤ] ℚ) (b : B) : Commute (f x) b := by
    induction x with
    | add x y hx hy => exact map_add f x y ▸ hx.add_left hy
    | tmul r s =>
      rw [show f (r ⊗ₜ s) = algebraMap k B r * algebraMap ℚ B s from
        Algebra.TensorProduct.lift_tmul ..]
      exact (Algebra.commute_algebraMap_left r b).mul_left (Algebra.commute_algebraMap_left s b)
  (f : k ⊗[ℤ] ℚ →+* B).toAlgebra' fun x b ↦ by rw [RingHom.coe_coe, (hf x b).eq]

/-- The structure map of `TauCeti.algebraTensorProductRat` on pure tensors. -/
theorem algebraMap_algebraTensorProductRat_tmul (r : k) (s : ℚ) :
    letI := algebraTensorProductRat k B
    algebraMap (k ⊗[ℤ] ℚ) B (r ⊗ₜ s) = algebraMap k B r * algebraMap ℚ B s :=
  let _ : Ring B := Algebra.semiringToRing k
  Algebra.TensorProduct.lift_tmul (Algebra.ofId k B) (algebraMap ℚ B).toIntAlgHom
    (fun r _ ↦ Algebra.commutes r _) r s

/-- The structure of `TauCeti.algebraTensorProductRat` extends the one over `k`. -/
theorem isScalarTower_algebraTensorProductRat :
    letI := algebraTensorProductRat k B
    IsScalarTower k (k ⊗[ℤ] ℚ) B :=
  letI := algebraTensorProductRat k B
  IsScalarTower.of_algebraMap_eq (R := k) (S := k ⊗[ℤ] ℚ) (A := B) fun r ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      algebraMap_algebraTensorProductRat_tmul, map_one, mul_one]

end TensorProduct

end TauCeti
