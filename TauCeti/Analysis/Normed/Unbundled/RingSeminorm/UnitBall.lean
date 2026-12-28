/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.FieldTheory.Perfect

/-!
# The unit ball of a nonarchimedean ring seminorm

Let `f` be a nonarchimedean ring seminorm on an `O`-algebra `A` with `f ≤ 1` on the image of `O`.
Then `{f ≤ 1}` is a subalgebra of `A`. If `f` is power-multiplicative, this subalgebra contains all
`n`-th roots in `A` of its elements, for `n ≠ 0`. So the `n`-th power map of the unit ball is
surjective if that of `A` is, and the unit ball of a perfect algebra is perfect.

## Main definitions

* `RingSeminorm.unitBall`: the subalgebra `{f ≤ 1}`.

## Main results

* `IsPowMul.pow_surjective_unitBall`: the `n`-th power map of `{f ≤ 1}` is surjective if that of
  `A` is.
* `IsPowMul.perfectRing_unitBall`: the unit ball of a perfect algebra is perfect.
-/

public section

variable {O A F : Type*} [CommSemiring O] [CommRing A] [Algebra O A] [FunLike F A ℝ]
  [RingSeminormClass F A ℝ] {f : F}

/-- **The unit ball `{f ≤ 1}`** of a nonarchimedean ring seminorm `f` on an `O`-algebra, as a
subalgebra. It is assumed that `f ≤ 1` on the image of `O`. -/
def RingSeminorm.unitBall (hf : IsNonarchimedean f) (hO : ∀ a : O, f (algebraMap O A a) ≤ 1) :
    Subalgebra O A where
  carrier := {a | f a ≤ 1}
  mul_mem' ha hb := (map_mul_le_mul f _ _).trans <|
    (mul_le_mul ha hb (apply_nonneg f _) zero_le_one).trans_eq (one_mul 1)
  add_mem' ha hb := (hf _ _).trans (max_le ha hb)
  algebraMap_mem' := hO

variable {hf : IsNonarchimedean f} {hO : ∀ a : O, f (algebraMap O A a) ≤ 1}

@[simp]
theorem RingSeminorm.mem_unitBall {a : A} : a ∈ RingSeminorm.unitBall hf hO ↔ f a ≤ 1 :=
  .rfl

namespace IsPowMul

/-- If `f` is power-multiplicative and every element of `A` is an `n`-th power, then every element
of the unit ball `{f ≤ 1}` is an `n`-th power in the unit ball. -/
theorem pow_surjective_unitBall (hpow : IsPowMul f) {n : ℕ} (hn : n ≠ 0)
    (hA : Function.Surjective fun a : A ↦ a ^ n) :
    Function.Surjective fun a : RingSeminorm.unitBall hf hO ↦ a ^ n := fun a ↦ by
  obtain ⟨b, hb⟩ := hA a
  have hfb : f b ^ n ≤ 1 := by
    rw [← hpow b (Nat.one_le_iff_ne_zero.2 hn)]
    exact (congrArg f hb).trans_le (RingSeminorm.mem_unitBall.1 a.property)
  exact ⟨⟨b, RingSeminorm.mem_unitBall.2 ((pow_le_one_iff_of_nonneg (apply_nonneg f b) hn).1 hfb)⟩,
    Subtype.ext hb⟩

/-- **The unit ball of a perfect algebra is perfect**, for a power-multiplicative seminorm. -/
theorem perfectRing_unitBall (hpow : IsPowMul f) {n : ℕ} (hn : n ≠ 0) [PerfectRing A n] :
    PerfectRing (RingSeminorm.unitBall hf hO) n where
  bijective_frobenius :=
    ⟨fun _ _ h ↦ Subtype.ext ((powMulEquiv A n).injective (congrArg Subtype.val h)),
      hpow.pow_surjective_unitBall hn (powMulEquiv A n).surjective⟩

end IsPowMul
