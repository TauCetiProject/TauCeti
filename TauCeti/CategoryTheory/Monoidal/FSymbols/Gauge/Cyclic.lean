/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.Twisted.Cyclic
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Contragredient
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Pointed
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination

/-!
# F-symbols of cyclic groups that are not equivalent to their contragredient

An `n`-th root of unity `ζ` gives F-symbols for the group fusion rules of `ℤ/n`, and their
contragredient is given by `ζ⁻¹`. The product `∏ j < n, w(a, a ^ j, a)` of the entries `w` at `a` is
`ζ ^ (a ^ 2)`, and it is invariant under gauges
(`TauCeti.FSymbols.prod_range_eq_of_eq_smul_reindex`). So if `ζ` is primitive and some gauge and
relabeling carry the F-symbols to their contragredient, then `-1` is a square modulo `n`. For
`n = 3` it is not a square, and these F-symbols are not equivalent to their contragredient.

## Main definitions

* `TauCeti.FSymbols.cyclic`: the F-symbols of `ℤ/n` given by an `n`-th root of unity.

## Main results

* `TauCeti.FSymbols.contragredient_cyclic`: the contragredient is the system of `ζ⁻¹`.
* `IsPrimitiveRoot.isSquare_neg_one_of_contragredient_cyclic_eq`: a necessary condition for the
  F-symbols of a primitive root of unity to be equivalent to their contragredient.
* `IsPrimitiveRoot.contragredient_cyclic_three_ne`: the condition fails for a primitive cube root of
  unity, so those F-symbols are not equivalent to their contragredient.
-/

public section

open TauCeti.GradedObject

namespace TauCeti

universe v

variable {R : Type v} [CommSemiring R]

namespace FSymbols

variable {n : ℕ} [NeZero n]

/-- The F-symbols of `ℤ/n` given by an `n`-th root of unity `ζ`: for the representatives
`0 ≤ a, b, c < n`, the entry of `F^{abc}_{a+b+c}` is `ζ ^ a` if `b + c ≥ n`, and `1` otherwise. -/
def cyclic (ζ : Rˣ) (hζ : ζ ^ n = 1) :
    FSymbols R (FusionRules.ofMul (Multiplicative (ZMod n))) :=
  ofMulOfCocycle (fun a b c ↦ (TwistingCocycle.cyclic ζ hζ).ω a.toAdd b.toAdd c.toAdd)
    (fun _ _ _ _ ↦ (TwistingCocycle.cyclic ζ hζ).cocycle _ _ _ _)
    fun _ _ ↦ (TwistingCocycle.cyclic ζ hζ).ω_zero _ _

@[simp]
theorem cyclic_F (ζ : Rˣ) (hζ : ζ ^ n = 1) {a b c d : Multiplicative (ZMod n)}
    (x : (FusionRules.ofMul (Multiplicative (ZMod n))).Left a b c d)
    (y : (FusionRules.ofMul (Multiplicative (ZMod n))).Right a b c d) :
    (cyclic ζ hζ).F a b c d x y =
      ↑(ζ ^ (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / n))) := by
  rw [cyclic, ofMulOfCocycle_F, TwistingCocycle.cyclic_ω]

/-- The entry of the inverse F-matrix is the inverse power of `ζ`. -/
@[simp]
theorem cyclic_Finv (ζ : Rˣ) (hζ : ζ ^ n = 1) {a b c d : Multiplicative (ZMod n)}
    (y : (FusionRules.ofMul (Multiplicative (ZMod n))).Right a b c d)
    (x : (FusionRules.ofMul (Multiplicative (ZMod n))).Left a b c d) :
    (cyclic ζ hζ).Finv a b c d y x =
      ↑(ζ ^ (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / n)))⁻¹ := by
  rw [cyclic, ofMulOfCocycle_Finv, TwistingCocycle.cyclic_ω]

/-- The contragredient of the F-symbols of `ζ` are the F-symbols of `ζ⁻¹`. -/
@[simp]
theorem contragredient_cyclic (ζ : Rˣ) (hζ : ζ ^ n = 1) :
    (cyclic ζ hζ).contragredient = cyclic ζ⁻¹ (by rw [inv_pow, hζ, inv_one]) := by
  ext a b c d x y
  simp [cyclic]

/-- If a relabeling and a gauge carry the F-symbols of a primitive `n`-th root of unity to their
contragredient, then `-1` is a square modulo `n`. -/
theorem _root_.IsPrimitiveRoot.isSquare_neg_one_of_contragredient_cyclic_eq {ζ : Rˣ}
    (hζ : IsPrimitiveRoot ζ n)
    {σ : (FusionRules.ofMul (Multiplicative (ZMod n))).Equiv
      (FusionRules.ofMul (Multiplicative (ZMod n)))}
    {g : (FusionRules.ofMul (Multiplicative (ZMod n))).gaugeGroup R}
    (h : (cyclic ζ hζ.pow_eq_one).contragredient = g • (cyclic ζ hζ.pow_eq_one).reindex σ) :
    IsSquare (-1 : ZMod n) := by
  let a : Multiplicative (ZMod n) := .ofAdd 1
  have ha : a ^ n = 1 := by simp [a, ← ofAdd_nsmul]
  rw [contragredient_cyclic] at h
  have key := prod_range_eq_of_eq_smul_reindex (fun _ _ _ _ ↦ cyclic_F _ _)
    (fun _ _ _ _ ↦ cyclic_F _ _) h ha
  have hprod (ξ : Rˣ) (hξ : ξ ^ n = 1) (b : Multiplicative (ZMod n)) :
      ∏ j ∈ Finset.range n,
        ((ξ ^ (b.toAdd.val * (((b ^ j).toAdd.val + b.toAdd.val) / n)) : Rˣ) : R) =
          ↑(ξ ^ b.toAdd.val ^ 2) := by
    simpa only [TwistingCocycle.cyclic_ω, Units.coe_prod, toAdd_pow] using
      congrArg Units.val (TwistingCocycle.prod_range_cyclic_ω ξ hξ b.toAdd)
  have hinv : ζ⁻¹ ^ (σ a).toAdd.val ^ 2 = ζ ^ a.toAdd.val ^ 2 := Units.ext <|
    (hprod ζ⁻¹ (by rw [inv_pow, hζ.pow_eq_one, inv_one]) (σ a)).symm.trans
      (key.trans (hprod ζ hζ.pow_eq_one a))
  have hone : ζ ^ (a.toAdd.val ^ 2 + (σ a).toAdd.val ^ 2) = 1 := by
    rw [pow_add, ← hinv, ← mul_pow, inv_mul_cancel, one_pow]
  have hzero : ((a.toAdd.val ^ 2 + (σ a).toAdd.val ^ 2 : ℕ) : ZMod n) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 ((hζ.pow_eq_one_iff_dvd _).1 hone)
  refine ⟨(σ a).toAdd, ?_⟩
  simp only [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val, a, toAdd_ofAdd, one_pow] at hzero
  linear_combination -hzero

/-- **F-symbols that are not equivalent to their contragredient**: for a primitive cube root of
unity, no relabeling and gauge carry the F-symbols of `ℤ/3` to their contragredient. -/
theorem _root_.IsPrimitiveRoot.contragredient_cyclic_three_ne {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ 3)
    (σ : (FusionRules.ofMul (Multiplicative (ZMod 3))).Equiv
      (FusionRules.ofMul (Multiplicative (ZMod 3))))
    (g : (FusionRules.ofMul (Multiplicative (ZMod 3))).gaugeGroup R) :
    (cyclic ζ hζ.pow_eq_one).contragredient ≠ g • (cyclic ζ hζ.pow_eq_one).reindex σ :=
  fun h ↦ absurd (hζ.isSquare_neg_one_of_contragredient_cyclic_eq h) (by decide)

end FSymbols

end TauCeti
