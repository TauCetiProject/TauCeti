/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.TensorProduct
public import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.AdicCompletion
import Mathlib.Data.Nat.PrimeFin

/-!
# Infinite prime support in the multiplicative completion of the rationals

The valuation at each prime `q` extends to a `ℤ_[p]`-linear functional on the multiplicative
`p`-adic completion of `ℚˣ`. The valuations of an algebraic tensor have finite support, since
each rational factor contributes only finitely many primes. In the completion we can form
the product of distinct primes `q i` with exponents `p ^ i`. Its valuation at `q i` is
`p ^ i`, even though only the first `m` factors contribute modulo `p ^ m`.

This gives the obstruction to surjectivity of the algebraic tensor map in global Kummer
theory. The valuation uses `padicCompletionUnitsAdicEquiv` and `AdicCompletion.map` to
extend the ordinary integral valuation.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable (p : ℕ)

/-- The product of `u i ^ (p ^ i)` in the multiplicative completion. At level `m` the
factors with `m ≤ i` are trivial. -/
def padicCompletionUnitsProd {L : Type*} [CommMonoid L] (u : ℕ → Lˣ) :
    padicCompletionUnits p L :=
  ⟨fun m ↦ QuotientGroup.mk (∏ i ∈ Finset.range m, u i ^ (p ^ i)), by
    rw [mem_padicCompletionUnits_iff]
    intro m
    simp [Finset.prod_range_succ, QuotientGroup.pow_eq_one_quotient_range_powMonoidHom]⟩

/-- The power class of the product is represented by its partial product. -/
@[simp]
theorem padicCompletionUnitsProd_apply {L : Type*} [CommMonoid L] (u : ℕ → Lˣ) (m : ℕ) :
    (padicCompletionUnitsProd p u).val m =
      QuotientGroup.mk (∏ i ∈ Finset.range m, u i ^ (p ^ i)) :=
  (rfl)

variable [Fact p.Prime]

/-- The `q`-adic valuation of a rational unit, extended to the multiplicative
`p`-adic completion with values in `ℤ_[p]`. The primes may coincide. -/
def padicCompletionUnitsValRat (q : Nat.Primes) :
    Additive (padicCompletionUnits p ℚ) →ₗ[ℤ_[p]] ℤ_[p] :=
  let v : Additive ℚˣ →+ ℤ :=
    AddMonoidHom.mk' (fun u ↦ padicValRat q u.toMul) fun u w ↦ by
      have : Fact (q : ℕ).Prime := ⟨q.prop⟩
      simp [padicValRat.mul u.toMul.ne_zero w.toMul.ne_zero]
  { toFun := fun x ↦ (PadicInt.adicCompletionRingEquiv p).symm
      (AdicCompletion.map _ v.toIntLinearMap (padicCompletionUnitsAdicEquiv p ℚ x))
    map_add' := by intros; simp
    map_smul' := by
      intros
      apply (PadicInt.adicCompletionRingEquiv p).injective
      simp [smul_eq_mul]
      -- The completed scalar action on the completed ring is definitionally multiplication.
      rfl }

/-- On a rational unit the extended valuation is the usual integral valuation. -/
@[simp]
theorem padicCompletionUnitsValRat_of (q : Nat.Primes) (u : ℚˣ) :
    padicCompletionUnitsValRat p q (Additive.ofMul (padicCompletionUnitsOf p ℚ u)) =
      (padicValRat q u : ℤ_[p]) := by
  simp only [padicCompletionUnitsValRat, LinearMap.coe_mk, AddHom.coe_mk,
    padicCompletionUnitsAdicEquiv_of, AdicCompletion.map_of]
  apply (PadicInt.adicCompletionRingEquiv p).injective
  rw [RingEquiv.apply_symm_apply, map_intCast]
  apply AdicCompletion.ext_evalₐ
  simp [AdicCompletion.evalₐ_of]

/-- Equal power classes at level `m` have the same valuation modulo `p ^ m`. -/
theorem toZModPow_padicCompletionUnitsValRat_eq_of_eq (q : Nat.Primes)
    {x y : Additive (padicCompletionUnits p ℚ)} {m : ℕ} (h : x.toMul.val m = y.toMul.val m) :
    PadicInt.toZModPow m (padicCompletionUnitsValRat p q x) =
      PadicInt.toZModPow m (padicCompletionUnitsValRat p q y) := by
  have he : (padicCompletionUnitsAdicEquiv p ℚ x).val m =
      (padicCompletionUnitsAdicEquiv p ℚ y).val m := by
    simp only [← AdicCompletion.eval_apply, padicCompletionUnitsAdicEquiv_apply, h]
  simp only [padicCompletionUnitsValRat, LinearMap.coe_mk, AddHom.coe_mk,
    PadicInt.toZModPow_adicCompletionRingEquiv_symm]
  rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ (le_of_eq (Ideal.mul_top _)),
    ← AdicCompletion.factor_eval_eq_evalₐ _ _ (le_of_eq (Ideal.mul_top _))]
  simp only [AdicCompletion.eval_apply, AdicCompletion.map_val_apply, he]

/-- Only finitely many prime valuations are nonzero on the image of a single tensor,
uniformly over all levels of the completion. -/
theorem finite_setOf_padicCompletionUnitsValRat_ne_zero_ofTensorProduct
    (z : ℤ_[p] ⊗[ℤ] Additive ℚˣ) :
    {q |
      padicCompletionUnitsValRat p q (padicCompletionUnitsOfTensorProduct p ℚ z) ≠ 0}.Finite := by
  induction z with
  | tmul a u =>
    refine (padicValRat.finite_setOf_ne_zero u.toMul).subset fun q hq ↦ ?_
    intro hzero
    exact hq (by simp [hzero])
  | add x y hx hy =>
    refine (hx.union hy).subset fun q hq ↦ ?_
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hq ⊢
    contrapose! hq
    simp [hq.1, hq.2]

/-- The valuation of a completed product modulo `p ^ m` is the corresponding
weighted sum of the first `m` valuations. -/
theorem toZModPow_padicCompletionUnitsValRat_prod (q : Nat.Primes) (u : ℕ → ℚˣ) (m : ℕ) :
    PadicInt.toZModPow m
        (padicCompletionUnitsValRat p q (Additive.ofMul (padicCompletionUnitsProd p u))) =
      ∑ i ∈ Finset.range m, (p : ZMod (p ^ m)) ^ i * padicValRat q (u i) := by
  let a := ∏ i ∈ Finset.range m, u i ^ (p ^ i)
  rw [toZModPow_padicCompletionUnitsValRat_eq_of_eq p q
    (y := Additive.ofMul (padicCompletionUnitsOf p ℚ a)) (by simp [a])]
  simp only [a, map_prod, map_pow, ofMul_prod, ofMul_pow, map_sum, map_nsmul,
    padicCompletionUnitsValRat_of, nsmul_eq_mul, Nat.cast_pow, map_mul, map_natCast, map_intCast]

/-- For any sequence of distinct primes, the completed product with exponents
`p ^ i` has exactly the indicated valuation at each prime in the sequence. -/
@[simp]
theorem padicCompletionUnitsValRat_prod_primes (q : ℕ ↪ Nat.Primes) (i : ℕ) :
    padicCompletionUnitsValRat p (q i) (Additive.ofMul (padicCompletionUnitsProd p
      fun j ↦ Units.mk0 ((q j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (q j).prop.ne_zero))) =
      (p : ℤ_[p]) ^ i := by
  have : Fact (q i : ℕ).Prime := ⟨(q i).prop⟩
  refine PadicInt.ext_of_toZModPow.mp fun m ↦ ?_
  rw [toZModPow_padicCompletionUnitsValRat_prod, map_pow, map_natCast,
    Finset.sum_eq_single i]
  · simp [padicValRat.self (q i).prop.one_lt]
  · intro j _ hji
    have hne : (q i : ℕ) ≠ q j := fun h ↦ hji (q.injective (Subtype.ext h)).symm
    have hv := padicValRat.prime_pow_eq_zero (q j).prop hne 1
    simp only [pow_one] at hv
    simp [hv]
  · intro hi
    rw [Finset.mem_range, not_lt] at hi
    simp [ZMod.natCast_pow_eq_zero_of_le p hi]

/-- The algebraic tensor map misses the completed product of any sequence of distinct
primes with exponents `p ^ i`. -/
theorem padicCompletionUnitsProd_primes_notMem_range (q : ℕ ↪ Nat.Primes) :
    Additive.ofMul (padicCompletionUnitsProd p fun j ↦
      Units.mk0 ((q j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (q j).prop.ne_zero)) ∉
      LinearMap.range (padicCompletionUnitsOfTensorProduct p ℚ) := by
  rintro ⟨z, hz⟩
  apply Set.infinite_range_of_injective q.injective
  refine (finite_setOf_padicCompletionUnitsValRat_ne_zero_ofTensorProduct p z).subset ?_
  rintro _ ⟨i, rfl⟩
  rw [Set.mem_ofPred_eq, hz, padicCompletionUnitsValRat_prod_primes]
  exact pow_ne_zero _ (NeZero.ne _)

/-- Over `ℚ` the algebraic tensor map to multiplicative completion is not surjective. -/
theorem padicCompletionUnitsOfTensorProduct_not_surjective_rat :
    ¬ Function.Surjective (padicCompletionUnitsOfTensorProduct p ℚ) :=
  fun h ↦ padicCompletionUnitsProd_primes_notMem_range p (Infinite.natEmbedding _) (h _)

end TauCeti
