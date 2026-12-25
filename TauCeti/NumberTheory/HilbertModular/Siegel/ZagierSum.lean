/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.HilbertModular.Siegel.Sum
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Zagier's constant sum over binary quadratic forms

Let `D` be a positive integer which is not a square and is congruent to `0` or `1` modulo `4`.
This file proves a theorem of Zagier: for every real number `x`, the sum
```
∑ max(0, a x² + b x + c)    over the integers a, b, c with b² - 4 a c = D and a < 0
```
converges, and its value does not depend on `x`. The constant is Siegel's divisor sum
`α = ∑ σ₁((D - b²) / 4)`, over the integers `b` with `b² < D` and `b ≡ D mod 2`, which is
`TauCeti.HilbertModular.siegelDivisorSum D`. When `D` is the discriminant of a real quadratic field
`F`, Siegel's formula identifies it with `60 ζ_F(-1)`.

## Main results

* `TauCeti.HilbertModular.hasSum_max_zero_eval`: the sum of `max 0 (f(x, 1))` over the integral
  forms `f = a x² + b x y + c y²` of discriminant `D` with `a < 0` is Siegel's divisor sum, for
  every real number `x`.

## Outline of the proof

Write `A x` for the sum, as an element of `[0, ∞]`.

1. `A` has period `1`, because the translation `T` permutes the forms.
2. `A 0 = α`, because only the forms with `a < 0 < c` contribute to it. They correspond to the
   integers `b` with `b² < D`, `b ≡ D mod 2` together with a divisor `c` of `(D - b²) / 4`.
3. `A x - α = x² (A x⁻¹ - α)` for `x ≠ 0`. Indeed `(a, b, c) ↦ (c, b, a)` permutes the forms with
   `a < 0` and `c < 0`, while `(a, b, c) ↦ (-c, -b, -a)` permutes the forms with `a < 0 < c`, and
   the values of the latter at `(x, 1)` sum to `α (1 - x²)`.
4. By the Euclidean algorithm, `A x = α` for every rational number `x`. As `A` is lower
   semicontinuous, `A x ≤ α` for every real number `x`.
5. The function `F = α - A` is thus bounded and nonnegative, has period `1`, vanishes at `0` and
   satisfies `F x = x² F x⁻¹`. On `[-1/2, 1/2]`, hence everywhere, it is at most `(sup F) / 4`, so
   it is zero.

## References

* D. Zagier, *From quadratic functions to modular functions*, in: Number Theory in Progress, Vol. 2
  (Zakopane-Kościelisko, 1997), de Gruyter, Berlin (1999), 1147–1178.
-/

public section

open scoped ENNReal

namespace TauCeti.HilbertModular

open BinaryQuadraticForm

variable {D : ℕ}

/-- The value `f(x, 1) = a x² + b x + c` of an integral form at a real number `x`. -/
private def value (f : BinaryQuadraticForm ℤ) (x : ℝ) : ℝ :=
  (f.map (Int.castRingHom ℝ)).eval x 1

private theorem value_def (f : BinaryQuadraticForm ℤ) (x : ℝ) :
    value f x = f.a * x ^ 2 + f.b * x + f.c := by
  simp [value, eval_def]

/-- `x² f(x⁻¹, 1)` is the value at `(x, 1)` of the form with the outer coefficients exchanged. -/
private theorem sq_mul_value_inv {x : ℝ} (hx : x ≠ 0) (f : BinaryQuadraticForm ℤ) :
    x ^ 2 * value f x⁻¹ = value ⟨f.c, f.b, f.a⟩ x := by
  rw [value_def, value_def]
  field_simp
  ring

/-! ### The finitely many forms with `a < 0 < c` -/

/-- The finite set of forms of discriminant `D` with `a < 0 < c`, built from the integers `b` with
`b² < D` and `b ≡ D mod 2` and the factorizations `(-a) c = (D - b²) / 4`. -/
private def mixedForms (D : ℕ) : Finset (BinaryQuadraticForm ℤ) :=
  ((siegelIndexSet D).sigma fun b ↦ (((D : ℤ) - b ^ 2) / 4).toNat.divisorsAntidiagonal).image
    fun p ↦ ⟨-p.2.1, p.1, p.2.2⟩

/-- As `D ≡ 0, 1 mod 4`, the set `mixedForms D` consists of all the forms of discriminant `D` with
`a < 0 < c`. -/
private theorem mem_mixedForms (hD4 : D % 4 = 0 ∨ D % 4 = 1) {f : BinaryQuadraticForm ℤ} :
    f ∈ mixedForms D ↔ f.discrim = D ∧ f.a < 0 ∧ 0 < f.c := by
  simp only [mixedForms, Finset.mem_image, Finset.mem_sigma, mem_siegelIndexSet,
    Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨⟨b, d, e⟩, ⟨⟨-, hbD⟩, hde, hne⟩, rfl⟩
    dsimp only at hbD hde hne ⊢
    obtain ⟨hd, he⟩ := CanonicallyOrderedAdd.mul_pos.1 (hde ▸ Nat.pos_of_ne_zero hne)
    -- the division by `4` is exact, since `b² ≡ b ≡ D mod 2` and `b²`, `D` are `0` or `1` mod `4`
    have hb4 := Int.sq_emod_four b
    have h4 : 4 * ((d : ℤ) * e) = D - b ^ 2 := by
      rw [← Nat.cast_mul]
      omega
    exact ⟨by rw [discrim_def, discrim]; linear_combination h4, by omega, by omega⟩
  · obtain ⟨a, b, c⟩ := f
    rintro ⟨hf, ha, hc⟩
    dsimp only at ha hc
    obtain ⟨d, rfl⟩ := Int.exists_eq_neg_ofNat ha.le
    obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hc.le
    have hb := discrim_emod_two ⟨-d, b, e⟩
    rw [hf] at hb
    rw [discrim_def, discrim] at hf
    have hde : 0 < d * e := by
      apply Nat.mul_pos <;> omega
    have h4 : 4 * ((d * e : ℕ) : ℤ) = D - b ^ 2 := by
      push_cast
      linear_combination hf
    refine ⟨⟨b, d, e⟩, ⟨⟨?_, hb.symm⟩, ?_, ?_⟩, rfl⟩ <;> dsimp only <;> omega

/-- The divisor sum is the sum of the last coefficients of the forms with `a < 0 < c`. -/
private theorem sum_c_mixedForms (D : ℕ) : ∑ f ∈ mixedForms D, f.c = siegelDivisorSum D := by
  rw [mixedForms, Finset.sum_image, Finset.sum_sigma, siegelDivisorSum_def, Nat.cast_sum]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    exact Nat.sum_divisorsAntidiagonal' fun _ e ↦ (e : ℤ)
  · rintro ⟨b, d, e⟩ - ⟨b', d', e'⟩ - h
    simp only [BinaryQuadraticForm.mk.injEq, neg_inj, Nat.cast_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

/-- A sum over the forms with `a < 0 < c` does not change under `(a, b, c) ↦ (-c, -b, -a)`, which
permutes these forms. -/
private theorem sum_mixedForms_neg_swap (hD4 : D % 4 = 0 ∨ D % 4 = 1) {M : Type*}
    [AddCommMonoid M] (g : BinaryQuadraticForm ℤ → M) :
    ∑ f ∈ mixedForms D, g ⟨-f.c, -f.b, -f.a⟩ = ∑ f ∈ mixedForms D, g f := by
  have hmem (f) (hf : f ∈ mixedForms D) :
      (⟨-f.c, -f.b, -f.a⟩ : BinaryQuadraticForm ℤ) ∈ mixedForms D := by
    rw [mem_mixedForms hD4] at hf ⊢
    exact ⟨((discrim_neg _ _ _).trans f.discrim_swap).trans hf.1, neg_neg_of_pos hf.2.2,
      neg_pos.2 hf.2.1⟩
  exact Finset.sum_nbij' (fun f ↦ ⟨-f.c, -f.b, -f.a⟩) (fun f ↦ ⟨-f.c, -f.b, -f.a⟩) hmem hmem
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)

/-- The values at `(x, 1)` of the forms with `a < 0 < c` sum to `α (1 - x²)`, for `α` the divisor
sum, because their coefficients `a`, `b`, `c` sum to `-α`, `0`, `α`. -/
private theorem sum_value_mixedForms (hD4 : D % 4 = 0 ∨ D % 4 = 1) (x : ℝ) :
    ∑ f ∈ mixedForms D, value f x = siegelDivisorSum D * (1 - x ^ 2) := by
  have hc := sum_c_mixedForms D
  have ha : ∑ f ∈ mixedForms D, f.a = -siegelDivisorSum D := by
    rw [← sum_mixedForms_neg_swap hD4, ← hc, Finset.sum_neg_distrib]
  have hb : ∑ f ∈ mixedForms D, f.b = 0 := by
    have := sum_mixedForms_neg_swap hD4 fun f ↦ f.b
    rw [Finset.sum_neg_distrib] at this
    omega
  simp only [value_def, Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum, ha, hb, hc]
  push_cast
  ring

/-- `sum_value_mixedForms`, with the positive and the negative values separated. -/
private theorem sum_ofReal_value_mixedForms_add (hD4 : D % 4 = 0 ∨ D % 4 = 1) (x : ℝ) :
    ∑ f ∈ mixedForms D, ENNReal.ofReal (value f x) + ENNReal.ofReal (x ^ 2) * siegelDivisorSum D =
      ∑ f ∈ mixedForms D, ENNReal.ofReal (-value f x) + siegelDivisorSum D := by
  have h : ∑ f ∈ mixedForms D, max (value f x) 0 - ∑ f ∈ mixedForms D, max (-value f x) 0 =
      siegelDivisorSum D * (1 - x ^ 2) := by
    simp only [← Finset.sum_sub_distrib, max_zero_sub_max_neg_zero_eq_self,
      sum_value_mixedForms hD4 x]
  have hmax (r : ℝ) : ENNReal.ofReal r = ENNReal.ofReal (max r 0) := by simp
  simp only [hmax (value _ x), hmax (-value _ x)]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (sq_nonneg x),
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_right _ _,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_right _ _,
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (by positivity),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (by positivity)]
  congr 1
  linear_combination h

/-! ### The sum over all forms with `a < 0` -/

/-- The sum of `max 0 (f(x, 1))` over the forms `f` of discriminant `D` with `a < 0`, as an
extended nonnegative real number. It runs over all forms, so that it can be reindexed along
permutations of the type of forms. -/
private noncomputable def posPartSum (D : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑' f : BinaryQuadraticForm ℤ,
    if f.discrim = D ∧ f.a < 0 then ENNReal.ofReal (value f x) else 0

/-- The part of `posPartSum D x` coming from the forms with `c < 0`. -/
private noncomputable def posPartSumNeg (D : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑' f : BinaryQuadraticForm ℤ,
    if f.discrim = D ∧ f.a < 0 ∧ f.c < 0 then ENNReal.ofReal (value f x) else 0

/-- The sum is the contribution of the forms with `a < 0 < c` plus that of the forms with `a < 0`
and `c < 0`; no form has `c = 0`, as `D` is not a square. -/
private theorem posPartSum_eq_add (hD : ¬ IsSquare D) (hD4 : D % 4 = 0 ∨ D % 4 = 1) (x : ℝ) :
    posPartSum D x = ∑ f ∈ mixedForms D, ENNReal.ofReal (value f x) + posPartSumNeg D x := by
  rw [sum_eq_tsum_indicator, posPartSum, posPartSumNeg, ← tsum_add]
  refine tsum_congr fun f ↦ ?_
  simp only [Set.indicator_apply, Finset.mem_coe, mem_mixedForms hD4]
  by_cases hf : f.discrim = D ∧ f.a < 0
  · have hc : f.c ≠ 0 := c_ne_zero_of_not_isSquare_discrim <| by
      rwa [hf.1, Int.isSquare_natCast_iff]
    rcases hc.lt_or_gt with hc | hc <;> simp [hf, hc, hc.not_gt]
  · simp [hf, ← and_assoc]

/-- The contribution `R` of the forms with `a < 0` and `c < 0` satisfies `x² R x⁻¹ = R x`, because
`(a, b, c) ↦ (c, b, a)` permutes these forms. -/
private theorem ofReal_sq_mul_posPartSumNeg_inv (D : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ENNReal.ofReal (x ^ 2) * posPartSumNeg D x⁻¹ = posPartSumNeg D x := by
  have hswap : Function.Involutive fun f : BinaryQuadraticForm ℤ ↦
      (⟨f.c, f.b, f.a⟩ : BinaryQuadraticForm ℤ) := fun _ ↦ rfl
  rw [posPartSumNeg, posPartSumNeg, ← ENNReal.tsum_mul_left]
  refine Eq.trans (tsum_congr fun f ↦ ?_) (hswap.toPerm.tsum_eq _)
  simp only [Function.Involutive.coe_toPerm, discrim_swap, mul_ite, mul_zero,
    ← ENNReal.ofReal_mul (sq_nonneg x), sq_mul_value_inv hx, and_comm (a := f.a < 0)]

/-- For `A = posPartSum D` and `α = siegelDivisorSum D`, this is the identity
`A x - α = x² (A x⁻¹ - α)`, written without subtractions. -/
private theorem posPartSum_add_ofReal_sq_mul (hD : ¬ IsSquare D) (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    {x : ℝ} (hx : x ≠ 0) :
    posPartSum D x + ENNReal.ofReal (x ^ 2) * siegelDivisorSum D =
      ENNReal.ofReal (x ^ 2) * posPartSum D x⁻¹ + siegelDivisorSum D := by
  have hmixed : ENNReal.ofReal (x ^ 2) * ∑ f ∈ mixedForms D, ENNReal.ofReal (value f x⁻¹) =
      ∑ f ∈ mixedForms D, ENNReal.ofReal (-value f x) := by
    rw [← sum_mixedForms_neg_swap hD4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg x), sq_mul_value_inv hx, value_def, value_def]
    congr 1
    push_cast
    ring
  rw [posPartSum_eq_add hD hD4, posPartSum_eq_add hD hD4, mul_add, hmixed,
    ofReal_sq_mul_posPartSumNeg_inv D hx, add_right_comm, sum_ofReal_value_mixedForms_add hD4,
    add_right_comm]

/-- The sum has period `1`, because the translation `T` permutes the forms of discriminant `D` with
`a < 0`. -/
private theorem periodic_posPartSum (D : ℕ) : Function.Periodic (posPartSum D) 1 := by
  intro x
  rw [posPartSum, posPartSum, ← (MulAction.toPerm ModularGroup.T).tsum_eq]
  refine tsum_congr fun f ↦ ?_
  have hval : value (ModularGroup.T • f) (x + 1) = value f x := by
    rw [T_smul, value_def, value_def]
    push_cast
    ring
  rw [MulAction.toPerm_apply, discrim_smul, hval, T_smul]

/-- At `x = 0` the sum is the divisor sum: only the forms with `a < 0 < c` contribute, each with the
value `c`. -/
private theorem posPartSum_zero (hD : ¬ IsSquare D) (hD4 : D % 4 = 0 ∨ D % 4 = 1) :
    posPartSum D 0 = siegelDivisorSum D := by
  have hneg : posPartSumNeg D 0 = 0 := by
    refine tsum_eq_zero_iff.2 fun f ↦ ?_
    split_ifs with hf
    · exact ENNReal.ofReal_of_nonpos (by simpa [value_def] using hf.2.2.le)
    · rfl
  have hmixed : ∑ f ∈ mixedForms D, ENNReal.ofReal (-value f 0) = 0 :=
    Finset.sum_eq_zero fun f hf ↦ ENNReal.ofReal_of_nonpos <| by
      simpa [value_def] using ((mem_mixedForms hD4).1 hf).2.2.le
  simpa [posPartSum_eq_add hD hD4, hneg, hmixed] using sum_ofReal_value_mixedForms_add hD4 0

/-- At every rational number the sum is the divisor sum. This is the Euclidean algorithm:
subtracting the integral part and then inverting lowers the denominator. -/
private theorem posPartSum_ratCast (hD : ¬ IsSquare D) (hD4 : D % 4 = 0 ∨ D % 4 = 1) (x : ℚ) :
    posPartSum D x = siegelDivisorSum D := by
  induction h : x.den using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst h
    rw [← (periodic_posPartSum D).sub_int_mul_eq ⌊x⌋, mul_one, ← Rat.cast_intCast, ← Rat.cast_sub,
      Int.self_sub_floor]
    rcases (Int.fract_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0, Rat.cast_zero, posPartSum_zero hD hD4]
    have hlt : (Int.fract x)⁻¹.den < x.den := by
      have := Rat.num_lt_denom_iff.2 (Int.fract_lt_one x)
      have := Rat.num_pos.2 h0
      rw [Rat.den_inv_of_ne_zero h0.ne', ← Rat.den_intFract x]
      omega
    have key := posPartSum_add_ofReal_sq_mul hD hD4 (Rat.cast_ne_zero.2 h0.ne')
    rw [← Rat.cast_inv, ih _ hlt _ rfl, add_comm] at key
    exact (ENNReal.add_right_inj (by finiteness)).1 key

/-- The sum is at most the divisor sum at every real number, since it is lower semicontinuous and
equal to the divisor sum at the rational numbers. -/
private theorem posPartSum_le (hD : ¬ IsSquare D) (hD4 : D % 4 = 0 ∨ D % 4 = 1) (x : ℝ) :
    posPartSum D x ≤ siegelDivisorSum D := by
  have hlsc : LowerSemicontinuous (posPartSum D) := by
    refine lowerSemicontinuous_tsum fun f ↦ Continuous.lowerSemicontinuous ?_
    split_ifs
    · refine ENNReal.continuous_ofReal.comp (Continuous.congr ?_ fun y ↦ (value_def f y).symm)
      fun_prop
    · exact continuous_const
  exact isClosed_property Rat.denseRange_cast (hlsc.isClosed_preimage _)
    (fun r ↦ (posPartSum_ratCast hD hD4 r).le) x

private theorem posPartSum_ne_top (hD : ¬ IsSquare D) (hD4 : D % 4 = 0 ∨ D % 4 = 1) (x : ℝ) :
    posPartSum D x ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (posPartSum_le hD hD4 x)

/-- The difference `α - A x` between the divisor sum and the sum over the forms, as a real
number. -/
private noncomputable def defect (D : ℕ) (x : ℝ) : ℝ :=
  siegelDivisorSum D - (posPartSum D x).toReal

private theorem defect_nonneg (hD : ¬ IsSquare D) (hD4 : D % 4 = 0 ∨ D % 4 = 1) (x : ℝ) :
    0 ≤ defect D x :=
  sub_nonneg.2 <| by
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (posPartSum_le hD hD4 x)

/-- `posPartSum_add_ofReal_sq_mul`, in terms of the defect. -/
private theorem defect_eq_sq_mul_defect_inv (hD : ¬ IsSquare D) (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    {x : ℝ} (hx : x ≠ 0) : defect D x = x ^ 2 * defect D x⁻¹ := by
  have key := congrArg ENNReal.toReal (posPartSum_add_ofReal_sq_mul hD hD4 hx)
  rw [ENNReal.toReal_add (posPartSum_ne_top hD hD4 x) (by finiteness),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (posPartSum_ne_top hD hD4 _))
      (ENNReal.natCast_ne_top _), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg x), ENNReal.toReal_natCast] at key
  rw [defect, defect]
  linear_combination -key

/-- The defect vanishes: on `[-1/2, 1/2]`, hence everywhere, it is at most a quarter of its
supremum. -/
private theorem defect_eq_zero (hD : ¬ IsSquare D) (hD4 : D % 4 = 0 ∨ D % 4 = 1) (x : ℝ) :
    defect D x = 0 := by
  have hnonneg := defect_nonneg hD hD4
  have hbdd : BddAbove (Set.range (defect D)) :=
    ⟨siegelDivisorSum D, by rintro _ ⟨y, rfl⟩; exact sub_le_self _ ENNReal.toReal_nonneg⟩
  have hper : Function.Periodic (defect D) 1 := fun y ↦ by
    rw [defect, defect, periodic_posPartSum D y]
  have hquarter (y : ℝ) : defect D y ≤ 1 / 4 * ⨆ z, defect D z := by
    have hy := abs_sub_round y
    rw [← hper.sub_int_mul_eq (round y), mul_one]
    generalize y - round y = u at hy ⊢
    have hu : u ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg u]
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [defect, posPartSum_zero hD hD4, ENNReal.toReal_natCast, sub_self]
      exact mul_nonneg (by norm_num) (Real.iSup_nonneg hnonneg)
    · rw [defect_eq_sq_mul_defect_inv hD hD4 hu0]
      exact mul_le_mul hu (le_ciSup hbdd _) (hnonneg _) (by norm_num)
  linarith [hnonneg x, ciSup_le hquarter, le_ciSup hbdd x]

/-- At every real number the sum is the divisor sum. -/
private theorem posPartSum_eq (hD : ¬ IsSquare D) (hD4 : D % 4 = 0 ∨ D % 4 = 1) (x : ℝ) :
    posPartSum D x = siegelDivisorSum D := by
  have h := defect_eq_zero hD hD4 x
  rw [defect, sub_eq_zero, ← ENNReal.toReal_natCast] at h
  exact ((ENNReal.toReal_eq_toReal_iff' (ENNReal.natCast_ne_top _)
    (posPartSum_ne_top hD hD4 x)).1 h).symm

/-- **Zagier's theorem.** Let `D ≡ 0, 1 mod 4` be a positive integer which is not a square. For
every real number `x`, the sum of `max 0 (a x² + b x + c)` over the integral binary quadratic forms
`a x² + b x y + c y²` of discriminant `D` with `a < 0` converges to Siegel's divisor sum
`∑ σ₁((D - b²) / 4)`, over the integers `b` with `b² < D` and `b ≡ D mod 2`. In particular its value
does not depend on `x`.

Both hypotheses are needed. For `D = 6` there are no forms of discriminant `D`, while the divisor
sum is `1`. For the square `D = 1` the divisor sum is `0`, while the form `-x² + x y` contributes
`1 / 4` to the sum at `x = 1 / 2`. -/
theorem hasSum_max_zero_eval {D : ℕ} (hD : ¬ IsSquare D) (hD4 : D % 4 = 0 ∨ D % 4 = 1) (x : ℝ) :
    HasSum (fun f : {f : BinaryQuadraticForm ℤ // f.discrim = D ∧ f.a < 0} ↦
      max 0 ((f.val.map (Int.castRingHom ℝ)).eval x 1)) (siegelDivisorSum D) := by
  let g (f : {f : BinaryQuadraticForm ℤ // f.discrim = D ∧ f.a < 0}) : ℝ≥0∞ :=
    ENNReal.ofReal (value f x)
  have hg : ∑' f, g f = siegelDivisorSum D := by
    rw [← posPartSum_eq hD hD4 x, posPartSum]
    refine (tsum_subtype {f : BinaryQuadraticForm ℤ | f.discrim = D ∧ f.a < 0}
      fun f ↦ ENNReal.ofReal (value f x)).trans (tsum_congr fun f ↦ ?_)
    simp [Set.indicator_apply]
  simpa [g, ENNReal.toReal_ofReal', max_comm, value] using
    (CompleteLattice.summable.hasSum_iff.2 hg).toReal (ENNReal.natCast_ne_top _)

end TauCeti.HilbertModular
