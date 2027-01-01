/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.AdmissibleBasis
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Grading

/-!
# Milnor primitives in the mod 2 Steenrod algebra

The recursion starts with `Sq¹` and takes the commutator with `Sq^(2^(i + 1))` at step `i`.
Over the field of two elements this commutator is a sum. The degree is `2^(i + 1) - 1`.
The resulting operations are dual to the generators of the Milnor Hopf algebra.

## Main results

* `toMilnorDual_milnorPrimitive`: `Qᵢ` is the coefficient functional of `ξ_(i + 1)`.
* `milnorPrimitive_mul_self` and `commute_milnorPrimitive`: the operations square to zero
  and commute pairwise.
* `steenrodSq_mul_milnorPrimitive_add`: the commutator with any Steenrod square.

## Proof

Write `shift x f` for the functional sending `y` to `f (x * y)`. A functional is determined
by its value on the unit and its shifts by generators. Milnor's coproduct computes the shifts
of a convolution product. When the left factor extracts the coefficient of a generator,
only the two outer terms of the coproduct contribute. This gives both exterior relations.
When the right factor extracts that coefficient, a mixed term can also contribute.
Comparing the shifts in the two orders gives the commutator formula in the dual.
At the first nonzero value of the square index the formula gives the defining recursion.

## References

* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), 150–171.
-/

public section

noncomputable section

namespace TauCeti.ModTwoSteenrodAlgebra

/-- Milnor's operation `Qᵢ` in the mod 2 Steenrod algebra, defined by iterated commutators. -/
def milnorPrimitive : ℕ → ModTwoSteenrodAlgebra
  | 0 => steenrodSq 1
  | i + 1 => steenrodSq (2 ^ (i + 1)) * milnorPrimitive i +
      milnorPrimitive i * steenrodSq (2 ^ (i + 1))

/-- The initial Milnor operation is the Bockstein. -/
@[simp]
theorem milnorPrimitive_zero : milnorPrimitive 0 = steenrodSq 1 := (rfl)

/-- The recursive commutator formula in characteristic two. -/
theorem milnorPrimitive_succ (i : ℕ) :
    milnorPrimitive (i + 1) = steenrodSq (2 ^ (i + 1)) * milnorPrimitive i +
      milnorPrimitive i * steenrodSq (2 ^ (i + 1)) := (rfl)

/-- The operation `Qᵢ` is homogeneous of degree `2^(i + 1) - 1`. -/
theorem milnorPrimitive_mem_grading (i : ℕ) :
    milnorPrimitive i ∈ grading (2 ^ (i + 1) - 1) := by
  induction i with
  | zero => exact steenrodSq_mem_grading 1
  | succ i ih =>
    have h := steenrodSq_mem_grading (2 ^ (i + 1))
    have hdeg : (2 : ℤ) ^ (i + 1 + 1) - 1 =
        ↑((2 : ℕ) ^ (i + 1)) + (2 ^ (i + 1) - 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ (2 : ℤ) (i + 1)]
      omega
    rw [milnorPrimitive_succ, hdeg]
    refine add_mem (SetLike.mul_mem_graded h ih) ?_
    rw [add_comm]
    exact SetLike.mul_mem_graded ih h

/-! ### Shifts of coefficient functionals -/

open MilnorHopfAlgebra WithConv TensorProduct Finset

private abbrev K := ZMod 2
private abbrev H := MilnorHopfAlgebra K 2
private abbrev D := ConvolutionDual K H

/-- Precompose a functional with left multiplication by the element `x`. -/
private def shift (x : H) : D →ₗ[K] D where
  toFun f := toConv (f.ofConv ∘ₗ LinearMap.mul K H x)
  map_add' _ _ := ofConv_injective (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := ofConv_injective (LinearMap.ext fun _ ↦ rfl)

/-- The coefficient of `ξ_(i + 1)^n`. -/
private def coord (i n : ℕ) : D := dualMonomial K 2 (Finsupp.single i n)

private theorem shift_one (f : D) : shift 1 f = f := by
  apply ofConv_injective
  ext
  simp [shift]

private theorem shift_coord (i n j r : ℕ) (hr : 0 < r) :
    shift (xi (j + 1) ^ r) (coord i n) =
      if j = i ∧ r ≤ n then coord i (n - r) else 0 := by
  apply ofConv_injective
  ext x
  change (dualMonomial K 2 (Finsupp.single i n)).ofConv (xi (j + 1) ^ r * x) = _
  have hx : (xi (j + 1) ^ r : H) =
      (Finsupp.single j r).prod fun a k ↦ xi (a + 1) ^ k :=
    (Finsupp.prod_single_index (h := fun a k ↦ (xi (a + 1) : H) ^ k) (pow_zero _)).symm
  rw [hx, ofConv_dualMonomial_prod_mul]
  simp only [Finsupp.single_le_iff]
  by_cases h : j = i
  · subst j
    by_cases h : r ≤ n <;> simp [h, Finsupp.single_tsub, coord]
  · simp [Finsupp.single_eq_of_ne h, h, hr.ne']

/-- Apply the coproduct of one generator to shift a convolution product. -/
private theorem shift_mul (k : ℕ) (f g : D) :
    shift (xi (k + 1)) (f * g) =
      ∑ q ∈ antidiagonal (k + 1), shift (xi q.1 ^ 2 ^ q.2) f * shift (xi q.2) g := by
  apply ofConv_injective
  ext x
  change (f * g).ofConv (xi (k + 1) * x) = _
  rw [LinearMap.convMul_apply, Bialgebra.comul_mul, comul_xi, sum_mul, map_sum, map_sum]
  simp only [ofConv_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [LinearMap.convMul_apply]
  generalize Coalgebra.comul (R := K) x = z
  induction z with
  | add y z hy hz => rw [mul_add, map_add, map_add, map_add, map_add, hy, hz]
  | tmul y z => simp [Algebra.TensorProduct.tmul_mul_tmul, shift]

private theorem shift_generator (i k : ℕ) :
    shift (xi (k + 1)) (coord i 1) = if k = i then 1 else 0 := by
  simpa [coord] using shift_coord i 1 k 1 (by decide)

/-- With a generator functional on the left, all mixed terms vanish. -/
private theorem shift_generator_mul (k i : ℕ) (g : D) :
    shift (xi (k + 1)) (coord i 1 * g) =
      coord i 1 * shift (xi (k + 1)) g + (if k = i then g else 0) := by
  rw [shift_mul, sum_eq_add (0, k + 1) (k + 1, 0) (by simp) _ (by simp) (by simp)]
  · simp [shift_one, shift_generator, ite_mul]
  · rintro ⟨u, v⟩ hq ⟨h₁, h₂⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := u) (by
      rintro rfl; exact h₁ (by simpa using hq))
    have hv : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; exact h₂ (by simpa using hq))
    have hv' : 1 < 2 ^ v := Nat.one_lt_pow hv.ne' (by decide)
    simp [shift_coord i 1 u (2 ^ v) (pow_pos (by decide) v), hv'.not_ge]

/-- With a generator functional on the right, the coproduct index on that side must be
zero or `i + 1`. -/
private theorem shift_mul_generator (k i : ℕ) (f : D) :
    shift (xi (k + 1)) (f * coord i 1) = shift (xi (k + 1)) f * coord i 1 +
      if i ≤ k then shift (xi (k - i) ^ 2 ^ (i + 1)) f else 0 := by
  rw [shift_mul]
  by_cases h : i ≤ k
  · rw [sum_eq_add (k + 1, 0) (k - i, i + 1) (by simp) _ (by simp) (by simp; omega)]
    · simp [shift_one, shift_generator, h]
    · rintro ⟨u, v⟩ hq ⟨h₁, h₂⟩
      obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := v) (by
        rintro rfl; exact h₁ (by simpa using hq))
      have hv : v ≠ i := by
        rintro rfl
        simp at hq h₂
        omega
      simp [shift_generator, hv]
  · rw [sum_eq_single (k + 1, 0)]
    · simp [h, shift_one]
    · rintro ⟨u, v⟩ hq h₁
      obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := v) (by
        rintro rfl; exact h₁ (by simpa using hq))
      have hv : v ≠ i := by simp at hq; omega
      simp [shift_generator, hv]
    · simp

/-- Shifting tests all nonconstant monomials. -/
private theorem ext_shift {f g : D} (h : f.ofConv 1 = g.ofConv 1)
    (hs : ∀ k : ℕ, shift (xi (k + 1)) f = shift (xi (k + 1)) g) : f = g := by
  apply convolutionDual_ext
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using h
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ht
  obtain ⟨t, rfl⟩ : ∃ u, t = u + Finsupp.single i 1 :=
    ⟨t - Finsupp.single i 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr hi))).symm⟩
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add ..,
    Finsupp.prod_single_index (by simp), pow_one, mul_comm]
  exact LinearMap.congr_fun (congrArg ofConv (hs i)) _

private theorem coord_one (i : ℕ) : (coord i 1).ofConv 1 = 0 := by
  simpa [coord] using ofConv_dualMonomial_prod (R := K) (p := 2) (Finsupp.single i 1) 0

/-! ### Products of generator functionals -/

private theorem coord_mul_self (i : ℕ) : coord i 1 * coord i 1 = 0 := by
  apply ext_shift
  · simp [LinearMap.convMul_apply, Algebra.TensorProduct.one_def, coord_one]
  intro k
  rw [shift_generator_mul, shift_generator, map_zero]
  split
  · rw [mul_one, ← two_nsmul]
    exact ZModModule.char_nsmul_eq_zero 2 _
  · simp

private theorem coord_commute (i j : ℕ) : Commute (coord i 1) (coord j 1) := by
  apply ext_shift
  · simp [LinearMap.convMul_apply, Algebra.TensorProduct.one_def, coord_one]
  intro k
  rw [shift_generator_mul, shift_generator_mul, shift_generator, shift_generator]
  simp [mul_ite, add_comm]

/-! ### Commutation with the coefficient of a power of the first generator -/

/-- The two outer terms cancel in the commutator except for the shifted commutator
itself. The mixed term survives precisely when `k = i + 1` and `2^(i + 1) ≤ n`. -/
private theorem shift_comm (k i n : ℕ) :
    shift (xi (k + 1)) (coord 0 n * coord i 1 + coord i 1 * coord 0 n) =
      let f := shift (xi (k + 1)) (coord 0 n)
      (f * coord i 1 + coord i 1 * f) +
      (if 2 ^ (i + 1) ≤ n ∧ k = i + 1 then coord 0 (n - 2 ^ (i + 1)) else 0) := by
  dsimp only
  rw [map_add, shift_mul_generator, shift_generator_mul, add_add_add_comm]
  congr 1
  rcases lt_trichotomy k i with h | h | h
  · simp [h.not_ge, h.ne, show k ≠ i + 1 by omega]
  · subst k
    simp only [le_refl, tsub_self, xi_zero, one_pow, shift_one, ite_true]
    rw [← two_nsmul, ZModModule.char_nsmul_eq_zero, ite_eq_right (by omega)]
  · obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
    rw [ite_eq_left h.le, ite_eq_right h.ne', add_zero, hj, shift_coord _ _ _ _ (by positivity)]
    exact if_congr (by omega) rfl rfl

private theorem shift_coord_succ (k n : ℕ) :
    shift (xi (k + 1)) (coord 0 (n + 1)) = if k = 0 then coord 0 n else 0 := by
  simpa using shift_coord 0 (n + 1) k 1 (by decide)

/-- Shifts by `ξ₁` reduce the exponent in the first factor, so induction gives the
full commutator with a generator functional. -/
private theorem coord_commutator (i n : ℕ) :
    coord 0 n * coord i 1 + coord i 1 * coord 0 n =
      if 2 ^ (i + 1) ≤ n then coord (i + 1) 1 * coord 0 (n - 2 ^ (i + 1)) else 0 := by
  induction n with
  | zero =>
    rw [ite_eq_right (Nat.not_le.mpr (pow_pos (by decide : 0 < 2) _))]
    have h : coord 0 0 = 1 := by simp [coord]
    rw [h, one_mul, mul_one, ← two_nsmul]
    exact ZModModule.char_nsmul_eq_zero 2 _
  | succ n ih =>
    apply ext_shift
    · split <;> simp [LinearMap.convMul_apply, Algebra.TensorProduct.one_def, coord_one]
    intro k
    rw [shift_comm]
    dsimp only
    rw [shift_coord_succ]
    rcases lt_trichotomy (n + 1) (2 ^ (i + 1)) with h | h | h
    · rw [ite_eq_right (by omega)] at ih
      split <;> simp [h.not_ge, ih]
    · rw [ite_eq_right (by omega)] at ih
      have h₀ : coord 0 (n + 1 - 2 ^ (i + 1)) = 1 := by simp [h, coord]
      rw [ite_eq_left h.ge, h₀, mul_one, shift_generator]
      split <;> simp [ih, h.ge]
    · rw [ite_eq_left (by omega)] at ih
      rw [ite_eq_left h.le, shift_generator_mul, show n + 1 - 2 ^ (i + 1) =
        n - 2 ^ (i + 1) + 1 by omega, shift_coord_succ]
      simp only [h.le, true_and]
      split <;> simp [ih]

/-! ### Identification and relations in the Steenrod algebra -/

private theorem sq_coord (n : ℕ) : toMilnorDual (steenrodSq n) = coord 0 n := by
  apply convolutionDual_ext
  intro t
  simp [coord, eq_comm]

/-- Milnor's operation `Qᵢ` is dual to the generator `ξ_(i + 1)`. -/
theorem toMilnorDual_milnorPrimitive (i : ℕ) :
    toMilnorDual (milnorPrimitive i) = dualMonomial (ZMod 2) 2 (Finsupp.single i 1) := by
  induction i with
  | zero => exact sq_coord 1
  | succ i ih =>
    rw [milnorPrimitive_succ, map_add, map_mul, map_mul, sq_coord, ih]
    simpa [coord] using coord_commutator i (2 ^ (i + 1))

/-- Every Milnor operation squares to zero. -/
theorem milnorPrimitive_mul_self (i : ℕ) : milnorPrimitive i * milnorPrimitive i = 0 := by
  apply toMilnorDual_injective
  rw [map_mul, map_zero, toMilnorDual_milnorPrimitive]
  exact coord_mul_self i

/-- The Milnor operations commute pairwise. -/
theorem commute_milnorPrimitive (i j : ℕ) :
    Commute (milnorPrimitive i) (milnorPrimitive j) := by
  apply toMilnorDual_injective
  rw [map_mul, map_mul, toMilnorDual_milnorPrimitive, toMilnorDual_milnorPrimitive]
  exact coord_commute i j

/-- The commutator of `Sqⁿ` with `Qᵢ` vanishes below `2^(i + 1)`.
At and above that threshold it is `Q_(i + 1) Sq^(n - 2^(i + 1))`. -/
theorem steenrodSq_mul_milnorPrimitive_add (n i : ℕ) :
    steenrodSq n * milnorPrimitive i + milnorPrimitive i * steenrodSq n =
      if 2 ^ (i + 1) ≤ n then milnorPrimitive (i + 1) * steenrodSq (n - 2 ^ (i + 1))
      else 0 := by
  apply toMilnorDual_injective
  rw [map_add, map_mul, map_mul, sq_coord, toMilnorDual_milnorPrimitive,
    apply_ite toMilnorDual,
    map_mul, toMilnorDual_milnorPrimitive, sq_coord, map_zero]
  exact coord_commutator i n

end TauCeti.ModTwoSteenrodAlgebra
