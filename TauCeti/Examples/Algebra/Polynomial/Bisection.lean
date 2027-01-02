/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.RealClosed.Isolation

/-!
# Examples: the theorem of three circles and Descartes' method of bisection

The Descartes bound `V_{a,b}(f)` (`Polynomial.intervalSignVariations`) is the number of sign
variations of `(1 + y) ^ n f((a + b y)/(1 + y))`, `n = natDegree f`. For a squarefree `f` over an
archimedean ordered field, the termination of Descartes' method
(`Polynomial.exists_forall_intervalSignVariations_le_one`) gives a uniform subdivision of `[a, b]`
into `2ᴺ` intervals with `V ≤ 1` on each of them, and then root isolation by sign variations, in
`TauCeti.Algebra.Polynomial.RealClosed.IntervalSignVariations`, locates the real roots. This file
computes the first such level `N` for three polynomials over `ℚ` and shows that the hypotheses of
the theorem of three circles, of the short-interval bound and of the termination theorem cannot be
dropped.

* `x³ - x` on `[-2, 2]`: `N = 1`; each half has `V = 1` and one real root, and the third real root
  `0` is the point of subdivision.
* `x³ - 2x - 5` on `[-4, 4]` has first level `N = 2`, and `(x - 1/3)(x - 2/5)(x² + 1)` on `[0, 1]`
  has first level `N = 3`.
* `x` on `[-1, 1]` has `V = 0` on both halves of the subdivision at `N = 1`: `V` does not see its
  root `0`, which is the point of subdivision.
* `V_{a,b}((x - c)(x - d)) = 2` whenever `c` and `d` lie in `(a, b)`
  (`TauCeti.Examples.intervalSignVariations_X_sub_C_mul_X_sub_C`). With `c = d` this shows that
  squarefreeness is needed in the second part of the theorem of three circles, in the
  short-interval bound and in the termination of bisection, where `(x - 1/3)²` on `[0, 1]` has an
  interval with `V = 2` at every level; with `x (x - 1)` on `[-1/2, 3/2]` it shows that the
  separation of the roots is needed in the short-interval theorem.
* `x - b` has its only root `b` in the circumscribed discs of `[a, b]` and `V = 0`, so the second
  part of the theorem of three circles needs `f(a) f(b) ≠ 0`.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][BPR2006],
  Theorem 10.44, Remark 10.46 and Algorithm 10.4.
-/

public section

open Polynomial

namespace TauCeti.Examples

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- If `(X - c)(X - d)` divides a nonzero `f` and `c, d ∈ (a, b)`, then `V_{a,b}(f) ≥ 2`, by
Descartes' rule of signs on an interval. -/
theorem two_le_intervalSignVariations_of_dvd {f : K[X]} (hf : f ≠ 0) {a b c d : K}
    (hdvd : (X - C c) * (X - C d) ∣ f) (hc : c ∈ Set.Ioo a b) (hd : d ∈ Set.Ioo a b) :
    2 ≤ intervalSignVariations f a b := by
  refine le_trans ?_ ((Multiset.countP_le_of_le _ (roots.le_of_dvd hf hdvd)).trans
    (countP_roots_Ioo_le_intervalSignVariations f a b))
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero c) (X_sub_C_ne_zero d)), roots_X_sub_C,
    roots_X_sub_C, Multiset.countP_add, ← Multiset.cons_zero, ← Multiset.cons_zero,
    Multiset.countP_cons_of_pos _ (p := fun x ↦ a < x ∧ x < b) hc,
    Multiset.countP_cons_of_pos _ (p := fun x ↦ a < x ∧ x < b) hd]
  simp

/-- The Descartes bound of `(X - c)(X - d)` is `2` on every interval containing `c` and `d`,
however short, and for `c = d` as well. -/
theorem intervalSignVariations_X_sub_C_mul_X_sub_C {a b c d : K} (hc : c ∈ Set.Ioo a b)
    (hd : d ∈ Set.Ioo a b) : intervalSignVariations ((X - C c) * (X - C d)) a b = 2 := by
  have hdeg : ((X - C c) * (X - C d)).natDegree = 2 := by compute_degree!
  refine le_antisymm ?_ (two_le_intervalSignVariations_of_dvd
    (mul_ne_zero (X_sub_C_ne_zero c) (X_sub_C_ne_zero d)) dvd_rfl hc hd)
  -- The transformed polynomial has degree at most `2`, hence at most two sign variations.
  rw [intervalSignVariations_def, hdeg, signVariations_eq_signVariations_map_coeff_range
    (natDegree_homogSubst_le _ _ _)]
  exact (List.signVariations_le_length_sub_one _).trans (by simp)

/-- Without squarefreeness there is no short-interval bound: for `(X - c)²` no `δ > 0` gives
`V_{a,b} ≤ 1` for all `a, b` with `|a - b| < δ`, unlike
`Polynomial.exists_pos_forall_intervalSignVariations_le_one`. -/
example (c : K) : ¬ ∃ δ > 0, ∀ a b : K, |a - b| < δ →
    intervalSignVariations ((X - C c) ^ 2) a b ≤ 1 := by
  rintro ⟨δ, hδ, h⟩
  have hV := h (c - δ / 4) (c + δ / 4) (by
    rw [show c - δ / 4 - (c + δ / 4) = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  rw [sq, intervalSignVariations_X_sub_C_mul_X_sub_C (by constructor <;> linarith)
    (by constructor <;> linarith)] at hV
  omega

/-- Without separated roots the short-interval theorem fails: the roots `0` and `1` of `x (x - 1)`
are at distance `1`, less than twice the length of `[-1/2, 3/2]`, and `V_{-1/2,3/2} = 2`. -/
example : intervalSignVariations (X * (X - 1) : ℚ[X]) (-1 / 2) (3 / 2) = 2 := by
  simpa using intervalSignVariations_X_sub_C_mul_X_sub_C (K := ℚ) (c := 0) (d := 1)
    (a := -1 / 2) (b := 3 / 2) (by norm_num) (by norm_num)

end OrderedField

section RealClosed

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- The second part of the theorem of three circles needs `f(a) f(b) ≠ 0`: for `a ≠ b` the
squarefree polynomial `X - b` does not vanish at `a`, its only root in `R[i]` lies in the
circumscribed discs, and yet `V_{a,b}(X - b) = 0`. -/
example {a b : R} (hab : a ≠ b) :
    Squarefree (X - C b) ∧ (X - C b).eval a ≠ 0 ∧
      (∃! z, z ∈ ((X - C b).map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots ∧
        z ∈ TauCeti.circumscribedDiscs a b) ∧
      intervalSignVariations (X - C b) a b = 0 := by
  refine ⟨(irreducible_X_sub_C b).squarefree, by simpa [sub_eq_zero] using hab,
    ⟨algebraMap R _ b, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · simpa using intervalSignVariations_X_sub_C_mul_right (1 : R[X]) a b

/-- The second part of the theorem of three circles needs squarefreeness: for `c ∈ (a, b)` the
polynomial `(X - c)²` does not vanish at `a` and `b`, its only root in `R[i]` lies in the
circumscribed discs, and yet `V_{a,b}((X - c)²) = 2`. -/
example {a b c : R} (hc : c ∈ Set.Ioo a b) :
    ¬ Squarefree ((X - C c) ^ 2) ∧ ((X - C c) ^ 2).eval a ≠ 0 ∧
      ((X - C c) ^ 2).eval b ≠ 0 ∧
      (∃! z, z ∈ (((X - C c) ^ 2).map (algebraMap R (QuadraticAlgebra R (-1) 0))).roots ∧
        z ∈ TauCeti.circumscribedDiscs a b) ∧
      intervalSignVariations ((X - C c) ^ 2) a b = 2 := by
  refine ⟨fun h ↦ not_isUnit_X_sub_C c (h _ (by rw [sq])), ?_, ?_,
    ⟨algebraMap R _ c, ?_, ?_⟩, by rw [sq]; exact intervalSignVariations_X_sub_C_mul_X_sub_C hc hc⟩
  · simpa [sub_eq_zero] using hc.1.ne
  · simpa [sub_eq_zero] using hc.2.ne'
  · simp [Polynomial.map_pow, roots_pow, Set.mem_uIcc, hc.1.le, hc.2.le]
  · simp [Polynomial.map_pow, roots_pow]

end RealClosed

section Bisection

/-! ### Uniform subdivisions over `ℚ` -/

/-- The transform of `X³ - X` along `!![b, a; 1, 1]`. -/
private theorem homogSubst_X_pow_three_sub_X {K : Type*} [CommRing K] (a b : K) :
    (X ^ 3 - X : K[X]).homogSubst 3 !![b, a; 1, 1] =
      C (b ^ 3 - b) * X ^ 3 + C (3 * a * b ^ 2 - 2 * b - a) * X ^ 2 +
        C (3 * a ^ 2 * b - b - 2 * a) * X + C (a ^ 3 - a) := by
  rw [homogSubst_eq_sum]
  simp [Finset.sum_range_succ, coeff_X, map_ofNat]
  ring

/-- `x³ - x` on `[-2, 2]`: at `N = 1` both halves have `V = 1`. -/
theorem intervalSignVariations_X_pow_three_sub_X :
    intervalSignVariations (X ^ 3 - X : ℚ[X]) (-2) 0 = 1 ∧
      intervalSignVariations (X ^ 3 - X : ℚ[X]) 0 2 = 1 := by
  have hd : (X ^ 3 - X : ℚ[X]).natDegree = 3 := by compute_degree!
  simp only [intervalSignVariations_def, hd, homogSubst_X_pow_three_sub_X]
  constructor <;>
  rw [signVariations_eq_signVariations_map_coeff_range (N := 3) (by compute_degree)] <;>
  norm_num [List.range_succ, coeff_X, coeff_C, coeff_X_pow, List.signVariations_cons]

/-- Root isolation for `x³ - x` on `[-2, 2]` in a real closed field `R`, for the image of the
polynomial under `ℚ → R`: each half of the subdivision at `N = 1` holds exactly one root, and all
three roots in `[-2, 2]` are these two and the point of subdivision `0`. -/
example {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    ((X ^ 3 - X : ℚ[X]).map (Rat.castHom R)).roots.countP (fun x ↦ -2 < x ∧ x < 0) = 1 ∧
      ((X ^ 3 - X : ℚ[X]).map (Rat.castHom R)).roots.countP (fun x ↦ 0 < x ∧ x < 2) = 1 ∧
      ((X ^ 3 - X : ℚ[X]).map (Rat.castHom R)).roots.countP (fun x ↦ -2 ≤ x ∧ x ≤ 2) = 3 := by
  have hι : StrictMono (Rat.castHom R) := Rat.cast_strictMono
  obtain ⟨h₁, h₂⟩ := intervalSignVariations_X_pow_three_sub_X
  refine ⟨?_, ?_, ?_⟩
  · simpa [h₁] using countP_roots_map_Ioo_eq_intervalSignVariations_of_le_one hι
      (by norm_num : (-2 : ℚ) ≤ 0) h₁.le
  · simpa [h₂] using countP_roots_map_Ioo_eq_intervalSignVariations_of_le_one hι
      (by norm_num : (0 : ℚ) ≤ 2) h₂.le
  -- Root isolation for the subdivision `-2 < 0 < 2`.
  have h :=
    countP_roots_map_Icc_eq_sum_intervalSignVariations_add_sum_rootMultiplicity_of_forall_le_one
      hι (X ^ 3 - X) (t := fun k : ℕ ↦ -2 + 2 * (k : ℚ)) (M := 2)
      (fun k _ ↦ by push_cast; linarith)
      (fun k hk ↦ by interval_cases k <;> norm_num [h₁, h₂])
  -- The ends `±2` are not roots, and `0` is a simple root.
  have h0 : (X ^ 3 - X : ℚ[X]).rootMultiplicity 0 = 1 := by
    rw [show (X ^ 3 - X : ℚ[X]) = (X ^ 2 - C 1) * (X - C 0) ^ 1 by simp; ring,
      rootMultiplicity_mul_X_sub_C_pow (monic_X_pow_sub_C 1 two_ne_zero).ne_zero,
      rootMultiplicity_eq_zero (by simp)]
  have hm2 : (X ^ 3 - X : ℚ[X]).rootMultiplicity (-2) = 0 :=
    rootMultiplicity_eq_zero (by norm_num)
  have hp2 : (X ^ 3 - X : ℚ[X]).rootMultiplicity 2 = 0 :=
    rootMultiplicity_eq_zero (by norm_num)
  norm_num [Finset.sum_range_succ, h₁, h₂, h0, hm2, hp2] at h ⊢
  exact h

/-- `x` on `[-1, 1]` at `N = 1`: both halves have `V = 0`, as the open halves hold no root, and the
root `0` is the point of subdivision. -/
example : intervalSignVariations (X : ℚ[X]) (-1) 0 = 0 ∧
    intervalSignVariations (X : ℚ[X]) 0 1 = 0 := by
  constructor
  · simpa using intervalSignVariations_X_sub_C_mul_right (1 : ℚ[X]) (-1) 0
  · simpa using intervalSignVariations_X_sub_C_mul_left (1 : ℚ[X]) 0 1

/-- The transform of `X³ - 2X - 5` along `!![b, a; 1, 1]`. -/
private theorem homogSubst_X_pow_three_sub_two_mul_X_sub_five {K : Type*} [CommRing K] (a b : K) :
    (X ^ 3 - 2 * X - 5 : K[X]).homogSubst 3 !![b, a; 1, 1] =
      C (b ^ 3 - 2 * b - 5) * X ^ 3 + C (3 * a * b ^ 2 - 4 * b - 2 * a - 15) * X ^ 2 +
        C (3 * a ^ 2 * b - 2 * b - 4 * a - 15) * X + C (a ^ 3 - 2 * a - 5) := by
  rw [homogSubst_eq_sum]
  simp [Finset.sum_range_succ, coeff_X, map_ofNat]
  ring

/-- `x³ - 2x - 5` on `[-4, 4]`: the first level of the uniform subdivision at which every interval
has `V ≤ 1` is `N = 2`. At `N = 0` the whole interval has `V = 3`, and at `N = 1` the interval
`[-4, 0]` has `V = 2` although it holds no root. -/
example : IsLeast {N : ℕ | ∀ k : ℕ, k < 2 ^ N →
    intervalSignVariations (X ^ 3 - 2 * X - 5 : ℚ[X])
      (-4 + k * (4 - -4) / 2 ^ N) (-4 + (k + 1) * (4 - -4) / 2 ^ N) ≤ 1} 2 := by
  have hd : (X ^ 3 - 2 * X - 5 : ℚ[X]).natDegree = 3 := by compute_degree!
  have hV (a b : ℚ) : intervalSignVariations (X ^ 3 - 2 * X - 5 : ℚ[X]) a b =
      ((List.range 4).map (C (b ^ 3 - 2 * b - 5) * X ^ 3 +
        C (3 * a * b ^ 2 - 4 * b - 2 * a - 15) * X ^ 2 +
          C (3 * a ^ 2 * b - 2 * b - 4 * a - 15) * X +
            C (a ^ 3 - 2 * a - 5)).coeff).signVariations := by
    rw [intervalSignVariations_def, hd, homogSubst_X_pow_three_sub_two_mul_X_sub_five,
      signVariations_eq_signVariations_map_coeff_range (N := 3) (by compute_degree)]
  refine ⟨fun k hk ↦ ?_, fun N hN ↦ ?_⟩
  · interval_cases k <;> norm_num [hV, List.range_succ, coeff_X, coeff_C, coeff_X_pow, coeff_one,
      List.signVariations_cons]
  · by_contra! h
    have h0 := hN 0 (by positivity)
    interval_cases N <;>
      norm_num [hV, List.range_succ, coeff_X, coeff_C, coeff_X_pow, List.signVariations_cons] at h0

/-- The transform of `(X - c)(X - d)(X² + 1)` along `!![b, a; 1, 1]`, the product of the
transforms `(b - c) y + (a - c)`, `(b - d) y + (a - d)` and `(b² + 1) y² + 2(a b + 1) y + a² + 1`
of the three factors. -/
private theorem homogSubst_X_sub_C_mul_X_sub_C_mul_X_sq_add_one {K : Type*} [CommRing K]
    (a b c d : K) :
    ((X - C c) * (X - C d) * (X ^ 2 + 1) : K[X]).homogSubst 4 !![b, a; 1, 1] =
      C ((b - c) * (b - d) * (b ^ 2 + 1)) * X ^ 4 +
      C ((b - c) * (b - d) * (2 * (a * b + 1)) +
          ((b - c) * (a - d) + (a - c) * (b - d)) * (b ^ 2 + 1)) * X ^ 3 +
      C ((b - c) * (b - d) * (a ^ 2 + 1) +
          ((b - c) * (a - d) + (a - c) * (b - d)) * (2 * (a * b + 1)) +
          (a - c) * (a - d) * (b ^ 2 + 1)) * X ^ 2 +
      C (((b - c) * (a - d) + (a - c) * (b - d)) * (a ^ 2 + 1) +
          (a - c) * (a - d) * (2 * (a * b + 1))) * X +
      C ((a - c) * (a - d) * (a ^ 2 + 1)) := by
  rw [show 4 = 1 + 1 + 2 from rfl, mul_homogSubst _ _ (by compute_degree) (by compute_degree),
    mul_homogSubst _ _ (by compute_degree) (by compute_degree), X_sub_C_homogSubst,
    X_sub_C_homogSubst, homogSubst_eq_sum]
  simp [Finset.sum_range_succ, coeff_one, map_ofNat]
  ring

/-- `(x - 1/3)(x - 2/5)(x² + 1)` on `[0, 1]`: the first level of the uniform subdivision at which
every interval has `V ≤ 1` is `N = 3`. Below it, the interval of the subdivision containing both
real roots `1/3` and `2/5` has `V ≥ 2`. -/
example : IsLeast {N : ℕ | ∀ k : ℕ, k < 2 ^ N →
    intervalSignVariations ((X - C (1 / 3)) * (X - C (2 / 5)) * (X ^ 2 + 1) : ℚ[X])
      (0 + k * (1 - 0) / 2 ^ N) (0 + (k + 1) * (1 - 0) / 2 ^ N) ≤ 1} 3 := by
  have hd : ((X - C (1 / 3)) * (X - C (2 / 5)) * (X ^ 2 + 1) : ℚ[X]).natDegree = 4 := by
    compute_degree!
  refine ⟨fun k hk ↦ ?_, fun N hN ↦ ?_⟩
  · rw [intervalSignVariations_def, hd, homogSubst_X_sub_C_mul_X_sub_C_mul_X_sq_add_one,
      signVariations_eq_signVariations_map_coeff_range (N := 4) (by compute_degree)]
    interval_cases k <;>
    norm_num [List.range_succ, coeff_X, coeff_C, coeff_X_pow, List.signVariations_cons]
  · by_contra! h
    -- The interval `[k / 2 ^ N, (k + 1) / 2 ^ N]` with `k = 2 ^ N / 4` contains `1/3` and `2/5`.
    have hk := hN (2 ^ N / 4) (Nat.div_lt_self (by positivity) (by norm_num))
    have h2 := two_le_intervalSignVariations_of_dvd (ne_zero_of_natDegree_gt (hd ▸ four_pos))
      (dvd_mul_right ((X - C (1 / 3 : ℚ)) * (X - C (2 / 5))) (X ^ 2 + 1))
      (a := 0 + ((2 ^ N / 4 : ℕ) : ℚ) * (1 - 0) / 2 ^ N)
      (b := 0 + (((2 ^ N / 4 : ℕ) : ℚ) + 1) * (1 - 0) / 2 ^ N)
    interval_cases N <;> norm_num at h2 hk <;> omega

/-- Termination of bisection needs squarefreeness: for `(x - 1/3)²` on `[0, 1]`, at every level `N`
the interval of the uniform subdivision containing `1/3` has `V = 2`, since `1/3` is never a point
of subdivision. -/
example : ¬ ∃ N : ℕ, ∀ k : ℕ, k < 2 ^ N →
    intervalSignVariations ((X - C (1 / 3)) ^ 2 : ℚ[X])
      (0 + k * (1 - 0) / 2 ^ N) (0 + (k + 1) * (1 - 0) / 2 ^ N) ≤ 1 := by
  rintro ⟨N, hN⟩
  -- With `k = ⌊2 ^ N / 3⌋` one has `3 k < 2 ^ N < 3 (k + 1)`, as `3` does not divide `2 ^ N`.
  obtain ⟨k, hk⟩ : ∃ k, k = 2 ^ N / 3 := ⟨_, rfl⟩
  have hpos : (0 : ℚ) < 2 ^ N := by positivity
  have hlt : 3 * k < 2 ^ N := lt_of_le_of_ne (hk ▸ Nat.mul_div_le _ _) fun h ↦ by
    have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow (h ▸ dvd_mul_right 3 k)
    omega
  have hgt : 2 ^ N < 3 * (k + 1) := by omega
  have hV := hN k (by omega)
  rw [sq, intervalSignVariations_X_sub_C_mul_X_sub_C] at hV
  · omega
  all_goals
    have h₁ : (3 : ℚ) * k < 2 ^ N := by exact_mod_cast hlt
    have h₂ : (2 : ℚ) ^ N < 3 * (k + 1) := by exact_mod_cast hgt
    simp only [zero_add, sub_zero, mul_one]
    constructor
    · rw [div_lt_iff₀ hpos]
      linarith
    · rw [lt_div_iff₀ hpos]
      linarith

end Bisection

end TauCeti.Examples
