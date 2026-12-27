/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.RealClosed.Vincent
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.GoldenRatio
import TauCeti.Algebra.Polynomial.Homogenize.SignVariations
import TauCeti.Algebra.Polynomial.Reverse.SignVariations

/-!
# Examples: Vincent's theorem

Vincent's theorem (`Polynomial.eventually_signVariations_homogSubst_nums_dens_le_one`) says that
the transforms of a squarefree polynomial `f` along the convergents of a simple continued fraction
with partial denominators at least `1` over an archimedean ordered field eventually have at most
one sign variation. This file applies the theorem, computes the transforms in simple cases, and
shows that two of its hypotheses are needed.

* The theorem applies to the continued fraction of an element of an ordered field with a floor
  function.
* From the index at which a continued fraction terminates, no transform has a sign variation.
* For `f = X² - X - 1` and the continued fraction `[1; 1, 1, …]` of the golden ratio, the `m`-th
  transform is `(-1)ᵐ f` (`TauCeti.Examples.homogSubst_X_sq_sub_X_sub_one_goldenRatio`), so it has
  one sign variation for every `m`.
* The square of this polynomial has two sign variations for every `m`, so `f` has to be
  squarefree.
* For the continued fraction `[0; 0, 0, …]` the transforms of `(X - 1)(X - 2)` have two sign
  variations for every `m`, so the lower bound on the partial denominators cannot be omitted.
-/

public section

open Polynomial
open scoped goldenRatio

namespace TauCeti.Examples

/-- Vincent's theorem for the continued fraction of an element `v` of an ordered field with a floor
function. -/
example {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {f : K[X]} (hf : Squarefree f) (v : K) :
    ∀ᶠ m in Filter.atTop, (f.homogSubst f.natDegree
      !![(GenContFract.of v).nums (m + 1), (GenContFract.of v).nums m;
         (GenContFract.of v).dens (m + 1), (GenContFract.of v).dens m]).signVariations ≤ 1 :=
  have := FloorRing.archimedean K
  eventually_signVariations_homogSubst_nums_dens_le_one hf (SimpContFract.of v)
    fun _ _ ↦ GenContFract.of_one_le_get?_partDen

/-- If a continued fraction has terminated at `m`, then the `m`-th transform of any polynomial has
no sign variation. -/
example {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : K[X])
    (c : GenContFract K) {m : ℕ} (hm : c.TerminatedAt m) :
    (f.homogSubst f.natDegree
      !![c.nums (m + 1), c.nums m; c.dens (m + 1), c.dens m]).signVariations = 0 := by
  rw [GenContFract.nums_stable_of_terminated m.le_succ hm,
    GenContFract.dens_stable_of_terminated m.le_succ hm,
    signVariations_homogSubst_const_columns_eq_zero]

/-- The `m`-th transform of `X² - X - 1` along the continued fraction `[1; 1, 1, …]` of the golden
ratio is `(-1)ᵐ (X² - X - 1)`. -/
theorem homogSubst_X_sq_sub_X_sub_one_goldenRatio (m : ℕ) :
    (X ^ 2 - X - 1 : ℝ[X]).homogSubst 2
      !![(GenContFract.of φ).nums (m + 1), (GenContFract.of φ).nums m;
         (GenContFract.of φ).dens (m + 1), (GenContFract.of φ).dens m] =
      C ((-1) ^ m) * (X ^ 2 - X - 1) := by
  induction m with
  | zero =>
    simp [homogSubst_eq_sum, Finset.sum_range_succ, coeff_X, coeff_one, Nat.fib_add_two, map_ofNat]
    ring
  | succ m ih =>
    -- The next matrix is the product with `!![1, 1; 1, 0]`, which negates `X² - X - 1`.
    have hM : !![(GenContFract.of φ).nums (m + 1 + 1), (GenContFract.of φ).nums (m + 1);
         (GenContFract.of φ).dens (m + 1 + 1), (GenContFract.of φ).dens (m + 1)] =
        !![(GenContFract.of φ).nums (m + 1), (GenContFract.of φ).nums m;
         (GenContFract.of φ).dens (m + 1), (GenContFract.of φ).dens m] * !![1, 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Nat.fib_add_two] <;> ring
    have hstep : (X ^ 2 - X - 1 : ℝ[X]).homogSubst 2 !![1, 1; 1, 0] =
        C (-1) * (X ^ 2 - X - 1) := by
      simp [homogSubst_eq_sum, Finset.sum_range_succ, coeff_X, coeff_one]
      ring
    rw [hM, homogSubst_mul_matrix, ih, C_mul_homogSubst, hstep, ← mul_assoc, ← C_mul, ← pow_succ]

/-- Every transform of `X² - X - 1` along the continued fraction of the golden ratio has one sign
variation. -/
example (m : ℕ) : ((X ^ 2 - X - 1 : ℝ[X]).homogSubst 2
      !![(GenContFract.of φ).nums (m + 1), (GenContFract.of φ).nums m;
         (GenContFract.of φ).dens (m + 1), (GenContFract.of φ).dens m]).signVariations = 1 := by
  rw [homogSubst_X_sq_sub_X_sub_one_goldenRatio, signVariations_C_mul _ (by simp),
    signVariations_eq_signVariations_map_coeff_range (N := 2) (by compute_degree)]
  simp [List.range_succ, coeff_X, coeff_one, List.signVariations_cons]

/-- Every transform of `(X² - X - 1)²` along the continued fraction of the golden ratio has two sign
variations. -/
example (m : ℕ) : (((X ^ 2 - X - 1) ^ 2 : ℝ[X]).homogSubst (2 * 2)
      !![(GenContFract.of φ).nums (m + 1), (GenContFract.of φ).nums m;
         (GenContFract.of φ).dens (m + 1), (GenContFract.of φ).dens m]).signVariations = 2 := by
  have h : (C ((-1) ^ m) * (X ^ 2 - X - 1) : ℝ[X]) ^ 2 =
      X ^ 4 - 2 * X ^ 3 - X ^ 2 + 2 * X + 1 := by
    rw [mul_pow, ← C_pow, ← pow_mul, pow_mul', neg_one_sq, one_pow, C_1]
    ring
  rw [sq_homogSubst _ (by compute_degree), homogSubst_X_sq_sub_X_sub_one_goldenRatio, h,
    signVariations_eq_signVariations_map_coeff_range (N := 4) (by compute_degree)]
  simp [List.range_succ, coeff_X, coeff_one, List.signVariations_cons]

/-- There is a simple continued fraction with all partial denominators `0` along which every
transform of `(X - 1)(X - 2) = X² - 3X + 2` has two sign variations. -/
example : ∃ c : SimpContFract ℚ, (∀ n, (c : GenContFract ℚ).partDens.get? n = some 0) ∧
    ∀ m, ((X ^ 2 - 3 * X + 2 : ℚ[X]).homogSubst 2
      !![(c : GenContFract ℚ).nums (m + 1), (c : GenContFract ℚ).nums m;
         (c : GenContFract ℚ).dens (m + 1), (c : GenContFract ℚ).dens m]).signVariations = 2 := by
  let g : GenContFract ℚ := ⟨0, fun _ ↦ some ⟨1, 0⟩, fun h ↦ absurd h (Option.some_ne_none _)⟩
  have hs (n : ℕ) : g.s.get? n = some ⟨1, 0⟩ := congrFun (Stream'.Seq.get?_mk _ _) n
  have hg : g.IsSimpContFract := fun n a h ↦ by
    rw [GenContFract.partNum_eq_s_a (hs n)] at h
    exact (Option.some.inj h).symm
  suffices h : ∀ m, ((X ^ 2 - 3 * X + 2 : ℚ[X]).homogSubst 2
      !![g.nums (m + 1), g.nums m; g.dens (m + 1), g.dens m]).signVariations = 2 from
    ⟨⟨g, hg⟩, fun n ↦ GenContFract.partDen_eq_s_b (hs n), h⟩
  intro m
  have hdeg : (X ^ 2 - 3 * X + 2 : ℚ[X]).natDegree ≤ 2 := by compute_degree
  have hf : (X ^ 2 - 3 * X + 2 : ℚ[X]).signVariations = 2 := by
    rw [signVariations_eq_signVariations_map_coeff_range (N := 2) hdeg]
    simp [List.range_succ, coeff_X, List.signVariations_cons]
  have hnum (n : ℕ) : g.nums (n + 2) = g.nums n := by
    simp [GenContFract.nums_recurrence (hs (n + 1)) rfl rfl]
  have hden (n : ℕ) : g.dens (n + 2) = g.dens n := by
    simp [GenContFract.dens_recurrence (hs (n + 1)) rfl rfl]
  have hnum₁ : g.nums 1 = 1 := by simp [GenContFract.first_num_eq (hs 0)]
  have hden₁ : g.dens 1 = 0 := by simp [GenContFract.first_den_eq (hs 0)]
  have hnum₀ : g.nums 0 = 0 := g.zeroth_num_eq_h
  -- The matrices alternate between the identity and the exchange of the two variables.
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, hnum₀, hnum₁, hden₁, GenContFract.zeroth_den_eq_one, ← Matrix.one_fin_two,
      homogSubst_one _ hdeg, hf]
  | one =>
    rw [hnum, hden, hnum₀, hnum₁, hden₁, GenContFract.zeroth_den_eq_one,
      homogSubst_eq_reflect hdeg, signVariations_reflect hdeg, hf]
  | more m ih _ => rwa [hnum (m + 1), hden (m + 1), hnum m, hden m]

end TauCeti.Examples
