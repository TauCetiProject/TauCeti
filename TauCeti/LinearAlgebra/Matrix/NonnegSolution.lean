/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Cone.Alternative
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.ColumnBasis
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TauCeti.Analysis.Convex.Cone.Caratheodory
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Data.SignType.Basic
import TauCeti.Logic.Function.Extend
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Nonnegative solutions of linear systems

This file collects four facts about the nonnegative solutions `x ≥ 0` of a linear system
`A *ᵥ x = b`, the fibres counted by vector partition functions.

* **Integer heights.** The columns of an integer matrix `A` admit a strictly positive integer
  functional `h`, that is `0 < (h ᵥ* A) j` for every column `j`, exactly when `A` has no nonzero
  nonnegative vector in its kernel: over `ℕ`, or equivalently over any linearly ordered ring. This
  is Gordan's theorem with the denominators of the functional cleared, obtained from the integer
  form of Tucker's theorem `TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos`.
* **Basic solutions.** If an integer matrix `A` has linearly independent rows, then every vector
  `A *ᵥ x` with `x` nonnegative over a linearly ordered field is a nonnegative combination of the
  columns of some column basis (`Matrix.ColumnBasis`). Carathéodory's theorem for cones
  `TauCeti.exists_nonneg_sum_smul_eq_and_linearIndepOn` applied to the columns gives a nonnegative
  solution with linearly independent support, which extends to a column basis.
* **Integral basic solutions.** If an integer matrix `A` has linearly independent rows and each
  of its maximal minors is `0`, `1` or `-1`, then every integer right-hand side `b` with a
  nonnegative solution over a linearly ordered field has a solution in natural numbers: the
  square submatrix of the column basis of a basic solution has determinant `±1`, so Cramer's rule
  makes the solution integral. Totally unimodular matrices (`Matrix.IsTotallyUnimodular`)
  satisfy the minor hypothesis, by `Matrix.isTotallyUnimodular_iff_fintype` applied to the rows
  `id`.
* **Unit determinants.** If each nonnegative real solution of `B *ᵥ z = d` with `d` integral is
  integral for a square integer matrix `B`, then `det B` is a unit.

Both hypotheses of the third result are needed: the `1 × 1` matrix `[2]` has the nonnegative
solution `1 / 2` for `b = 1`, and the `2 × 1` matrix with rows `[2]` and `[0]`, which has no
nonzero maximal minor, has the nonnegative solution `1 / 2` for `b = (1, 0)`, while neither
system has an integer solution.

## Main results

* `Matrix.exists_pos_vecMul_iff`, `Matrix.exists_pos_vecMul_iff_forall_nonneg`: integer heights.
* `Matrix.exists_columnBasis_submatrix_mulVec_eq_of_nonneg`: basic solutions, and
  `Matrix.exists_columnBasis_submatrix_mulVec_eq_and_sum_mul_le`: basic solutions of bounded cost.
* `Matrix.exists_natCast_mulVec_eq_of_nonneg`: integral basic solutions.
* `Matrix.isUnit_det_of_forall_nonneg_mulVec_eq_intCast`,
  `Matrix.det_ne_zero_of_forall_nonneg_mulVec_eq_intCast`: unit determinants.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, §7.7 (Carathéodory's
  theorem) and §19.1 (unimodular matrices and integral polyhedra, Theorem 19.2).
* J. A. De Loera and B. Sturmfels, *Algebraic unimodular counting*, Math. Program. **96** (2003),
  183–203, §1.
-/

public section

open Function

namespace Matrix

variable {κ ι K : Type*} [Fintype ι]

section Height

variable [Fintype κ]

/-- **Integer heights.** An integer matrix has an integer functional `h` strictly positive on
each of its columns exactly when the only natural-number vector in its kernel is `0`. -/
theorem exists_pos_vecMul_iff (A : Matrix κ ι ℤ) :
    (∃ h : κ → ℤ, ∀ j, 0 < (h ᵥ* A) j) ↔
      ∀ c : ι → ℕ, A *ᵥ (fun j => (c j : ℤ)) = 0 → c = 0 := by
  classical
  constructor
  · rintro ⟨h, hh⟩ c hc
    have h0 : (h ᵥ* A) ⬝ᵥ (fun j => (c j : ℤ)) = 0 := by
      rw [← dotProduct_mulVec, hc, dotProduct_zero]
    have := (TauCeti.dotProduct_eq_zero_iff_of_pos hh fun j => Int.natCast_nonneg (c j)).1 h0
    funext j
    simpa using congrFun this j
  · intro hA
    -- Tucker's theorem over `ℤ` for the columns: the relation part vanishes by hypothesis.
    obtain ⟨x, m, hsum, -, hpos⟩ :=
      TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos A.col
    have hx : x = 0 := hA x <| by
      rw [← hsum]
      ext i
      simp [mulVec, dotProduct, Finset.sum_apply, col_apply, mul_comm]
    refine ⟨fun k => m (Pi.single k 1), fun j => ?_⟩
    have hcol : A.col j = ∑ k, A k j • Pi.single k (1 : ℤ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply, col_apply]
    have hm : ((fun k => m (Pi.single k 1)) ᵥ* A) j = m (A.col j) := by
      rw [hcol, map_sum]
      simp only [map_zsmul, smul_eq_mul, vecMul, dotProduct]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    simpa [hm, hx] using hpos j

/-- **Integer heights**, real form. An integer matrix has an integer functional `h` strictly
positive on each of its columns exactly when, over a linearly ordered ring `K`, the only
nonnegative vector in its kernel is `0`. For `K = ℝ` this says that the cone spanned by the
columns is pointed and contains no column `0`. -/
theorem exists_pos_vecMul_iff_forall_nonneg [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix κ ι ℤ) :
    (∃ h : κ → ℤ, ∀ j, 0 < (h ᵥ* A) j) ↔
      ∀ x : ι → K, 0 ≤ x → A.map (Int.cast : ℤ → K) *ᵥ x = 0 → x = 0 := by
  constructor
  · rintro ⟨h, hh⟩ x hx hAx
    refine (TauCeti.dotProduct_eq_zero_iff_of_pos (c := fun j => ((h ᵥ* A) j : K))
      (fun j => by exact_mod_cast hh j) hx).1 ?_
    rw [← map_intCast_vecMul, ← dotProduct_mulVec, hAx, dotProduct_zero]
  · intro hA
    refine (exists_pos_vecMul_iff A).2 fun c hc => ?_
    have h0 := hA (fun j => ((c j : ℤ) : K)) (fun j => by positivity) <| by
      rw [map_intCast_mulVec, hc]
      ext
      simp
    funext j
    simpa using congrFun h0 j

end Height

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Basic solutions of bounded cost.** Let `A` be an integer matrix with linearly independent rows
and `w` a nonnegative weight on its columns. If `x` is nonnegative over a linearly ordered field,
then `A *ᵥ x` is a nonnegative combination `z` of the columns of some column basis `e` of `A`, of
cost `∑ k, w (e k) * z k` at most `∑ j, w j * x j`. -/
theorem exists_columnBasis_submatrix_mulVec_eq_and_sum_mul_le [Fintype κ] [DecidableEq κ]
    {A : Matrix κ ι ℤ} (hA : LinearIndependent ℤ A.row) {w x : ι → K} (hw : 0 ≤ w) (hx : 0 ≤ x) :
    ∃ (e : A.ColumnBasis) (z : κ → K), 0 ≤ z ∧
      (A.map (Int.cast : ℤ → K)).submatrix id e *ᵥ z = A.map Int.cast *ᵥ x ∧
      ∑ k, w (e k) * z k ≤ ∑ j, w j * x j := by
  classical
  -- A nonnegative solution with linearly independent support, by Carathéodory's theorem.
  obtain ⟨y, hy, -, hsum, hcost, hli⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_and_sum_mul_le_and_linearIndepOn
      (A.map (Int.cast : ℤ → K)).col hw hx
  have hyx : A.map (Int.cast : ℤ → K) *ᵥ y = A.map Int.cast *ᵥ x := by
    simpa only [mulVec_eq_sum, op_smul_eq_smul, col_def] using hsum
  have hrow : LinearIndependent K (A.map (Int.cast : ℤ → K)).row := by
    simpa using (linearIndependent_map_algebraMap_row_iff (S := K)).2 hA
  -- Its support extends to a column basis `e`, and `y` is `y ∘ e` extended by zero.
  obtain ⟨f, hyf, hdet⟩ := hrow.exists_subset_range_det_submatrix_ne_zero hli
  let e : A.ColumnBasis := ⟨f, det_submatrix_ne_zero_of_map (Int.castRingHom K) hdet⟩
  have h0 : ∀ j ∉ Set.range e, y j = 0 := fun j hj => by_contra fun hyj => hj (hyf hyj)
  have hext : y = extend e (y ∘ e) 0 := (extend_comp_eq_of_forall_notMem_range h0).symm
  refine ⟨e, y ∘ e, fun k => hy (e k), ?_, le_of_eq_of_le ?_ hcost⟩
  · rw [← mulVec_extend_zero e.injective, ← hext, hyx]
  · exact Fintype.sum_of_injective e e.injective _ _ (fun j hj => by simp [h0 j hj]) fun _ => rfl

/-- **Basic solutions.** Let `A` be an integer matrix with linearly independent rows. If `x` is
nonnegative over a linearly ordered field, then `A *ᵥ x` is a nonnegative combination of the
columns of some column basis `e` of `A`. -/
theorem exists_columnBasis_submatrix_mulVec_eq_of_nonneg [Fintype κ] [DecidableEq κ]
    {A : Matrix κ ι ℤ} (hA : LinearIndependent ℤ A.row) {x : ι → K} (hx : 0 ≤ x) :
    ∃ (e : A.ColumnBasis) (z : κ → K), 0 ≤ z ∧
      (A.map (Int.cast : ℤ → K)).submatrix id e *ᵥ z = A.map Int.cast *ᵥ x := by
  obtain ⟨e, z, hz, hzx, -⟩ :=
    exists_columnBasis_submatrix_mulVec_eq_and_sum_mul_le hA (le_refl (0 : ι → K)) hx
  exact ⟨e, z, hz, hzx⟩

/-- **Integral basic solutions.** Let `A` be an integer matrix with linearly independent rows all of
whose maximal minors are `0`, `1` or `-1`. If an integer vector `b` is the image `A *ᵥ x` of a
nonnegative vector `x` over a linearly ordered field, then it is the image of a vector of natural
numbers. -/
theorem exists_natCast_mulVec_eq_of_nonneg [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℤ)
    (hA : LinearIndependent ℤ A.row)
    (hunit : ∀ e : κ → ι, Injective e → (A.submatrix id e).det ∈ Set.range SignType.cast)
    {b : κ → ℤ} {x : ι → K} (hx : 0 ≤ x)
    (hxb : A.map (Int.cast : ℤ → K) *ᵥ x = fun i => (b i : K)) :
    ∃ c : ι → ℕ, A *ᵥ (fun j => (c j : ℤ)) = b := by
  -- A basic solution `z` for a column basis `e`.
  obtain ⟨e, z, hz, hzb⟩ := exists_columnBasis_submatrix_mulVec_eq_of_nonneg hA hx
  rw [hxb] at hzb
  -- The integer square submatrix `N` on the columns `e` has determinant `±1`.
  set N := A.submatrix id e
  have hdet : IsUnit N.det :=
    SignType.isUnit_of_mem_range_cast (hunit e e.injective) e.det_submatrix_ne_zero
  -- By Cramer's rule `z` is the integer vector `N⁻¹ *ᵥ b`, which is therefore nonnegative.
  have hzN : z = fun k => ((N⁻¹ *ᵥ b) k : K) := (map_intCast_mulVec_eq_intCast_iff hdet).1 hzb
  have hN : ∀ k, 0 ≤ (N⁻¹ *ᵥ b) k := fun k => by
    have := hz k
    rwa [hzN, Pi.zero_apply, Int.cast_nonneg_iff] at this
  refine ⟨extend e (fun k => ((N⁻¹ *ᵥ b) k).toNat) 0, ?_⟩
  have hc : (fun j => ((extend e (fun k => ((N⁻¹ *ᵥ b) k).toNat) 0 j : ℕ) : ℤ)) =
      extend e (N⁻¹ *ᵥ b) 0 := by
    funext j
    rw [apply_extend Nat.cast]
    congr 1
    funext k
    exact Int.toNat_of_nonneg (hN k)
  rw [hc, mulVec_extend_zero_nonsing_inv_mulVec _ e.injective hdet]

end Field

/-- A square integer matrix `B` has a nonzero determinant if each nonnegative real solution `z`
of `B z = d` with `d` integral is integral. -/
theorem det_ne_zero_of_forall_nonneg_mulVec_eq_intCast {k : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix k k ℤ}
    (h : ∀ z : k → ℝ, 0 ≤ z → ∀ d : k → ℤ, B.map ((↑) : ℤ → ℝ) *ᵥ z = (fun i => (d i : ℝ)) →
      ∀ j, ∃ v : ℤ, z j = v) :
    B.det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hBc⟩ := exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  have hj' : (c j : ℝ) ≠ 0 := by exact_mod_cast hj
  -- Shift the kernel vector `c / (2 c j)` into the orthant by an integer vector `N`.
  let N : k → ℤ := fun _ => ∑ i, |c i|
  let z : k → ℝ := (fun i => (N i : ℝ)) + (2 * (c j : ℝ))⁻¹ • fun i => (c i : ℝ)
  have hz : 0 ≤ z := fun i => by
    have h1 : (1 : ℝ) ≤ |2 * (c j : ℝ)| := by
      rw [abs_mul, abs_two]
      have : (1 : ℝ) ≤ |(c j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
      linarith
    have h2 : |(c i : ℝ)| ≤ (N i : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast Finset.single_le_sum (f := fun l => |c l|)
        (fun l _ => abs_nonneg (c l)) (Finset.mem_univ i)
    have h3 : |(c i : ℝ) / (2 * c j)| ≤ |(c i : ℝ)| := by
      rw [abs_div]
      exact div_le_self (abs_nonneg _) h1
    have h4 := neg_abs_le ((c i : ℝ) / (2 * c j))
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, inv_mul_eq_div]
    linarith
  obtain ⟨v, hv⟩ := h z hz (B *ᵥ N) (by
    rw [mulVec_add, mulVec_smul, map_intCast_mulVec, map_intCast_mulVec, hBc]
    ext i
    simp) j
  have hzj : z j = (N j : ℝ) + 1 / 2 := by
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h2 : (2 : ℝ) * ((v - N j : ℤ) : ℝ) = 1 := by
    push_cast
    linarith
  have h2' : 2 * (v - N j) = 1 := by exact_mod_cast h2
  omega

/-- A square integer matrix `B` has a unit determinant if each nonnegative real solution `z` of
`B z = d` with `d` integral is integral. -/
theorem isUnit_det_of_forall_nonneg_mulVec_eq_intCast {k : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix k k ℤ}
    (h : ∀ z : k → ℝ, 0 ≤ z → ∀ d : k → ℤ, B.map ((↑) : ℤ → ℝ) *ᵥ z = (fun i => (d i : ℝ)) →
      ∀ j, ∃ v : ℤ, z j = v) :
    IsUnit B.det := by
  have hdet := det_ne_zero_of_forall_nonneg_mulVec_eq_intCast h
  have hB : IsUnit (B.map ((↑) : ℤ → ℝ)).det := isUnit_det_map_intCast hdet
  refine (isUnit_iff_isUnit_det B).mp (mulVec_surjective_iff_isUnit.mp fun v => ?_)
  obtain ⟨w, hw⟩ := mulVec_surjective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr hB) (fun i => (v i : ℝ))
  -- Translate a real solution into the nonnegative orthant by an integer vector.
  let u : k → ℤ := fun j => ⌈-w j⌉
  let z : k → ℝ := (fun j => (u j : ℝ)) + w
  have hz : 0 ≤ z := fun j => by
    dsimp [z, u]
    linarith [Int.le_ceil (-w j)]
  have hdz : B.map ((↑) : ℤ → ℝ) *ᵥ z = fun i => ((B *ᵥ u + v) i : ℝ) := by
    dsimp only [z]
    rw [mulVec_add, map_intCast_mulVec, hw]
    ext i
    simp
  choose q hq using h z hz _ hdz
  have hqeq : B *ᵥ q = B *ᵥ u + v := by
    have hreal : B.map ((↑) : ℤ → ℝ) *ᵥ (fun j => (q j : ℝ)) =
        fun i => ((B *ᵥ u + v) i : ℝ) := by
      rw [← funext hq]
      exact hdz
    rw [map_intCast_mulVec] at hreal
    ext i
    exact_mod_cast congrFun hreal i
  refine ⟨q - u, ?_⟩
  rw [mulVec_sub, hqeq]
  abel

end Matrix
