/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.JacobiSOR
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.WeakRegularSplitting
import TauCeti.LinearAlgebra.Matrix.MMatrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Comparison
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.NeumannSeries

/-!
# The Stein–Rosenberg theorem

Let `A` be a real square matrix with positive diagonal and nonpositive off-diagonal entries, and
let `ρ_J` and `ρ_G` be the spectral radii over `ℂ` of its Jacobi matrix `jacobiMatrix A` and of its
Gauss–Seidel matrix `sorMatrix A 1`. The Stein–Rosenberg theorem (`Matrix.stein_rosenberg`) says
that one of the following mutually exclusive cases holds:

* `ρ_J = ρ_G = 0`;
* `0 < ρ_G < ρ_J < 1`;
* `ρ_J = ρ_G = 1`;
* `1 < ρ_J < ρ_G`.

So the two iterations converge or diverge together, and when the Jacobi iteration converges the
Gauss–Seidel iteration converges strictly faster. No irreducibility is assumed.

The Jacobi matrix `B` of such an `A` is entrywise nonnegative with zero diagonal, and the
Gauss–Seidel matrix is `(1 - L)⁻¹ * U`, where `L` and `U` are the strictly lower and the strictly
upper triangular parts of `B` (`Matrix.sorMatrix_one_eq_inv_one_sub_strictLowerPart_mul`). The
theorem is proved in this form, for any entrywise nonnegative `B` with zero diagonal
(`Matrix.stein_rosenberg_of_nonneg`). Write `r` for the spectral radius of `B`, `h` for that of
`H = (1 - L)⁻¹ * U`, and `φ σ` for that of `L + σ⁻¹ • U`, for `σ > 0`; thus `φ 1 = r`.

* *The key equivalence* (`Matrix.spectralRadius_inv_one_sub_strictLowerPart_mul_lt_iff`): for
  `σ > 0`, `h < σ` if and only if `φ σ < 1`. Indeed `1 - (L + σ⁻¹ • U) = (1 - L) - σ⁻¹ • U` is a
  regular splitting, as `1 - L` is a lower triangular Z-matrix with unit diagonal, and its
  iteration matrix is `σ⁻¹ • H`. The regular splitting theorem and the Neumann series criterion
  turn `σ⁻¹ h < 1` into `φ σ < 1`.
* *Diagonal scaling.* Number the indices in increasing order by `0, …, n - 1` and conjugate by the
  diagonal matrix with entries `t ^ k`. For `t ≥ 1` this multiplies the entries of `L` by at most
  `t⁻¹` and those of `U` by at most `t ^ n`, and with the entries `t⁻¹ ^ k` it multiplies the
  entries of `L` by at most `t ^ n` and those of `U` by at most `t⁻¹`. As the spectral radius is
  invariant under similarity and monotone on nonnegative matrices
  (`Matrix.spectralRadius_le_spectralRadius_of_norm_mul_le`), the spectral radius of
  `α • L + β • U` is at most that of `(α / t) • L + (β * t ^ n) • U` and that of
  `(α * t ^ n) • L + (β / t) • U`.
* *Conclusion.* Choosing `σ` as a power of `t` makes the right-hand sides multiples of `B`, whose
  spectral radius is a multiple of `r`. If `r = 0`, then `φ σ = 0` for every `σ`, so `h = 0`. If
  `r > 0`, then `φ (t ^ (n + 1))⁻¹ ≥ t r ≥ 1` for large `t`, so `h > 0`. If `0 < r < 1`, then
  `φ r ≤ t⁻¹ < 1` for `t ^ (n + 1) = r⁻¹`, so `h < r`. If `r = 1`, then `φ 1 = 1` gives `h ≥ 1`, and
  `φ σ ≤ t⁻¹ < 1` for `σ = t ^ (n + 1) > 1` gives `h ≤ 1`. If `r > 1`, then `φ σ ≥ 1` for
  `σ = t ^ (n + 1)` with `t ^ n = r`, so `h ≥ σ = t r > r`.

The argument needs no irreducibility and no reduction to irreducible diagonal blocks: the diagonal
scaling bounds `φ` above and below by multiples of `r` in every case.

## Main results

* `Matrix.spectralRadius_inv_one_sub_strictLowerPart_mul_lt_iff`: the key equivalence `h < σ`
  if and only if `φ σ < 1`.
* `Matrix.spectralRadius_inv_one_sub_strictLowerPart_mul_eq_zero`,
  `Matrix.spectralRadius_inv_one_sub_strictLowerPart_mul_pos`,
  `Matrix.spectralRadius_inv_one_sub_strictLowerPart_mul_lt_spectralRadius`,
  `Matrix.spectralRadius_inv_one_sub_strictLowerPart_mul_eq_one`,
  `Matrix.spectralRadius_lt_spectralRadius_inv_one_sub_strictLowerPart_mul`: the comparison of `h`
  with `r` in each case, for an entrywise nonnegative `B` with zero diagonal.
* `Matrix.stein_rosenberg_of_nonneg`: the Stein–Rosenberg theorem for an entrywise nonnegative
  matrix `B` with zero diagonal and the matrix `(1 - L)⁻¹ * U`.
* `Matrix.stein_rosenberg`: **the Stein–Rosenberg theorem** for the Jacobi and the Gauss–Seidel
  matrices of a real matrix with positive diagonal and nonpositive off-diagonal entries.

## References

* P. Stein and R. L. Rosenberg, *On the solution of linear simultaneous equations by iteration*,
  J. London Math. Soc. 23 (1948), 111–118.
* R. S. Varga, *Matrix Iterative Analysis*, second edition, Springer, 2000: Section 3.3, the
  Stein–Rosenberg theorem.
-/

public section

open Finset

namespace Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Scaling

/-- The position `#{j | j < i}` of an index in the increasing enumeration of `ι`. -/
private def position (i : ι) : ℕ := #{j | j < i}

private theorem position_lt_position {i j : ι} (h : j < i) : position j < position i := by
  refine card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact hk.trans h
  · simpa using hsub (by simpa using h : j ∈ ({k | k < i} : Finset ι))

private theorem position_lt_card (i : ι) : position i < Fintype.card ι := by
  refine card_lt_card ⟨subset_univ _, fun hsub ↦ ?_⟩
  simpa using hsub (mem_univ i)

/-- Comparison of `α • L + β • U` with `α' • L + β' • U` after conjugation by the diagonal matrix
with entries `s ^ position i`, where `L` and `U` are the strictly lower and upper triangular parts
of a nonnegative matrix. -/
private theorem spectralRadius_smul_add_smul_le {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {s α β α' β' : ℝ} (hs : 0 < s) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL : ∀ i j : ι, j < i → α * s ^ position j ≤ α' * s ^ position i)
    (hU : ∀ i j : ι, i < j → β * s ^ position j ≤ β' * s ^ position i) :
    spectralRadius ℂ ((α • strictLowerPart B + β • strictUpperPart B).map ((↑) : ℝ → ℂ)) ≤
      spectralRadius ℂ ((α' • strictLowerPart B + β' • strictUpperPart B).map ((↑) : ℝ → ℂ)) := by
  refine spectralRadius_le_spectralRadius_of_norm_mul_le (d := fun i ↦ s ^ position i)
    (fun i ↦ pow_pos hs _) fun i j ↦ ?_
  simp only [map_apply, Complex.norm_real, Real.norm_eq_abs, Matrix.add_apply, Matrix.smul_apply,
    strictLowerPart_apply, strictUpperPart_apply, smul_eq_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, h.not_gt, ite_true, ite_false, mul_zero, zero_add,
      abs_of_nonneg (mul_nonneg hβ (hB i j))]
    nlinarith [hU i j h, hB i j]
  · simp
  · simp only [h, h.not_gt, ite_true, ite_false, mul_zero, add_zero,
      abs_of_nonneg (mul_nonneg hα (hB i j))]
    nlinarith [hL i j h, hB i j]

/-- Diagonal scaling by increasing powers of `t ≥ 1`: the spectral radius of `α • L + β • U` is at
most that of `(α / t) • L + (β * t ^ n) • U`, where `n` is the size of the matrix. -/
private theorem spectralRadius_smul_add_smul_le_div_mul_pow {B : Matrix ι ι ℝ}
    (hB : ∀ i j, 0 ≤ B i j) {t α β : ℝ} (ht : 1 ≤ t) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    spectralRadius ℂ ((α • strictLowerPart B + β • strictUpperPart B).map ((↑) : ℝ → ℂ)) ≤
      spectralRadius ℂ (((α / t) • strictLowerPart B +
        (β * t ^ Fintype.card ι) • strictUpperPart B).map ((↑) : ℝ → ℂ)) := by
  have ht0 : 0 < t := one_pos.trans_le ht
  refine spectralRadius_smul_add_smul_le hB ht0 hα hβ (fun i j h ↦ ?_) fun i j _ ↦ ?_
  · -- `t ^ position j * t ≤ t ^ position i`, as `position j < position i`.
    have hp : t ^ position j * t ≤ t ^ position i := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ ht (position_lt_position h)
    rw [div_mul_eq_mul_div, le_div_iff₀ ht0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hα
  · -- `t ^ position j ≤ t ^ n * t ^ position i`, as `position j < n`.
    have hp : t ^ position j ≤ t ^ Fintype.card ι * t ^ position i := by
      rw [← pow_add]
      exact pow_le_pow_right₀ ht ((position_lt_card j).le.trans (Nat.le_add_right _ _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hβ

/-- Diagonal scaling by decreasing powers of `t ≥ 1`: the spectral radius of `α • L + β • U` is at
most that of `(α * t ^ n) • L + (β / t) • U`, where `n` is the size of the matrix. -/
private theorem spectralRadius_smul_add_smul_le_mul_pow_div {B : Matrix ι ι ℝ}
    (hB : ∀ i j, 0 ≤ B i j) {t α β : ℝ} (ht : 1 ≤ t) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    spectralRadius ℂ ((α • strictLowerPart B + β • strictUpperPart B).map ((↑) : ℝ → ℂ)) ≤
      spectralRadius ℂ (((α * t ^ Fintype.card ι) • strictLowerPart B +
        (β / t) • strictUpperPart B).map ((↑) : ℝ → ℂ)) := by
  have ht0 : 0 < t := one_pos.trans_le ht
  have hs0 : 0 < t⁻¹ := inv_pos.2 ht0
  have hs1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  refine spectralRadius_smul_add_smul_le hB hs0 hα hβ (fun i j _ ↦ ?_) fun i j h ↦ ?_
  · -- `t⁻¹ ^ position j ≤ 1 ≤ t ^ n * t⁻¹ ^ position i`, as `position i < n`.
    have hp : t⁻¹ ^ position j ≤ t ^ Fintype.card ι * t⁻¹ ^ position i := by
      calc t⁻¹ ^ position j ≤ 1 := pow_le_one₀ hs0.le hs1
        _ = t ^ Fintype.card ι * t⁻¹ ^ Fintype.card ι := by
          rw [inv_pow, mul_inv_cancel₀ (pow_pos ht0 _).ne']
        _ ≤ t ^ Fintype.card ι * t⁻¹ ^ position i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0.le hs1 (position_lt_card i).le)
            (pow_nonneg ht0.le _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hα
  · -- `t⁻¹ ^ position j ≤ t⁻¹ ^ position i * t⁻¹`, as `position i < position j`.
    have hp : t⁻¹ ^ position j ≤ t⁻¹ * t⁻¹ ^ position i := by
      rw [← pow_succ']
      exact pow_le_pow_of_le_one hs0.le hs1 (position_lt_position h)
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hβ

end Scaling

/-- **The key equivalence of the Stein–Rosenberg theorem.** Let `B` be a real square matrix with
nonnegative off-diagonal entries and strictly lower and upper triangular parts `L` and `U`, and let
`σ > 0`. The spectral radius of `(1 - L)⁻¹ * U` is less than `σ` if and only if that of
`L + σ⁻¹ • U` is less than one, all spectral radii taken over `ℂ`. -/
theorem spectralRadius_inv_one_sub_strictLowerPart_mul_lt_iff {B : Matrix ι ι ℝ}
    (hB : ∀ i j, i ≠ j → 0 ≤ B i j) {σ : ℝ} (hσ : 0 < σ) :
    spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map ((↑) : ℝ → ℂ)) <
        ENNReal.ofReal σ ↔
      spectralRadius ℂ ((strictLowerPart B + σ⁻¹ • strictUpperPart B).map ((↑) : ℝ → ℂ)) < 1 := by
  set L := strictLowerPart B
  set U := strictUpperPart B
  have hL (i j : ι) : 0 ≤ L i j := by
    simp only [L, strictLowerPart_apply]
    split_ifs with h
    exacts [hB i j h.ne', le_rfl]
  have hU (i j : ι) : 0 ≤ U i j := by
    simp only [U, strictUpperPart_apply]
    split_ifs with h
    exacts [hB i j h.ne, le_rfl]
  -- `M = 1 - L` is a lower triangular Z-matrix with unit diagonal.
  have hMlow : (1 - L).IsLowerTriangular :=
    (blockTriangular_one).sub (isLowerTriangular_strictLowerPart B)
  have hMdiag (i : ι) : (1 - L) i i = 1 := by simp [L]
  have hMu : IsUnit (1 - L) := by
    rw [isUnit_iff_isUnit_det, det_of_isLowerTriangular _ hMlow]
    simp [hMdiag]
  have hMinv : ∀ i j, 0 ≤ (1 - L)⁻¹ i j :=
    hMlow.inv_apply_nonneg (fun i ↦ by rw [hMdiag]; exact zero_le_one) fun i j hij ↦ by
      rw [Matrix.sub_apply, one_apply_ne hij, zero_sub, neg_nonpos]
      exact hL i j
  -- The regular splitting `1 - (L + σ⁻¹ • U) = (1 - L) - σ⁻¹ • U`.
  have hsplit := spectralRadius_inv_mul_lt_one_iff (A := 1 - (L + σ⁻¹ • U)) (M := 1 - L)
    (N := σ⁻¹ • U) (by abel) hMu hMinv fun i j ↦ by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hσ.le) (hU i j)
  have hX (i j : ι) : 0 ≤ (L + σ⁻¹ • U) i j := by
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (hL i j) (mul_nonneg (inv_nonneg.2 hσ.le) (hU i j))
  -- The iteration matrix of the splitting is `σ⁻¹ • ((1 - L)⁻¹ * U)`.
  have hmap : ((1 - L)⁻¹ * (σ⁻¹ • U)).map ((↑) : ℝ → ℂ) =
      ((σ⁻¹ : ℝ) : ℂ) • ((1 - L)⁻¹ * U).map ((↑) : ℝ → ℂ) := by
    ext i j
    simp
  rw [spectralRadius_map_lt_one_iff_isUnit_one_sub_and_inv_nonneg hX, ← hsplit, hmap,
    spectralRadius_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hσ.le),
    ENNReal.ofReal_inv_of_pos hσ, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_lt_iff (Or.inl (by simpa using hσ)) (Or.inl ENNReal.ofReal_ne_top), one_mul]

section SteinRosenberg

variable {B : Matrix ι ι ℝ}

/-- The key equivalence for an entrywise nonnegative matrix. -/
private theorem lt_iff_of_nonneg (hB : ∀ i j, 0 ≤ B i j) {σ : ℝ} (hσ : 0 < σ) :
    spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map ((↑) : ℝ → ℂ)) <
        ENNReal.ofReal σ ↔
      spectralRadius ℂ ((strictLowerPart B + σ⁻¹ • strictUpperPart B).map ((↑) : ℝ → ℂ)) < 1 :=
  spectralRadius_inv_one_sub_strictLowerPart_mul_lt_iff (fun i j _ ↦ hB i j) hσ

/-- For a matrix with zero diagonal, `c • L + c • U = c • B` has spectral radius `c r`. -/
private theorem spectralRadius_smul_add_smul_eq (hdiag : ∀ i, B i i = 0) {c : ℝ} (hc : 0 ≤ c) :
    spectralRadius ℂ ((c • strictLowerPart B + c • strictUpperPart B).map ((↑) : ℝ → ℂ)) =
      ENNReal.ofReal c * spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) := by
  have h0 : diagonal B.diag = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hdiag]
    · simp [diagonal_apply_ne _ hij]
  have hLU : strictLowerPart B + strictUpperPart B = B := by
    simpa [h0] using diagonal_diag_add_strictLowerPart_add_strictUpperPart B
  have hmap : (c • B).map ((↑) : ℝ → ℂ) = (c : ℂ) • B.map ((↑) : ℝ → ℂ) := by
    ext i j
    simp
  rw [← smul_add, hLU, hmap, spectralRadius_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg hc]

/-- For an entrywise nonnegative `B`, `c • L + c • U ≤ c • B` entrywise, so the spectral radius of
`c • L + c • U` is at most `c r`. -/
private theorem spectralRadius_smul_add_smul_le_ofReal_mul (hB : ∀ i j, 0 ≤ B i j) {c : ℝ}
    (hc : 0 ≤ c) :
    spectralRadius ℂ ((c • strictLowerPart B + c • strictUpperPart B).map ((↑) : ℝ → ℂ)) ≤
      ENNReal.ofReal c * spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) := by
  have hmap : (c • B).map ((↑) : ℝ → ℂ) = (c : ℂ) • B.map ((↑) : ℝ → ℂ) := by
    ext i j
    simp
  calc _ ≤ spectralRadius ℂ ((c • B).map ((↑) : ℝ → ℂ)) := by
        refine spectralRadius_le_spectralRadius_of_nonneg_of_le (fun i j ↦ ?_) fun i j ↦ ?_ <;>
          simp only [Matrix.add_apply, Matrix.smul_apply, strictLowerPart_apply,
            strictUpperPart_apply, smul_eq_mul] <;>
          split_ifs with h₁ h₂ <;>
          first
          | exact absurd h₁ (lt_asymm h₂)
          | nlinarith [mul_nonneg hc (hB i j)]
    _ = _ := by
        rw [hmap, spectralRadius_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc]

omit [LinearOrder ι] in
/-- A nonnegative matrix whose spectral radius is positive has a real positive spectral radius
`r` and the size `n ≠ 0`. -/
private theorem exists_spectralRadius_eq_ofReal (hB : ∀ i j, 0 ≤ B i j)
    (hr : 0 < spectralRadius ℂ (B.map ((↑) : ℝ → ℂ))) :
    ∃ r : ℝ, 0 < r ∧ spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) = ENNReal.ofReal r ∧
      Fintype.card ι ≠ 0 := by
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp [spectralRadius_of_subsingleton] at hr
  obtain ⟨r, -, hρ, -⟩ := exists_mulVec_eq_smul_of_nonneg hB
  rw [hρ] at hr
  exact ⟨r, ENNReal.ofReal_pos.1 hr, hρ, Fintype.card_ne_zero⟩

/-- If `B ≥ 0` has spectral radius `0`, then `(1 - L)⁻¹ * U` has spectral radius `0`, where `L` and
`U` are the strictly lower and upper triangular parts of `B`. -/
theorem spectralRadius_inv_one_sub_strictLowerPart_mul_eq_zero (hB : ∀ i j, 0 ≤ B i j)
    (hr : spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) = 0) :
    spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map ((↑) : ℝ → ℂ)) = 0 := by
  -- For every `σ > 0`, the spectral radius of `L + σ⁻¹ • U ≤ max 1 σ⁻¹ • B` is `0`.
  by_contra hne
  obtain ⟨σ, -, hσ0, hσh⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 hne)
  have hσ : 0 < σ := ENNReal.ofReal_pos.1 hσ0
  refine hσh.not_gt ((lt_iff_of_nonneg hB hσ).2 ?_)
  have hle := spectralRadius_smul_add_smul_le (s := 1) (α := 1) (β := σ⁻¹)
    (α' := max 1 σ⁻¹) (β' := max 1 σ⁻¹) hB one_pos zero_le_one (inv_nonneg.2 hσ.le)
    (fun _ _ _ ↦ by simp) fun _ _ _ ↦ by simp
  rw [one_smul] at hle
  refine (hle.trans (spectralRadius_smul_add_smul_le_ofReal_mul hB
    (le_max_of_le_left zero_le_one))).trans_lt ?_
  rw [hr, mul_zero]
  exact zero_lt_one

/-- If `B ≥ 0` has zero diagonal and positive spectral radius, then `(1 - L)⁻¹ * U` has positive
spectral radius, where `L` and `U` are the strictly lower and upper triangular parts of `B`. -/
theorem spectralRadius_inv_one_sub_strictLowerPart_mul_pos (hB : ∀ i j, 0 ≤ B i j)
    (hdiag : ∀ i, B i i = 0) (hr : 0 < spectralRadius ℂ (B.map ((↑) : ℝ → ℂ))) :
    0 < spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map ((↑) : ℝ → ℂ)) := by
  obtain ⟨r, hrpos, hρ, -⟩ := exists_spectralRadius_eq_ofReal hB hr
  -- With `t = max 1 r⁻¹` and `σ = (t ^ (n + 1))⁻¹`, the spectral radius of `L + σ⁻¹ • U` is at
  -- least `t r ≥ 1`, so that of `(1 - L)⁻¹ * U` is at least `σ`.
  set n := Fintype.card ι
  set t := max 1 r⁻¹
  have ht : 1 ≤ t := le_max_left _ _
  have ht0 : 0 < t := one_pos.trans_le ht
  have htr : 1 ≤ t * r := by
    rw [← inv_mul_cancel₀ hrpos.ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hrpos.le
  have hσ : 0 < (t ^ (n + 1))⁻¹ := inv_pos.2 (pow_pos ht0 _)
  have hle := spectralRadius_smul_add_smul_le_div_mul_pow hB ht ht0.le ht0.le
  have e : t * t ^ n = ((t ^ (n + 1))⁻¹)⁻¹ := by rw [inv_inv, pow_succ']
  rw [spectralRadius_smul_add_smul_eq hdiag ht0.le, div_self ht0.ne', one_smul, e, hρ,
    ← ENNReal.ofReal_mul ht0.le] at hle
  have hnot := fun hlt ↦ ((ENNReal.one_le_ofReal.2 htr).trans hle).not_gt
    ((lt_iff_of_nonneg hB hσ).1 hlt)
  exact (ENNReal.ofReal_pos.2 hσ).trans_le (not_lt.1 hnot)

/-- If `B ≥ 0` has spectral radius `r` with `0 < r < 1`, then `(1 - L)⁻¹ * U` has spectral radius
less than `r`, where `L` and `U` are the strictly lower and upper triangular
parts of `B`. -/
theorem spectralRadius_inv_one_sub_strictLowerPart_mul_lt_spectralRadius (hB : ∀ i j, 0 ≤ B i j)
    (hr : 0 < spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)))
    (hr1 : spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) < 1) :
    spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map ((↑) : ℝ → ℂ)) <
      spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) := by
  obtain ⟨r, hrpos, hρ, -⟩ := exists_spectralRadius_eq_ofReal hB hr
  rw [hρ, ENNReal.ofReal_lt_one] at hr1
  -- With `t ^ (n + 1) = r⁻¹`, the spectral radius of `L + r⁻¹ • U` is at most `t ^ n r = t⁻¹ < 1`.
  set n := Fintype.card ι
  obtain ⟨t, ht, htn⟩ : ∃ t : ℝ, 1 < t ∧ t ^ (n + 1) = r⁻¹ :=
    ⟨_, Real.one_lt_rpow ((one_lt_inv₀ hrpos).2 hr1) (by positivity),
      Real.rpow_inv_natCast_pow (by positivity) n.succ_ne_zero⟩
  have ht0 : 0 < t := one_pos.trans ht
  have hle := spectralRadius_smul_add_smul_le_mul_pow_div hB (α := 1) (β := r⁻¹) ht.le
    zero_le_one (inv_nonneg.2 hrpos.le)
  have e : r⁻¹ / t = t ^ n := by
    rw [← htn, pow_succ, mul_div_assoc, div_self ht0.ne', mul_one]
  have hrt : t ^ n * r = t⁻¹ := by
    have hr' : r = (t ^ (n + 1))⁻¹ := by rw [htn, inv_inv]
    rw [hr', pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos ht0 _).ne', one_mul]
  rw [one_smul, one_mul, e] at hle
  have hle' := hle.trans (spectralRadius_smul_add_smul_le_ofReal_mul hB (pow_nonneg ht0.le _))
  rw [hρ, ← ENNReal.ofReal_mul (pow_nonneg ht0.le _), hrt] at hle'
  rw [hρ]
  exact (lt_iff_of_nonneg hB hrpos).2
    (hle'.trans_lt (ENNReal.ofReal_lt_one.2 (inv_lt_one_of_one_lt₀ ht)))

/-- If `B ≥ 0` has zero diagonal and spectral radius `1`, then so does `(1 - L)⁻¹ * U`, where `L`
and `U` are the strictly lower and upper triangular parts of `B`. -/
theorem spectralRadius_inv_one_sub_strictLowerPart_mul_eq_one (hB : ∀ i j, 0 ≤ B i j)
    (hdiag : ∀ i, B i i = 0) (hr : spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) = 1) :
    spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map ((↑) : ℝ → ℂ)) = 1 := by
  obtain ⟨-, -, -, hn⟩ := exists_spectralRadius_eq_ofReal hB (hr ▸ zero_lt_one)
  set n := Fintype.card ι
  refine le_antisymm ?_ ?_
  · -- For `σ = t ^ (n + 1) > 1`, the spectral radius of `L + σ⁻¹ • U` is at most `t⁻¹ < 1`.
    by_contra hne
    obtain ⟨σ, -, hσ1, hσh⟩ := ENNReal.lt_iff_exists_real_btwn.1 (not_le.1 hne)
    have hσ1' : 1 < σ := ENNReal.one_lt_ofReal.1 hσ1
    have hσ0 : 0 < σ := one_pos.trans hσ1'
    refine hσh.not_gt ((lt_iff_of_nonneg hB hσ0).2 ?_)
    obtain ⟨t, ht, htn⟩ : ∃ t : ℝ, 1 < t ∧ t ^ (n + 1) = σ :=
      ⟨_, Real.one_lt_rpow hσ1' (by positivity), Real.rpow_inv_natCast_pow hσ0.le n.succ_ne_zero⟩
    have ht0 : 0 < t := one_pos.trans ht
    have hle := spectralRadius_smul_add_smul_le_div_mul_pow hB (α := 1) (β := σ⁻¹) ht.le
      zero_le_one (inv_nonneg.2 hσ0.le)
    have hst : σ⁻¹ * t ^ n = 1 / t := by
      rw [← htn, pow_succ, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_pos ht0 _).ne',
        one_mul, one_div]
    rw [one_smul, hst, spectralRadius_smul_add_smul_eq hdiag (one_div_nonneg.2 ht0.le), hr,
      mul_one] at hle
    exact hle.trans_lt (ENNReal.ofReal_lt_one.2 ((div_lt_one ht0).2 ht))
  · -- The spectral radius of `L + U = B` is `1`, not less than `1`.
    refine not_lt.1 fun hlt ↦ ?_
    have h1 := (lt_iff_of_nonneg hB one_pos).1 (by simpa using hlt)
    rw [inv_one, ← one_smul ℝ (strictLowerPart B),
      spectralRadius_smul_add_smul_eq hdiag zero_le_one, hr] at h1
    simp at h1

/-- If `B ≥ 0` has zero diagonal and spectral radius greater than `1`, then `(1 - L)⁻¹ * U` has a
still larger spectral radius, where `L` and `U` are the strictly lower and upper triangular parts
of `B`. -/
theorem spectralRadius_lt_spectralRadius_inv_one_sub_strictLowerPart_mul (hB : ∀ i j, 0 ≤ B i j)
    (hdiag : ∀ i, B i i = 0) (hr1 : 1 < spectralRadius ℂ (B.map ((↑) : ℝ → ℂ))) :
    spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) <
      spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map ((↑) : ℝ → ℂ)) := by
  obtain ⟨r, hrpos, hρ, hn⟩ := exists_spectralRadius_eq_ofReal hB (zero_lt_one.trans hr1)
  rw [hρ, ENNReal.one_lt_ofReal] at hr1
  rw [hρ]
  -- With `t ^ n = r` and `σ = t ^ (n + 1)`, the spectral radius of `L + σ⁻¹ • U` is at least
  -- `t⁻¹ ^ n r = 1`, so that of `(1 - L)⁻¹ * U` is at least `σ = t r > r`.
  set n := Fintype.card ι
  obtain ⟨t, ht, htn⟩ : ∃ t : ℝ, 1 < t ∧ t ^ n = r :=
    ⟨_, Real.one_lt_rpow hr1 (by positivity), Real.rpow_inv_natCast_pow hrpos.le hn⟩
  have ht0 : 0 < t := one_pos.trans ht
  have hσ : 0 < t ^ (n + 1) := pow_pos ht0 _
  have hc : 0 ≤ (t ^ n)⁻¹ := inv_nonneg.2 (pow_nonneg ht0.le _)
  have hle := spectralRadius_smul_add_smul_le_mul_pow_div hB ht.le hc hc
  have e : (t ^ n)⁻¹ / t = (t ^ (n + 1))⁻¹ := by rw [pow_succ, mul_inv, div_eq_mul_inv]
  rw [spectralRadius_smul_add_smul_eq hdiag hc, inv_mul_cancel₀ (pow_pos ht0 _).ne', one_smul, e,
    hρ, ← ENNReal.ofReal_mul hc, htn, inv_mul_cancel₀ hrpos.ne', ENNReal.ofReal_one] at hle
  have hge : ENNReal.ofReal (t ^ (n + 1)) ≤
      spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map ((↑) : ℝ → ℂ)) :=
    not_lt.1 fun hlt ↦ ((lt_iff_of_nonneg hB hσ).1 hlt).not_ge hle
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hσ).2 ?_) hge
  rw [pow_succ, htn]
  exact lt_mul_of_one_lt_right hrpos ht

/-- **The Stein–Rosenberg theorem for a nonnegative matrix.** Let `B` be an entrywise nonnegative
real square matrix with zero diagonal, `L` and `U` its strictly lower and upper triangular parts,
`r` the spectral radius of `B` and `h` that of `(1 - L)⁻¹ * U`, both over `ℂ`. Then one of the
mutually exclusive cases `r = h = 0`, `0 < h < r < 1`, `r = h = 1` and `1 < r < h` holds. -/
theorem stein_rosenberg_of_nonneg (hB : ∀ i j, 0 ≤ B i j) (hdiag : ∀ i, B i i = 0) :
    (spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) = 0 ∧
        spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map
          ((↑) : ℝ → ℂ)) = 0) ∨
      (0 < spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map
          ((↑) : ℝ → ℂ)) ∧
        spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map ((↑) : ℝ → ℂ)) <
          spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) ∧
        spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) < 1) ∨
      (spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) = 1 ∧
        spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map
          ((↑) : ℝ → ℂ)) = 1) ∨
      (1 < spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) ∧
        spectralRadius ℂ (B.map ((↑) : ℝ → ℂ)) <
          spectralRadius ℂ (((1 - strictLowerPart B)⁻¹ * strictUpperPart B).map
            ((↑) : ℝ → ℂ))) := by
  rcases eq_or_ne (spectralRadius ℂ (B.map ((↑) : ℝ → ℂ))) 0 with h0 | h0
  · exact Or.inl ⟨h0, spectralRadius_inv_one_sub_strictLowerPart_mul_eq_zero hB h0⟩
  have hpos := pos_iff_ne_zero.2 h0
  rcases lt_trichotomy (spectralRadius ℂ (B.map ((↑) : ℝ → ℂ))) 1 with h1 | h1 | h1
  · exact Or.inr <| Or.inl ⟨spectralRadius_inv_one_sub_strictLowerPart_mul_pos hB hdiag hpos,
      spectralRadius_inv_one_sub_strictLowerPart_mul_lt_spectralRadius hB hpos h1, h1⟩
  · exact Or.inr <| Or.inr <| Or.inl
      ⟨h1, spectralRadius_inv_one_sub_strictLowerPart_mul_eq_one hB hdiag h1⟩
  · exact Or.inr <| Or.inr <| Or.inr
      ⟨h1, spectralRadius_lt_spectralRadius_inv_one_sub_strictLowerPart_mul hB hdiag h1⟩

end SteinRosenberg

/-- **The Stein–Rosenberg theorem.** Let `A` be a real square matrix with positive diagonal and
nonpositive off-diagonal entries, and let `ρ_J` and `ρ_G` be the spectral radii over `ℂ` of its
Jacobi matrix and of its Gauss–Seidel matrix `sorMatrix A 1`. Then one of the mutually exclusive
cases `ρ_J = ρ_G = 0`, `0 < ρ_G < ρ_J < 1`, `ρ_J = ρ_G = 1` and `1 < ρ_J < ρ_G` holds. -/
theorem stein_rosenberg {A : Matrix ι ι ℝ} (hd : ∀ i, 0 < A i i)
    (hA : ∀ i j, i ≠ j → A i j ≤ 0) :
    (spectralRadius ℂ ((jacobiMatrix A).map ((↑) : ℝ → ℂ)) = 0 ∧
        spectralRadius ℂ ((sorMatrix A 1).map ((↑) : ℝ → ℂ)) = 0) ∨
      (0 < spectralRadius ℂ ((sorMatrix A 1).map ((↑) : ℝ → ℂ)) ∧
        spectralRadius ℂ ((sorMatrix A 1).map ((↑) : ℝ → ℂ)) <
          spectralRadius ℂ ((jacobiMatrix A).map ((↑) : ℝ → ℂ)) ∧
        spectralRadius ℂ ((jacobiMatrix A).map ((↑) : ℝ → ℂ)) < 1) ∨
      (spectralRadius ℂ ((jacobiMatrix A).map ((↑) : ℝ → ℂ)) = 1 ∧
        spectralRadius ℂ ((sorMatrix A 1).map ((↑) : ℝ → ℂ)) = 1) ∨
      (1 < spectralRadius ℂ ((jacobiMatrix A).map ((↑) : ℝ → ℂ)) ∧
        spectralRadius ℂ ((jacobiMatrix A).map ((↑) : ℝ → ℂ)) <
          spectralRadius ℂ ((sorMatrix A 1).map ((↑) : ℝ → ℂ))) := by
  have hdiag (i : ι) : jacobiMatrix A i i = 0 := by
    rw [jacobiMatrix_apply (fun i ↦ (hd i).ne'.isUnit), one_apply_eq, Ring.inverse_eq_inv',
      inv_mul_cancel₀ (hd i).ne', sub_self]
  rw [sorMatrix_one_eq_inv_one_sub_strictLowerPart_mul]
  exact stein_rosenberg_of_nonneg (jacobiMatrix_nonneg hd hA) hdiag

end Matrix
