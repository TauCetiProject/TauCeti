/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# Triangular elements of the unitary group of a diagonal form

Let `o : n → α` be an injective order and `B = TauCeti.blockTriangularGroup K o` the group of
invertible matrices upper triangular for `o`. For `w : n → ℂ` with nonzero entries, an element of
`Matrix.unitaryGroupOf (diagonal w)` that lies in `B` is diagonal with entries of norm one. Hence
a factorisation `g * b` of an invertible complex matrix, with `g` in `unitaryGroupOf (diagonal w)`
and `b` in `B` with positive diagonal entries, has a unique first factor.

## Main results

* `TauCeti.val_inv_apply_self_of_mem_blockTriangularGroup`: the diagonal entries of the inverse
  of an element of `B` are the inverses of its diagonal entries.
* `TauCeti.apply_eq_zero_of_mem_unitaryGroupOf_of_mem_blockTriangularGroup`: an element of
  `unitaryGroupOf (diagonal w) ⊓ B` is diagonal.
* `TauCeti.norm_apply_self_eq_one_of_mem_unitaryGroupOf_of_mem_blockTriangularGroup`: its
  diagonal entries have norm one.
* `TauCeti.unitaryFactor_eq_of_mul_eq_mul_of_posDiag`: uniqueness of the factor `g` in `g * b`
  with `b` of positive diagonal.

## Provenance

Ported from leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
lsernau/grh-lean), file `src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean`:
`New.IsBorelMatrix.unitary_eq_of_mul_eq`, stated there for `New.USign ε` and matrices satisfying
`New.IsBorelMatrix`, here for `unitaryGroupOf (diagonal w)` and `blockTriangularGroup ℂ o`.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti

variable {n α : Type*} [Fintype n] [DecidableEq n] [LinearOrder α] {o : n → α}

/-- For an injective order `o`, the diagonal entries of the inverse of an invertible matrix upper
triangular for `o` are the inverses of its diagonal entries. -/
theorem val_inv_apply_self_of_mem_blockTriangularGroup {K : Type*} [Field K] (ho : o.Injective)
    {b : GL n K} (hb : b ∈ blockTriangularGroup K o) (i : n) :
    (↑b⁻¹ : Matrix n n K) i i = ((b : Matrix n n K) i i)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← (mem_blockTriangularGroup_iff.1 hb).mul_apply_self
    (mem_blockTriangularGroup_iff.1 (inv_mem hb)) ho]
  simp

variable {w : n → ℂ}

/-- For an injective order `o` and `w` with nonzero entries, an element of
`unitaryGroupOf (diagonal w)` that is upper triangular for `o` is diagonal. -/
theorem apply_eq_zero_of_mem_unitaryGroupOf_of_mem_blockTriangularGroup (hw : ∀ i, w i ≠ 0)
    (ho : o.Injective) {g : GL n ℂ} (hg : g ∈ unitaryGroupOf (diagonal w))
    (hb : g ∈ blockTriangularGroup ℂ o) {i j : n} (hij : i ≠ j) : (g : Matrix n n ℂ) i j = 0 := by
  rcases lt_or_gt_of_ne (ho.ne hij) with h | h
  · -- The inverse `J⁻¹ gᴴ J` is also triangular, and its entry `(j, i)` is
    -- `(w j)⁻¹ * conj (g i j) * w i`.
    have hw_unit : IsUnit w := Pi.isUnit_iff.2 fun i ↦ (hw i).isUnit
    have h_inv := mem_blockTriangularGroup_iff.1 (inv_mem hb) h
    rw [val_inv_of_mem_unitaryGroupOf (isUnit_diagonal.2 hw_unit) hg, inv_diagonal] at h_inv
    have hw_inv : Ring.inverse w j ≠ 0 :=
      left_ne_zero_of_mul_eq_one (congrFun (Ring.inverse_mul_cancel w hw_unit) j)
    simpa [star_eq_conjTranspose, diagonal_mul, mul_diagonal, hw, hw_inv] using h_inv
  · exact mem_blockTriangularGroup_iff.1 hb h

/-- For an injective order `o` and `w` with nonzero entries, the diagonal entries of an element of
`unitaryGroupOf (diagonal w)` that is upper triangular for `o` have norm one. -/
theorem norm_apply_self_eq_one_of_mem_unitaryGroupOf_of_mem_blockTriangularGroup
    (hw : ∀ i, w i ≠ 0) (ho : o.Injective) {g : GL n ℂ} (hg : g ∈ unitaryGroupOf (diagonal w))
    (hb : g ∈ blockTriangularGroup ℂ o) (i : n) : ‖(g : Matrix n n ℂ) i i‖ = 1 := by
  -- The entry `(i, i)` of `gᴴ J g = J` is `conj (g i i) * w i * g i i = w i`.
  have h := congrFun₂ (mem_unitaryGroupOf_iff.1 hg) i i
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk ↦ by
      simp [apply_eq_zero_of_mem_unitaryGroupOf_of_mem_blockTriangularGroup hw ho hg hb hk])
      (by simp)] at h
  simp only [mul_diagonal, star_apply, diagonal_apply_eq, Complex.star_def] at h
  have h_sq : ((‖(g : Matrix n n ℂ) i i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    exact mul_right_cancel₀ (hw i) (by linear_combination h)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h_sq)

/-- **Uniqueness of the unitary factor.** Let `o` be injective and `w` have nonzero entries. If
`g * b = g' * c` with `g`, `g'` in `unitaryGroupOf (diagonal w)` and `b`, `c` invertible, upper
triangular for `o` and with positive diagonal entries, then `g = g'`. -/
theorem unitaryFactor_eq_of_mul_eq_mul_of_posDiag (hw : ∀ i, w i ≠ 0) (ho : o.Injective)
    {g g' b c : GL n ℂ} (hg : g ∈ unitaryGroupOf (diagonal w))
    (hg' : g' ∈ unitaryGroupOf (diagonal w)) (hb : b ∈ blockTriangularGroup ℂ o)
    (hc : c ∈ blockTriangularGroup ℂ o) (h_pos_b : ∀ i, 0 < (b : Matrix n n ℂ) i i)
    (h_pos_c : ∀ i, 0 < (c : Matrix n n ℂ) i i) (h : g * b = g' * c) : g = g' := by
  -- `t = g'⁻¹ g = c b⁻¹` is unitary and triangular, so diagonal with entries of norm one; its
  -- entries `c i i / b i i` are positive, hence equal to one.
  set t : GL n ℂ := g'⁻¹ * g with ht_def
  have ht_eq : t = c * b⁻¹ := by
    rw [ht_def, eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
  have ht_G : t ∈ unitaryGroupOf (diagonal w) := mul_mem (inv_mem hg') hg
  have ht_B : t ∈ blockTriangularGroup ℂ o := by
    rw [ht_eq]
    exact mul_mem hc (inv_mem hb)
  have h_diag (i : n) : (t : Matrix n n ℂ) i i = 1 := by
    have h_t_pos : 0 < (t : Matrix n n ℂ) i i := by
      rw [ht_eq, Units.val_mul, (mem_blockTriangularGroup_iff.1 hc).mul_apply_self
        (mem_blockTriangularGroup_iff.1 (inv_mem hb)) ho,
        val_inv_apply_self_of_mem_blockTriangularGroup ho hb]
      exact mul_pos (h_pos_c i) (inv_pos.2 (h_pos_b i))
    rw [Complex.eq_coe_norm_of_nonneg h_t_pos.le,
      norm_apply_self_eq_one_of_mem_unitaryGroupOf_of_mem_blockTriangularGroup hw ho ht_G ht_B,
      Complex.ofReal_one]
  have ht_one : t = 1 := Units.ext <| Matrix.ext fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp [h_diag]
    · simp [apply_eq_zero_of_mem_unitaryGroupOf_of_mem_blockTriangularGroup hw ho ht_G ht_B hij,
        hij]
  rwa [ht_def, inv_mul_eq_one, eq_comm] at ht_one

end TauCeti
