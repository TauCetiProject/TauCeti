/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.Analysis.RCLike.Basic

/-!
# Householder reflectors introduce zeros

The Householder reflector in a vector `v` over `ℝ` or `ℂ` is the identity-Gram case of
`Matrix.unitaryGroupOf.reflection`: its underlying matrix is `I - 2 v vᴴ / (vᴴ v)`, including
`I` when `v = 0`. Its formula, action, and involution laws are supplied by the existing
reflection API in `TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection`.

For every vector `x` and index `i₀`, let `r = ‖x‖₂`, and let `ω` be a phase, `|ω| = 1`, with
`conj ω * x i₀ = |x i₀|` (any phase when `x i₀ = 0`). The reflector in
`v = x + ω r e_{i₀}` sends `x` to `-ω r e_{i₀}`, a multiple `γ` of the coordinate vector with
`|γ| = ‖x‖₂`. The phase makes `vᴴ x = r² + r |x i₀|` real, which a real choice of the multiple
does not achieve over `ℂ`.

Applied to the entries of `x` with index in a set `s ∋ i₀`, this gives a reflector in a vector
supported in `s` that clears those entries except the `i₀`-th and keeps all the others, since
the vectors supported outside `s` are orthogonal to its direction. This is the step that
Householder reduction to Hessenberg form repeats column by column.

## Main results

* `Matrix.unitaryGroupOf.reflection_add_smul_single_mulVec`: the reflector in
  `x + ω ‖x‖₂ e_{i₀}` sends `x` to `-ω ‖x‖₂ e_{i₀}`.
* `Matrix.unitaryGroupOf.exists_reflection_mulVec_eq_add_single`: for a set `s` of indices
  containing `i₀`, some reflector in a vector supported in `s` maps the entries of `x` in `s` to
  a multiple `γ` of the `i₀`-th coordinate vector, with `|γ|² = ∑_{i ∈ s} |x i|²`, and keeps the
  other entries; its direction agrees with `x` on `s` off `i₀`.
* `Matrix.unitaryGroupOf.exists_reflection_mulVec_eq_single`: the case of all indices, in which
  some reflector maps `x` to a multiple `γ` of the `i₀`-th coordinate vector, with
  `|γ|² = ‖x‖₂²`, and its direction agrees with `x` off `i₀`.
* `Matrix.unitaryGroupOf.exists_reflection_mul_apply_eq_zero`: some reflector in a vector
  vanishing at the coordinates before a row `r` clears a column of a matrix below row `r`.
* `Matrix.unitaryGroupOf.reflection_one_mulVec_apply_of_eq_zero`: a reflector in `w` keeps the
  entries of a vector at the coordinates where `w` vanishes.

## References

* G. H. Golub, C. F. Van Loan, *Matrix Computations*, 4th ed., §5.1.2.
* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, Lecture 10.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix.unitaryGroupOf

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Householder reflectors introduce zeros.** Let `r = ‖x‖₂` and let `ω` be a phase with
`conj ω * x i₀ = |x i₀|`. The reflector in `x + ω r e_{i₀}` sends `x` to `-ω r e_{i₀}`. -/
theorem reflection_add_smul_single_mulVec {x : n → 𝕜} {i₀ : n} {ω : 𝕜}
    (hω : star ω * ω = 1) (hωx : star ω * x i₀ = ‖x i₀‖) :
    ((reflection (isHermitian_one (α := 𝕜))
      (x + (ω * Real.sqrt (∑ i, ‖x i‖ ^ 2)) • Pi.single i₀ 1) : GL n 𝕜) : Matrix n n 𝕜) *ᵥ x =
      Pi.single i₀ (-(ω * Real.sqrt (∑ i, ‖x i‖ ^ 2))) := by
  set r := Real.sqrt (∑ i, ‖x i‖ ^ 2) with hr
  have hS : star x ⬝ᵥ x = (r : 𝕜) ^ 2 := by
    rw [hr, ← RCLike.ofReal_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
    simp [dotProduct, RCLike.conj_mul]
  rcases eq_or_ne r 0 with h0 | h0
  · have hx : x = 0 := dotProduct_star_self_eq_zero.1 (by rw [hS, h0]; simp)
    simp [hx, h0]
  have hωx' : ω * star (x i₀) = ‖x i₀‖ := by
    simpa using congrArg star hωx
  have hω' : ω * star ω = 1 := by rw [mul_comm, hω]
  rw [RCLike.star_def] at hωx hωx' hω'
  have hD : ((r ^ 2 + r * ‖x i₀‖ : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.2 (by positivity)
  set v := x + (ω * r) • Pi.single i₀ (1 : 𝕜) with hv
  have hvx : star v ⬝ᵥ x = ((r ^ 2 + r * ‖x i₀‖ : ℝ) : 𝕜) := by
    simp only [v, star_add, star_smul, Pi.star_single, star_one, add_dotProduct,
      smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul, hS, star_mul',
      RCLike.star_def, RCLike.conj_ofReal]
    push_cast
    linear_combination (r : 𝕜) * hωx
  have hvv : star v ⬝ᵥ v = 2 * ((r ^ 2 + r * ‖x i₀‖ : ℝ) : 𝕜) := by
    calc
      star v ⬝ᵥ v = star v ⬝ᵥ (x + (ω * r) • Pi.single i₀ 1) :=
        congrArg (dotProduct (star v)) hv
      _ = star v ⬝ᵥ x + (ω * r) * star v i₀ := by
        simp only [dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
      _ = 2 * ((r ^ 2 + r * ‖x i₀‖ : ℝ) : 𝕜) := by
        rw [hvx]
        simp only [hv, Pi.add_apply, Pi.smul_apply, Pi.star_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one, star_add, star_mul', RCLike.star_def, RCLike.conj_ofReal]
        push_cast
        linear_combination (r : 𝕜) * hωx' + (r : 𝕜) ^ 2 * hω'
  have hne : star v ⬝ᵥ (1 : Matrix n n 𝕜) *ᵥ v ≠ 0 := by
    simpa only [one_mulVec, hvv] using mul_ne_zero (two_ne_zero : (2 : 𝕜) ≠ 0) hD
  rw [reflection_mulVec_eq_sub _ hne (by simp only [one_mulVec, hvv, hvx])]
  simp [hv, ← Pi.single_smul', Pi.single_neg]

/-- **Householder reflectors zero out a block of coordinates.** For a vector `x`, a finite set
`s` of indices and `i₀ ∈ s`, some reflector in a vector `v` supported in `s` replaces the entries
of `x` with index in `s` by those of a multiple `γ` of the `i₀`-th coordinate vector, with
`|γ|² = ∑_{i ∈ s} |x i|²`, and keeps the other entries of `x`. The direction `v`
agrees with `x` on `s` off `i₀`. -/
theorem exists_reflection_mulVec_eq_add_single (x : n → 𝕜) {s : Finset n} {i₀ : n}
    (hi₀ : i₀ ∈ s) :
    ∃ (v : n → 𝕜) (γ : 𝕜), (∀ i ∉ s, v i = 0) ∧
      ((reflection (isHermitian_one (α := 𝕜)) v : GL n 𝕜) : Matrix n n 𝕜) *ᵥ x =
        (fun i ↦ if i ∈ s then 0 else x i) + Pi.single i₀ γ ∧
      ‖γ‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 ∧ ∀ i ∈ s, i ≠ i₀ → v i = x i := by
  -- Split `x = y + z` into its entries `y` in `s` and `z` outside `s`, and reflect `y`.
  obtain ⟨c, hc, hcx⟩ := RCLike.exists_norm_eq_mul_self (if i₀ ∈ s then x i₀ else 0)
  have hω : star (star c) * star c = 1 := by
    simpa only [star_star] using
      Unitary.mul_star_self_of_mem (TauCeti.RCLike.mem_unitary_iff_norm_eq_one.2 hc)
  have hy := reflection_add_smul_single_mulVec (x := fun i ↦ if i ∈ s then x i else 0) hω
    (by simpa using hcx.symm)
  have hsum : ∑ i, ‖(if i ∈ s then x i else 0 : 𝕜)‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := by
    simp [apply_ite, Finset.sum_ite_mem]
  rw [hsum] at hy
  refine ⟨(fun i ↦ if i ∈ s then x i else 0) +
    (star c * Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2)) • Pi.single i₀ 1,
    -(star c * Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2)), fun i hi ↦ ?_, ?_, ?_,
    fun i hi hii₀ ↦ by simp [hi, hii₀]⟩
  · have hii₀ : i ≠ i₀ := fun h ↦ hi (h ▸ hi₀)
    simp [hi, hii₀]
  · have hxyz : x = (fun i ↦ if i ∈ s then x i else 0) + fun i ↦ if i ∈ s then 0 else x i := by
      ext i
      by_cases hi : i ∈ s <;> simp [hi]
    conv_lhs => enter [2]; rw [hxyz]
    rw [mulVec_add, hy, add_comm, reflection_one_mulVec_eq_self]
    intro i
    by_cases hi : i ∈ s
    · simp [hi]
    · have hii₀ : i ≠ i₀ := fun h ↦ hi (h ▸ hi₀)
      simp [hi, hii₀]
  · rw [norm_neg, norm_mul, norm_star, hc, one_mul, RCLike.norm_ofReal,
      abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]

/-- **Householder reflectors introduce zeros.** For every vector `x` and index `i₀`, some
Householder reflector maps `x` to a multiple `γ` of the `i₀`-th coordinate vector, with
`|γ|² = ‖x‖₂²`. Its direction `v` agrees with `x` off `i₀`, so it vanishes wherever `x` does,
except possibly at `i₀`. -/
theorem exists_reflection_mulVec_eq_single (x : n → 𝕜) (i₀ : n) :
    ∃ (v : n → 𝕜) (γ : 𝕜),
      ((reflection (isHermitian_one (α := 𝕜)) v : GL n 𝕜) : Matrix n n 𝕜) *ᵥ x = Pi.single i₀ γ ∧
        ‖γ‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 ∧ ∀ i, i ≠ i₀ → v i = x i := by
  obtain ⟨v, γ, -, hv, hγ, hvx⟩ := exists_reflection_mulVec_eq_add_single x (Finset.mem_univ i₀)
  exact ⟨v, γ, by simpa [← Pi.zero_def] using hv, hγ, fun i ↦ hvx i (Finset.mem_univ i)⟩

/-- A reflector in a vector `w` with `w i = 0` keeps the `i`-th entry of every vector. -/
theorem reflection_one_mulVec_apply_of_eq_zero {w : n → 𝕜} {i : n} (hw : w i = 0) (x : n → 𝕜) :
    (((reflection (isHermitian_one (α := 𝕜)) w : GL n 𝕜) : Matrix n n 𝕜) *ᵥ x) i = x i := by
  rw [reflection_mulVec]
  simp [hw]

/-- **Householder reflectors clear a column below a row.** For a matrix `B` with `p` rows, a row
index `r` and a column index `c`, some reflector in a vector `w` vanishing at the coordinates
`< r` maps column `c` of `B` to a vector vanishing below row `r`. When no row lies below `r` or
`B` has no column `c`, the vector is `w = 0`, whose reflector is the identity. -/
theorem exists_reflection_mul_apply_eq_zero {p q : ℕ} (B : Matrix (Fin p) (Fin q) 𝕜)
    (r c : ℕ) :
    ∃ w : Fin p → 𝕜, (∀ i : Fin p, i.val < r → w i = 0) ∧ (p ≤ r + 1 ∨ q ≤ c → w = 0) ∧
      ∀ (i : Fin p) (j : Fin q), j.val = c → r < i.val →
        (((reflection (isHermitian_one (α := 𝕜)) w : GL (Fin p) 𝕜) :
          Matrix (Fin p) (Fin p) 𝕜) * B) i j = 0 := by
  by_cases h : r + 1 < p ∧ c < q
  · obtain ⟨w, γ, hw, hHw, -⟩ := exists_reflection_mulVec_eq_add_single (B.col ⟨c, h.2⟩)
      (s := Finset.univ.filter fun i : Fin p ↦ r ≤ i.val) (i₀ := ⟨r, by omega⟩) (by simp)
    refine ⟨w, fun i hi ↦ hw i (by simpa using hi), fun h' ↦ by omega, fun i j hj hi ↦ ?_⟩
    have hj' : j = ⟨c, h.2⟩ := Fin.ext hj
    have hir : i ≠ ⟨r, by omega⟩ := fun h ↦ by simp [h] at hi
    rw [← col_apply (_ * B) j i, col_mul_eq_mulVec_col, hj', hHw]
    simp [show r ≤ i.val by omega, hir]
  · -- There is no entry below row `r` in a column `c`.
    refine ⟨0, fun _ _ ↦ rfl, fun _ ↦ rfl, fun i j hj hi ↦ absurd ⟨?_, ?_⟩ h⟩
    · have := i.isLt
      omega
    · have := j.isLt
      omega

end Matrix.unitaryGroupOf
