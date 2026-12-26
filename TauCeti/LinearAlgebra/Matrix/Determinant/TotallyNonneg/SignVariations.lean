/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.SignVariations.Max
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.TotallyPos

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Data.List.SignVariations.Alternating
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Density
import TauCeti.Topology.Order.SignVariations

/-!
# Totally positive and totally nonnegative matrices diminish sign variations

For a vector `x`, `S⁻(x)` is the number of sign changes of `x` after its zero entries are deleted,
and `S⁺(x)` is the largest number of sign changes obtained by giving each zero entry the sign
`±1` (`TauCeti.maxSignVariations`). The Gantmacher–Krein theorem says that a totally positive
matrix `A` maps every nonzero `x` to a vector with `S⁺(A x) ≤ S⁻(x)`: even counted generously,
`A x` changes sign no more often than `x`, counted sparingly. In particular `S⁻(A x) ≤ S⁻(x)`.

Schoenberg's theorem extends the last inequality to totally nonnegative matrices over a linearly
ordered field, by approximating them with totally positive ones. The bound on `S⁺(A x)` does not
extend: the identity matrix is totally nonnegative and `x = (1, 0, 1)` has `S⁺(x) = 2` and
`S⁻(x) = 0`.

## Main results

* `Matrix.maxSignVariations_mulVec_le_of_det_submatrix_pos`: if every maximal minor of an
  `n × (r + 1)` matrix `W` is positive, then `S⁺(W v) ≤ r` for `v ≠ 0`.
* `Matrix.IsTotallyPos.maxSignVariations_mulVec_le`: `S⁺(A x) ≤ S⁻(x)` for a totally positive
  square matrix `A` and `x ≠ 0`.
* `Matrix.IsTotallyPos.signVariations_mulVec_le`: `S⁻(A x) ≤ S⁻(x)` for a totally positive square
  matrix `A` and every `x`.
* `Matrix.IsTotallyNonneg.signVariations_mulVec_le`: `S⁻(A x) ≤ S⁻(x)` for a totally nonnegative
  square matrix `A` over a linearly ordered field and every `x`.

## Implementation notes

Let `r = S⁻(x)`. Split `x` into `r + 1` sign blocks (`TauCeti.exists_signBlocks`), and let `Z` be
the `n × (r + 1)` matrix whose column `j` holds the absolute values of the entries of `x` in block
`j`. Then `x = Z v` for the alternating vector `v = (ε, -ε, ε, …)`, so `A x = W v` with `W = A Z`.
By Cauchy–Binet every maximal minor of `W` is a sum of products of minors of `A`, all positive, and
minors of `Z`, all nonnegative and one of them positive, so every maximal minor of `W` is positive.
If `S⁺(A x) ≥ r + 1`, choose rows `i 0 < ⋯ < i (r + 1)` on which `A x` alternates weakly in sign,
not all its entries zero (`TauCeti.exists_strictMono_alternating_of_le_maxSignVariations`). The
square matrix with columns `A x, W 0, …, W r` on these rows is singular, since its first column is
a combination of the others, but its expansion along the first column is a sum of nonnegative
terms, one of them positive.

For a totally nonnegative `A`, Whitney's theorem (`Matrix.IsTotallyNonneg.mem_closure_isTotallyPos`)
supplies totally positive matrices `B` arbitrarily close to `A`, in the order topology of the field.
Since `S⁻` is lower semicontinuous, `S⁻(A x) ≤ S⁻(B x) ≤ S⁻(x)` for `B` close enough to `A`.

## References

* I. J. Schoenberg, *Über variationsvermindernde lineare Transformationen*, Math. Z. **32** (1930),
  321–328.
* F. R. Gantmacher and M. G. Krein, *Oscillation Matrices and Kernels and Small Vibrations of
  Mechanical Systems*, 1950; revised English edition, AMS Chelsea, 2002.
* A. Pinkus, *Totally Positive Matrices*, Cambridge Tracts in Mathematics 181, Cambridge
  University Press, 2010, Theorem 3.3.
* P. N. Choudhury, *Characterizing total positivity: single vector tests via linear
  complementarity, sign non-reversal, and variation diminution*, Bull. London Math. Soc. 54
  (2022), Theorems 4.2 and 4.3.
-/

public section

namespace Matrix

open TauCeti

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The minor on rows `f` of the matrix whose row `c` is `z c` times the unit row vector at
`β c`: it is `∏ i, z (f i)` times the determinant of the `0`/`1` matrix whose row `i` is the unit
row vector at `β (f i)`. -/
private theorem det_submatrix_of_ite_eq {n k : ℕ} (β : Fin n → Fin k) (z : Fin n → R)
    (f : Fin k → Fin n) :
    ((of fun c j ↦ if β c = j then z c else 0).submatrix f id).det =
      (∏ i, z (f i)) * (of fun i j : Fin k ↦ if β (f i) = j then (1 : R) else 0).det := by
  rw [← det_diagonal, ← det_mul]
  congr 1
  ext i j
  simp [diagonal_mul]

/-- For a monotone `g`, the `0`/`1` matrix whose row `i` is the unit row vector at `g i` is the
identity or has two equal rows, so its determinant is nonnegative. -/
private theorem det_of_ite_eq_nonneg {k : ℕ} {g : Fin k → Fin k} (hg : Monotone g) :
    0 ≤ (of fun i j : Fin k ↦ if g i = j then (1 : R) else 0).det := by
  by_cases hinj : Function.Injective g
  · have h1 : (of fun i j : Fin k ↦ if g i = j then (1 : R) else 0) = 1 := by
      ext i j
      simp [(hg.strictMono_of_injective hinj).eq_id, Matrix.one_apply]
    rw [h1, det_one]
    exact zero_le_one
  · obtain ⟨a, b, hab, hne⟩ : ∃ a b, g a = g b ∧ a ≠ b := by
      simpa [Function.Injective] using hinj
    rw [det_zero_of_row_eq hne (by ext j; simp [hab])]

/-- Let `Z` be the matrix whose row `c` is `z c ≥ 0` times the unit row vector at `β c`, for a
monotone `β` that maps some `c j` with `z (c j) > 0` to each `j`. Every maximal minor of `A * Z` is
positive for a totally positive `A`: by Cauchy–Binet it is a sum of products of minors of `A`, all
positive, and minors of `Z`, all nonnegative and one of them positive. -/
private theorem det_submatrix_mul_of_ite_eq_pos {n k : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyPos) {β : Fin n → Fin k} (hβ : Monotone β) {z : Fin n → R} (hz : 0 ≤ z)
    {c : Fin k → Fin n} (hc : ∀ j, 0 < z (c j) ∧ β (c j) = j) {ρ : Fin k → Fin n}
    (hρ : StrictMono ρ) :
    0 < ((A * of fun c j ↦ if β c = j then z c else 0).submatrix ρ id).det := by
  have hc_mono : StrictMono c := fun j j' hjj' ↦ hβ.reflect_lt (by simpa [(hc j).2, (hc j').2])
  refine det_submatrix_mul_pos (fun T hT ↦ (hA.det_submatrix_pos hρ hT).le) (fun T hT ↦ ?_) hc_mono
    (hA.det_submatrix_pos hρ hc_mono) ?_
  · rw [det_submatrix_of_ite_eq]
    exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ hz _)
      (det_of_ite_eq_nonneg (hβ.comp hT.monotone))
  · rw [det_submatrix_of_ite_eq]
    have h1 : (of fun i j ↦ if β (c i) = j then (1 : R) else 0) = 1 := by
      ext i j
      simp [(hc i).2, Matrix.one_apply]
    rw [h1, det_one, mul_one]
    exact Finset.prod_pos fun j _ ↦ (hc j).1

/-- If every maximal minor of an `n × (r + 1)` matrix `W` is positive, then every vector `W v` with
`v ≠ 0` has `S⁺(W v) ≤ r`. -/
theorem maxSignVariations_mulVec_le_of_det_submatrix_pos {n r : ℕ}
    {W : Matrix (Fin n) (Fin (r + 1)) R}
    (hW : ∀ ⦃ρ : Fin (r + 1) → Fin n⦄, StrictMono ρ → 0 < (W.submatrix ρ id).det)
    {v : Fin (r + 1) → R} (hv : v ≠ 0) : maxSignVariations (W *ᵥ v) ≤ r := by
  rcases eq_or_ne (W *ᵥ v) 0 with h0 | hWv
  · -- Then `W` has at most `r` rows, since otherwise its top square block would be singular.
    have hn : n ≤ r := by
      by_contra hn
      have hρ := Fin.strictMono_castLE (show r + 1 ≤ n by omega)
      refine hv (eq_zero_of_mulVec_eq_zero (hW hρ).ne' (funext fun t ↦ ?_))
      simpa [mulVec, dotProduct] using congrFun h0 (Fin.castLE _ t)
    cases n with
    | zero => exact maxSignVariations_le_iff.2 fun e ↦ by simp
    | succ n => exact (maxSignVariations_le _).trans (by omega)
  by_contra hlt
  obtain ⟨i, hi, δ, hδ, halt, t₀, ht₀⟩ :=
    exists_strictMono_alternating_of_le_maxSignVariations (m := r + 1) hWv (by omega)
  -- The matrix with columns `W v, W 0, …, W r` on the rows `i` is singular.
  set M : Matrix (Fin (r + 1 + 1)) (Fin (r + 1 + 1)) R :=
    of fun t s ↦ Fin.cases ((W *ᵥ v) (i t)) (fun j ↦ W (i t) j) s with hM
  have hdet : M.det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨Fin.cons (-1) v, fun h ↦ by simpa using congrFun h 0, funext fun t ↦ ?_⟩
    simp [hM, mulVec, dotProduct, Fin.sum_univ_succ]
  -- Its expansion along the first column is a sum of nonnegative terms, one of them positive.
  rw [det_succ_column_zero] at hdet
  have hsub (t : Fin (r + 1 + 1)) :
      M.submatrix t.succAbove Fin.succ = W.submatrix (i ∘ t.succAbove) id := by
    ext s j
    simp [hM]
  have hpos : 0 < δ * ∑ t : Fin (r + 1 + 1),
      (-1) ^ (t : ℕ) * M t 0 * (M.submatrix t.succAbove Fin.succ).det := by
    rw [Finset.mul_sum]
    refine Finset.sum_pos' (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ _, ?_⟩
    · rw [hsub, ← mul_assoc, ← mul_assoc]
      exact mul_nonneg (halt t) (hW (hi.comp (Fin.strictMono_succAbove t))).le
    · rw [hsub, ← mul_assoc, ← mul_assoc]
      refine mul_pos ((halt t₀).lt_of_ne' (mul_ne_zero (mul_ne_zero ?_ ?_) ht₀))
        (hW (hi.comp (Fin.strictMono_succAbove t₀)))
      · rcases hδ with rfl | rfl <;> simp
      · exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  rw [hdet, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Gantmacher–Krein.** A totally positive matrix `A` maps every nonzero vector `x` to a vector
whose largest number of sign changes, over all ways of signing its zero entries, is at most the
number of sign changes of `x` with its zero entries deleted: `S⁺(A x) ≤ S⁻(x)`. -/
theorem IsTotallyPos.maxSignVariations_mulVec_le {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyPos) {x : Fin n → R} (hx : x ≠ 0) :
    maxSignVariations (A *ᵥ x) ≤ (List.ofFn x).signVariations := by
  obtain ⟨β, ε, hβ, hε, hsign, hsurj⟩ := exists_signBlocks hx
  choose c hc using hsurj
  -- `x = Z *ᵥ v`, where column `j` of `Z` carries the absolute values of block `j` of `x`, and
  -- `v j = ε * (-1) ^ j`.
  have hu (d : Fin n) : ε * (-1) ^ (β d : ℕ) * (ε * (-1) ^ (β d : ℕ)) = 1 := by
    rcases hε with rfl | rfl <;> rcases neg_one_pow_eq_or R (β d : ℕ) with h | h <;> simp [h]
  set Z : Matrix (Fin n) (Fin ((List.ofFn x).signVariations + 1)) R :=
    of fun c j ↦ if β c = j then ε * (-1) ^ (β c : ℕ) * x c else 0
  have hx_eq : Z *ᵥ (fun j ↦ ε * (-1) ^ (j : ℕ)) = x := by
    ext d
    simp [Z, mulVec, dotProduct, ite_mul, mul_right_comm _ (x d), hu]
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  -- The entries of `Z` on the chosen nonzero entries `c j` of the blocks are positive.
  have hcpos (j) : 0 < ε * (-1) ^ (β (c j) : ℕ) * x (c j) := by
    exact (hsign (c j)).lt_of_ne' (mul_ne_zero (mul_ne_zero hε0
      (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))) (hc j).1)
  have key := maxSignVariations_mulVec_le_of_det_submatrix_pos
    (fun ρ hρ ↦ det_submatrix_mul_of_ite_eq_pos hA hβ hsign (fun j ↦ ⟨hcpos j, (hc j).2⟩) hρ)
    (v := fun j ↦ ε * (-1) ^ (j : ℕ)) fun h ↦ hε0 (by simpa using congrFun h 0)
  rwa [← mulVec_mulVec, hx_eq] at key

/-- A totally positive matrix does not increase the number of sign changes of a vector with its
zero entries deleted: `S⁻(A x) ≤ S⁻(x)`. -/
theorem IsTotallyPos.signVariations_mulVec_le {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsTotallyPos) (x : Fin n → R) :
    (List.ofFn (A *ᵥ x)).signVariations ≤ (List.ofFn x).signVariations := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [List.signVariations_eq_zero_of_forall_eq_zero]
  · exact (signVariations_le_maxSignVariations _).trans (hA.maxSignVariations_mulVec_le hx)

/-- **Schoenberg's variation diminishing theorem**: a totally nonnegative matrix does not increase
the number of sign changes of a vector with its zero entries deleted, `S⁻(A x) ≤ S⁻(x)`. -/
theorem IsTotallyNonneg.signVariations_mulVec_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.IsTotallyNonneg)
    (x : Fin n → K) :
    (List.ofFn (A *ᵥ x)).signVariations ≤ (List.ofFn x).signVariations := by
  let _ : TopologicalSpace K := Preorder.topology K
  have : OrderTopology K := ⟨rfl⟩
  have hcont : Continuous fun B : Matrix (Fin n) (Fin n) K ↦ B *ᵥ x := by fun_prop
  -- The matrices `B` with `S⁻(B x) ≤ S⁻(x)` form a closed set containing the totally positive ones.
  refine closure_minimal ?_
    ((List.lowerSemicontinuous_signVariations_ofFn.isClosed_preimage _).preimage hcont)
    hA.mem_closure_isTotallyPos
  exact fun B hB ↦ IsTotallyPos.signVariations_mulVec_le hB x

end Matrix
