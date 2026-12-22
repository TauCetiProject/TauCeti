/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Laplace.Datum
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NoncompactPart
import TauCeti.Analysis.Matrix.Polar.Frobenius
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Localization of a Laplace datum near the identity

For a Laplace datum (`TauCeti.DiscreteSeries.IsLaplaceDatum`), with `j s = (g, g')` in
`U(ε) × U(η)`, suppose that the noncompact parts `y`, `y'` of `g`, `g'` (the entries between
coordinates of opposite sign) are small: `‖y‖² + ‖y'‖² ≤ r²` with `r ≤ 1 / 6`, in Frobenius norms.
Then `s` can be multiplied by an element that lies over the diagonal copy of `U(X)`, on which the
phase vanishes, so that both components of `j` come within `4 r` of `1`
(`TauCeti.DiscreteSeries.IsLaplaceDatum.exists_norm_subOnePair_mul_le`). The unitary element has to
be removed because the integrand of Laplace's method does not decay along `U(X)`. That integrand is
built from the discrete series coefficients of Flensted-Jensen, which do not occur in this file.

The proof has three steps. The weights are at most `-B` off `X`, and the phase is imaginary, so the
rows and the columns of `g - 1` off `X` have squared norm at most `6 (‖y‖² + ‖y'‖²)`. So the block
`a` of `g` on `X` is nearly unitary, and dividing by its polar unitary factor brings it near `1`.
Finally `g - 1` and `g' - 1` have the same trace, which gives the bound for `g'`.

## Main results

* `TauCeti.DiscreteSeries.IsLaplaceDatum.frobenius_norm_subOnePair_rows_sq_le`,
  `TauCeti.DiscreteSeries.IsLaplaceDatum.frobenius_norm_subOnePair_cols_sq_le`: the bounds for the
  rows and the columns of `g - 1` off `X`.
* `TauCeti.DiscreteSeries.IsLaplaceDatum.frobenius_norm_subOnePair_snd_sq`: the norm of `g' - 1` in
  terms of `g - 1` and the noncompact parts.
* `TauCeti.DiscreteSeries.IsLaplaceDatum.exists_norm_subOnePair_mul_le`: the localization, with the
  element of `U(X)`.
* `TauCeti.DiscreteSeries.IsLaplaceDatum.exists_phase_eq_and_norm_subOnePair_le`: some `t` with the
  same phase as `s` has both components of `j t - 1` of norm at most `4 r`.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111 (1980),
  253–311, for the coefficients in the integrand.

## Attribution

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0), file `src/New/Appendix/DiscreteSeries/Localization.lean`, declarations
`New.DiscreteSeries.IsLaplaceDatum.norm_intDiagonal_mul_subOnePair_sq_le`,
`norm_subOnePair_mul_intDiagonal_sq_le`, `norm_snd_sq` and
`exists_laplaceIntegrand_eq_and_norm_subOnePair_le`, without the statement on the integrand. That
project descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace TauCeti.DiscreteSeries

/-! ### Rows, columns and block of a matrix -/

section Block

variable {n X Y : Type*} [Fintype n] [Fintype X] [Fintype Y]

/-- For a splitting `e : X ⊕ Y ≃ n` of the coordinates, the square of the norm of `A` is at most the
sum of the squares of the norms of its rows in `Y`, its columns in `Y` and its block on `X`. -/
private theorem frobenius_norm_sq_le_rows_add_cols_add_block (e : X ⊕ Y ≃ n) (A : Matrix n n ℂ) :
    ‖A‖ ^ 2 ≤ ‖A.submatrix (e ∘ .inr) id‖ ^ 2 + ‖A.submatrix id (e ∘ .inr)‖ ^ 2 +
      ‖A.submatrix (e ∘ .inl) (e ∘ .inl)‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_norm_sq, submatrix_apply, Function.comp_apply, id_eq,
    ← e.sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
  have h : 0 ≤ ∑ y : Y, ∑ y' : Y, ‖A (e (.inr y)) (e (.inr y'))‖ ^ 2 := by positivity
  linarith

/-- Let `A` preserve the diagonal form with signs `ε`, which are `+1` on `X`. The block `a` of `A`
on `X` satisfies `‖aᴴ a - 1‖ ≤ ‖c‖²`, for the block `c` of `A` with rows in `Y` and columns in
`X`. -/
private theorem frobenius_norm_block_gram_sub_one_le [DecidableEq n] [DecidableEq X]
    {ε : n → ℤˣ} {A : Matrix n n ℂ}
    (hA : Aᴴ * diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) * A = diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    (e : X ⊕ Y ≃ n) (hε : ∀ x, ε (e (.inl x)) = 1) :
    ‖(A.submatrix (e ∘ .inl) (e ∘ .inl))ᴴ * A.submatrix (e ∘ .inl) (e ∘ .inl) - 1‖ ≤
      ‖A.submatrix (e ∘ .inr) (e ∘ .inl)‖ ^ 2 := by
  classical
  set a := A.submatrix (e ∘ .inl) (e ∘ .inl)
  set c := A.submatrix (e ∘ .inr) (e ∘ .inl)
  let d : Y → ℂ := fun y ↦ ((ε (e (.inr y)) : ℤ) : ℂ)
  have h_block : aᴴ * a + cᴴ * diagonal d * c = 1 := by
    ext x x'
    have h := congrFun (congrFun hA (e (.inl x))) (e (.inl x'))
    simpa [Matrix.mul_apply, diagonal_apply, ← e.sum_comp, hε, a, c, d, Matrix.one_apply] using h
  rw [← h_block, sub_add_cancel_left, norm_neg]
  exact frobenius_norm_conjTranspose_mul_diagonal_mul_self_le (fun y z ↦ by
    rcases Int.units_eq_one_or (ε (e (.inr y))) with h | h <;> simp [d, h]) c

end Block

/-! ### Near isometries, and multiplication by the copy of `U(X)` -/

section Copy

variable {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X]

/-- A matrix `a` with `‖aᴴ a - 1‖ ≤ r < 1` is invertible, and dividing it by its polar unitary
factor `w` brings it within `r` of `1`. -/
private theorem exists_norm_star_mul_sub_one_le [DecidableEq X] {a : Matrix X X ℂ} {r : ℝ}
    (h_gram : ‖aᴴ * a - 1‖ ≤ r) (hr : r < 1) :
    ∃ w : unitaryGroup X ℂ, ‖star w.val * a - 1‖ ≤ r := by
  have ha : IsUnit a := by
    refine isUnit_of_mul_isUnit_right (x := aᴴ) ?_
    have h_lt : ‖1 - aᴴ * a‖ < 1 := by
      rw [norm_sub_rev]
      exact h_gram.trans_lt hr
    simpa using isUnit_one_sub_of_norm_lt_one h_lt
  obtain ⟨A, rfl⟩ := ha
  let w : unitaryGroup X ℂ := A.polarUnitary
  have h_star : star w.val * w.val = 1 := Unitary.star_mul_self_of_mem w.property
  refine ⟨w, ?_⟩
  calc ‖star w.val * A.val - 1‖ = ‖((star w : unitaryGroup X ℂ) : Matrix X X ℂ) * (A - w.val)‖ := by
        rw [Unitary.coe_star, Matrix.mul_sub, h_star]
    _ = ‖A.val - w.val‖ := UnitaryGroup.frobenius_norm_mul_left _ _
    _ ≤ r :=
        (GeneralLinearGroup.frobenius_norm_sub_polarUnitary_le_norm_star_mul_self_sub_one A).trans
          h_gram

/-- Let `K` preserve the diagonal form with signs `ε`, and let `K - 1` be supported on a block of
coordinates `σ` of sign `+1`. Then multiplication by `K` keeps the norm of the noncompact part:
`K` is block diagonal for `ε`, hence unitary. -/
private theorem frobenius_norm_noncompactPart_mul_of_sub_one_eq {ε : n → ℤˣ} {K : Matrix n n ℂ}
    (hK : Kᴴ * diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) * K = diagonal fun i ↦ ((ε i : ℤ) : ℂ))
    {σ : X → n} (hσ : ∀ x, ε (σ x) = 1) {M : Matrix X X ℂ}
    (hKM : K - 1 = (1 : Matrix n n ℂ).submatrix id σ * M * ((1 : Matrix n n ℂ).submatrix id σ)ᴴ)
    (A : Matrix n n ℂ) : ‖noncompactPart ε (K * A)‖ = ‖noncompactPart ε A‖ := by
  have h_nc : noncompactPart ε K = 0 := by
    rw [sub_eq_iff_eq_add.1 hKM, noncompactPart_add, noncompactPart_one, add_zero]
    ext i j
    rw [noncompactPart_apply]
    split_ifs with hij
    · -- one of `i`, `j` has sign `-1`, so it is not of the form `σ x`
      by_cases hi : ε i = 1
      · have hj (x : X) : σ x ≠ j := fun h ↦ hij (by rw [hi, ← h, hσ])
        simp [Matrix.mul_apply, Matrix.one_apply, hj]
      · have hi' (x : X) : i ≠ σ x := fun h ↦ hi (by rw [h, hσ])
        simp [Matrix.mul_apply, Matrix.one_apply, hi']
    · rfl
  have h_c : compactPart ε K = K := by
    simpa [h_nc] using compactPart_add_noncompactPart ε K
  have h_unit : K ∈ unitaryGroup n ℂ := by
    have h := conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq ε hK
    rw [h_c, h_nc, Matrix.mul_zero, add_zero] at h
    exact mem_unitaryGroup_iff'.2 h
  rw [noncompactPart_mul_of_compactPart_eq_left h_c]
  exact UnitaryGroup.frobenius_norm_mul_left ⟨K, h_unit⟩ _

/-- If `K - 1` is `u - 1` placed on the coordinates `σ`, then the block of `K A - 1` on these
coordinates is `u a - 1`, for the block `a` of `A`. -/
private theorem submatrix_mul_sub_one_eq [DecidableEq X] {σ : X → n} (hσ : Function.Injective σ)
    {K : Matrix n n ℂ} {u : Matrix X X ℂ} (hKu : K - 1 =
      (1 : Matrix n n ℂ).submatrix id σ * (u - 1) * ((1 : Matrix n n ℂ).submatrix id σ)ᴴ)
    (A : Matrix n n ℂ) : (K * A - 1).submatrix σ σ = u * A.submatrix σ σ - 1 := by
  rw [sub_eq_iff_eq_add.1 hKu]
  ext x y
  simp [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply, sub_mul,
    hσ.eq_iff, Finset.sum_sub_distrib]

end Copy

/-! ### Laplace data -/

namespace IsLaplaceDatum

variable {n m X S : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Group S]
  [Fintype X] [DecidableEq X] {ε : n → ℤˣ} {η : m → ℤˣ} {l : n → ℤ} {k : m → ℤ}
  {j : S →* unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) ×
    unitaryGroupOf (diagonal fun i ↦ ((η i : ℤ) : ℂ))}
  {τ : X ↪ m} {B : ℝ} {M : ℕ} {e : X ⊕ Fin M ≃ n} {φ : S →* Multiplicative ℂ}

/-- **Rows off `X`.** For `(g, g') = j s` with noncompact parts `y`, `y'`, the rows of `g - 1` off
`X` have squared norm at most `6 (‖y‖² + ‖y'‖²)`. The weights of `l` are at most `-B` in these rows,
and the real part of the phase, a difference of weighted traces, is zero. -/
theorem frobenius_norm_subOnePair_rows_sq_le (h : IsLaplaceDatum ε l η k j τ B e φ) (hB : 1 ≤ B)
    (s : S) : ‖(subOnePair j s).1.submatrix (e ∘ .inr) id‖ ^ 2 ≤
      6 * (‖noncompactPart ε ((j s).1 : GL n ℂ).val‖ ^ 2 +
        ‖noncompactPart η ((j s).2 : GL m ℂ).val‖ ^ 2) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  -- the indicator function of the rows off `X`
  let v : n → ℝ := fun i ↦ (e.symm i).elim 0 1
  have h_rows : ‖diagonal (fun i ↦ (RCLike.ofReal (v i) : ℂ)) * (((j s).1 : GL n ℂ).val - 1)‖ ^ 2 =
      ‖(subOnePair j s).1.submatrix (e ∘ .inr) id‖ ^ 2 := by
    simp [frobenius_norm_sq_eq_sum_norm_sq, diagonal_mul, ← e.sum_comp, v, mul_pow]
  -- the weighted bounds for `g` with the weights `-l` and for `g'` with the weights of `k`
  have h_fst := mul_frobenius_norm_diagonal_mul_sub_one_sq_add_two_mul_re_trace_le ε
    (mem_unitaryGroupOf_iff.1 (j s).1.property) B (3 * B) v (fun i ↦ -(lowestKType ε l i : ℝ))
    (fun i _ ↦ by
      obtain ⟨x | a, rfl⟩ := e.surjective i
      · simp [v, h.weight_inl]
      · have := (h.weight_inr_mem_Icc a).2
        simp only [v, e.symm_apply_apply, Sum.elim_inr, Pi.one_apply, one_pow, mul_one]
        linarith)
    (fun i _ _ ↦ by
      obtain ⟨x | a, rfl⟩ := e.surjective i
      · simp [h.weight_inl, hB₀.le]
      · linarith [(h.weight_inr_mem_Icc a).1])
  have h_snd := mul_frobenius_norm_diagonal_mul_sub_one_sq_add_two_mul_re_trace_le η
    (mem_unitaryGroupOf_iff.1 (j s).2.property) 0 (3 * B) 0 (fun i ↦ (lowestKType η k i : ℝ))
    (fun i _ ↦ by simpa using (h.weight_nonneg_and_le i i).1)
    (fun i i' hii' ↦ (h.weight_nonneg_and_le i i').2 fun h_eq ↦ hii' (by simp [h_eq]))
  -- the two weighted traces differ by the phase, which is imaginary
  have h_phase := h.re_phase_eq_zero s
  rw [← h.phase_eq s, phaseDiff_eq_trace, Complex.sub_re] at h_phase
  have h_neg : RCLike.re (diagonal (fun i ↦ (RCLike.ofReal (-(lowestKType ε l i : ℝ)) : ℂ)) *
      (((j s).1 : GL n ℂ).val - 1)).trace =
        -(diagonal (fun i ↦ (lowestKType ε l i : ℂ)) * (((j s).1 : GL n ℂ).val - 1)).trace.re := by
    simp [trace, diagonal_mul]
  rw [h_rows, h_neg] at h_fst
  simp only [RCLike.ofReal_intCast, RCLike.re_eq_complex_re, zero_mul, zero_add] at h_snd
  simp only [subOnePair_fst, subOnePair_snd] at h_phase h_fst ⊢
  exact le_of_mul_le_mul_left (by linarith) hB₀

/-- For `g` in `U(ε)`, the noncompact parts of `g⁻¹` and of `g` have the same norm. -/
private theorem frobenius_norm_noncompactPart_inv (g : unitaryGroupOf
    (diagonal fun i ↦ ((ε i : ℤ) : ℂ))) :
    ‖noncompactPart ε ((g⁻¹ : unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ))) : GL n ℂ).val‖ =
      ‖noncompactPart ε (g : GL n ℂ).val‖ :=
  frobenius_norm_noncompactPart_eq_of_conjTranspose_mul_diagonal_mul_eq
    (mem_unitaryGroupOf_iff.1 g.property) (by simp)

/-- **Columns off `X`.** For `(g, g') = j s` with noncompact parts `y`, `y'`, the columns of `g - 1`
off `X` have squared norm at most `6 (‖y‖² + ‖y'‖²)`. They are, up to signs, the conjugates of the
rows of `g⁻¹ - 1`. -/
theorem frobenius_norm_subOnePair_cols_sq_le (h : IsLaplaceDatum ε l η k j τ B e φ) (hB : 1 ≤ B)
    (s : S) : ‖(subOnePair j s).1.submatrix id (e ∘ .inr)‖ ^ 2 ≤
      6 * (‖noncompactPart ε ((j s).1 : GL n ℂ).val‖ ^ 2 +
        ‖noncompactPart η ((j s).2 : GL m ℂ).val‖ ^ 2) := by
  let J : Matrix n n ℂ := diagonal fun i ↦ ((ε i : ℤ) : ℂ)
  have hJ : J * J = 1 := diagonal_intCast_units_mul_self ε
  have h_inv : (subOnePair j s⁻¹).1 = J * (subOnePair j s).1ᴴ * J := by
    have h₁ : J * (((j s).1⁻¹ : unitaryGroupOf J) : GL n ℂ).val = ((j s).1 : GL n ℂ).valᴴ * J :=
      mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf (j s).1.property
    rw [subOnePair_fst, subOnePair_fst, map_inv, Prod.fst_inv, conjTranspose_sub,
      conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ← h₁,
      ← Matrix.mul_assoc, hJ, Matrix.one_mul, Matrix.mul_one, hJ]
  have h_norm : ‖(subOnePair j s⁻¹).1.submatrix (e ∘ .inr) id‖ =
      ‖(subOnePair j s).1.submatrix id (e ∘ .inr)‖ := by
    rw [← frobenius_norm_conjTranspose ((subOnePair j s).1.submatrix id (e ∘ .inr)), h_inv,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_sum_norm_sq,
      frobenius_norm_sq_eq_sum_norm_sq]
    have h_sign (i : n) : ‖((ε i : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simp only [J, submatrix_apply, mul_diagonal, diagonal_mul, norm_mul, h_sign, one_mul, mul_one,
      conjTranspose_apply]
  have h_le := h.frobenius_norm_subOnePair_rows_sq_le hB s⁻¹
  rwa [h_norm, map_inv, Prod.fst_inv, Prod.snd_inv, frobenius_norm_noncompactPart_inv,
    frobenius_norm_noncompactPart_inv] at h_le

/-- For `(g, g') = j s` with noncompact parts `y`, `y'`, one has
`‖g' - 1‖² = ‖g - 1‖² - 2 ‖y‖² + 2 ‖y'‖²`, because `g - 1` and `g' - 1` have the same trace. -/
theorem frobenius_norm_subOnePair_snd_sq (h : IsLaplaceDatum ε l η k j τ B e φ) (s : S) :
    ‖(subOnePair j s).2‖ ^ 2 = ‖(subOnePair j s).1‖ ^ 2 -
      2 * ‖noncompactPart ε ((j s).1 : GL n ℂ).val‖ ^ 2 +
        2 * ‖noncompactPart η ((j s).2 : GL m ℂ).val‖ ^ 2 := by
  have h_fst := frobenius_norm_sub_one_sq_of_conjTranspose_mul_mul_eq ε
    (mem_unitaryGroupOf_iff.1 (j s).1.property)
  have h_snd := frobenius_norm_sub_one_sq_of_conjTranspose_mul_mul_eq η
    (mem_unitaryGroupOf_iff.1 (j s).2.property)
  have h_tr := congrArg RCLike.re (h.trace_eq s)
  rw [subOnePair_fst, subOnePair_snd] at h_tr ⊢
  linarith

/-- If the noncompact parts at `t` satisfy `‖y‖² + ‖y'‖² ≤ r²` and the block of `g - 1` on `X` has
norm at most `r`, then both components of `j t - 1` have norm at most `4 r`. -/
private theorem frobenius_norm_subOnePair_le (h : IsLaplaceDatum ε l η k j τ B e φ) (hB : 1 ≤ B)
    {r : ℝ} (hr : 0 ≤ r) {t : S} (ht : ‖noncompactPart ε ((j t).1 : GL n ℂ).val‖ ^ 2 +
      ‖noncompactPart η ((j t).2 : GL m ℂ).val‖ ^ 2 ≤ r ^ 2)
    (h_block : ‖(subOnePair j t).1.submatrix (e ∘ .inl) (e ∘ .inl)‖ ≤ r) :
    ‖(subOnePair j t).1‖ ≤ 4 * r ∧ ‖(subOnePair j t).2‖ ≤ 4 * r := by
  -- the rows and the columns off `X` contribute `6 r²` each, the block on `X` contributes `r²`
  have h_fst : ‖(subOnePair j t).1‖ ^ 2 ≤ 13 * r ^ 2 := by
    have h_sq := pow_le_pow_left₀ (norm_nonneg _) h_block 2
    linarith [frobenius_norm_sq_le_rows_add_cols_add_block e (subOnePair j t).1,
      h.frobenius_norm_subOnePair_rows_sq_le hB t, h.frobenius_norm_subOnePair_cols_sq_le hB t]
  have h_snd : ‖(subOnePair j t).2‖ ^ 2 ≤ 15 * r ^ 2 := by
    linarith [h.frobenius_norm_subOnePair_snd_sq t,
      sq_nonneg ‖noncompactPart ε ((j t).1 : GL n ℂ).val‖]
  constructor <;> refine le_of_sq_le_sq ?_ (by positivity) <;> nlinarith [sq_nonneg r]

/-- **Localization.** Let `1 ≤ B` and `0 ≤ r ≤ 1 / 6`, and let the noncompact parts `y`, `y'` of the
components of `j s` satisfy `‖y‖² + ‖y'‖² ≤ r²`. There are a unitary `u` on `ℂ^X` and an element
`s₀` of phase `0` over the diagonal copy of `u`, such that both components of `j (s₀ s) - 1` have
Frobenius norm at most `4 r`. -/
theorem exists_norm_subOnePair_mul_le (h : IsLaplaceDatum ε l η k j τ B e φ) (hB : 1 ≤ B) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 6⁻¹) {s : S} (hs : ‖noncompactPart ε ((j s).1 : GL n ℂ).val‖ ^ 2 +
      ‖noncompactPart η ((j s).2 : GL m ℂ).val‖ ^ 2 ≤ r ^ 2) :
    ∃ u ∈ unitaryGroup X ℂ, ∃ s₀ : S,
      subOnePair j s₀ =
        ((1 : Matrix n n ℂ).submatrix id (e ∘ Sum.inl) * (u - 1) *
            ((1 : Matrix n n ℂ).submatrix id (e ∘ Sum.inl))ᴴ,
          (1 : Matrix m m ℂ).submatrix id ⇑τ * (u - 1) *
            ((1 : Matrix m m ℂ).submatrix id ⇑τ)ᴴ) ∧
      (φ s₀).toAdd = 0 ∧ ‖(subOnePair j (s₀ * s)).1‖ ≤ 4 * r ∧
      ‖(subOnePair j (s₀ * s)).2‖ ≤ 4 * r := by
  have h_inl : Function.Injective (e ∘ Sum.inl) := e.injective.comp Sum.inl_injective
  -- the block `a` of `g` on `X` is nearly unitary
  set a : Matrix X X ℂ := ((j s).1 : GL n ℂ).val.submatrix (e ∘ .inl) (e ∘ .inl)
  have h_gram : ‖aᴴ * a - 1‖ ≤ r := by
    have h_off : ((j s).1 : GL n ℂ).val.submatrix (e ∘ .inr) (e ∘ .inl) =
        ((subOnePair j s).1.submatrix (e ∘ .inr) id).submatrix id (e ∘ .inl) := by
      ext; simp
    calc ‖aᴴ * a - 1‖
        ≤ ‖((j s).1 : GL n ℂ).val.submatrix (e ∘ .inr) (e ∘ .inl)‖ ^ 2 :=
          frobenius_norm_block_gram_sub_one_le (mem_unitaryGroupOf_iff.1 (j s).1.property) e
            h.sign_inl
      _ ≤ ‖(subOnePair j s).1.submatrix (e ∘ .inr) id‖ ^ 2 := by
          rw [h_off]
          gcongr
          exact frobenius_norm_submatrix_le _ Function.injective_id h_inl
      _ ≤ 6 * r ^ 2 := (h.frobenius_norm_subOnePair_rows_sq_le hB s).trans (by gcongr)
      _ ≤ r := by nlinarith
  obtain ⟨w, h_near⟩ := exists_norm_star_mul_sub_one_le h_gram (hr'.trans_lt (by norm_num))
  -- multiplication by the copy of `w⁻¹` changes neither noncompact part in norm
  obtain ⟨s₀, hs₀, hφ⟩ := h.exists_subOnePair_eq_and_phase_eq_zero (star w.val)
    (Unitary.star_mem w.property)
  have hs₀_fst := congrArg Prod.fst hs₀
  have hs₀_snd := congrArg Prod.snd hs₀
  rw [subOnePair_fst] at hs₀_fst
  rw [subOnePair_snd] at hs₀_snd
  refine ⟨star w.val, Unitary.star_mem w.property, s₀, hs₀, hφ,
    h.frobenius_norm_subOnePair_le hB hr ?_ ?_⟩
  · rw [map_mul, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul,
      Units.val_mul, frobenius_norm_noncompactPart_mul_of_sub_one_eq
        (mem_unitaryGroupOf_iff.1 (j s₀).1.property) h.sign_inl hs₀_fst,
      frobenius_norm_noncompactPart_mul_of_sub_one_eq (mem_unitaryGroupOf_iff.1 (j s₀).2.property)
        (fun x ↦ (h.sign_weight_right x).1) hs₀_snd]
    exact hs
  · rw [subOnePair_fst, map_mul, Prod.fst_mul, Subgroup.coe_mul, Units.val_mul,
      submatrix_mul_sub_one_eq h_inl hs₀_fst]
    exact h_near

/-- Let `1 ≤ B` and `0 ≤ r ≤ 1 / 6`, and let the noncompact parts `y`, `y'` of the components of
`j s` satisfy `‖y‖² + ‖y'‖² ≤ r²`. Some `t` has the same phase as `s`, and both components of
`j t - 1` have Frobenius norm at most `4 r`. -/
theorem exists_phase_eq_and_norm_subOnePair_le (h : IsLaplaceDatum ε l η k j τ B e φ) (hB : 1 ≤ B)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 6⁻¹) {s : S}
    (hs : ‖noncompactPart ε ((j s).1 : GL n ℂ).val‖ ^ 2 +
      ‖noncompactPart η ((j s).2 : GL m ℂ).val‖ ^ 2 ≤ r ^ 2) :
    ∃ t : S, φ t = φ s ∧ ‖(subOnePair j t).1‖ ≤ 4 * r ∧ ‖(subOnePair j t).2‖ ≤ 4 * r := by
  obtain ⟨-, -, s₀, -, hφ, h_le⟩ := h.exists_norm_subOnePair_mul_le hB hr hr' hs
  exact ⟨s₀ * s, by rw [map_mul, toAdd_eq_zero.1 hφ, one_mul], h_le⟩

end IsLaplaceDatum

end TauCeti.DiscreteSeries
