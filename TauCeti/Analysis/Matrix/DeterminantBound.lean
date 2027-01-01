/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
public import TauCeti.LinearAlgebra.Matrix.Minor
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Factorial determinant bounds for norms and logarithms

For a square matrix `A` of size `n` whose row `i` is bounded entrywise by `b i`,
`Matrix.abv_det_le_factorial_prod` bounds `abv A.det` by `n! · ∏ i, b i` for every absolute value
`abv`. This file records the forms of that bound used for interpolation determinants:

* the norm form over a seminormed commutative ring with `‖1‖ = 1`, such as `ℂ`; for a matrix over a
  number field after a complex embedding `σ`, apply it to `σ.mapMatrix A` and use `σ.map_det`;
* the logarithmic form for a real-valued absolute value and a nonzero determinant.

In the logarithmic form every `b i` is positive: a nonzero determinant has no zero row, so each
row has an entry of positive absolute value.

## Main results

* `Matrix.norm_det_le_factorial_prod`: `‖A.det‖ ≤ n! · ∏ i, b i` when `‖A i j‖ ≤ b i`.
* `Matrix.norm_det_le_factorial_prod_of_nonempty`: the same for a nonempty index type over a
  seminormed commutative ring with no assumption on `‖1‖`.
* `Matrix.norm_det_le_factorial_mul_pow`: `‖A.det‖ ≤ n! · c ^ n` when `‖A i j‖ ≤ c`; for a
  nonempty index type it needs no `‖1‖ = 1` (`Matrix.norm_det_le_factorial_mul_pow_of_nonempty`).
* `Matrix.norm_adjugate_apply_le`: the entries of the adjugate of a matrix of size `k + 1` with
  entries of norm at most `c` have norm at most `k! · c ^ k`.
* `Matrix.log_abv_det_le`: `log (abv A.det) ≤ log n! + ∑ i, log (b i)` when `A.det ≠ 0`.
* `Matrix.norm_det_le_prod_sum_norm_of_nonempty`: Hadamard's `ℓ¹` row bound
  `‖A.det‖ ≤ ∏ i, ∑ j, ‖A i j‖` for a nonempty index type, with no assumption on `‖1‖`.
* `ContinuousLinearMap.det_ne_zero_and_norm_inv_det_le_of_norm_le_mul_norm`: a continuous
  linear endomorphism `L` of `Fin n → 𝕜` with `‖v‖ ≤ Λ * ‖L v‖` is invertible, and
  `‖(det L)⁻¹‖ ≤ n! * Λ ^ n`, by the norm form applied to the matrix of `L⁻¹`.

## References

* M. Waldschmidt, *Diophantine approximation on linear algebraic groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, Lemma 2.8, p. 43.
-/

public section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Factorial determinant bound for a nonempty index type.** Over a seminormed commutative ring,
with no assumption on `‖1‖`, if the index type is nonempty and row `i` of `A` is bounded entrywise
in norm by `b i`, then `‖A.det‖ ≤ n! · ∏ i, b i`, where `n` is the size of the matrix. -/
theorem norm_det_le_factorial_prod_of_nonempty {R : Type*} [SeminormedCommRing R] [Nonempty n]
    (A : Matrix n n R) {b : n → ℝ} (hA : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ (Fintype.card n).factorial * ∏ i, b i := by
  -- Each of the `n!` Leibniz terms takes one entry from every row.
  have hterm (σ : Equiv.Perm n) : ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ ∏ i, b i := by
    rw [norm_units_zsmul]
    calc ‖∏ i, A (σ i) i‖ ≤ ∏ i, ‖A (σ i) i‖ :=
          Finset.norm_prod_le' _ univ_nonempty _
      _ ≤ ∏ i, b (σ i) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hA _ _
      _ = ∏ i, b i := Equiv.prod_comp σ b
  rw [det_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun σ _ ↦ hterm σ).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- **Factorial determinant bound, norm form.** Over a seminormed commutative ring with `‖1‖ = 1`,
such as `ℂ`, if row `i` of `A` is bounded entrywise in norm by `b i`, then
`‖A.det‖ ≤ n! · ∏ i, b i`, where `n` is the size of the matrix. The norm need only be
submultiplicative. -/
theorem norm_det_le_factorial_prod {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    (A : Matrix n n R) {b : n → ℝ} (hA : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ (Fintype.card n).factorial * ∏ i, b i := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  exact norm_det_le_factorial_prod_of_nonempty A hA

/-- **Factorial determinant bound for a nonempty index type and a constant bound.** Over a
seminormed commutative ring, with no assumption on `‖1‖`, if the index type is nonempty and every
entry of `A` has norm at most `c`, then `‖A.det‖ ≤ n! · c ^ n`, where `n` is the size of the
matrix. -/
theorem norm_det_le_factorial_mul_pow_of_nonempty {R : Type*} [SeminormedCommRing R] [Nonempty n]
    {A : Matrix n n R} {c : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ (Fintype.card n).factorial * c ^ Fintype.card n := by
  simpa [prod_const, card_univ] using norm_det_le_factorial_prod_of_nonempty A (b := fun _ ↦ c) hA

/-- **Factorial determinant bound for a constant bound.** Over a seminormed commutative ring with
`‖1‖ = 1`, if every entry of `A` has norm at most `c`, then `‖A.det‖ ≤ n! · c ^ n`, where `n` is
the size of the matrix. -/
theorem norm_det_le_factorial_mul_pow {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    {A : Matrix n n R} {c : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ (Fintype.card n).factorial * c ^ Fintype.card n := by
  simpa [prod_const, card_univ] using norm_det_le_factorial_prod A (b := fun _ ↦ c) hA

/-- **Entrywise bound for the adjugate.** Over a seminormed commutative ring with `‖1‖ = 1`, if
every entry of a matrix `A` of size `k + 1` has norm at most `c`, then every entry of its adjugate
has norm at most `k! · c ^ k`. -/
theorem norm_adjugate_apply_le {R : Type*} [SeminormedCommRing R] [NormOneClass R] {k : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) R} {c : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ c)
    (i j : Fin (k + 1)) : ‖A.adjugate i j‖ ≤ k.factorial * c ^ k := by
  have h := norm_det_le_factorial_mul_pow (A := A.submatrix j.succAbove i.succAbove)
    fun _ _ ↦ hA _ _
  rw [adjugate_fin_succ_eq_det_submatrix]
  -- The sign `(-1) ^ (j + i)` is `1` or `-1`.
  rcases neg_one_pow_eq_or R (j + i : ℕ) with hs | hs <;> simpa [hs] using h

/-- **Factorial determinant bound, logarithmic form.** For a real-valued absolute value `abv`, if
row `i` of `A` is bounded entrywise in `abv` by `b i` and `A.det ≠ 0`, then
`log (abv A.det) ≤ log n! + ∑ i, log (b i)`, where `n` is the size of the matrix. Every `b i` is
then positive, since a nonzero determinant has no zero row. -/
theorem log_abv_det_le {R : Type*} [CommRing R] (A : Matrix n n R) (abv : AbsoluteValue R ℝ)
    {b : n → ℝ} (hA : ∀ i j, abv (A i j) ≤ b i) (hdet : A.det ≠ 0) :
    Real.log (abv A.det) ≤ Real.log (Fintype.card n).factorial + ∑ i, Real.log (b i) := by
  have hb : ∀ i, 0 < b i := by
    intro i
    by_contra! h
    exact hdet (det_eq_zero_of_row_eq_zero i fun j ↦
      abv.eq_zero.mp (le_antisymm ((hA i j).trans h) (abv.nonneg _)))
  rw [← Real.log_prod fun i _ ↦ (hb i).ne', ← Real.log_mul (by positivity)
    (prod_pos fun i _ ↦ hb i).ne']
  exact Real.log_le_log (abv.pos hdet) (abv_det_le_factorial_prod A abv hA)

/-- **Hadamard's bound, `ℓ¹` row form, for a submultiplicative norm.** Over a seminormed
commutative ring, with no assumption on `‖1‖`, if the index type is nonempty, then the norm of a
determinant is at most the product of the `ℓ¹` norms of the rows. For an absolute value this is
`Matrix.abv_det_le_prod_sum_abv`, which needs no nonemptiness. -/
theorem norm_det_le_prod_sum_norm_of_nonempty {R : Type*} [SeminormedCommRing R] [Nonempty n]
    (A : Matrix n n R) : ‖A.det‖ ≤ ∏ i, ∑ j, ‖A i j‖ := by
  rw [← det_transpose, det_apply]
  calc ‖∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, Aᵀ (σ i) i‖
        ≤ ∑ σ : Equiv.Perm n, ∏ i, ‖A i (σ i)‖ :=
        (norm_sum_le _ _).trans <| sum_le_sum fun σ _ ↦ by
          simpa only [norm_units_zsmul, transpose_apply] using
            Finset.norm_prod_le' _ univ_nonempty fun i ↦ Aᵀ (σ i) i
    _ ≤ ∑ f : n → n, ∏ i, ‖A i (f i)‖ :=
        sum_le_sum_of_injOn (⇑) DFunLike.coe_injective.injOn (subset_univ _)
          (fun _ _ ↦ le_rfl) fun _ _ _ ↦ prod_nonneg fun _ _ ↦ norm_nonneg _
    _ = ∏ i, ∑ j, ‖A i j‖ := (Fintype.prod_sum fun i j ↦ ‖A i j‖).symm

/-- **Hadamard's bound for principal minors.** If the row sums of norms on the nonempty
submatrix indexed by `s` are bounded by `r`, the minor has norm at most `∏ i ∈ s, r i`. -/
theorem norm_principalMinor_le_prod_of_nonempty {ι R : Type*} [DecidableEq ι]
    [SeminormedCommRing R] (A : Matrix ι ι R)
    {r : ι → ℝ} {s : Finset ι}
    (hr : ∀ i ∈ s, ∑ j ∈ s, ‖A i j‖ ≤ r i)
    (hs : s.Nonempty) : ‖A.principalMinor s‖ ≤ ∏ i ∈ s, r i := by
  have : Nonempty s := hs.to_subtype
  rw [principalMinor_def]
  refine (norm_det_le_prod_sum_norm_of_nonempty _).trans ?_
  rw [← prod_coe_sort s r]
  refine prod_le_prod₀ (fun i _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  simp only [submatrix_apply]
  rw [sum_coe_sort s fun j ↦ ‖A i j‖]
  exact hr i i.property

end Matrix

namespace ContinuousLinearMap

/-- **A lower bound makes the determinant invertible, with a factorial bound.** If a continuous
linear endomorphism `L` of `Fin n → 𝕜` satisfies `‖v‖ ≤ Λ * ‖L v‖`, then `det L ≠ 0` and
`‖(det L)⁻¹‖ ≤ n! * Λ ^ n`: the entries of the matrix of `L⁻¹` are bounded by `Λ`. -/
theorem det_ne_zero_and_norm_inv_det_le_of_norm_le_mul_norm {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}
    (L : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) {Λ : ℝ} (hlower : ∀ v, ‖v‖ ≤ Λ * ‖L v‖) :
    LinearMap.det L.toLinearMap ≠ 0 ∧ ‖(LinearMap.det L.toLinearMap)⁻¹‖ ≤ n.factorial * Λ ^ n := by
  -- The lower bound makes `L` injective, hence a linear automorphism `e`.
  have hinj : Function.Injective L.toLinearMap := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.2 fun v (hv : L v = 0) ↦ by simpa [hv] using hlower v)
  let e := LinearEquiv.ofInjectiveEndo L.toLinearMap hinj
  have he (v : Fin n → 𝕜) : ‖e.symm v‖ ≤ Λ * ‖v‖ := by
    simpa [show L (e.symm v) = v from e.apply_symm_apply v] using hlower (e.symm v)
  -- The entries of the matrix of `e⁻¹` are bounded by `Λ`, which bounds `det e⁻¹`.
  have hb (i j : Fin n) : ‖LinearMap.toMatrix' e.symm.toLinearMap i j‖ ≤ Λ := by
    rw [LinearMap.toMatrix'_apply]
    exact (norm_le_pi_norm _ _).trans (by simpa [Pi.norm_single] using he (Pi.single j 1))
  have hdet := Matrix.norm_det_le_factorial_prod _ hb
  rw [LinearMap.det_toMatrix'] at hdet
  -- `det e⁻¹` is the inverse of `det L`, since `e` is `L` as a linear map.
  have hmul : LinearMap.det L.toLinearMap * LinearMap.det e.symm.toLinearMap = 1 :=
    e.det_mul_det_symm
  have hne : LinearMap.det L.toLinearMap ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hsymm : LinearMap.det e.symm.toLinearMap = (LinearMap.det L.toLinearMap)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  exact ⟨hne, by simpa [hsymm] using hdet⟩

end ContinuousLinearMap
