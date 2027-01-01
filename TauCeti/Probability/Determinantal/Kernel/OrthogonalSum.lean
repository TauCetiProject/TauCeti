/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Kernel.Fredholm
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.LinearAlgebra.Matrix.Determinant.Perturbation
import TauCeti.LinearAlgebra.Matrix.Determinant.Reindex
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The Fredholm determinant of a sum of orthogonal kernels

If two bounded kernels `K` and `L` on a finite measure space satisfy `∫ K(x, z) L(z, y) dμ(z) = 0`,
then `I - K - L = (I - K) (I - L)` for the integral operators, and the Fredholm determinant of
the sum is the product `det(I - K - L) = det(I - K) det(I - L)`. This file proves it for Fredholm's
series. Only one of the two compositions has to vanish.

Expand the determinant `det [K(xᵢ, xⱼ) + L(xᵢ, xⱼ)]` over the set `T` of the rows taken from `K`.
In the term of a permutation that does not preserve `T`, some factor `K(xᵢ, xⱼ)` with `i ∈ T` and
`j ∉ T` is followed by `L(xⱼ, xₖ)`, and the integral over `xⱼ` vanishes. What is left is the
determinant of a block triangular matrix, and the series becomes a Cauchy product.

## Main results

* `Measurable.integral_det_submatrix_add`: the integrated kernel determinants of `K + L`.
* `Measurable.fredholmDet_add`: the Fredholm determinant of `K + L`.

## References

* B. Simon, *Trace Ideals and Their Applications*, 2nd ed., Mathematical Surveys and Monographs 120,
  AMS, 2005, Chapter 3 (multiplicativity of the Fredholm determinant).
-/

public section

open MeasureTheory Finset Function

namespace TauCeti

variable {S 𝕜 ι : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
  {K L : S → S → 𝕜} {s : Set S} {c : ℝ} [Fintype ι] [DecidableEq ι]

/-- The products of kernel values in the expansion of a kernel determinant whose rows in `T` are
those of `K` and whose other rows are those of `L` are integrable. -/
private theorem integrable_prod_ite (hKm : Measurable (uncurry K)) (hLm : Measurable (uncurry L))
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (hL : ∀ x ∈ s, ∀ y ∈ s, ‖L x y‖ ≤ c)
    (T : Finset ι) (σ : Equiv.Perm ι) :
    Integrable (fun x : ι → S ↦ ∏ i, (if i ∈ T then K else L) (x i) (x (σ i)))
      (Measure.pi fun _ ↦ μ) := by
  refine Integrable.of_bound (C := ∏ _i : ι, c) (Measurable.aestronglyMeasurable ?_) ?_
  · refine Finset.measurable_fun_prod _ fun i _ ↦ ?_
    have hx : Measurable fun x : ι → S ↦ (x i, x (σ i)) := by fun_prop
    by_cases hi : i ∈ T
    · simpa only [hi, ite_true, comp_def, uncurry_apply_pair] using hKm.comp hx
    · simpa only [hi, ite_false, comp_def, uncurry_apply_pair] using hLm.comp hx
  · filter_upwards [Measure.ae_pi_of_ae (μ := fun _ : ι ↦ μ) fun _ ↦ hs] with x hx
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    by_cases hi : i ∈ T
    · simpa only [hi, ite_true] using hK _ (hx i) _ (hx (σ i))
    · simpa only [hi, ite_false] using hL _ (hx i) _ (hx (σ i))

/-- If a permutation maps a point `i` of `T` out of `T`, then the product of the values of `K`,
in the rows of `T`, and of `L`, in the other rows, has integral zero. -/
private theorem integral_prod_ite_eq_zero (hKm : Measurable (uncurry K))
    (hLm : Measurable (uncurry L)) (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c)
    (hL : ∀ x ∈ s, ∀ y ∈ s, ‖L x y‖ ≤ c)
    (h0 : ∀ x ∈ s, ∀ y ∈ s, ∫ z, K x z * L z y ∂μ = 0) {T : Finset ι} {σ : Equiv.Perm ι} {i : ι}
    (hi : i ∈ T) (hσ : σ i ∉ T) :
    ∫ x : ι → S, ∏ k, (if k ∈ T then K else L) (x k) (x (σ k)) ∂(Measure.pi fun _ ↦ μ) = 0 := by
  set j := σ i with hj
  have hji : j ≠ i := fun h ↦ hσ (h ▸ hi)
  have hjj : σ j ≠ j := fun h ↦ hji (σ.injective (h.trans hj))
  have hint := integrable_prod_ite hKm hLm hs hK hL T σ
  -- Integrating over the coordinate `j` alone already gives zero.
  have hin : ∀ᵐ y ∂(Measure.pi fun _ : ι ↦ μ),
      ∫ a, ∏ k, (if k ∈ T then K else L) (update y j a k) (update y j a (σ k)) ∂μ = 0 := by
    filter_upwards [Measure.ae_pi_of_ae (μ := fun _ : ι ↦ μ) fun _ ↦ hs] with y hy
    have hprod (a : S) : ∏ k, (if k ∈ T then K else L) (update y j a k) (update y j a (σ k)) =
        K (y i) a * L a (y (σ j)) *
          ∏ k ∈ (univ.erase i).erase j, (if k ∈ T then K else L) (y k) (y (σ k)) := by
      rw [← mul_prod_erase univ _ (mem_univ i),
        ← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hji, mem_univ j⟩), ← mul_assoc]
      congr 1
      · simp [hi, hσ, ← hj, hji.symm, hjj]
      · refine prod_congr rfl fun k hk ↦ ?_
        obtain ⟨hkj, hki⟩ : k ≠ j ∧ k ≠ i := by simpa using hk
        rw [update_of_ne hkj, update_of_ne fun h ↦ hki (σ.injective (h.trans hj))]
    simp only [hprod]
    rw [integral_mul_const, h0 _ (hy i) _ (hy _), zero_mul]
  have h := integral_integral_update_pi_swap (fun _ : ι ↦ μ) j hint
  rw [integral_integral_swap (f := fun a y ↦ ∏ k, (if k ∈ T then K else L) (update y j a k)
    (update y j a (σ k))) (integrable_comp_update_prod (fun _ : ι ↦ μ) j hint).swap,
    integral_congr_ae hin, integral_zero] at h
  rcases smul_eq_zero.1 h.symm with h | h
  · -- If `μ = 0`, then so is the product measure.
    have hμ : μ = 0 := Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 h)
    simp [Measure.pi_eq_zero_of_eq_zero (μ := fun _ : ι ↦ μ) (k := i) hμ]
  · exact h

omit [MeasurableSpace S] in
/-- Cutting off the entries of `K` outside `T` gives a block triangular matrix, whose determinant is
the product of those of the two blocks. -/
private theorem det_ite_eq_mul {R : Type*} [CommRing R] (K L : S → S → R) (T : Finset ι)
    (x : ι → S) :
    (Matrix.of fun i j ↦
        if i ∈ T ∧ j ∉ T then 0 else (if i ∈ T then K else L) (x i) (x j)).det =
      ((Matrix.of K).submatrix (fun i : {i // i ∈ T} ↦ x i) fun i : {i // i ∈ T} ↦ x i).det *
        ((Matrix.of L).submatrix (fun i : {i // i ∉ T} ↦ x i) fun i : {i // i ∉ T} ↦ x i).det := by
  rw [Matrix.twoBlockTriangular_det' _ (· ∈ T) fun i hi j hj ↦ by simp [hi, hj]]
  congr 1
  · -- `convert`, because the two determinants have different instances of `Fintype {i // i ∈ T}`.
    convert rfl using 2
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, i.property, j.property, not_true_eq_false,
      and_false, ite_false, ite_true]
  · congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, i.property, false_and, ite_false]

/-- The entries of `K` outside `T` do not contribute to the integral of the determinant whose rows
in `T` are those of `K` and whose other rows are those of `L`. -/
private theorem integral_det_ite_eq_integral_mul (hKm : Measurable (uncurry K))
    (hLm : Measurable (uncurry L)) (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c)
    (hL : ∀ x ∈ s, ∀ y ∈ s, ‖L x y‖ ≤ c)
    (h0 : ∀ x ∈ s, ∀ y ∈ s, ∫ z, K x z * L z y ∂μ = 0) (T : Finset ι) :
    ∫ x : ι → S, (Matrix.of fun i j ↦ (if i ∈ T then K else L) (x i) (x j)).det
        ∂(Measure.pi fun _ ↦ μ) =
      ∫ x : ι → S,
        ((Matrix.of K).submatrix (fun i : {i // i ∈ T} ↦ x i) fun i : {i // i ∈ T} ↦ x i).det *
          ((Matrix.of L).submatrix (fun i : {i // i ∉ T} ↦ x i) fun i : {i // i ∉ T} ↦ x i).det
        ∂(Measure.pi fun _ ↦ μ) := by
  simp only [← det_ite_eq_mul]
  let M (x : ι → S) (i j : ι) : 𝕜 :=
    if i ∈ T ∧ j ∉ T then 0 else (if i ∈ T then K else L) (x i) (x j)
  have hint (σ : Equiv.Perm ι) :=
    (integrable_prod_ite hKm hLm hs hK hL T σ).const_mul ((σ.sign : ℤ) : 𝕜)
  have hterm (σ : Equiv.Perm ι) :
      (∀ x : ι → S, ∏ i, M x i (σ i) = ∏ i, (if i ∈ T then K else L) (x i) (x (σ i))) ∨
        (∀ x : ι → S, ∏ i, M x i (σ i) = 0) ∧
          ∫ x : ι → S, ∏ i, (if i ∈ T then K else L) (x i) (x (σ i))
            ∂(Measure.pi fun _ ↦ μ) = 0 := by
    by_cases hσ : ∀ i ∈ T, σ i ∈ T
    · exact .inl fun x ↦ prod_congr rfl fun i _ ↦ ite_eq_right fun h ↦ h.2 (hσ i h.1)
    · push Not at hσ
      obtain ⟨i, hi, hσi⟩ := hσ
      exact .inr ⟨fun x ↦ prod_eq_zero (mem_univ i) (by simp [M, hi, hσi]),
        integral_prod_ite_eq_zero hKm hLm hs hK hL h0 hi hσi⟩
  have hintM (σ : Equiv.Perm ι) : Integrable
      (fun x : ι → S ↦ ((σ.sign : ℤ) : 𝕜) * ∏ i, M x i (σ i)) (Measure.pi fun _ ↦ μ) := by
    rcases hterm σ with h | h
    · simpa only [h] using hint σ
    · simp only [h.1, mul_zero, integrable_fun_zero]
  have hdet (A : Matrix ι ι 𝕜) :
      A.det = ∑ σ : Equiv.Perm ι, ((σ.sign : ℤ) : 𝕜) * ∏ i, A i (σ i) := by
    simpa using Matrix.det_submatrix_id_symm_eq_sum A (Equiv.refl ι)
  simp only [hdet, Matrix.of_apply]
  rw [integral_finsetSum _ fun σ _ ↦ hint σ, integral_finsetSum _ fun σ _ ↦ hintM σ]
  refine sum_congr rfl fun σ _ ↦ ?_
  rcases hterm σ with h | h
  · simp only [← h, M]
  · simp only [h.1, integral_const_mul, h.2, mul_zero, integral_zero]

/-- The determinant whose rows in `T` are those of `K` and whose other rows are those of `L`
integrates to the product of the integrated determinants of `K` and of `L`. -/
private theorem integral_det_ite (hKm : Measurable (uncurry K))
    (hLm : Measurable (uncurry L)) (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c)
    (hL : ∀ x ∈ s, ∀ y ∈ s, ‖L x y‖ ≤ c)
    (h0 : ∀ x ∈ s, ∀ y ∈ s, ∫ z, K x z * L z y ∂μ = 0) (T : Finset ι) {n : ℕ}
    (hn : Fintype.card {i // i ∉ T} = n) :
    ∫ x : ι → S, (Matrix.of fun i j ↦ (if i ∈ T then K else L) (x i) (x j)).det
        ∂(Measure.pi fun _ ↦ μ) =
      (∫ x : Fin #T → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)) *
        ∫ x : Fin n → S, ((Matrix.of L).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) := by
  have hT : Fintype.card {i // i ∈ T} = #T := by simp
  rw [integral_det_ite_eq_integral_mul hKm hLm hs hK hL h0,
    ← integral_det_submatrix_equiv (Fintype.equivFinOfCardEq hT),
    ← integral_det_submatrix_equiv (Fintype.equivFinOfCardEq hn), ← integral_prod_mul]
  -- The coordinates in `T` and the other ones are independent.
  have h := (measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ μ) (· ∈ T)).integral_comp'
    fun p ↦ ((Matrix.of K).submatrix p.1 p.1).det * ((Matrix.of L).submatrix p.2 p.2).det
  simp only [MeasurableEquiv.piEquivPiSubtypeProd_apply] at h
  -- `h` has another instance of `Fintype {i // i ∈ T}`.
  convert h

/-- **Integrated kernel determinants of a sum of orthogonal kernels.** Let the finite measure `μ` be
carried by a set `s` on which the measurable kernels `K` and `L` are bounded, and suppose
`∫ K(x, z) L(z, y) dμ(z) = 0` for `x, y ∈ s`. Then the integral of `det [(K + L)(xᵢ, xⱼ)]` over
`n`-tuples is the binomial convolution of those of `K` and of `L`. -/
theorem _root_.Measurable.integral_det_submatrix_add (hKm : Measurable (uncurry K))
    (hLm : Measurable (uncurry L)) (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c)
    (hL : ∀ x ∈ s, ∀ y ∈ s, ‖L x y‖ ≤ c)
    (h0 : ∀ x ∈ s, ∀ y ∈ s, ∫ z, K x z * L z y ∂μ = 0) (n : ℕ) :
    ∫ x : Fin n → S, ((Matrix.of (K + L)).submatrix x x).det ∂(Measure.pi fun _ ↦ μ) =
      ∑ k ∈ range (n + 1), n.choose k •
        ((∫ x : Fin k → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)) *
          ∫ x : Fin (n - k) → S, ((Matrix.of L).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)) := by
  have hexp (x : Fin n → S) : ((Matrix.of (K + L)).submatrix x x).det =
      ∑ T : Finset (Fin n), (Matrix.of fun i j ↦ (if i ∈ T then K else L) (x i) (x j)).det := by
    have h : (Matrix.of (K + L)).submatrix x x =
        (Matrix.of K).submatrix x x + (Matrix.of L).submatrix x x := by
      ext i j
      simp
    rw [h, Matrix.det_add_eq_sum]
    refine sum_congr rfl fun T _ ↦ congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp only [Matrix.of_apply, Matrix.submatrix_apply, ite_apply]
  have hint (T : Finset (Fin n)) : Integrable
      (fun x : Fin n → S ↦ (Matrix.of fun i j ↦ (if i ∈ T then K else L) (x i) (x j)).det)
      (Measure.pi fun _ ↦ μ) := by
    have hdet (A : Matrix (Fin n) (Fin n) 𝕜) :
        A.det = ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : 𝕜) * ∏ i, A i (σ i) := by
      simpa using Matrix.det_submatrix_id_symm_eq_sum A (Equiv.refl _)
    simp only [hdet, Matrix.of_apply]
    exact integrable_finsetSum _ fun σ _ ↦
      (integrable_prod_ite hKm hLm hs hK hL T σ).const_mul _
  simp only [hexp]
  rw [integral_finsetSum _ fun T _ ↦ hint T]
  have h := Finset.sum_powerset_apply_card (x := (univ : Finset (Fin n))) fun k ↦
    (∫ x : Fin k → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)) *
      ∫ x : Fin (n - k) → S, ((Matrix.of L).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  refine (sum_congr rfl fun T _ ↦ ?_).trans h
  exact integral_det_ite hKm hLm hs hK hL h0 T (by simp [Fintype.card_subtype_compl])

/-- **The Fredholm determinant of a sum of orthogonal kernels.** Let the finite measure `μ` be
carried by a set `s` on which the measurable kernels `K` and `L` are bounded. If
`∫ K(x, z) L(z, y) dμ(z) = 0` for `x, y ∈ s`, then `det(I - K - L) = det(I - K) det(I - L)`. -/
theorem _root_.Measurable.fredholmDet_add (hKm : Measurable (uncurry K))
    (hLm : Measurable (uncurry L)) (hs : ∀ᵐ x ∂μ, x ∈ s) (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c)
    (hL : ∀ x ∈ s, ∀ y ∈ s, ‖L x y‖ ≤ c)
    (h0 : ∀ x ∈ s, ∀ y ∈ s, ∫ z, K x z * L z y ∂μ = 0) :
    fredholmDet (K + L) μ = fredholmDet K μ * fredholmDet L μ := by
  rw [fredholmDet_def K, fredholmDet_def L, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (hasSum_fredholmDet hs hK).summable.norm (hasSum_fredholmDet hs hL).summable.norm,
    fredholmDet_def]
  refine tsum_congr fun n ↦ ?_
  rw [hKm.integral_det_submatrix_add hLm hs hK hL h0, Finset.mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have h1 := Nat.inv_factorial_mul_choose (K := 𝕜) n k (n - k) (Nat.add_sub_cancel' hk)
  have h2 : (-1 : 𝕜) ^ n = (-1) ^ k * (-1) ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [nsmul_eq_mul, h2]
  simp only [div_eq_mul_inv]
  linear_combination (-1 : 𝕜) ^ k * (-1) ^ (n - k) *
    ((∫ x : Fin k → S, ((Matrix.of K).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)) *
      ∫ x : Fin (n - k) → S, ((Matrix.of L).submatrix x x).det ∂(Measure.pi fun _ ↦ μ)) * h1

end TauCeti
