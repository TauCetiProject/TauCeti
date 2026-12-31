/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InfinitePlace
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.NumberField.Global.Approximation.AdelicBalls
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

/-!
# Effective approximation of adeles from an element of the different

Let `K` be a number field of degree `r` with `r₂` complex places, and let `d` be a nonzero element
of the different of `K`. For every adele `(z, y)` there is `a ∈ K` with `y - a` integral and
`|z_w - a|_w ≤ κ |d|_w` at every infinite place `w`, for every constant `κ ≥ 0` with
`√r ^ r ≤ 2 ^ r₂ κ ^ r`. This holds for `κ ≥ √r`, and for `κ ≥ √(r / 2)` if `K` is totally complex.

This is the covering by adelic balls `TauCeti.GlobalNumberFields.exists_mem_closedBalls` with unit
balls at the finite places and radii `κ |d|_w` at the infinite ones: the discriminant divides the
norm of `d`, so the product of the radii is large enough.

## Main results

* `TauCeti.NumberField.exists_sub_mem_integralAdeles_norm_sub_le` and, entrywise for matrices,
  `TauCeti.NumberField.exists_matrix_sub_mem_integralAdeles_norm_le`: the approximation of adeles.
* `TauCeti.NumberField.sqrt_finrank_pow_le`,
  `TauCeti.NumberField.sqrt_finrank_pow_le_of_isTotallyComplex`: the condition on `κ` holds for
  `κ ≥ √r`, and for `κ ≥ √(r / 2)` if `K` is totally complex.
* `TauCeti.NumberField.exists_sub_mem_integralAdeles_norm_sub_embedding_le`: the approximation over
  a totally complex field for complex numbers `z_w`, with the constant `√(r / 2)`.

## References

The approximation of adeles is `New.exists_principal_near_of_mem_differentIdeal` in
`src/Lib/Adelic/Adeles/SemilocalProducts.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6)
at `bc0e48a9c6` (Apache 2.0, descended from lsernau/grh-lean), for CM fields and with the constant
`r ^ 2`.
-/

public section

open IsDedekindDomain Module NumberField NumberField.InfinitePlace
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The discriminant is at most the norm of any nonzero element of the different. -/
private theorem abs_discr_le_prod_of_mem_differentIdeal {d : K} (hd₀ : d ≠ 0)
    (hd : d ∈ (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)) :
    |(discr K : ℝ)| ≤ ∏ w : InfinitePlace K, w d ^ w.mult := by
  obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hd
  have hc₀ : Algebra.norm ℤ c ≠ 0 := Algebra.norm_ne_zero_iff.2 fun h ↦ hd₀ (by rw [h, map_zero])
  have hle : (discr K).natAbs ≤ (Algebra.norm ℤ c).natAbs := by
    rw [← absNorm_differentIdeal (K := K) (𝒪 := 𝓞 K), ← Ideal.absNorm_span_singleton]
    exact Nat.le_of_dvd (by simpa [Nat.pos_iff_ne_zero] using hc₀)
      (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hc))
  rw [prod_eq_abs_norm, ← Algebra.coe_norm_int]
  rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Nat.cast_natAbs] at hle
  exact_mod_cast hle

variable (K) in
/-- The constants `κ ≥ √[K : ℚ]` satisfy the condition of
`TauCeti.NumberField.exists_sub_mem_integralAdeles_norm_sub_le`. -/
theorem sqrt_finrank_pow_le {κ : ℝ} (hκ : √(finrank ℚ K) ≤ κ) :
    √(finrank ℚ K) ^ finrank ℚ K ≤ 2 ^ nrComplexPlaces K * κ ^ finrank ℚ K :=
  (pow_le_pow_left₀ (Real.sqrt_nonneg _) hκ _).trans <|
    le_mul_of_one_le_left (pow_nonneg ((Real.sqrt_nonneg _).trans hκ) _) (one_le_pow₀ one_le_two)

variable (K) in
/-- For a totally complex field, the constants `κ ≥ √([K : ℚ] / 2)` satisfy the condition of
`TauCeti.NumberField.exists_sub_mem_integralAdeles_norm_sub_le`. -/
theorem sqrt_finrank_pow_le_of_isTotallyComplex [IsTotallyComplex K] {κ : ℝ}
    (hκ : √(finrank ℚ K / 2) ≤ κ) :
    √(finrank ℚ K) ^ finrank ℚ K ≤ 2 ^ nrComplexPlaces K * κ ^ finrank ℚ K := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hκ _) (by positivity))
  rw [IsTotallyComplex.finrank K, pow_mul, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), ← mul_pow, mul_div_cancel₀ _ two_ne_zero]

/-- **Effective approximation of adeles.** Let `K` have degree `r` and `r₂` complex places, let
`d ≠ 0` lie in the different of `K`, and let `κ ≥ 0` satisfy `√r ^ r ≤ 2 ^ r₂ κ ^ r`. For every
infinite adele `z` and every finite adele `y` there is `a ∈ K` with `y - a` integral and
`‖z_w - a‖ ≤ κ |d|_w` at every infinite place `w`. -/
theorem exists_sub_mem_integralAdeles_norm_sub_le {κ : ℝ} (hκ₀ : 0 ≤ κ)
    (hκ : √(finrank ℚ K) ^ finrank ℚ K ≤ 2 ^ nrComplexPlaces K * κ ^ finrank ℚ K)
    {d : K} (hd₀ : d ≠ 0) (hd : d ∈ (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K))
    (z : InfiniteAdeleRing K) (y : 𝔸ᶠ[K]) :
    ∃ a : K, y - algebraMap K 𝔸ᶠ[K] a ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K ∧
      ∀ w : InfinitePlace K, ‖z w - algebraMap K (InfiniteAdeleRing K) a w‖ ≤ κ * w d := by
  have hr : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have hκ₁ : 0 < κ := hκ₀.lt_of_ne' fun h ↦ by
    rw [h, zero_pow finrank_pos.ne', mul_zero] at hκ
    exact (pow_pos (Real.sqrt_pos.2 hr) _).not_ge hκ
  obtain ⟨a, ha, haw⟩ := GlobalNumberFields.exists_mem_closedBalls (fun v ↦ y v) z (fun _ ↦ 1)
    (fun w ↦ κ * w d) (fun _ ↦ ⟨1, one_ne_zero, norm_one⟩)
    (fun w ↦ mul_pos hκ₁ (pos_iff.2 hd₀))
    (y.property.mono fun v hv ↦ ⟨rfl, by
      rwa [Valued.toNormedField.norm_le_one_iff, ← HeightOneSpectrum.mem_adicCompletionIntegers]⟩)
    (by
      simp_rw [finprod_one, one_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        sum_mult_eq, ← mul_assoc]
      exact mul_le_mul hκ (abs_discr_le_prod_of_mem_differentIdeal hd₀ hd) (abs_nonneg _)
        (by positivity))
  refine ⟨a, FiniteAdeleRing.mem_integralAdeles.2 fun v ↦ ?_, fun w ↦ ?_⟩
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← Valued.toNormedField.norm_le_one_iff,
      FiniteAdeleRing.sub_apply, FiniteAdeleRing.algebraMap_apply, norm_sub_rev]
    exact ha v
  · rw [norm_sub_rev, InfiniteAdeleRing.algebraMap_apply]
    exact haw w

/-- **Effective approximation of adelic matrices.** Let `d ≠ 0` lie in the different of `K`, and let
`κ ≥ 0` satisfy the condition of `TauCeti.NumberField.exists_sub_mem_integralAdeles_norm_sub_le`,
for example `κ = √[K : ℚ]`. For every matrix `z` over `K_∞` and every matrix `y` over `𝔸_f` there is
a matrix `P` over `K` with `y - P` integral and every entry of `z - P` of size at most
`κ |w.embedding d|` at every infinite place `w`. -/
theorem exists_matrix_sub_mem_integralAdeles_norm_le {m n : Type*} {κ : ℝ} (hκ₀ : 0 ≤ κ)
    (hκ : √(finrank ℚ K) ^ finrank ℚ K ≤ 2 ^ nrComplexPlaces K * κ ^ finrank ℚ K)
    {d : K} (hd₀ : d ≠ 0) (hd : d ∈ (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K))
    (z : Matrix m n (InfiniteAdeleRing K)) (y : Matrix m n 𝔸ᶠ[K]) :
    ∃ P : Matrix m n K,
      (∀ i j, (y - P.map (algebraMap K 𝔸ᶠ[K])) i j ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K) ∧
      ∀ w : InfinitePlace K, ∀ i j,
        ‖((z - P.map (algebraMap K (InfiniteAdeleRing K))).map
          (infiniteAdeleToComplex K w)) i j‖ ≤ κ * ‖w.embedding d‖ := by
  choose P hP₁ hP₂ using fun i j ↦
    exists_sub_mem_integralAdeles_norm_sub_le hκ₀ hκ hd₀ hd (z i j) (y i j)
  refine ⟨Matrix.of P, hP₁, fun w i j ↦ ?_⟩
  rw [Matrix.map_apply, infiniteAdeleToComplex_apply, Completion.norm_extensionEmbedding,
    norm_embedding_eq]
  exact hP₂ i j w

/-- **Effective approximation of adeles of a totally complex field.** If a nonzero `d` lies in the
different of the totally complex field `K`, then for every `z : InfinitePlace K → ℂ` and every
finite adele `y` there is `a ∈ K` with `y - a` integral and
`|z_w - w.embedding a| ≤ √([K : ℚ] / 2) · |w.embedding d|` at every infinite place `w`. -/
theorem exists_sub_mem_integralAdeles_norm_sub_embedding_le [IsTotallyComplex K]
    {d : K} (hd₀ : d ≠ 0) (hd : d ∈ (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K))
    (z : InfinitePlace K → ℂ) (y : 𝔸ᶠ[K]) :
    ∃ a : K, y - algebraMap K 𝔸ᶠ[K] a ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K ∧
      ∀ w : InfinitePlace K, ‖z w - w.embedding a‖ ≤ √(finrank ℚ K / 2) * ‖w.embedding d‖ := by
  choose z' hz' using fun w : InfinitePlace K ↦
    Completion.surjective_extensionEmbedding_of_isComplex (IsTotallyComplex.isComplex w) (z w)
  obtain ⟨a, ha, haw⟩ := exists_sub_mem_integralAdeles_norm_sub_le (Real.sqrt_nonneg _)
    (sqrt_finrank_pow_le_of_isTotallyComplex K le_rfl) hd₀ hd z' y
  refine ⟨a, ha, fun w ↦ ?_⟩
  have h : z w - w.embedding a =
      Completion.extensionEmbedding w (z' w - algebraMap K (InfiniteAdeleRing K) a w) := by
    rw [map_sub, hz', ← infiniteAdeleToComplex_apply w (algebraMap K _ a),
      ← RingHom.comp_apply, infiniteAdeleToComplex_comp_algebraMap]
  rw [h, Completion.norm_extensionEmbedding, norm_embedding_eq]
  exact haw w

end TauCeti.NumberField
