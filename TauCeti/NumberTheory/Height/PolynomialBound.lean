/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.MvPolynomial
public import TauCeti.NumberTheory.Height.NumberField

/-!
# Height bounds for polynomial maps, uniformly in the number field

Let `p` be a finite family of homogeneous polynomials of degree `N` over a number field `K`.
Mathlib bounds the logarithmic height of the value tuple `p(x)`, for `x` over `K`, by
`N h_K(x) + log (max (Height.mulHeightBound p) 1)`, and bounds it from below by means of a
certificate that the forms `p` generate a power of every coordinate. The constants depend on the
field over which the heights are computed. This file shows that they grow exactly as heights do:

`mulHeightBound (p over L) = mulHeightBound p ^ [L : K]`

for every extension `L / K` of number fields. Both bounds therefore hold for points `x` over every
such `L`, with constants computed over `K` and multiplied by the degree. After division by
`[L : ℚ]` the constants no longer depend on `L`, which is the uniformity needed to compare heights
along a map of projective space over an algebraic closure of `ℚ`.

## Main results

* `NumberField.prod_iSup_infinitePlace_algebraMap` and
  `NumberField.finprod_iSup_finitePlace_algebraMap`: the archimedean and the finite part of the
  height of a tuple over `K` are each raised to the power `[L : K]` over `L`.
* `NumberField.mulHeightBound_map_algebraMap`: `B_L(p) = B_K(p) ^ [L : K]` for Mathlib's constant
  `B = Height.mulHeightBound`.
* `NumberField.logHeight_aeval_le`: the upper bound
  `h_L(p(x)) ≤ [L : K] log (max (B_K(p)) 1) + N h_L(x)` for `x` over `L`.
* `NumberField.le_logHeight_aeval`: the corresponding lower bound, given a certificate for the
  powers of the coordinates.

## References

* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §4.1,
  Theorem 12.
-/

public section

open Height Module MvPolynomial

namespace NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
variable {ι ι' : Type*}

/-- Under an extension `L / K` of number fields, the archimedean part of the height of a tuple
over `K` is raised to the power `[L : K]`. -/
theorem prod_iSup_infinitePlace_algebraMap (x : ι → K) :
    ∏ w : InfinitePlace L, (⨆ i, w (algebraMap K L (x i))) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ finrank K L := by
  simp_rw [← InfinitePlace.comap_apply]
  rw [InfinitePlace.prod_comap_pow_mult fun v : InfinitePlace K ↦ ⨆ i, v (x i)]
  simp_rw [pow_mul, Finset.prod_pow]

/-- Under an extension `L / K` of number fields, the finite part of the height of a nonzero tuple
over `K` is raised to the power `[L : K]`. -/
theorem finprod_iSup_finitePlace_algebraMap [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    ∏ᶠ w : FinitePlace L, ⨆ i, w (algebraMap K L (x i)) =
      (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ^ finrank K L := by
  have hx' : algebraMap K L ∘ x ≠ 0 := fun h ↦ hx <| funext fun i ↦
    (map_eq_zero (algebraMap K L)).mp (congrFun h i)
  have h := mulHeight_algebraMap (L := L) x
  have h0 : mulHeight x ≠ 0 := (mulHeight_pos x).ne'
  rw [mulHeight_eq hx] at h0
  rw [mulHeight_eq hx, mulHeight_eq hx', mul_pow] at h
  simp only [Function.comp_apply] at h
  rw [prod_iSup_infinitePlace_algebraMap] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (left_ne_zero_of_mul h0)) h

/-- Mathlib's constant `Height.mulHeightBound` for a family of polynomials over a number field, as
a product over its places. -/
theorem mulHeightBound_eq (p : ι' → MvPolynomial ι K) :
    mulHeightBound p =
      (∏ v : InfinitePlace K, (⨆ j, ∑ s ∈ (p j).support, v ((p j).coeff s)) ^ v.mult) *
        ∏ᶠ v : FinitePlace K, ⨆ j, max (⨆ s : (p j).support, v ((p j).coeff s)) 1 := by
  rw [Height.mulHeightBound_eq, prod_archAbsVal_eq,
    prod_nonarchAbsVal_eq fun v ↦ ⨆ j, max (⨆ s : (p j).support, v ((p j).coeff s)) 1]
  rfl

/-- The local factor of `Height.mulHeightBound` at a nonarchimedean place is the sup norm of the
tuple formed by `1` and all the coefficients. -/
private theorem iSup_max_iSup_coeff_eq [Finite ι'] [Nonempty ι'] (p : ι' → MvPolynomial ι K)
    (v : FinitePlace K) :
    ⨆ j, max (⨆ s : (p j).support, v ((p j).coeff s)) 1 =
      ⨆ o : Option (Σ j, (p j).support), v (o.elim 1 fun a ↦ (p a.1).coeff a.2) := by
  refine le_antisymm (ciSup_le fun j ↦ max_le ?_ ?_) (ciSup_le fun o ↦ ?_)
  · exact Real.iSup_le (fun s ↦ Finite.le_ciSup_of_le (some ⟨j, s⟩) le_rfl)
      (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
  · exact Finite.le_ciSup_of_le none (by simp)
  · cases o with
    | none =>
      exact Finite.le_ciSup_of_le (Classical.arbitrary ι') (by simp)
    | some a =>
      exact Finite.le_ciSup_of_le a.1 (le_max_of_le_left (Finite.le_ciSup_of_le a.2 le_rfl))

/-- **Mathlib's height-bound constant under a finite extension.** For an extension `L / K` of
number fields and a finite family `p` of polynomials over `K`, the constant
`Height.mulHeightBound` of `p` computed over `L` is its value over `K` raised to the power
`[L : K]`. -/
theorem mulHeightBound_map_algebraMap [Finite ι'] (p : ι' → MvPolynomial ι K) :
    mulHeightBound (fun j ↦ (p j).map (algebraMap K L)) = mulHeightBound p ^ finrank K L := by
  have hsupp (j : ι') : ((p j).map (algebraMap K L)).support = (p j).support :=
    support_map_of_injective _ (algebraMap K L).injective
  have harch (w : InfinitePlace L) :
      ⨆ j, ∑ s ∈ ((p j).map (algebraMap K L)).support, w (((p j).map (algebraMap K L)).coeff s) =
        ⨆ j, ∑ s ∈ (p j).support, w.comap (algebraMap K L) ((p j).coeff s) := by
    simp_rw [hsupp, coeff_map, InfinitePlace.comap_apply]
  rw [mulHeightBound_eq, mulHeightBound_eq, mul_pow]
  simp_rw [harch]
  rw [InfinitePlace.prod_comap_pow_mult
    fun v : InfinitePlace K ↦ ⨆ j, ∑ s ∈ (p j).support, v ((p j).coeff s)]
  simp_rw [pow_mul, Finset.prod_pow]
  rcases isEmpty_or_nonempty ι' with hι' | hι'
  · -- For the empty family both constants vanish, because there is an infinite place.
    obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [v.mult_ne_zero]),
      zero_pow finrank_pos.ne', zero_mul, zero_mul]
  congr 1
  let x : Option (Σ j, (p j).support) → K := fun o ↦ o.elim 1 fun a ↦ (p a.1).coeff a.2
  have hx : x ≠ 0 := fun h ↦ one_ne_zero (congrFun h none)
  simp_rw [iSup_max_iSup_coeff_eq p]
  rw [← finprod_iSup_finitePlace_algebraMap hx]
  refine finprod_congr fun w ↦ ?_
  rw [iSup_max_iSup_coeff_eq]
  let e : (Σ j, ((p j).map (algebraMap K L)).support) ≃ Σ j, (p j).support :=
    Equiv.sigmaCongrRight fun j ↦ Equiv.subtypeEquivRight fun s ↦ by rw [hsupp]
  refine (Equiv.optionCongr e).iSup_congr fun o ↦ ?_
  cases o <;> simp [x, e, coeff_map]

omit [NumberField K] [NumberField L] in
private theorem eval_map_algebraMap_eq (x : ι → L) (p : MvPolynomial ι K) :
    eval x (p.map (algebraMap K L)) = aeval x p := by
  rw [eval_map, aeval_def]

private theorem log_max_mulHeightBound_map [Finite ι'] (p : ι' → MvPolynomial ι K) :
    Real.log (max (mulHeightBound fun j ↦ (p j).map (algebraMap K L)) 1) =
      finrank K L * Real.log (max (mulHeightBound p) 1) := by
  have h0 : 0 ≤ mulHeightBound p := by
    rw [mulHeightBound_eq]
    exact mul_nonneg
      (Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun j ↦
        Finset.sum_nonneg fun s _ ↦ apply_nonneg _ _) _)
      (finprod_nonneg fun v ↦ Real.iSup_nonneg fun j ↦ zero_le_one.trans (le_max_right _ _))
  rw [mulHeightBound_map_algebraMap, ← Real.log_pow]
  congr 1
  rcases le_total (mulHeightBound p) 1 with h | h
  · rw [max_eq_right h, one_pow, max_eq_right (pow_le_one₀ h0 h)]
  · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]

/-- **Upper height bound, uniform in the number field.** Let `p` be a finite family of homogeneous
polynomials of degree `N` over a number field `K`. For every number field `L` containing `K` and
every tuple `x` over `L`,
`h_L(p(x)) ≤ [L : K] log (max (B_K(p)) 1) + N h_L(x)`, where `B_K(p) = Height.mulHeightBound p` is
computed over `K`. -/
theorem logHeight_aeval_le [Finite ι] [Finite ι'] {N : ℕ} {p : ι' → MvPolynomial ι K}
    (hp : ∀ j, (p j).IsHomogeneous N) (x : ι → L) :
    logHeight (fun j ↦ aeval x (p j)) ≤
      finrank K L * Real.log (max (mulHeightBound p) 1) + N * logHeight x := by
  rw [← log_max_mulHeightBound_map]
  simpa only [eval_map_algebraMap_eq] using
    logHeight_eval_le (fun j ↦ (hp j).map (algebraMap K L)) x

/-- **Lower height bound, uniform in the number field.** Let `p` be a finite family of polynomials
over a number field `K` and let `q` be forms of degree `M` over `K` with
`∑ⱼ qₖⱼ pⱼ = X_k ^ (M + N)` for every `k`. For every number field `L` containing `K` and every
tuple `x` over `L`,
`N h_L(x) - ([L : ℚ] log (#ι') + [L : K] log (max (B_K(q)) 1)) ≤ h_L(p(x))`, where
`B_K(q) = Height.mulHeightBound q` is computed over `K`. -/
theorem le_logHeight_aeval [Finite ι] [Fintype ι'] {M N : ℕ}
    {p : ι' → MvPolynomial ι K} {q : ι × ι' → MvPolynomial ι K} (hq : ∀ a, (q a).IsHomogeneous M)
    (h : ∀ k, ∑ j, q (k, j) * p j = X k ^ (M + N)) (x : ι → L) :
    N * logHeight x - (finrank ℚ L * Real.log (Nat.card ι') +
        finrank K L * Real.log (max (mulHeightBound q) 1)) ≤
      logHeight (fun j ↦ aeval x (p j)) := by
  have key := logHeight_eval_ge (N := N) (fun a ↦ (hq a).map (algebraMap K L))
    (fun j ↦ (p j).map (algebraMap K L)) (x := x) fun k ↦ by
      have hk := congrArg (aeval x) (h k)
      simpa only [eval_map_algebraMap_eq, map_sum, map_mul, map_pow, aeval_X] using hk
  simp only [eval_map_algebraMap_eq] at key
  rcases isEmpty_or_nonempty ι' with hι' | hι'
  · -- For an empty family `log (#ι')` is zero, and the remaining constant is nonnegative.
    have h0 : 0 ≤ finrank K L * Real.log (max (mulHeightBound q) 1) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_right _ _))
    simp only [Nat.card_of_isEmpty, Nat.cast_zero, zero_pow (totalWeight_pos L).ne', zero_mul,
      Real.log_zero, neg_zero, zero_add, mul_zero] at key ⊢
    linarith
  have hcard : (Nat.card ι' : ℝ) ^ totalWeight L ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [Real.log_mul hcard (lt_max_of_lt_right one_pos).ne', Real.log_pow, totalWeight_eq_finrank,
    log_max_mulHeightBound_map] at key
  linarith

end NumberField
