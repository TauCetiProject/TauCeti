/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Normed.MulAction

/-!
# Norms on products

The norm on a nonempty finite product of seminormed groups is the maximum of the coordinate norms,
so it is attained at some coordinate (`Pi.exists_norm_apply_eq_norm`). Hence for every positive
exponent `n` its `n`-th power is at most the sum of the `n`-th powers of the coordinate norms
(`Pi.norm_pow_le_sum_norm_pow`). For seminormed rings with multiplicative norms, the norm of a
power is the power of the norm (`Pi.norm_pow`), and multiplying by a family of unit-norm elements
preserves the norm (`Pi.norm_mul_of_forall_norm_eq_one`). Replacing a coordinate of a point of the
closed ball of radius `R` about `0` by an element of norm at most `R` stays in that ball
(`Pi.norm_update_le`). For the extended norms, `‖f‖ₑ ≤ r` holds exactly when every coordinate
satisfies it (`TauCeti.pi_eNorm_le_iff`, `TauCeti.eNorm_le_pi_eNorm`, with the multiplicative forms
`TauCeti.pi_eNorm_le_iff'` and `TauCeti.eNorm_le_pi_eNorm'`).

Over an arbitrary index type, every coordinate of `Pi.single i c` has norm at most `‖c‖`
(`Pi.norm_single_apply_le`).

In a finite product of copies of one seminormed group, a difference of two coordinates has norm at
most twice the norm (`Pi.norm_sub_le_two_mul_norm`). For real coordinates this is
`|v i - v j| ≤ 2 * ‖v‖` (`Pi.abs_sub_le_two_mul_norm`), with equality at `v = eᵢ - eⱼ`
(`Pi.abs_sub_eq_two_mul_norm_single_sub_single`). For a non-unital seminormed ring, a row of
coefficients against a vector satisfies `‖∑ⱼ aⱼ wⱼ‖ ≤ (∑ⱼ ‖aⱼ‖) ‖w‖` (`Pi.norm_sum_mul_le`), and
hence `‖∑ⱼ aⱼ wⱼ‖ ≤ |ι| ‖a‖ ‖w‖` (`Pi.norm_sum_mul_le_card_mul_norm_mul_norm`). In a finite
product of seminormed groups, the decay weight `(1 + ‖s‖) ^ (-k |ι|)` is at most the product
`∏ᵢ (1 + ‖sᵢ‖) ^ (-k)` of the coordinate weights (`Pi.inv_one_add_norm_pow_le_prod`).
Pointwise norm domination bounds every power of the sup norm of a sampled quotient by one
(`TauCeti.norm_sampled_div_pow_le_one`).
In a finite product the sum of the `p`-th powers of the coordinate norms is at most `|ι| ‖v‖ ^ p`
(`Pi.sum_norm_pow_le_card_mul_norm_pow`). For a real vector, the dot product `x ⬝ᵥ x` is therefore
at most `|ι| ‖x‖²` (`TauCeti.dotProduct_self_le_card_mul_sq_norm`); conversely each coordinate
satisfies `x i ^ 2 ≤ x ⬝ᵥ x`, so `x ⬝ᵥ x ≤ B ^ 2` with `0 ≤ B` gives `‖x‖ ≤ B`
(`TauCeti.norm_le_of_dotProduct_self_le_sq`). Over a seminormed ring, the map
`x ↦ x - (∑ i, ℓ i * x i - t) • a` moves a point of norm `R` to one of norm at most
`R + ‖a‖ ((∑ i, ‖ℓ i‖) R + ‖t‖)` (`TauCeti.norm_sub_sum_mul_sub_smul_le`).
-/

public section

open scoped ENNReal

/-- The extended norm on a finite product of seminormed groups is at most `r` exactly when every
coordinate has extended norm at most `r`. -/
@[to_additive pi_eNorm_le_iff /-- The extended norm on a finite product of seminormed additive
groups is at most `r` exactly when every coordinate has extended norm at most `r`. -/]
theorem TauCeti.pi_eNorm_le_iff' {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedGroup (E i)] {f : ∀ i, E i} {r : ℝ≥0∞} : ‖f‖ₑ ≤ r ↔ ∀ i, ‖f i‖ₑ ≤ r := by
  induction r with
  | top => simp
  | coe r => simp only [eNorm_le_coe, pi_nnNorm_le_iff']

/-- Every coordinate of an element of a finite product of seminormed groups has extended norm at
most that of the element. -/
@[to_additive eNorm_le_pi_eNorm /-- Every coordinate of an element of a finite product of seminormed
additive groups has extended norm at most that of the element. -/]
theorem TauCeti.eNorm_le_pi_eNorm' {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedGroup (E i)] (f : ∀ i, E i) (i : ι) : ‖f i‖ₑ ≤ ‖f‖ₑ :=
  pi_eNorm_le_iff'.1 le_rfl i

/-- The norm on a nonempty finite product of seminormed groups is attained at some coordinate. -/
theorem Pi.exists_norm_apply_eq_norm {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] (f : ∀ i, E i) : ∃ i, ‖f i‖ = ‖f‖ := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i ↦ ‖f i‖₊
  exact ⟨i, by rw [Pi.norm_def, hi, coe_nnNorm]⟩

/-- The `n`-th power of the norm on a finite product is at most the sum of the `n`-th powers of
the coordinate norms, for every positive exponent `n`. -/
theorem Pi.norm_pow_le_sum_norm_pow {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] (f : ∀ i, E i) {n : ℕ} (hn : n ≠ 0) :
    ‖f‖ ^ n ≤ ∑ i, ‖f i‖ ^ n := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim f 0, hn]
  obtain ⟨i, hi⟩ := Pi.exists_norm_apply_eq_norm f
  rw [← hi]
  exact Finset.single_le_sum (f := fun i ↦ ‖f i‖ ^ n) (fun _ _ ↦ by positivity)
    (Finset.mem_univ i)

/-- The sum of the `p`-th powers of the coordinate norms on a finite product is at most the number
of coordinates times the `p`-th power of the norm. -/
theorem Pi.sum_norm_pow_le_card_mul_norm_pow {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] (f : ∀ i, E i) (p : ℕ) :
    ∑ i, ‖f i‖ ^ p ≤ Fintype.card ι * ‖f‖ ^ p := by
  calc ∑ i, ‖f i‖ ^ p ≤ ∑ _i : ι, ‖f‖ ^ p := by
        gcongr with i
        exact norm_le_pi_norm f i
    _ = Fintype.card ι * ‖f‖ ^ p := by simp

/-- On a nonempty finite product of seminormed rings with multiplicative norms, the sup norm of a
power is the power of the sup norm. -/
theorem Pi.norm_pow {ι : Type*} [Fintype ι] [Nonempty ι] {R : ι → Type*}
    [∀ i, SeminormedRing (R i)] [∀ i, NormOneClass (R i)] [∀ i, NormMulClass (R i)]
    (f : ∀ i, R i) (n : ℕ) : ‖f ^ n‖ = ‖f‖ ^ n := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_) ?_
  · rw [Pi.pow_apply, _root_.norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm f i) n
  obtain ⟨i, hi⟩ := Pi.exists_norm_apply_eq_norm f
  rw [← hi, ← _root_.norm_pow, ← Pi.pow_apply]
  exact norm_le_pi_norm (f ^ n) i

/-- On a finite product of seminormed rings with multiplicative norms, multiplying by a family of
unit-norm elements preserves the sup norm. -/
theorem Pi.norm_mul_of_forall_norm_eq_one {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ i, SeminormedRing (R i)] [∀ i, NormMulClass (R i)] {a : ∀ i, R i} (ha : ∀ i, ‖a i‖ = 1)
    (x : ∀ i, R i) : ‖a * x‖ = ‖x‖ := by
  have h (i : ι) : ‖(a * x) i‖ = ‖x i‖ := by rw [Pi.mul_apply, norm_mul, ha i, one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
  · exact (h i).trans_le (norm_le_pi_norm x i)
  · exact (h i).symm.trans_le (norm_le_pi_norm (a * x) i)

/-- Every coordinate of `Pi.single i c` has norm at most `‖c‖`, over any index type. -/
theorem Pi.norm_single_apply_le {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] (i j : ι) (c : E i) :
    ‖(Pi.single i c : ∀ j, E j) j‖ ≤ ‖c‖ := by
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

/-- Replacing a coordinate of a point of norm at most `R` in a finite product by an element of norm
at most `R` gives a point of norm at most `R`. -/
theorem Pi.norm_update_le {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] {x : ∀ i, E i} {i : ι} {y : E i} {R : ℝ} (hx : ‖x‖ ≤ R)
    (hy : ‖y‖ ≤ R) : ‖Function.update x i y‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg y).trans hy)).2 fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hy
    · simpa [Function.update_of_ne hj] using (norm_le_pi_norm x j).trans hx

/-- In the sup norm, a difference of two coordinates has norm at most twice the norm. -/
theorem Pi.norm_sub_le_two_mul_norm {ι : Type*} [Fintype ι] {E : Type*} [SeminormedAddGroup E]
    (v : ι → E) (i j : ι) : ‖v i - v j‖ ≤ 2 * ‖v‖ := by
  linarith [norm_sub_le (v i) (v j), norm_le_pi_norm v i, norm_le_pi_norm v j]

/-- In the sup norm, a difference of two real coordinates is at most twice the norm. -/
theorem Pi.abs_sub_le_two_mul_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i j : ι) :
    |v i - v j| ≤ 2 * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact Pi.norm_sub_le_two_mul_norm v i j

/-- The vector `eᵢ - eⱼ` attains the bound `Pi.abs_sub_le_two_mul_norm`. -/
theorem Pi.abs_sub_eq_two_mul_norm_single_sub_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) :
    |(Pi.single i 1 - Pi.single j 1 : ι → ℝ) i - (Pi.single i 1 - Pi.single j 1 : ι → ℝ) j| =
      2 * ‖(Pi.single i 1 - Pi.single j 1 : ι → ℝ)‖ := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  rw [← dist_eq_norm, dist_single_single i j _ _ hij]
  norm_num [hij, hij.symm]

/-- In the sup norm, a row of coefficients against a vector: `‖∑ⱼ aⱼ wⱼ‖ ≤ (∑ⱼ ‖aⱼ‖) ‖w‖`. -/
theorem Pi.norm_sum_mul_le {ι : Type*} [Fintype ι] {E : Type*} [NonUnitalSeminormedRing E]
    (a w : ι → E) :
    ‖∑ j, a j * w j‖ ≤ (∑ j, ‖a j‖) * ‖w‖ := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (norm_nonneg _)))

/-- In the sup norm, the pairing of two vectors is bounded by the number of coordinates times the
product of the norms: `‖∑ⱼ aⱼ wⱼ‖ ≤ |ι| ‖a‖ ‖w‖`. -/
theorem Pi.norm_sum_mul_le_card_mul_norm_mul_norm {ι : Type*} [Fintype ι] {E : Type*}
    [NonUnitalSeminormedRing E] (a w : ι → E) :
    ‖∑ j, a j * w j‖ ≤ Fintype.card ι * (‖a‖ * ‖w‖) := by
  rw [← mul_assoc, ← nsmul_eq_mul]
  exact (Pi.norm_sum_mul_le a w).trans (by gcongr; exact Pi.sum_norm_apply_le_norm a)

/-- In the sup norm on a finite product, `(1 + ‖s‖) ^ (-k |ι|) ≤ ∏ᵢ (1 + ‖sᵢ‖) ^ (-k)`. -/
theorem Pi.inv_one_add_norm_pow_le_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] (s : ∀ i, E i) (k : ℕ) :
    ((1 + ‖s‖) ^ (k * Fintype.card ι))⁻¹ ≤ ∏ i, ((1 + ‖s i‖) ^ k)⁻¹ := by
  rw [Finset.prod_inv_distrib, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact inv_anti₀ (Finset.prod_pos fun _ _ ↦ by positivity) (Finset.prod_le_prod₀
    (fun _ _ ↦ by positivity) fun i _ ↦
      pow_le_pow_left₀ (by positivity) (by linarith [norm_le_pi_norm s i]) k)

/-- Pointwise norm domination bounds every power of the sup norm of the sampled quotient
by one, even when the denominator vanishes at a sample point. -/
theorem TauCeti.norm_sampled_div_pow_le_one {α ι 𝕜 : Type*} [Fintype ι] [NormedDivisionRing 𝕜]
    {a b : α → 𝕜} (h : ∀ θ, ‖a θ‖ ≤ ‖b θ‖) (θ : ι → α) (n : ℕ) :
    ‖fun k ↦ a (θ k) / b (θ k)‖ ^ n ≤ 1 := by
  refine pow_le_one₀ (norm_nonneg _) ?_
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
  rw [norm_div]
  exact div_le_one_of_le₀ (h _) (norm_nonneg _)

/-- The dot product of a real vector with itself is at most the number of coordinates times the
square of its sup norm. -/
theorem TauCeti.dotProduct_self_le_card_mul_sq_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    x ⬝ᵥ x ≤ Fintype.card ι * ‖x‖ ^ 2 := by
  simpa [dotProduct, sq] using Pi.sum_norm_pow_le_card_mul_norm_pow x 2

/-- A real vector whose Euclidean length is at most `B` has sup norm at most `B`:
`x ⬝ᵥ x ≤ B ^ 2` and `0 ≤ B` give `‖x‖ ≤ B`. This is a converse of
`TauCeti.dotProduct_self_le_card_mul_sq_norm`. -/
theorem TauCeti.norm_le_of_dotProduct_self_le_sq {ι : Type*} [Fintype ι] {x : ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hx : x ⬝ᵥ x ≤ B ^ 2) : ‖x‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, ← pow_le_pow_iff_left₀ (abs_nonneg _) hB two_ne_zero, sq_abs, sq]
  exact (Finset.single_le_sum (f := fun j ↦ x j * x j) (fun j _ ↦ mul_self_nonneg _)
    (Finset.mem_univ i)).trans hx

/-- The map `x ↦ x - (∑ i, ℓ i * x i - t) • a` sends a point of norm `R` to a point of norm at most
`R + ‖a‖ ((∑ i, ‖ℓ i‖) R + ‖t‖)`, for the sup norm. -/
theorem TauCeti.norm_sub_sum_mul_sub_smul_le {ι 𝕜 : Type*} [Fintype ι] [SeminormedRing 𝕜]
    (ℓ a x : ι → 𝕜) (t : 𝕜) :
    ‖x - (∑ i, ℓ i * x i - t) • a‖ ≤ ‖x‖ + ‖a‖ * ((∑ i, ‖ℓ i‖) * ‖x‖ + ‖t‖) := by
  calc ‖x - (∑ i, ℓ i * x i - t) • a‖ ≤ ‖x‖ + ‖∑ i, ℓ i * x i - t‖ * ‖a‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_smul_le _ _)
    _ ≤ ‖x‖ + ((∑ i, ‖ℓ i‖) * ‖x‖ + ‖t‖) * ‖a‖ := by
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr; exact Pi.norm_sum_mul_le ℓ x)
    _ = _ := by ring
