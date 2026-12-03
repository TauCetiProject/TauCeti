/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular

/-!
# LLL-reduced families and the short-vector bound

Size reduction bounds the Gram–Schmidt coefficients of the family. The Lovász condition
uses each adjacent coefficient and the corresponding two squared residual lengths. At parameters
`1/2` and `3/4`, the squared lengths of successive Gram–Schmidt vectors can decrease by at most
a factor of two.
For a nonzero integer combination, its last nonzero coefficient has absolute value at least
one. Orthogonal projection onto the corresponding Gram–Schmidt vector then bounds that
vector's length by the length of the combination.

## Main declarations

* `TauCeti.InnerProductSpace.lllCoefficient` is the coefficient of the `j`-th orthogonalized vector
  in the `i`-th input vector.
* `TauCeti.InnerProductSpace.IsLLLReduced` expresses independence, size reduction and the Lovász
  condition.
* `TauCeti.InnerProductSpace.lll_gramSchmidt_bound` bounds the earlier squared residual length
  at `j` by `2^(i-j)` times the later one at `i` for `j ≤ i`.
* `TauCeti.InnerProductSpace.lll_short_vector_factor` compares the first basis vector against any
  nonzero vector in the integer span.

## References

* [A. K. Lenstra, H. W. Lenstra Jr. and L. Lovász, *Factoring polynomials with rational
  coefficients*](https://doi.org/10.1007/BF01457454), §1, Propositions 1.6 and 1.11.
-/

public section

open Finset InnerProductSpace

namespace TauCeti.InnerProductSpace

attribute [local instance] IsWellOrder.toHasWellFounded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- An LLL-reduced family is linearly independent, size-reduced with parameter `1/2`, and
satisfies the Lovász condition with parameter `3/4` at each pair of adjacent indices. -/
structure IsLLLReduced (b : Fin n → E) : Prop where
  /-- The input vectors are linearly independent over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ b
  /-- The coefficients of earlier Gram–Schmidt vectors have absolute value at most `1/2`. -/
  size_reduced : ∀ i j, j < i → |lllCoefficient b i j| ≤ 1 / 2
  /-- The Lovász inequality relating adjacent squared Gram–Schmidt lengths. -/
  lovasz : ∀ i j, j.val + 1 = i.val →
    (3 / 4 - lllCoefficient b i j ^ 2) * ‖gramSchmidt ℝ b j‖ ^ 2 ≤ ‖gramSchmidt ℝ b i‖ ^ 2

/-- Reducedness is equivalent to linear independence, size reduction, and the adjacent
Lovász inequalities. -/
@[grind =]
theorem isLLLReduced_iff (b : Fin n → E) : IsLLLReduced b ↔
    LinearIndependent ℝ b ∧
    (∀ i j, j < i → |lllCoefficient b i j| ≤ 1 / 2) ∧
    (∀ i j, j.val + 1 = i.val →
      (3 / 4 - lllCoefficient b i j ^ 2) * ‖gramSchmidt ℝ b j‖ ^ 2 ≤ ‖gramSchmidt ℝ b i‖ ^ 2) :=
  ⟨fun h ↦ ⟨h.linearIndependent, h.size_reduced, h.lovasz⟩,
    fun ⟨hli, hs, hl⟩ ↦ ⟨hli, hs, hl⟩⟩

/-- The empty family is LLL-reduced. -/
@[simp]
theorem isLLLReduced_fin_zero (b : Fin 0 → E) : IsLLLReduced b :=
  ⟨linearIndependent_empty_type, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- A singleton family is LLL-reduced exactly when its vector is nonzero. -/
@[simp]
theorem isLLLReduced_fin_one_iff (b : Fin 1 → E) : IsLLLReduced b ↔ b 0 ≠ 0 := by
  have noLt : ∀ i j : Fin 1, ¬ j < i := by decide
  have noAdj : ∀ i j : Fin 1, j.val + 1 ≠ i.val := by decide
  rw [← Fin.default_eq_zero, ← linearIndependent_unique_iff (R := ℝ)]
  exact ⟨IsLLLReduced.linearIndependent,
    fun h ↦ ⟨h, fun i j hij ↦ (noLt i j hij).elim, fun i j hij ↦ (noAdj i j hij).elim⟩⟩

/-- An orthonormal family is LLL-reduced. -/
theorem _root_.Orthonormal.isLLLReduced {b : Fin n → E} (hb : Orthonormal ℝ b) :
    IsLLLReduced b := by
  have hcoef (i j : Fin n) (hij : i ≠ j) : lllCoefficient b i j = 0 :=
    lllCoefficient_eq_zero_of_orthogonal (fun _ hkj ↦ hb.2 hkj.ne) (hb.2 hij)
  refine ⟨hb.linearIndependent, ?_, ?_⟩
  · intro i j hij
    rw [hcoef i j hij.ne']
    norm_num
  · intro i j hij
    have hne : i ≠ j := by omega
    rw [hcoef i j hne, gramSchmidt_of_orthogonal ℝ hb.2]
    norm_num [hb.norm_eq_one]

private theorem half_le_lovasz_factor {μ : ℝ} (hμ : |μ| ≤ 1 / 2) :
    1 / 2 ≤ 3 / 4 - μ ^ 2 := by
  have hsq : μ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (sq_le_sq).2 (by simpa using hμ)
  linarith

/-- The square of each Gram–Schmidt length in an LLL-reduced family is at most twice the
square of the next length. -/
theorem IsLLLReduced.gramSchmidt_bound_succ {b : Fin n → E} (h : IsLLLReduced b)
    {i j : Fin n} (hij : j.val + 1 = i.val) :
    ‖gramSchmidt ℝ b j‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by
  have hji : j < i := by omega
  have hcoeff := half_le_lovasz_factor (h.size_reduced i j hji)
  have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖gramSchmidt ℝ b j‖)
  linarith [hmul.trans (h.lovasz i j hij)]

/-- The earlier squared Gram–Schmidt length at `j` is at most `2^(i-j)` times the
later squared length at `i` in an LLL-reduced family for `j ≤ i`. -/
theorem lll_gramSchmidt_bound {b : Fin n → E} (h : IsLLLReduced b) {i j : Fin n} (hji : j ≤ i) :
    ‖gramSchmidt ℝ b j‖ ^ 2 ≤ (2 : ℝ) ^ (i.val - j.val) * ‖gramSchmidt ℝ b i‖ ^ 2 := by
  have bound (k : ℕ) (hjk : j.val ≤ k) (hkn : k < n) :
      ‖gramSchmidt ℝ b j‖ ^ 2 ≤ (2 : ℝ) ^ (k - j.val) * ‖gramSchmidt ℝ b ⟨k, hkn⟩‖ ^ 2 := by
    induction k, hjk using Nat.le_induction with
    | base => simp
    | succ k hjk ih =>
      have hk : k < n := Nat.lt_of_succ_lt hkn
      calc
        _ ≤ (2 : ℝ) ^ (k - j.val) * ‖gramSchmidt ℝ b ⟨k, hk⟩‖ ^ 2 := ih hk
        _ ≤ (2 : ℝ) ^ (k - j.val) * (2 * ‖gramSchmidt ℝ b ⟨k + 1, hkn⟩‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (h.gramSchmidt_bound_succ (i := ⟨k + 1, hkn⟩) (j := ⟨k, hk⟩)
            rfl) (by positivity)
        _ = _ := by rw [Nat.succ_sub hjk, pow_succ (2 : ℝ) (k - j.val), mul_assoc]
  exact bound i.val (Fin.le_iff_val_le_val.mp hji) i.isLt

/-- The first vector of a nonempty LLL-reduced family has squared length at most `2^(n-1)`
times the squared length of any nonzero vector in its integer span. -/
theorem lll_short_vector_factor {b : Fin n → E} (h : IsLLLReduced b) (hn : 0 < n)
    {x : E} (hx : x ∈ Submodule.span ℤ (Set.range b)) (hx0 : x ≠ 0) :
    ‖b ⟨0, hn⟩‖ ^ 2 ≤ (2 : ℝ) ^ (n - 1) * ‖x‖ ^ 2 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have hsum : (∑ i ∈ c.support, c i • b i) ≠ 0 := hx0
  obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨j, hj, hjmax⟩ := exists_max_image c.support id ⟨i, hi⟩
  have hjlater (k : Fin n) (hk : j < k) : c k = 0 := by
    by_contra hck
    exact hk.not_ge (hjmax k (Finsupp.mem_support_iff.mpr hck))
  have hnorm := norm_gramSchmidt_le_norm_sum_zsmul (𝕜 := ℝ) (b := b)
    (Finsupp.mem_support_iff.mp hj) hjlater
  have hfirst : gramSchmidt ℝ b ⟨0, hn⟩ = b ⟨0, hn⟩ := by
    -- On a successor-sized `Fin`, the locally finite order with bottom is the canonical one
    -- used by `gramSchmidt_bot`.
    cases n with
    | zero => omega
    | succ n => simpa only [bot_eq_zero, Fin.mk_zero'] using gramSchmidt_bot ℝ b
  calc
    ‖b ⟨0, hn⟩‖ ^ 2 ≤ (2 : ℝ) ^ j.val * ‖gramSchmidt ℝ b j‖ ^ 2 := by
      simpa only [hfirst, Fin.val_mk, Nat.sub_zero] using
        lll_gramSchmidt_bound h (i := j) (j := ⟨0, hn⟩)
          (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.val))
    _ ≤ (2 : ℝ) ^ (n - 1) * ‖c.sum (fun i a ↦ a • b i)‖ ^ 2 :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (sq_nonneg _) (by positivity)

section Examples

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private noncomputable def planar (a c d : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![a • e 0, c • e 0 + d • e 1]

private theorem norm_smul_sq_of_norm_eq_one {u : E} (hu : ‖u‖ = 1) (t : ℝ) :
    ‖t • u‖ ^ 2 = t ^ 2 := by
  simp [norm_smul, hu, Real.norm_eq_abs]

private theorem twoVector_coefficient {u v : E} (hu : ‖u‖ = 1) (hvu : inner ℝ v u = 0)
    (a c : ℝ) : lllCoefficient (![a • u, c • u + v] : Fin 2 → E) 1 0 = c / a := by
  have hzero := gramSchmidt_bot ℝ (![a • u, c • u + v] : Fin 2 → E)
  rw [bot_eq_zero, Matrix.cons_val_zero] at hzero
  rw [lllCoefficient_def, hzero, Matrix.cons_val_one, Matrix.cons_val_zero]
  by_cases ha : a = 0
  · simp [ha]
  · have huu : inner ℝ u u = 1 := by simp only [real_inner_self_eq_norm_sq, hu, one_pow]
    simp only [real_inner_smul_right, inner_add_left, real_inner_smul_left, huu, hvu, mul_one,
      mul_zero, add_zero, norm_smul_sq_of_norm_eq_one hu]
    field_simp

private theorem gramSchmidt_twoVector_one {u v : E} (hu : ‖u‖ = 1)
    (hvu : inner ℝ v u = 0) {a c : ℝ} (ha : a ≠ 0) :
    gramSchmidt ℝ (![a • u, c • u + v] : Fin 2 → E) 1 = v := by
  have h := gramSchmidt_add_sum_lllCoefficient_smul (![a • u, c • u + v] : Fin 2 → E) 1
  have hIio : Iio (1 : Fin 2) = {0} := by decide
  have hzero := gramSchmidt_bot ℝ (![a • u, c • u + v] : Fin 2 → E)
  rw [bot_eq_zero, Matrix.cons_val_zero] at hzero
  rw [hIio, Finset.sum_singleton, twoVector_coefficient hu hvu, hzero] at h
  simp only [smul_smul, div_mul_cancel₀ _ ha, Matrix.cons_val_one, Matrix.cons_val_zero] at h
  simpa [add_sub_cancel_right, add_comm (c • u) v] using congrArg (· - c • u) h

private theorem planar_coefficient (a c d : ℝ) :
    lllCoefficient (planar a c d) 1 0 = c / a := by
  have h10 : inner ℝ (e 1) (e 0) = 0 := OrthonormalBasis.inner_eq_zero e (by decide)
  simpa only [planar] using twoVector_coefficient (v := d • e 1)
    (OrthonormalBasis.norm_eq_one e 0) (by simp only [real_inner_smul_left, h10, mul_zero]) a c

private theorem planar_gramSchmidt_one {a c d : ℝ} (ha : a ≠ 0) :
    gramSchmidt ℝ (planar a c d) 1 = d • e 1 := by
  have h10 : inner ℝ (e 1) (e 0) = 0 := OrthonormalBasis.inner_eq_zero e (by decide)
  simpa only [planar] using gramSchmidt_twoVector_one (v := d • e 1)
    (OrthonormalBasis.norm_eq_one e 0) (by simp only [real_inner_smul_left, h10, mul_zero])
    (c := c) ha

private theorem planar_linearIndependent {a c d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) :
    LinearIndependent ℝ (planar a c d) := by
  have hbasis : (![e 0, e 1] : Fin 2 → _) = e := by
    funext i
    fin_cases i <;> rfl
  have hli : LinearIndependent ℝ ![e 0, e 1] :=
    hbasis.symm ▸ (OrthonormalBasis.orthonormal e).linearIndependent
  have hdet : a * d ≠ 0 * c := by simpa only [zero_mul] using mul_ne_zero ha hd
  simpa only [planar, zero_smul, add_zero] using
    (LinearIndependent.pair_add_smul_add_smul_iff a (0 : ℝ) c d).2 ⟨hli, hdet⟩

private theorem planar_reduced {a c d : ℝ} (ha : a ≠ 0)
    (hsize : |c / a| ≤ 1 / 2) (hlovasz : (3 / 4 - (c / a) ^ 2) * a ^ 2 ≤ d ^ 2) :
    IsLLLReduced (planar a c d) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hfactor := hhalf.trans_le (half_le_lovasz_factor hsize)
  have hd := sq_pos_iff.mp ((mul_pos hfactor (sq_pos_of_ne_zero ha)).trans_le hlovasz)
  have indices : ∀ {i j : Fin 2}, j < i → i = 1 ∧ j = 0 := by decide
  refine ⟨planar_linearIndependent ha hd, ?_, ?_⟩
  · intro i j hij
    obtain ⟨rfl, rfl⟩ := indices hij
    simpa only [planar_coefficient] using hsize
  · intro i j hij
    have hlt : j < i := by omega
    obtain ⟨rfl, rfl⟩ := indices hlt
    have hzero := gramSchmidt_bot ℝ (planar a c d)
    rw [bot_eq_zero] at hzero
    conv_rhs at hzero => rw [planar, Matrix.cons_val_zero]
    simpa only [planar_coefficient, hzero, planar_gramSchmidt_one ha,
      norm_smul_sq_of_norm_eq_one (OrthonormalBasis.norm_eq_one e _)] using hlovasz

example : lllCoefficient (planar 1 (1 / 2) 1) 1 0 = 1 / 2 ∧
    IsLLLReduced (planar 1 (1 / 2) 1) := by
  refine ⟨?_, planar_reduced (by norm_num) (by norm_num) (by norm_num)⟩
  rw [planar_coefficient, div_one]

example : lllCoefficient (planar 1 0 1) 1 0 = 0 ∧ IsLLLReduced (planar 1 0 1) := by
  refine ⟨?_, planar_reduced (by norm_num) (by norm_num) (by norm_num)⟩
  rw [planar_coefficient, zero_div]

-- The two size-reduced families below have different off-diagonal coefficients. Both violate
-- Lovász because the first Gram–Schmidt vector is too long.
example (c : ℝ) (hc : c = 0 ∨ c = 1) :
    |lllCoefficient (planar 2 c 1) 1 0| ≤ 1 / 2 ∧ ¬ IsLLLReduced (planar 2 c 1) := by
  constructor
  · rw [planar_coefficient]
    rcases hc with rfl | rfl <;> norm_num
  intro h
  have hl := h.lovasz 1 0 rfl
  have hzero := gramSchmidt_bot ℝ (planar 2 c 1)
  rw [bot_eq_zero] at hzero
  conv_rhs at hzero => rw [planar, Matrix.cons_val_zero]
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  simp only [planar_coefficient, hzero, planar_gramSchmidt_one htwo,
    norm_smul_sq_of_norm_eq_one (OrthonormalBasis.norm_eq_one e _)] at hl
  rcases hc with rfl | rfl <;> norm_num at hl

example : ¬ IsLLLReduced (planar 1 2 0) := by
  intro h
  have h0 : gramSchmidt ℝ (planar 1 2 0) 1 = 0 := by
    rw [planar_gramSchmidt_one one_ne_zero, zero_smul]
  exact gramSchmidt_ne_zero 1 h.linearIndependent h0

example : IsLLLReduced (planar 1 (1 / 2) (Real.sqrt (1 / 2))) ∧
    ‖gramSchmidt ℝ (planar 1 (1 / 2) (Real.sqrt (1 / 2))) 0‖ ^ 2 =
      2 * ‖gramSchmidt ℝ (planar 1 (1 / 2) (Real.sqrt (1 / 2))) 1‖ ^ 2 := by
  have hs := Real.sq_sqrt (x := 1 / 2) (by norm_num)
  refine ⟨planar_reduced one_ne_zero (by norm_num) (by rw [hs]; norm_num), ?_⟩
  have hzero := gramSchmidt_bot ℝ (planar 1 (1 / 2) (Real.sqrt (1 / 2)))
  rw [bot_eq_zero] at hzero
  conv_rhs at hzero => rw [planar, Matrix.cons_val_zero]
  simp only [hzero, planar_gramSchmidt_one (one_ne_zero : (1 : ℝ) ≠ 0),
    norm_smul_sq_of_norm_eq_one (OrthonormalBasis.norm_eq_one e _), hs]
  norm_num

example : lllCoefficient (![1, 1 / 2] : Fin 2 → ℝ) 1 0 = 1 / 2 := by
  have hu : ‖(1 : ℝ)‖ = 1 := norm_one
  have horth : inner ℝ (0 : ℝ) 1 = 0 := inner_zero_left _
  simpa [smul_eq_mul] using twoVector_coefficient hu horth 1 (1 / 2)

example :
    gramSchmidt ℝ (![1, 1] : Fin 2 → ℝ) 1 = 0 ∧
    lllCoefficient (![1, 1] : Fin 2 → ℝ) 0 1 = 0 ∧
    ¬ IsLLLReduced (![1, 1] : Fin 2 → ℝ) := by
  have hzero : gramSchmidt ℝ (![1, 1] : Fin 2 → ℝ) 1 = 0 := by
    apply gramSchmidt_eq_zero_iff_mem_span.mpr
    exact Submodule.subset_span ⟨0, by decide, rfl⟩
  exact ⟨hzero, lllCoefficient_eq_zero_of_gramSchmidt_eq_zero 0 hzero,
    fun h ↦ gramSchmidt_ne_zero 1 h.linearIndependent hzero⟩

example {b : Fin 1 → E} {x : E} (hx : x ∈ Submodule.span ℤ (Set.range b)) (hx0 : x ≠ 0) :
    ‖b 0‖ ≤ ‖x‖ := by
  have hb : b 0 ≠ 0 := by
    intro hb
    rw [Set.range_unique, Fin.default_eq_zero, hb,
      Submodule.span_singleton_eq_bot.mpr rfl] at hx
    exact hx0 (by simpa using hx)
  have h := (isLLLReduced_fin_one_iff b).2 hb
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simpa using lll_short_vector_factor h Nat.one_pos hx hx0)

-- Real coordinates do not give the integer-coordinate bound, even in rank one.
example : (1 / 2 : ℝ) ∈ Submodule.span ℝ (Set.range (![1] : Fin 1 → ℝ)) ∧
    ‖(1 / 2 : ℝ)‖ < ‖(1 : ℝ)‖ := by
  constructor
  · simp
  · norm_num [Real.norm_eq_abs]

end Examples

end TauCeti.InnerProductSpace
