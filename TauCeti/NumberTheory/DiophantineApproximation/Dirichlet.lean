/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import TauCeti.MeasureTheory.Group.GeometryOfNumbers

/-!
# Dirichlet's theorem for systems of linear forms

Let `A` be a real `m × n` matrix, viewed as a system of `m` linear forms in `n` variables.
Dirichlet's theorem says that for every `Q > 1` there is a nonzero integer vector `y` with
`‖y‖∞ ≤ Q` such that every coordinate of `A y` lies within `Q ^ (-n / m)` of an integer.
Specializing to a single column gives simultaneous approximation of `m` real numbers by
rationals with a common denominator, and to a single row gives small values of one linear
form. Under the condition that no nonzero integer vector is sent to an integer vector, the
same bounds hold with `Q` replaced by `‖y‖∞` for infinitely many solutions; these are the
lower bounds behind exponents of approximation.

## Main results

* `Matrix.exists_int_abs_sum_mul_sub_le`: for `P, δ ≥ 0` with `δ < 1` and `P ^ n δ ^ m ≥ 1`
  there is a nonzero `y ∈ ℤⁿ` with `|yⱼ| ≤ P` and `x ∈ ℤᵐ` with `|(A y)ᵢ - xᵢ| ≤ δ`.
* `Matrix.dirichlet_linearForms`: Dirichlet's theorem with the bounds `Q` and `Q ^ (-n / m)`.
* `Matrix.dirichlet_linearForms_infinite`: there are infinitely many solutions of
  `|(A y)ᵢ - xᵢ| ≤ ‖y‖∞ ^ (-n / m)`.
* `TauCeti.simultaneous_dirichlet`: for `α ∈ ℝᵐ` and `Q > 1` there are integers `x` and
  `0 < y ≤ Q ^ m` with `|xᵢ - αᵢ y| ≤ Q⁻¹`.
* `Matrix.exists_ne_zero_int_norm_mulVec_lt_of_exists_mulVec_eq_zero` gives nonzero integer
  vectors with arbitrarily small images when the real kernel is nontrivial.
* `TauCeti.dirichlet_linearForm_infinite`: the case of a single linear form.
* `Real.infinite_setOf_mul_abs_mul_sub_round_le_one`: for every real `α`, infinitely many
  `q ≥ 1` satisfy `q ‖q α‖ ≤ 1`, where `‖x‖ = |x - round x|`.
* `Real.infinite_setOf_mul_le_one`: for every pair of reals `α`, `β`, infinitely many `q ≥ 1`
  satisfy `q ‖q α‖ ‖q β‖ ≤ 1`.
* `Real.exists_rat_abs_sub_lt_and_den_le`: for every real `ξ` and real `X ≥ 1` there is a
  rational `r` with `r.den ≤ X` and `|ξ - r| < 1 / (r.den X)`.
* `TauCeti.one_div_mul_le_abs_div_sub_div`: in a linearly ordered field, distinct fractions
  `a/q ≠ a'/q'` with positive integer denominators satisfy `1/(q q') ≤ |a/q - a'/q'|`.
* `TauCeti.div_eq_div_of_abs_div_sub_div_lt`: two fractions `a / q`, `a' / q'` with
  `c² q² < H` and `c² q'² < H` that lie less than `c² / H` apart are equal.

## Implementation notes

The proof applies Minkowski's convex body theorem
(`MeasureTheory.exists_ne_zero_int_vec_mem_of_two_pow_le_volume`) to the integer lattice in
`ℝ^(κ ⊕ ι)` and the preimage of a box under the integral shear `(y, x) ↦ (y, A y - x)`, an
involution of determinant `±1`.

## References

* J.-H. Evertse, *Diophantine Approximation*, lecture notes, Chapter 1, Theorems 1.1, 1.3
  and 1.4, and Chapter 2, Corollaries 2.6 and 2.7 and Exercise 2.6.
* W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics 785, Chapter II.
-/

public section

open MeasureTheory Filter

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Dirichlet's theorem for linear forms, with general bounds.** Let `A` be a real matrix
with rows indexed by `ι` and columns indexed by the nonempty type `κ`. If `P, δ ≥ 0`,
`δ < 1` and `P ^ |κ| δ ^ |ι| ≥ 1`, then there are a nonzero integer vector `y` with
`|yⱼ| ≤ P` and an integer vector `x` with `|∑ⱼ Aᵢⱼ yⱼ - xᵢ| ≤ δ` for every `i`. -/
theorem exists_int_abs_sum_mul_sub_le [Nonempty κ] (A : Matrix ι κ ℝ) {P δ : ℝ}
    (hP : 0 ≤ P) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (h : 1 ≤ P ^ Fintype.card κ * δ ^ Fintype.card ι) :
    ∃ (y : κ → ℤ) (x : ι → ℤ), y ≠ 0 ∧ (∀ j, |(y j : ℝ)| ≤ P) ∧
      ∀ i, |∑ j, A i j * y j - x i| ≤ δ := by
  classical
  -- The shear `(y, x) ↦ (y, A y - x)` is an involution, so it has determinant `±1`.
  set M : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ := fromBlocks 1 0 A (-1)
  set T := toLin' M
  have hT : ∀ v, T v = Sum.elim (fun j ↦ v (.inl j))
      (fun i ↦ ∑ j, A i j * v (.inl j) - v (.inr i)) := fun v ↦ by
    ext (j | i) <;> simp [T, M, mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]
  have hTT : Function.Involutive T := fun v ↦ by
    ext (j | i) <;> simp [hT]
  have hdet : |LinearMap.det T| = 1 := by
    have h2 := congrArg LinearMap.det (LinearMap.ext hTT : T ∘ₗ T = LinearMap.id)
    rw [LinearMap.det_comp, LinearMap.det_id] at h2
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs, sq, h2])
  -- Minkowski's theorem for the integer lattice and the preimage of a box under the shear.
  set r : κ ⊕ ι → ℝ := Sum.elim (fun _ ↦ P) (fun _ ↦ δ)
  have _ : 0 ≤ r := fun k ↦ by cases k <;> simp [r, hP, hδ₀]
  set S := T ⁻¹' Set.Icc (-r) r
  have hsymm : ∀ v ∈ S, -v ∈ S := fun v hv ↦ by
    simp only [S, Set.mem_preimage, map_neg, Set.mem_Icc] at hv ⊢
    exact ⟨neg_le_neg hv.2, by simpa using neg_le_neg hv.1⟩
  have hcpt : IsCompact S := by
    have hS : T '' Set.Icc (-r) r = S := congrFun hTT.image_eq_preimage_symm _
    exact hS ▸ isCompact_Icc.image (LinearMap.continuous_of_finiteDimensional T)
  have hvol : 2 ^ Fintype.card (κ ⊕ ι) ≤ volume S := by
    rw [Measure.addHaar_preimage_linearMap _ (by simp [← abs_ne_zero, hdet]), abs_inv, hdet,
      inv_one, ENNReal.ofReal_one, one_mul, Real.volume_Icc_pi, Fintype.prod_sum_type,
      Fintype.card_sum]
    simp only [r, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, sub_neg_eq_add, Finset.prod_const,
      Finset.card_univ]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_pow zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (2 : ℝ) ^ (Fintype.card κ + Fintype.card ι)
        ≤ 2 ^ (Fintype.card κ + Fintype.card ι) * (P ^ Fintype.card κ * δ ^ Fintype.card ι) :=
          le_mul_of_one_le_right (by positivity) h
      _ = (P + P) ^ Fintype.card κ * (δ + δ) ^ Fintype.card ι := by ring
  obtain ⟨z, hz0, hzS⟩ := exists_ne_zero_int_vec_mem_of_two_pow_le_volume hsymm
    ((convex_Icc _ _).linear_preimage T) hcpt hvol
  have hk : ∀ k, |T (fun k ↦ (z k : ℝ)) k| ≤ r k := fun k ↦ abs_le.2 ⟨hzS.1 k, hzS.2 k⟩
  refine ⟨fun j ↦ z (.inl j), fun i ↦ z (.inr i), ?_, fun j ↦ by simpa [hT, r] using hk (.inl j),
    fun i ↦ by simpa [hT, r] using hk (.inr i)⟩
  -- If `y = 0`, then every `|xᵢ| ≤ δ < 1`, so the lattice point would be zero.
  intro hy
  have hy' : ∀ j, z (.inl j) = 0 := congrFun hy
  have hx : ∀ i, z (.inr i) = 0 := fun i ↦ by
    have := hk (.inr i)
    simp only [hT, hy', r, Sum.elim_inr, Int.cast_zero, mul_zero, Finset.sum_const_zero,
      zero_sub, abs_neg] at this
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this.trans_lt hδ₁)
  exact hz0 (funext fun k ↦ by cases k <;> simp [hy', hx])

/-- **Dirichlet's theorem for systems of linear forms.** Let `A` be a real matrix with
`m = |ι|` rows and `n = |κ| ≥ 1` columns, and let `Q > 1`. There are a nonzero integer
vector `y` with `|yⱼ| ≤ Q` and an integer vector `x` with `|∑ⱼ Aᵢⱼ yⱼ - xᵢ| ≤ Q ^ (-n / m)` for
every `i`. Without rows the second condition is empty. -/
theorem dirichlet_linearForms [Nonempty κ] (A : Matrix ι κ ℝ) {Q : ℝ}
    (hQ : 1 < Q) :
    ∃ (y : κ → ℤ) (x : ι → ℤ), y ≠ 0 ∧ (∀ j, |(y j : ℝ)| ≤ Q) ∧
      ∀ i, |∑ j, A i j * y j - x i| ≤ Q ^ (-(Fintype.card κ : ℝ) / Fintype.card ι) := by
  have hQ₀ : 0 < Q := zero_lt_one.trans hQ
  rcases isEmpty_or_nonempty ι with hι | _
  · exact ⟨1, isEmptyElim, one_ne_zero, fun j ↦ by simpa using hQ.le, isEmptyElim⟩
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  refine A.exists_int_abs_sum_mul_sub_le hQ₀.le (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hQ (div_neg_of_neg_of_pos (neg_lt_zero.2 hn) hm))
    (le_of_eq ?_)
  rw [← Real.rpow_mul_natCast hQ₀.le, div_mul_cancel₀ _ hm.ne', Real.rpow_neg hQ₀.le,
    Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]

/-- If `A y = x` for a nonzero integer vector `y` and an integer vector `x`, the multiples
`(k y, k x)` with `k ≥ 1` are infinitely many exact solutions of the approximation problem. -/
private theorem infinite_of_exists_int_sum_mul_eq (A : Matrix ι κ ℝ) {y : κ → ℤ} {x : ι → ℤ}
    (hy : y ≠ 0) (hx : ∀ i, ∑ j, A i j * y j = x i) :
    {p : (κ → ℤ) × (ι → ℤ) | p.1 ≠ 0 ∧ ∀ i, |∑ j, A i j * p.1 j - p.2 i| ≤
      ‖p.1‖ ^ (-(Fintype.card κ : ℝ) / Fintype.card ι)}.Infinite := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hy
  replace hj₀ : y j₀ ≠ 0 := hj₀
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ ↦ ((((m + 1 : ℕ) : ℤ) • y), (((m + 1 : ℕ) : ℤ) • x))) (fun m n h ↦ ?_)
    fun m ↦ ⟨fun h ↦ hj₀ ?_, fun i ↦ ?_⟩
  · have := congrFun (congrArg Prod.fst h) j₀
    simpa [hj₀] using this
  · have := congrFun h j₀
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero,
      Nat.add_one_ne_zero, false_or] at this
    exact this
  · have : ∑ j, A i j * (((m + 1 : ℕ) : ℤ) • y) j = ((m + 1 : ℕ) : ℝ) * x i := by
      rw [← hx i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
    have h2 : (((((m + 1 : ℕ) : ℤ) • x) i : ℤ) : ℝ) = ((m + 1 : ℕ) : ℝ) * x i := by simp
    dsimp only
    rw [this, h2, sub_self, abs_zero]
    positivity

/-- **Dirichlet's theorem for systems of linear forms, infinitely many solutions.** Let `A` be
a real matrix with `m = |ι|` rows and `n = |κ| ≥ 1` columns. Then infinitely many pairs of integer
vectors `(y, x)` with `y ≠ 0` satisfy `|∑ⱼ Aᵢⱼ yⱼ - xᵢ| ≤ ‖y‖ ^ (-n / m)` for every `i`, where
`‖y‖` is the sup norm. If `A y` is an integer vector for some nonzero integer vector `y`, the
multiples `(k y, k x)` are exact solutions. -/
theorem dirichlet_linearForms_infinite [Nonempty κ] (A : Matrix ι κ ℝ) :
    {p : (κ → ℤ) × (ι → ℤ) | p.1 ≠ 0 ∧ ∀ i, |∑ j, A i j * p.1 j - p.2 i| ≤
      ‖p.1‖ ^ (-(Fintype.card κ : ℝ) / Fintype.card ι)}.Infinite := by
  by_cases hA : ∀ y : κ → ℤ, (∀ i, ∃ k : ℤ, ∑ j, A i j * y j = k) → y = 0
  swap
  · -- An exact solution `A y = x` has all its multiples `(k y, k x)` as exact solutions.
    push Not at hA
    obtain ⟨y, hyx, hy⟩ := hA
    choose x hx using hyx
    exact A.infinite_of_exists_int_sum_mul_eq hy hx
  -- Without rows, the hypothesis would force every integer vector to vanish.
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    exact one_ne_zero (hA 1 isEmptyElim)
  have he : 0 < (Fintype.card κ : ℝ) / Fintype.card ι :=
    div_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 Fintype.card_pos)
  intro hS
  set S := {p : (κ → ℤ) × (ι → ℤ) | p.1 ≠ 0 ∧ ∀ i, |∑ j, A i j * p.1 j - p.2 i| ≤
    ‖p.1‖ ^ (-(Fintype.card κ : ℝ) / Fintype.card ι)}
  -- Every solution has a nonzero error vector, by the hypothesis on `A`.
  set err : (κ → ℤ) × (ι → ℤ) → ℝ := fun p ↦ ‖fun i ↦ ∑ j, A i j * p.1 j - p.2 i‖
  have herr : ∀ p ∈ S, 0 < err p := by
    rintro p ⟨hp, -⟩
    refine norm_pos_iff.2 fun h0 ↦ hp (hA _ fun i ↦ ⟨p.2 i, ?_⟩)
    simpa [sub_eq_zero] using congrFun h0 i
  -- Take `Q` so large that `Q ^ (-n / m)` is below every such error.
  obtain ⟨Q, hQ, hQS⟩ := ((eventually_gt_atTop 1).and <| (eventually_all_finite hS).2
    fun p hp ↦ (tendsto_rpow_neg_atTop he).eventually (gt_mem_nhds (herr p hp))).exists
  obtain ⟨y, x, hy, hyQ, hx⟩ := A.dirichlet_linearForms hQ
  have hyQ' : ‖y‖ ≤ Q :=
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j ↦ by simpa [Int.norm_eq_abs] using hyQ j
  simp only [neg_div] at hx hQS
  have hmem : (y, x) ∈ S := ⟨hy, fun i ↦ (hx i).trans <| by
    simpa only [neg_div] using
      Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hy) hyQ' (neg_nonpos.2 he.le)⟩
  refine (hQS _ hmem).not_ge ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_)
  simpa [Real.norm_eq_abs] using hx i

end Matrix

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Simultaneous Dirichlet approximation.** For real numbers `αᵢ`, `i ∈ ι`, and `Q > 1`
there are integers `xᵢ` and `0 < y ≤ Q ^ |ι|` with `|xᵢ - αᵢ y| ≤ Q⁻¹` for every `i`. -/
theorem simultaneous_dirichlet (α : ι → ℝ) {Q : ℝ} (hQ : 1 < Q) :
    ∃ (x : ι → ℤ) (y : ℤ), 0 < y ∧ (y : ℝ) ≤ Q ^ Fintype.card ι ∧
      ∀ i, |x i - α i * y| ≤ Q⁻¹ := by
  have hQ₀ : 0 < Q := zero_lt_one.trans hQ
  obtain ⟨y, x, hy, hyQ, hx⟩ := (Matrix.of fun i (_ : Unit) ↦ α i).exists_int_abs_sum_mul_sub_le
    (P := Q ^ Fintype.card ι) (by positivity) (by positivity) (inv_lt_one_of_one_lt₀ hQ)
    (by simp [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hQ₀.ne')])
  have hy0 : y () ≠ 0 := fun h ↦ hy (funext fun _ ↦ h)
  simp only [Fintype.univ_unit, Finset.sum_singleton, Matrix.of_apply] at hx
  rcases hy0.lt_or_gt with hneg | hpos
  · refine ⟨-x, -y (), neg_pos.2 hneg, ?_, fun i ↦ ?_⟩
    · simpa [abs_of_neg (Int.cast_lt_zero.2 hneg)] using hyQ ()
    · simpa [neg_add_eq_sub] using hx i
  · refine ⟨x, y (), hpos, ?_, fun i ↦ ?_⟩
    · simpa [abs_of_pos (Int.cast_pos.2 hpos)] using hyQ ()
    · simpa [abs_sub_comm] using hx i

open Matrix in
/-- If the kernel of a real matrix contains a nonzero vector, the images of nonzero integer
vectors have arbitrarily small sup norm. -/
theorem _root_.Matrix.exists_ne_zero_int_norm_mulVec_lt_of_exists_mulVec_eq_zero
    (A : Matrix κ ι ℝ) (hA : ∃ v ≠ 0, A *ᵥ v = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ‖A *ᵥ (fun i ↦ (z i : ℝ))‖ < ε := by
  -- Normalize one coordinate to ensure that the integer approximation is nonzero.
  obtain ⟨v, hv, hAv⟩ := hA
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  simp only [Pi.zero_apply] at hj
  let w := (v j)⁻¹ • v
  have hw : w j = 1 := by simp [w, hj]
  have hAw : A *ᵥ w = 0 := by simp [w, mulVec_smul, hAv]
  have hc : Continuous (fun x ↦ A *ᵥ x) := by
    simpa only [Matrix.coe_mulVecLin] using A.mulVecLin.continuous_of_finiteDimensional
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  obtain ⟨Q, hQ, hsmall⟩ := exists_gt (max 1 δ⁻¹) |>.imp fun _ h ↦ max_lt_iff.mp h
  obtain ⟨z, y, hy, _, hz⟩ := simultaneous_dirichlet w hQ
  refine ⟨z, ?_, ?_⟩
  · intro h
    have hl : (1 : ℝ) ≤ y := Int.cast_one_le_of_pos hy
    have hu := hz j
    rw [h, Pi.zero_apply, Int.cast_zero, hw, one_mul, zero_sub, abs_neg,
      abs_of_pos (zero_lt_one.trans_le hl)] at hu
    exact hl.not_gt (hu.trans_lt (inv_lt_one_of_one_lt₀ hQ))
  · have hdist : dist ((fun i ↦ (z i : ℝ)) - (y : ℝ) • w) 0 < δ := by
      rw [dist_zero_right]
      refine (pi_norm_lt_iff hδ).mpr fun i ↦ ?_
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm (y : ℝ), Real.norm_eq_abs]
      exact (hz i).trans_lt ((inv_lt_comm₀ (zero_lt_one.trans hQ) hδ).mpr hsmall)
    have hlt := hd hdist
    simpa only [mulVec_sub, mulVec_smul, hAw, smul_zero, sub_zero, mulVec_zero,
      dist_zero_right] using hlt

/-- **Dirichlet's theorem for one linear form, infinitely many solutions.** Let `αⱼ`, `j ∈ κ`,
be real numbers and `n = |κ| ≥ 1`. Then infinitely many pairs `(x, y)` with `y ≠ 0` satisfy
`|∑ⱼ αⱼ yⱼ - x| ≤ ‖y‖ ^ (-n)`, where `‖y‖` is the sup norm. -/
theorem dirichlet_linearForm_infinite [Nonempty κ] (α : κ → ℝ) :
    {p : ℤ × (κ → ℤ) | p.2 ≠ 0 ∧
      |∑ j, α j * p.2 j - p.1| ≤ ‖p.2‖ ^ (-(Fintype.card κ : ℝ))}.Infinite := by
  refine Set.infinite_of_injOn_mapsTo (f := fun p : (κ → ℤ) × (Unit → ℤ) ↦ (p.2 (), p.1))
    (fun p _ q _ h ↦ ?_) (fun p hp ↦ ?_)
    (Matrix.of fun (_ : Unit) j ↦ α j).dirichlet_linearForms_infinite
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 (funext fun _ ↦ h.1)
  · simpa [Unique.forall_iff] using hp

/-- A rational number times a multiple of its denominator is an integer, so it has distance `0`
from the nearest integer. -/
theorem _root_.Rat.abs_den_mul_sub_round_eq_zero (r : ℚ) (n : ℕ) :
    |((n * r.den : ℕ) : ℝ) * r - round (((n * r.den : ℕ) : ℝ) * r)| = 0 := by
  have h : ((n * r.den : ℕ) : ℝ) * r = ((n * r.num : ℤ) : ℝ) := by
    push_cast
    rw [mul_assoc]
    exact congrArg _ (by exact_mod_cast r.den_mul_eq_num)
  rw [h, round_intCast, sub_self, abs_zero]

/-- **Dirichlet's theorem, nearest-integer form.** For every real `α`, infinitely many natural
numbers `q ≥ 1` satisfy `q ‖q α‖ ≤ 1`. -/
theorem _root_.Real.infinite_setOf_mul_abs_mul_sub_round_le_one (α : ℝ) :
    {q : ℕ | 0 < q ∧ q * |q * α - round (q * α)| ≤ 1}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  by_cases hα : Irrational α
  · -- The distances `‖k α‖` with `1 ≤ k ≤ N` are positive, so Dirichlet's theorem with a large
    -- parameter `n` produces some `k > N`.
    have hpos (k : ℕ) (hk : k ∈ Finset.Icc 1 N) : 0 < |k * α - round (k * α)| :=
      abs_pos.mpr <| sub_ne_zero.mpr <|
        (hα.natCast_mul (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)).ne_int _
    have hev : ∀ᶠ n : ℕ in atTop,
        0 < n ∧ ∀ k ∈ Finset.Icc 1 N, 1 / ((n : ℝ) + 1) < |k * α - round (k * α)| :=
      (eventually_gt_atTop 0).and <| (eventually_all_finset _).mpr fun k hk ↦
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (hpos k hk))
    obtain ⟨n, hn, hnN⟩ := hev.exists
    obtain ⟨k, hk, hkn, hkα⟩ := Real.exists_nat_abs_mul_sub_round_le α hn
    refine ⟨k, ⟨hk, ?_⟩, ?_⟩
    · calc (k : ℝ) * |k * α - round (k * α)| ≤ n * (1 / (n + 1)) := by gcongr
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    · by_contra hkN
      exact (hnN k (Finset.mem_Icc.mpr ⟨hk, not_lt.mp hkN⟩)).not_ge hkα
  · -- A rational `α = r` has `‖q α‖ = 0` at every multiple `q` of `den r`.
    obtain ⟨r, rfl⟩ := not_not.mp hα
    refine ⟨(N + 1) * r.den, ⟨Nat.mul_pos N.succ_pos r.den_pos, ?_⟩, ?_⟩
    · rw [r.abs_den_mul_sub_round_eq_zero, mul_zero]
      exact zero_le_one
    · exact (Nat.lt_succ_self N).trans_le (Nat.le_mul_of_pos_right _ r.den_pos)

/-- For all real `α`, `β`, infinitely many `y ≥ 1` satisfy `y ‖y α‖ ‖y β‖ ≤ 1`. -/
theorem _root_.Real.infinite_setOf_mul_le_one (α β : ℝ) :
    {y : ℕ | 0 < y ∧ y * |y * α - round (y * α)| * |y * β - round (y * β)| ≤ 1}.Infinite := by
  refine Set.Infinite.mono ?_ α.infinite_setOf_mul_abs_mul_sub_round_le_one
  rintro y ⟨hy, hyα⟩
  refine ⟨hy, ?_⟩
  exact (mul_le_of_le_one_right (by positivity) ((abs_sub_round _).trans (by norm_num))).trans hyα

/-- **Dirichlet's approximation theorem with a real bound.** For every real `ξ` and real `X ≥ 1`
there is a rational `r` with `r.den ≤ X` and `|ξ - r| < 1 / (r.den X)`. -/
theorem _root_.Real.exists_rat_abs_sub_lt_and_den_le (ξ : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    ∃ r : ℚ, |ξ - r| < 1 / (r.den * X) ∧ (r.den : ℝ) ≤ X := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le ξ (Nat.floor_pos.2 hX)
  refine ⟨r, hr.trans_lt ?_, (Nat.cast_le.2 hden).trans (Nat.floor_le (by linarith))⟩
  rw [mul_comm (r.den : ℝ)]
  gcongr
  exact Nat.lt_floor_add_one X

/-- In a linearly ordered field, distinct fractions `a/q ≠ a'/q'` with positive integer
denominators are at distance at least `1/(q q')`, since `a q' - q a'` is a nonzero integer. -/
theorem one_div_mul_le_abs_div_sub_div {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a a' q q' : ℤ} (hq : 0 < q) (hq' : 0 < q')
    (h : (a : K) / q ≠ a' / q') : 1 / ((q : K) * q') ≤ |(a : K) / q - a' / q'| := by
  have hq0 : (0 : K) < q := by exact_mod_cast hq
  have hq0' : (0 : K) < q' := by exact_mod_cast hq'
  have hne : a * q' - q * a' ≠ 0 := by
    refine fun h' => h ?_
    rw [div_eq_div_iff hq0.ne' hq0'.ne', mul_comm (a' : K)]
    exact_mod_cast sub_eq_zero.1 h'
  have hone : (1 : K) ≤ |((a * q' - q * a' : ℤ) : K)| := by
    exact_mod_cast Int.one_le_abs hne
  push_cast at hone
  rw [div_sub_div _ _ hq0.ne' hq0'.ne', abs_div, abs_of_pos (mul_pos hq0 hq0')]
  exact div_le_div_of_nonneg_right hone (mul_pos hq0 hq0').le

/-- Two fractions with `c² q² < H` and `c² q'² < H` that lie less than `c² / H` apart are
equal. -/
theorem div_eq_div_of_abs_div_sub_div_lt {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a a' q q' : ℤ} {c H : K} (hq : 0 < q) (hq' : 0 < q')
    (hH : c ^ 2 * (q : K) ^ 2 < H) (hH' : c ^ 2 * (q' : K) ^ 2 < H)
    (h : |(a : K) / q - a' / q'| < c ^ 2 / H) : (a : K) / q = a' / q' := by
  by_contra hne
  have hlow := one_div_mul_le_abs_div_sub_div hq hq' hne
  have hq0 : (0 : K) < q := by exact_mod_cast hq
  have hq0' : (0 : K) < q' := by exact_mod_cast hq'
  have hH0 : 0 < H := lt_of_le_of_lt (by positivity) hH
  have hqq : c ^ 2 * ((q : K) * q') < H := by
    by_contra! hc
    nlinarith [mul_lt_mul'' hH hH' (by positivity) (by positivity),
      mul_self_le_mul_self hH0.le hc]
  have hlt : c ^ 2 / H < 1 / ((q : K) * q') := by
    rw [div_lt_div_iff₀ hH0 (mul_pos hq0 hq0')]
    linarith
  linarith

end TauCeti
