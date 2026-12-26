/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Field
import TauCeti.Algebra.Order.Field.Basic

/-!
# Bernstein ellipses

We define `bernsteinEllipse` by the sum of distances to its foci. Its openness, nesting,
real interval inclusion and Joukowski membership are given by `isOpen_bernsteinEllipse`,
`bernsteinEllipse_mono`, `ofReal_mem_bernsteinEllipse_of_mem_Icc` and
`joukowski_mem_bernsteinEllipse_iff`; by `joukowski_mem_bernsteinEllipse_iff_of_ne_zero`, for
`1 ≤ ρ` the nonzero points with Joukowski image in the ellipse form the annulus
`ρ⁻¹ < ‖w‖ < ρ`. The parameter can be inverted by `bernsteinEllipse_inv`, and the nesting and
Joukowski criteria use `strictMonoOn_add_inv` for the focal-distance threshold. The closure of an
ellipse is compact (`isCompact_closure_bernsteinEllipse`), its points have focal distances summing
to at most `ρ + ρ⁻¹` (`norm_sub_one_add_norm_add_one_le_of_mem_closure_bernsteinEllipse`), and,
for `1 ≤ ρ < σ`, the closure of the ellipse of parameter `ρ` lies in that of parameter `σ`
(`closure_bernsteinEllipse_subset`). For `1 ≤ ρ`,
`ofReal_mem_bernsteinEllipse_iff` and `ofReal_mul_I_mem_bernsteinEllipse_iff` give exact
membership criteria for real points `α` with `1 ≤ α` and imaginary points `β * Complex.I` with
`0 ≤ β`, respectively. Analyticity on Bernstein ellipses controls the decay of Chebyshev
coefficients and the convergence rate of polynomial approximation (Trefethen, Chapter 8).
`norm_eval_le_of_mem_bernsteinEllipse` proves Bernstein’s polynomial bound using
`Complex.exists_one_le_norm_and_joukowski_eq` and the exterior growth estimate
`Polynomial.norm_eval_joukowski_le_of_one_le_norm` from the maximum modulus principle. The
ellipse of parameter `1` is empty (`bernsteinEllipse_one`), the points whose focal distances sum
to at most `2` are exactly the real points of `[-1, 1]`
(`norm_sub_one_add_norm_add_one_le_two_iff`), and the ellipse of parameter `ρ ≥ 1`
is the union of the ellipses of smaller parameters `s > 1` (`exists_lt_mem_bernsteinEllipse`).
As the parameter decreases to `1` the closed ellipses shrink to `[-1, 1]`, so every open set
containing `[-1, 1]` contains one of them (`exists_closure_bernsteinEllipse_subset`).
A function complex differentiable on an ellipse of parameter `ρ > 1` is continuous on `[-1, 1]`
(`continuousOn_ofReal_of_differentiableOn_bernsteinEllipse`).

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Chapter 8.
-/

public section

namespace TauCeti

/-- The open Bernstein ellipse with foci `1` and `-1` in `ℂ` is the strict sublevel set
of the sum of focal distances at `ρ + ρ⁻¹`.
Use `mem_bernsteinEllipse_iff` to simplify membership without unfolding the set itself. -/
def bernsteinEllipse (ρ : ℝ) : Set ℂ :=
  {z | ‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹}

/-- A point belongs to `bernsteinEllipse ρ` if and only if its distances to the two foci
sum to less than `ρ + ρ⁻¹`. -/
@[simp] theorem mem_bernsteinEllipse_iff {ρ : ℝ} {z : ℂ} :
    z ∈ bernsteinEllipse ρ ↔ ‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹ :=
  Iff.rfl

/-- Inverting the parameter of a Bernstein ellipse leaves its focal-distance threshold unchanged. -/
@[simp] theorem bernsteinEllipse_inv (ρ : ℝ) : bernsteinEllipse ρ⁻¹ = bernsteinEllipse ρ := by
  ext z
  simp only [mem_bernsteinEllipse_iff, inv_inv, add_comm ρ⁻¹ ρ]

/-- The strict focal-distance inequality defining `bernsteinEllipse ρ` gives an open set. -/
theorem isOpen_bernsteinEllipse (ρ : ℝ) : IsOpen (bernsteinEllipse ρ) :=
  isOpen_lt (by fun_prop) continuous_const

/-- The closure of a Bernstein ellipse is compact. -/
theorem isCompact_closure_bernsteinEllipse (ρ : ℝ) : IsCompact (closure (bernsteinEllipse ρ)) := by
  refine (Metric.isBounded_ball (x := (1 : ℂ)) (r := ρ + ρ⁻¹)).subset (fun z hz ↦ ?_)
    |>.isCompact_closure
  rw [mem_bernsteinEllipse_iff] at hz
  rw [mem_ball_iff_norm]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt hz

/-- On the closure of `bernsteinEllipse ρ` the focal distances sum to at most `ρ + ρ⁻¹`. -/
theorem norm_sub_one_add_norm_add_one_le_of_mem_closure_bernsteinEllipse {ρ : ℝ} {z : ℂ}
    (hz : z ∈ closure (bernsteinEllipse ρ)) : ‖z - 1‖ + ‖z + 1‖ ≤ ρ + ρ⁻¹ :=
  le_on_closure (fun _ hw ↦ (mem_bernsteinEllipse_iff.1 hw).le) (by fun_prop)
    continuousOn_const hz

/-- Bernstein ellipses are nested as their parameter increases from `1`. -/
theorem bernsteinEllipse_mono {ρ σ : ℝ} (hρ : 1 ≤ ρ) (hρσ : ρ ≤ σ) :
    bernsteinEllipse ρ ⊆ bernsteinEllipse σ := by
  intro z hz
  rw [mem_bernsteinEllipse_iff] at hz ⊢
  exact hz.trans_le (strictMonoOn_add_inv.monotoneOn hρ (hρ.trans hρσ) hρσ)

/-- As the parameter increases strictly from `1`, the closure of a Bernstein ellipse lies in the
larger ellipse. -/
theorem closure_bernsteinEllipse_subset {ρ σ : ℝ} (hρ : 1 ≤ ρ) (hρσ : ρ < σ) :
    closure (bernsteinEllipse ρ) ⊆ bernsteinEllipse σ := by
  intro z hz
  exact mem_bernsteinEllipse_iff.2 <|
    (norm_sub_one_add_norm_add_one_le_of_mem_closure_bernsteinEllipse hz).trans_lt
      (strictMonoOn_add_inv hρ (hρ.trans hρσ.le) hρσ)

/-- Every real point in `[-1, 1]` lies in the Bernstein ellipse of parameter `ρ > 1`. -/
theorem ofReal_mem_bernsteinEllipse_of_mem_Icc {ρ x : ℝ} (hρ : 1 < ρ)
    (hx : x ∈ Set.Icc (-1) 1) : (x : ℂ) ∈ bernsteinEllipse ρ := by
  have hbound : (1 : ℝ) + 1⁻¹ < ρ + ρ⁻¹ :=
    strictMonoOn_add_inv (Set.mem_Ici.mpr le_rfl) hρ.le hρ
  rw [mem_bernsteinEllipse_iff]
  simp only [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2),
    abs_of_nonneg (by linarith only [hx.1] : 0 ≤ x + 1)]
  rw [inv_one] at hbound
  linarith only [hbound]

/-- A function complex differentiable on the Bernstein ellipse of parameter `ρ > 1` is continuous
on `[-1, 1]`. -/
theorem continuousOn_ofReal_of_differentiableOn_bernsteinEllipse {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {ρ : ℝ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) :
    ContinuousOn (fun x : ℝ ↦ f x) (Set.Icc (-1) 1) :=
  hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
    fun _ hx ↦ ofReal_mem_bernsteinEllipse_of_mem_Icc hρ hx

/-- For `1 ≤ ρ` and `1 ≤ ‖w‖`, the Joukowski image of `w` is in the Bernstein ellipse
exactly when `‖w‖ < ρ`. -/
@[simp high] theorem joukowski_mem_bernsteinEllipse_iff {ρ : ℝ} {w : ℂ}
    (hρ : 1 ≤ ρ) (hw : 1 ≤ ‖w‖) :
    (w + w⁻¹) / 2 ∈ bernsteinEllipse ρ ↔ ‖w‖ < ρ := by
  have hw₀ : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have hne : w ≠ 0 := norm_pos_iff.mp hw₀
  have hsub : (w + w⁻¹) / 2 - 1 = (w - 1) ^ 2 / (2 * w) := by
    field
  have hadd : (w + w⁻¹) / 2 + 1 = (w + 1) ^ 2 / (2 * w) := by
    field
  have hpar : ‖w - 1‖ ^ 2 + ‖w + 1‖ ^ 2 = 2 * (‖w‖ ^ 2 + 1) := by
    simpa only [add_comm (‖w + 1‖ ^ 2), norm_one, one_pow] using
      parallelogram_law_with_norm ℂ w (1 : ℂ)
  rw [mem_bernsteinEllipse_iff, hsub, hadd]
  simp only [norm_div, norm_pow, norm_mul, Complex.norm_two, ← add_div, hpar]
  have hquot : 2 * (‖w‖ ^ 2 + 1) / (2 * ‖w‖) = ‖w‖ + ‖w‖⁻¹ := by
    field_simp [hw₀.ne']
  rw [hquot]
  exact strictMonoOn_add_inv.lt_iff_lt hw hρ

/-- For `1 ≤ ρ` and `w ≠ 0`, the Joukowski image of `w` is in the Bernstein ellipse exactly
when `w` lies in the open annulus `ρ⁻¹ < ‖w‖ < ρ`. -/
theorem joukowski_mem_bernsteinEllipse_iff_of_ne_zero {ρ : ℝ} {w : ℂ}
    (hρ : 1 ≤ ρ) (hw : w ≠ 0) :
    (w + w⁻¹) / 2 ∈ bernsteinEllipse ρ ↔ ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ := by
  have hw₀ : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  rcases le_or_gt 1 ‖w‖ with h1 | h1
  · rw [joukowski_mem_bernsteinEllipse_iff hρ h1]
    refine ⟨fun h ↦ ⟨(inv_lt_one_of_one_lt₀ (h1.trans_lt h)).trans_le h1, h⟩, And.right⟩
  · have h1' : 1 ≤ ‖w⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ hw₀).mpr h1 |>.le
    have hJ : (w + w⁻¹) / 2 = (w⁻¹ + w⁻¹⁻¹) / 2 := by rw [inv_inv, add_comm]
    rw [hJ, joukowski_mem_bernsteinEllipse_iff hρ h1', norm_inv, inv_lt_comm₀ hw₀ hρ₀]
    exact ⟨fun h ↦ ⟨h, h1.trans_le hρ⟩, And.left⟩

/-- For `1 ≤ α`, the sum of the focal distances at `α` is `2 * α`, so membership in
`bernsteinEllipse ρ` is equivalent to `2 * α < ρ + ρ⁻¹`. -/
theorem ofReal_mem_bernsteinEllipse_iff_two_mul_lt {ρ α : ℝ} (hα : 1 ≤ α) :
    (α : ℂ) ∈ bernsteinEllipse ρ ↔ 2 * α < ρ + ρ⁻¹ := by
  have hα₀ : 0 ≤ α := zero_le_one.trans hα
  have hnorm : ‖(α : ℂ) - 1‖ + ‖(α : ℂ) + 1‖ = 2 * α := by
    simp only [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hα),
      abs_of_nonneg (add_nonneg hα₀ zero_le_one)]
    ring
  rw [mem_bernsteinEllipse_iff, hnorm]

/-- For `1 ≤ ρ` and `1 ≤ α`, the real point `α` belongs to `bernsteinEllipse ρ`
exactly when `α + Real.sqrt (α ^ 2 - 1) < ρ`. -/
@[simp high] theorem ofReal_mem_bernsteinEllipse_iff {ρ α : ℝ} (hρ : 1 ≤ ρ) (hα : 1 ≤ α) :
    (α : ℂ) ∈ bernsteinEllipse ρ ↔ α + Real.sqrt (α ^ 2 - 1) < ρ := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have hsq : 2 * α < ρ + ρ⁻¹ ↔ α ^ 2 - 1 < (ρ - α) ^ 2 := by
    rw [← mul_lt_mul_iff_left₀ hρ₀, add_mul, inv_mul_cancel₀ hρ₀.ne']
    constructor <;> intro h <;> nlinarith only [h]
  rw [ofReal_mem_bernsteinEllipse_iff_two_mul_lt hα, ← lt_sub_iff_add_lt']
  constructor
  · intro h
    have hinv : ρ⁻¹ ≤ ρ := (inv_le_one_of_one_le₀ hρ).trans hρ
    have hpos : 0 < ρ - α := by linarith only [h, hinv]
    exact (Real.sqrt_lt' hpos).mpr (hsq.mp h)
  · intro h
    have hpos : 0 < ρ - α := (Real.sqrt_nonneg _).trans_lt h
    exact hsq.mpr ((Real.sqrt_lt' hpos).mp h)

/-- For `1 ≤ ρ` and `0 ≤ β`, the imaginary point `β * Complex.I` belongs to
`bernsteinEllipse ρ` exactly when `β + Real.sqrt (β ^ 2 + 1) < ρ`. -/
@[simp high] theorem ofReal_mul_I_mem_bernsteinEllipse_iff {ρ β : ℝ} (hρ : 1 ≤ ρ) (hβ : 0 ≤ β) :
    (β : ℂ) * Complex.I ∈ bernsteinEllipse ρ ↔ β + Real.sqrt (β ^ 2 + 1) < ρ := by
  have hminus : ‖(β : ℂ) * Complex.I - 1‖ = Real.sqrt (β ^ 2 + 1) := by
    rw [sub_eq_add_neg, add_comm, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      Complex.norm_add_mul_I]
    norm_num only [neg_sq, one_pow, add_comm]
  have hplus : ‖(β : ℂ) * Complex.I + 1‖ = Real.sqrt (β ^ 2 + 1) := by
    rw [add_comm, ← Complex.ofReal_one, Complex.norm_add_mul_I]
    norm_num only [one_pow, add_comm]
  set α := Real.sqrt (β ^ 2 + 1) with hαdef
  have hα : 1 ≤ α := by
    rw [hαdef]
    exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg β])
  have hsq : α ^ 2 = β ^ 2 + 1 := by rw [hαdef, Real.sq_sqrt (by positivity)]
  have hroot : Real.sqrt (α ^ 2 - 1) = β := by
    rw [hsq, add_sub_cancel_right, Real.sqrt_sq hβ]
  have hmem : (β : ℂ) * Complex.I ∈ bernsteinEllipse ρ ↔ (α : ℂ) ∈ bernsteinEllipse ρ := by
    rw [mem_bernsteinEllipse_iff, hminus, hplus, ← two_mul,
      ofReal_mem_bernsteinEllipse_iff_two_mul_lt hα]
  rw [hmem, ofReal_mem_bernsteinEllipse_iff hρ hα, hroot, add_comm α β]

/-- Every complex point is a Joukowski image of a point with norm at least one. -/
theorem _root_.Complex.exists_one_le_norm_and_joukowski_eq (z : ℂ) :
    ∃ w : ℂ, 1 ≤ ‖w‖ ∧ (w + w⁻¹) / 2 = z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 1) (n := 2) (by decide)
  have hmul : (z + s) * (z - s) = 1 := by linear_combination -hs
  have hne : z + s ≠ 0 := left_ne_zero_of_mul_eq_one hmul
  have hinv : (z + s)⁻¹ = z - s := (mul_eq_one_iff_inv_eq₀ hne).mp hmul
  have heq : ((z + s) + (z + s)⁻¹) / 2 = z := by rw [hinv]; ring
  by_cases hw : 1 ≤ ‖z + s‖
  · exact ⟨z + s, hw, heq⟩
  · refine ⟨(z + s)⁻¹, ?_, ?_⟩
    · rw [norm_inv, one_le_inv₀]
      · exact (lt_of_not_ge hw).le
      · exact norm_pos_iff.mpr hne
    · rw [inv_inv, add_comm, heq]

/-- A polynomial bounded by `M` on `[-1, 1]` grows at most as `‖w‖ ^ d * M` at
the Joukowski image of `w` outside the open unit disk, where `d` bounds its degree. -/
theorem _root_.Polynomial.norm_eval_joukowski_le_of_one_le_norm (p : Polynomial ℂ)
    {d : ℕ} (hp : p.natDegree ≤ d) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ M)
    {w : ℂ} (hw : 1 ≤ ‖w‖) : ‖p.eval ((w + w⁻¹) / 2)‖ ≤ ‖w‖ ^ d * M := by
  have hwpos : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have hwne : w ≠ 0 := norm_pos_iff.mp hwpos
  -- Clearing the negative powers gives a holomorphic function even at the origin.
  let q (v : ℂ) := ∑ i ∈ Finset.range (d + 1),
    p.coeff i * ((v ^ 2 + 1) / 2) ^ i * v ^ (d - i)
  have hq {v : ℂ} (hv : v ≠ 0) : q v = p.eval ((v + v⁻¹) / 2) * v ^ d := by
    have hbase : (v ^ 2 + 1) / 2 = ((v + v⁻¹) / 2) * v := by field_simp
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hpow : v ^ i * v ^ (d - i) = v ^ d := by rw [← pow_add, Nat.add_sub_cancel' hi']
    simp only [hbase, mul_pow, mul_assoc, hpow]
  have hd : Differentiable ℂ q := by fun_prop
  have hb (v : ℂ) (hv : v ∈ frontier (Metric.ball (0 : ℂ) 1)) : ‖q v‖ ≤ M := by
    have hn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (Metric.frontier_ball_subset_sphere hv)
    have hvne : v ≠ 0 := norm_pos_iff.mp (hn ▸ zero_lt_one)
    have hj : (v + v⁻¹) / 2 = (v.re : ℂ) := by
      rw [Complex.inv_eq_conj hn, ← Complex.re_eq_add_conj]
    have hre : v.re ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ((Complex.abs_re_le_norm v).trans_eq hn)
    simpa only [hq hvne, hj, norm_mul, norm_pow, hn, one_pow, mul_one] using hM _ hre
  have hv : w⁻¹ ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, norm_inv]
    exact (inv_le_one₀ hwpos).mpr hw
  rw [mul_comm, ← div_inv_eq_mul, ← inv_pow]
  apply (le_div_iff₀ (pow_pos (inv_pos.mpr hwpos) d)).mpr
  simpa only [hq (inv_ne_zero hwne), inv_inv, add_comm w⁻¹ w, norm_mul, norm_pow, norm_inv] using
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd.diffContOnCl hb hv

/-- Bernstein’s lemma: if a complex polynomial of degree at most `d` is bounded by `M`
on `[-1, 1]`, it is bounded by `ρ ^ d * M` on `bernsteinEllipse ρ` for `1 ≤ ρ`
(Trefethen, proof of Theorem 8.3). -/
theorem norm_eval_le_of_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 ≤ ρ) {d : ℕ}
    {p : Polynomial ℂ} (hp : p.natDegree ≤ d) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (x : ℂ)‖ ≤ M)
    {z : ℂ} (hz : z ∈ bernsteinEllipse ρ) :
    ‖p.eval z‖ ≤ ρ ^ d * M := by
  obtain ⟨w, hw, rfl⟩ := Complex.exists_one_le_norm_and_joukowski_eq z
  have hwρ : ‖w‖ < ρ := (joukowski_mem_bernsteinEllipse_iff hρ hw).mp hz
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 1 (by norm_num))
  calc
    ‖p.eval ((w + w⁻¹) / 2)‖ ≤ ‖w‖ ^ d * M := p.norm_eval_joukowski_le_of_one_le_norm hp hM hw
    _ ≤ ρ ^ d * M := by gcongr

/-- The sum of the focal distances of any point is at least `2`, the distance between the foci,
so the Bernstein ellipse of parameter `1` is empty. -/
@[simp] theorem bernsteinEllipse_one : bernsteinEllipse 1 = ∅ := by
  ext z
  simp only [mem_bernsteinEllipse_iff, inv_one, Set.mem_empty_iff_false, iff_false, not_lt]
  have h := norm_sub_le (z + 1) (z - 1)
  rw [add_sub_sub_cancel, one_add_one_eq_two, Complex.norm_two] at h
  linarith only [h]

/-- Every point of the Bernstein ellipse of parameter `ρ ≥ 1` lies in the Bernstein ellipse of
some parameter `s` with `1 < s < ρ`. -/
theorem exists_lt_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 ≤ ρ) {z : ℂ}
    (hz : z ∈ bernsteinEllipse ρ) : ∃ s, 1 < s ∧ s < ρ ∧ z ∈ bernsteinEllipse s := by
  have hρ1 : 1 < ρ := hρ.lt_of_ne fun h ↦ by simp [← h] at hz
  rw [mem_bernsteinEllipse_iff] at hz
  -- `s + s⁻¹` is continuous at `ρ`, so it stays above the focal-distance sum just below `ρ`.
  have hcont : ContinuousAt (fun s : ℝ ↦ s + s⁻¹) ρ :=
    continuousAt_id.add (continuousAt_inv₀ (by linarith only [hρ1]))
  obtain ⟨s, hs, hs1, hsρ⟩ := ((hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (lt_mem_nhds hz)).and (Ioo_mem_nhdsLT hρ1) |>.exists
  exact ⟨s, hs1, hsρ, hs⟩

/-- The focal distances of a point sum to at most `2`, the distance between the foci, exactly when
it is a real point of `[-1, 1]`. -/
theorem norm_sub_one_add_norm_add_one_le_two_iff {z : ℂ} :
    ‖z - 1‖ + ‖z + 1‖ ≤ 2 ↔ ∃ x ∈ Set.Icc (-1 : ℝ) 1, (x : ℂ) = z := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have h₁ : |z.re - 1| ≤ ‖z - 1‖ := by simpa using Complex.abs_re_le_norm (z - 1)
    have h₂ : |z.re + 1| ≤ ‖z + 1‖ := by simpa using Complex.abs_re_le_norm (z + 1)
    have ha := le_abs_self (z.re - 1)
    have hb := neg_abs_le (z.re - 1)
    have hc := le_abs_self (z.re + 1)
    have hd := neg_abs_le (z.re + 1)
    -- Off the real axis the first focal distance exceeds `|re z - 1|`, and the sum exceeds `2`.
    have him : z.im = 0 := by
      by_contra him
      have h₃ : |z.re - 1| < ‖z - 1‖ := by
        simpa using (Complex.abs_re_lt_norm (z := z - 1)).2 (by simpa)
      linarith
    exact ⟨z.re, ⟨by linarith, by linarith⟩, Complex.ext (by simp) (by simp [him])⟩
  · rintro ⟨x, hx, rfl⟩
    simp only [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonneg (by linarith only [hx.1] : 0 ≤ x + 1)]
    linarith only

/-- Every open set containing `[-1, 1]` contains the closure of a Bernstein ellipse of some
parameter `ρ > 1`: these closures are compact and shrink to `[-1, 1]` as `ρ` decreases to `1`. -/
theorem exists_closure_bernsteinEllipse_subset {U : Set ℂ} (hU : IsOpen U)
    (hIcc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (x : ℂ) ∈ U) :
    ∃ ρ > 1, closure (bernsteinEllipse ρ) ⊆ U := by
  set V : ℕ → Set ℂ := fun n ↦ closure (bernsteinEllipse (1 + 1 / (n + 1)))
  have hV₁ (n : ℕ) : 1 ≤ 1 + 1 / ((n : ℝ) + 1) := le_add_of_nonneg_right (by positivity)
  -- On the closure of the ellipse of parameter `1 + t` the focal distances sum to at most `2 + t`.
  have hle {n : ℕ} {z : ℂ} (hz : z ∈ V n) : ‖z - 1‖ + ‖z + 1‖ ≤ 2 + 1 / ((n : ℝ) + 1) := by
    have h := norm_sub_one_add_norm_add_one_le_of_mem_closure_bernsteinEllipse hz
    have h' : (1 + 1 / ((n : ℝ) + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hV₁ n)
    linarith
  have hdir : Directed (· ⊇ ·) V := Antitone.directed_ge fun m n hmn ↦ closure_mono <|
    bernsteinEllipse_mono (hV₁ n) (by gcongr)
  -- The closures meet in `[-1, 1]`, so they eventually lie in `U`.
  have hU' : U ∈ nhdsSet (⋂ n, V n) := hU.mem_nhdsSet.2 fun z hz ↦ by
    have h2 : ‖z - 1‖ + ‖z + 1‖ ≤ 2 := le_of_forall_pos_lt_add fun ε hε ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact (hle (Set.mem_iInter.1 hz n)).trans_lt (by linarith)
    obtain ⟨x, hx, rfl⟩ := norm_sub_one_add_norm_add_one_le_two_iff.1 h2
    exact hIcc x hx
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' hdir
    (fun n ↦ isCompact_closure_bernsteinEllipse _) (fun n ↦ isClosed_closure) hU'
  exact ⟨1 + 1 / (n + 1), lt_add_of_pos_right _ (by positivity), hn⟩

end TauCeti
