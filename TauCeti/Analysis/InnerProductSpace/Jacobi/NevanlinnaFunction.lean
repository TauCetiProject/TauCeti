/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.InnerProductSpace.Jacobi.Nevanlinna
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.InnerProductSpace.Jacobi.LimitCircle
import TauCeti.Analysis.Normed.Lp.L2Norm

/-!
# The Nevanlinna functions of a Jacobi matrix

Let `pₙ`, `qₙ` be the polynomials of the first and second kind of a Jacobi matrix with real
entries `aₙ`, `bₙ`. The four Nevanlinna functions are
`A(z) = z ∑ qₙ(z) qₙ(0)`, `B(z) = -1 + z ∑ pₙ(z) qₙ(0)`, `C(z) = 1 + z ∑ qₙ(z) pₙ(0)` and
`D(z) = z ∑ pₙ(z) pₙ(0)`.

The series need not converge in general, and a series that does not converge has the value `0`.
The results below, except for the values at `0` and the conjugation formulas, assume that both
sequences `p_w = (pₙ(w))ₙ` and `q_w = (qₙ(w))ₙ` are square summable for one complex number `w`;
then they are for every `w`, and all four series converge absolutely. For nonzero `aₙ` this is the
limit circle case. The entries are otherwise unrestricted.

## Main definitions

* `TauCeti.JacobiMatrix.nevA`, `TauCeti.JacobiMatrix.nevB`, `TauCeti.JacobiMatrix.nevC`,
  `TauCeti.JacobiMatrix.nevD`: the four Nevanlinna functions.

## Main results

* `TauCeti.JacobiMatrix.nevA_conj` through `TauCeti.JacobiMatrix.nevD_conj`: the functions commute
  with complex conjugation, for all entries.
* `TauCeti.JacobiMatrix.differentiable_tsum_kindSeq_mul`: for `v ∈ ℓ²`, the series
  `∑ pₙ(z) vₙ` and `∑ qₙ(z) vₙ` are entire functions of `z`.
* `TauCeti.JacobiMatrix.differentiable_nev`: `A`, `B`, `C`, `D` are entire.
* `TauCeti.JacobiMatrix.tendsto_nevPoly`: they are the limits of the finite Nevanlinna polynomials
  `Aₙ(z,0)`, `Bₙ(z,0)`, `Cₙ(z,0)`, `Dₙ(z,0)`.
* `TauCeti.JacobiMatrix.nevA_mul_nevD_sub_nevB_mul_nevC`: `A D - B C = 1`.
* `TauCeti.JacobiMatrix.nevB_mul_nevD_sub_nevB_mul_nevD`:
  `B(z) D(z') - B(z') D(z) = (z - z') ∑ pₙ(z) pₙ(z')`, and for `z' = conj z`
  `TauCeti.JacobiMatrix.nevB_mul_conj_nevD_sub_conj_nevB_mul_nevD`.
* `TauCeti.JacobiMatrix.nevD_ne_zero_of_im_ne_zero`: `D` has no nonreal zeros.
* `TauCeti.JacobiMatrix.nevD_mul_add_nevB_ne_zero`: `D(z) ζ + B(z) ≠ 0` for nonreal `z` when
  `Im z` and `Im ζ` do not have opposite signs; in particular `B + t D` has no nonreal zeros for
  real `t`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  §7.1, pp. 145-148.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*,
  Cambridge University Press, 2005, §21.1, pp. 530-531.
-/

public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate Topology

namespace TauCeti.JacobiMatrix

section Definitions

variable (a b : ℕ → ℝ) (z : ℂ)

/-- The Nevanlinna function `A(z) = z ∑ qₙ(z) qₙ(0)`; the sum is `0` where the series does not
converge. -/
def nevA : ℂ := z * ∑' n, secondKindSeq a b z n * secondKindSeq a b 0 n

/-- The Nevanlinna function `B(z) = -1 + z ∑ pₙ(z) qₙ(0)`; the sum is `0` where the series does not
converge. -/
def nevB : ℂ := -1 + z * ∑' n, firstKindSeq a b z n * secondKindSeq a b 0 n

/-- The Nevanlinna function `C(z) = 1 + z ∑ qₙ(z) pₙ(0)`; the sum is `0` where the series does not
converge. -/
def nevC : ℂ := 1 + z * ∑' n, secondKindSeq a b z n * firstKindSeq a b 0 n

/-- The Nevanlinna function `D(z) = z ∑ pₙ(z) pₙ(0)`; the sum is `0` where the series does not
converge. -/
def nevD : ℂ := z * ∑' n, firstKindSeq a b z n * firstKindSeq a b 0 n

theorem nevA_def : nevA a b z = z * ∑' n, secondKindSeq a b z n * secondKindSeq a b 0 n := (rfl)

theorem nevB_def : nevB a b z = -1 + z * ∑' n, firstKindSeq a b z n * secondKindSeq a b 0 n :=
  (rfl)

theorem nevC_def : nevC a b z = 1 + z * ∑' n, secondKindSeq a b z n * firstKindSeq a b 0 n :=
  (rfl)

theorem nevD_def : nevD a b z = z * ∑' n, firstKindSeq a b z n * firstKindSeq a b 0 n := (rfl)

@[simp] theorem nevA_zero : nevA a b 0 = 0 := by simp [nevA_def]

@[simp] theorem nevB_zero : nevB a b 0 = -1 := by simp [nevB_def]

@[simp] theorem nevC_zero : nevC a b 0 = 1 := by simp [nevC_def]

@[simp] theorem nevD_zero : nevD a b 0 = 0 := by simp [nevD_def]

/-- The polynomials of the first kind are real at the origin. -/
private theorem conj_firstKindSeq_zero (n : ℕ) :
    conj (firstKindSeq a b 0 n) = firstKindSeq a b 0 n := by
  rw [← firstKindSeq_conj, map_zero]

/-- The polynomials of the second kind are real at the origin. -/
private theorem conj_secondKindSeq_zero (n : ℕ) :
    conj (secondKindSeq a b 0 n) = secondKindSeq a b 0 n := by
  rw [← secondKindSeq_conj, map_zero]

/-- The function `A` commutes with complex conjugation. -/
@[simp] theorem nevA_conj : nevA a b (conj z) = conj (nevA a b z) := by
  simp [nevA_def, Complex.conj_tsum, conj_secondKindSeq_zero]

/-- The function `B` commutes with complex conjugation. -/
@[simp] theorem nevB_conj : nevB a b (conj z) = conj (nevB a b z) := by
  simp [nevB_def, Complex.conj_tsum, conj_secondKindSeq_zero]

/-- The function `C` commutes with complex conjugation. -/
@[simp] theorem nevC_conj : nevC a b (conj z) = conj (nevC a b z) := by
  simp [nevC_def, Complex.conj_tsum, conj_firstKindSeq_zero]

/-- The function `D` commutes with complex conjugation. -/
@[simp] theorem nevD_conj : nevD a b (conj z) = conj (nevD a b z) := by
  simp [nevD_def, Complex.conj_tsum, conj_firstKindSeq_zero]

end Definitions

variable {a b : ℕ → ℝ}

/-! ### Entire functions -/

/-- If `p_w` and `q_w` are square summable for one complex `w`, then for every square summable
sequence `v` the series `∑ pₙ(z) vₙ` and `∑ qₙ(z) vₙ` are entire functions of `z`. -/
theorem differentiable_tsum_kindSeq_mul
    (h : ∃ w : ℂ, Memℓp (firstKindSeq a b w) 2 ∧ Memℓp (secondKindSeq a b w) 2) {v : ℕ → ℂ}
    (hv : Memℓp v 2) :
    Differentiable ℂ (fun z ↦ ∑' n, firstKindSeq a b z n * v n) ∧
      Differentiable ℂ (fun z ↦ ∑' n, secondKindSeq a b z n * v n) := by
  -- On a ball around each point both series are dominated by one convergent series.
  have key (P : ℕ → Polynomial ℝ) (hP : ∀ z : ℂ, ∃ g : ℕ → ℝ, Memℓp g 2 ∧
      ∀ x ∈ Metric.ball z 1, ∀ n, ‖Polynomial.aeval x (P n)‖ ≤ g n) :
      Differentiable ℂ (fun z ↦ ∑' n, Polynomial.aeval z (P n) * v n) := by
    intro z
    obtain ⟨g, hg, hle⟩ := hP z
    have hsum : Summable fun n ↦ ‖g n‖ * ‖‖v n‖‖ :=
      lp.summable_mul (p := 2) (q := 2) (by simpa using Real.HolderConjugate.two_two)
        ⟨g, hg⟩ ⟨_, hv.norm⟩
    refine (Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun n ↦ ((P n).differentiable_aeval.mul_const (v n)).differentiableOn) Metric.isOpen_ball
      fun n x hx ↦ ?_).differentiableAt (Metric.ball_mem_nhds z one_pos)
    grw [norm_mul, hle x hx n, ← Real.le_norm_self (g n), norm_norm]
  have hdom (z : ℂ) := exists_memℓp_forall_norm_kindSeq_le h (Metric.isBounded_ball (x := z)
    (r := 1))
  simp only [firstKindSeq_apply, secondKindSeq_apply] at hdom ⊢
  exact ⟨key _ fun z ↦ (hdom z).imp fun g hg ↦ ⟨hg.1, fun x hx n ↦ (hg.2 x hx n).1⟩,
    key _ fun z ↦ (hdom z).imp fun g hg ↦ ⟨hg.1, fun x hx n ↦ (hg.2 x hx n).2⟩⟩

/-- If `p_w` and `q_w` are square summable for one complex `w`, then the four Nevanlinna functions
are entire (Schmüdgen 2017, Lemma 7.2). -/
theorem differentiable_nev
    (h : ∃ w : ℂ, Memℓp (firstKindSeq a b w) 2 ∧ Memℓp (secondKindSeq a b w) 2) :
    Differentiable ℂ (nevA a b) ∧ Differentiable ℂ (nevB a b) ∧ Differentiable ℂ (nevC a b) ∧
      Differentiable ℂ (nevD a b) := by
  obtain ⟨hp, hq⟩ := exists_memℓp_kindSeq_iff_forall.1 h 0
  obtain ⟨hpp, hqp⟩ := differentiable_tsum_kindSeq_mul h hp
  obtain ⟨hpq, hqq⟩ := differentiable_tsum_kindSeq_mul h hq
  simp only [funext (nevA_def a b), funext (nevB_def a b), funext (nevC_def a b),
    funext (nevD_def a b)]
  exact ⟨differentiable_id.mul hqq, (differentiable_id.mul hpq).const_add _,
    (differentiable_id.mul hqp).const_add _, differentiable_id.mul hpp⟩

/-! ### Limits of the finite Nevanlinna polynomials -/

/-- The partial sums through the index `n` in the finite Nevanlinna polynomials converge. -/
private theorem tendsto_mul_sum_mul {u v : ℕ → ℂ} (hu : Memℓp u 2) (hv : Memℓp v 2) (c : ℂ) :
    Tendsto (fun n ↦ c * ∑ k ∈ range (n + 1), u k * v k) atTop (𝓝 (c * ∑' k, u k * v k)) := by
  have hsum : Summable fun k ↦ u k * v k :=
    .of_norm_bounded (lp.summable_mul (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) ⟨u, hu⟩ ⟨v, hv⟩) fun _ ↦ norm_mul_le _ _
  exact (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul c

/-- If `p_w` and `q_w` are square summable for one complex `w`, then the Nevanlinna functions at
`z` are the limits of the finite Nevanlinna polynomials at `(z, 0)`. -/
theorem tendsto_nevPoly
    (h : ∃ w : ℂ, Memℓp (firstKindSeq a b w) 2 ∧ Memℓp (secondKindSeq a b w) 2) (z : ℂ) :
    Tendsto (fun n ↦ nevAPoly a b n z 0) atTop (𝓝 (nevA a b z)) ∧
      Tendsto (fun n ↦ nevBPoly a b n z 0) atTop (𝓝 (nevB a b z)) ∧
      Tendsto (fun n ↦ nevCPoly a b n z 0) atTop (𝓝 (nevC a b z)) ∧
      Tendsto (fun n ↦ nevDPoly a b n z 0) atTop (𝓝 (nevD a b z)) := by
  have hall := exists_memℓp_kindSeq_iff_forall.1 h
  obtain ⟨hp, hq⟩ := hall z
  obtain ⟨hp₀, hq₀⟩ := hall 0
  simp only [nevAPoly_def, nevBPoly_def, nevCPoly_def, nevDPoly_def, sub_zero, nevA_def, nevB_def,
    nevC_def, nevD_def]
  exact ⟨tendsto_mul_sum_mul hq hq₀ z, (tendsto_mul_sum_mul hp hq₀ z).const_add _,
    (tendsto_mul_sum_mul hq hp₀ z).const_add _, tendsto_mul_sum_mul hp hp₀ z⟩

/-- If `p_w` and `q_w` are square summable for one complex `w`, then `A D - B C = 1`
(Schmüdgen 2017, (7.2)). -/
theorem nevA_mul_nevD_sub_nevB_mul_nevC
    (h : ∃ w : ℂ, Memℓp (firstKindSeq a b w) 2 ∧ Memℓp (secondKindSeq a b w) 2) (z : ℂ) :
    nevA a b z * nevD a b z - nevB a b z * nevC a b z = 1 := by
  obtain ⟨hA, hB, hC, hD⟩ := tendsto_nevPoly h z
  refine tendsto_nhds_unique ((hA.mul hD).sub (hB.mul hC)) ?_
  simp only [nevAPoly_mul_nevDPoly_sub_nevBPoly_mul_nevCPoly, tendsto_const_nhds]

/-- If `p_w` and `q_w` are square summable for one complex `w`, then
`B(z) D(z') - B(z') D(z) = (z - z') ∑ pₙ(z) pₙ(z')` for all complex `z`, `z'`. -/
theorem nevB_mul_nevD_sub_nevB_mul_nevD
    (h : ∃ w : ℂ, Memℓp (firstKindSeq a b w) 2 ∧ Memℓp (secondKindSeq a b w) 2) (z z' : ℂ) :
    nevB a b z * nevD a b z' - nevB a b z' * nevD a b z =
      (z - z') * ∑' n, firstKindSeq a b z n * firstKindSeq a b z' n := by
  have hall := exists_memℓp_kindSeq_iff_forall.1 h
  obtain ⟨-, hB, -, hD⟩ := tendsto_nevPoly h z
  obtain ⟨-, hB', -, hD'⟩ := tendsto_nevPoly h z'
  refine tendsto_nhds_unique ((hB.mul hD').sub (hB'.mul hD)) ?_
  simpa only [nevBPoly_mul_nevDPoly_sub_nevBPoly_mul_nevDPoly, ← nevDPoly_def] using
    tendsto_mul_sum_mul (hall z).1 (hall z').1 (z - z')

/-! ### Zeros -/

/-- If `p_w` and `q_w` are square summable for one complex `w`, then
`B(z) conj D(z) - conj B(z) D(z) = (z - conj z) ∑ |pₙ(z)|²`
(Schmüdgen 2017, Proposition 7.4 (iii)). -/
theorem nevB_mul_conj_nevD_sub_conj_nevB_mul_nevD
    (h : ∃ w : ℂ, Memℓp (firstKindSeq a b w) 2 ∧ Memℓp (secondKindSeq a b w) 2) (z : ℂ) :
    nevB a b z * conj (nevD a b z) - conj (nevB a b z) * nevD a b z =
      (z - conj z) * ((∑' n, ‖firstKindSeq a b z n‖ ^ 2 : ℝ) : ℂ) := by
  simpa only [nevB_conj, nevD_conj, firstKindSeq_conj, Complex.mul_conj', Complex.ofReal_tsum,
    Complex.ofReal_pow] using
    nevB_mul_nevD_sub_nevB_mul_nevD h z (conj z)

/-- For nonreal `z`, the imaginary parts of `z` and of `B(z) conj D(z)` have the same sign. -/
private theorem im_mul_im_nevB_mul_conj_nevD_pos
    (h : ∃ w : ℂ, Memℓp (firstKindSeq a b w) 2 ∧ Memℓp (secondKindSeq a b w) 2) {z : ℂ}
    (hz : z.im ≠ 0) : 0 < z.im * (nevB a b z * conj (nevD a b z)).im := by
  have hS : 0 < ∑' n, ‖firstKindSeq a b z n‖ ^ 2 :=
    (memℓp_two_iff_summable_sq.1 (exists_memℓp_kindSeq_iff_forall.1 h z).1.norm).tsum_pos
      (fun _ ↦ sq_nonneg _) 0 (by simp)
  have him : (nevB a b z * conj (nevD a b z)).im = z.im * ∑' n, ‖firstKindSeq a b z n‖ ^ 2 := by
    have key := congrArg Complex.im (nevB_mul_conj_nevD_sub_conj_nevB_mul_nevD h z)
    rw [Complex.im_mul_ofReal] at key
    simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im] at key ⊢
    linarith
  rw [him, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 hz) hS

/-- If `p_w` and `q_w` are square summable for one complex `w`, then `D` has no nonreal zeros
(Schmüdgen 2017, Proposition 7.4 (iv)). -/
theorem nevD_ne_zero_of_im_ne_zero
    (h : ∃ w : ℂ, Memℓp (firstKindSeq a b w) 2 ∧ Memℓp (secondKindSeq a b w) 2) {z : ℂ}
    (hz : z.im ≠ 0) : nevD a b z ≠ 0 := by
  intro hD
  simpa [hD] using im_mul_im_nevB_mul_conj_nevD_pos h hz

/-- If `p_w` and `q_w` are square summable for one complex `w`, then `D(z) ζ + B(z) ≠ 0` whenever
`z` is not real and `Im z`, `Im ζ` do not have opposite signs. For real `ζ = t` this says that
`B + t D` has no nonreal zeros (Schmüdgen 2017, Proposition 7.4 (iv), (v)). -/
theorem nevD_mul_add_nevB_ne_zero
    (h : ∃ w : ℂ, Memℓp (firstKindSeq a b w) 2 ∧ Memℓp (secondKindSeq a b w) 2) {z ζ : ℂ}
    (hz : z.im ≠ 0) (hζ : 0 ≤ z.im * ζ.im) : nevD a b z * ζ + nevB a b z ≠ 0 := by
  intro h₀
  have hpos := im_mul_im_nevB_mul_conj_nevD_pos h hz
  have him : (nevB a b z * conj (nevD a b z)).im = -(Complex.normSq (nevD a b z) * ζ.im) := by
    rw [eq_neg_of_add_eq_zero_right h₀, neg_mul, mul_right_comm, Complex.mul_conj, Complex.neg_im,
      Complex.im_ofReal_mul]
  rw [him] at hpos
  nlinarith [mul_nonneg (Complex.normSq_nonneg (nevD a b z)) hζ]

end TauCeti.JacobiMatrix
