/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.TypeCotype
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Probability.Martingale.Basic

/-!
# A Hilbert-sum realization of the martingale square function

`hilbertSquareFunctionLift f N` puts the initial value of `f` in coordinate zero and each of
its first `N` differences in its own coordinate, when that difference becomes known. It is
constant after time `N`. Its extended terminal norm is the square function `jumpNorm f N 2`, and its
initial norm and successive jump norms agree with those of `f` through time `N`.

The lift preserves the martingale property on a sigma-finite filtration. If the original
fibre is a Hilbert space, so is the finite `PiLp 2` target. Applying a differential
subordination estimate to the original martingale and its lift, in both orders, therefore
gives the two square-function estimates with the same constant. The construction and its
norm identities themselves work in arbitrary seminormed spaces.

Two pointwise facts about the jump norms themselves are recorded here: for a path starting at `0`
the square function `jumpNorm f N 2` is the Euclidean norm of the first `N` increments
(`TauCeti.jumpNorm_two_eq_ofReal_sqrt`), and restarting the path at a later time from its previous
value can only decrease the jump norm `jumpNorm f N s` of any exponent `s ≥ 0`
(`TauCeti.jumpNorm_restart_le`).

## References

* D. L. Burkholder, *Sharp inequalities for martingales and stochastic integrals*,
  Astérisque 157–158 (1988), Theorem 3.1, pp. 87–88.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.5.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*}

section Algebra

variable [AddCommGroup E]

/-- The finite square-function lift: the initial value and each revealed difference occupy
separate coordinates of a finite ℓ² sum. -/
noncomputable def hilbertSquareFunctionLift (f : ℕ → Ω → E) (N t : ℕ) (ω : Ω) :
    PiLp 2 (fun _ : Fin (N + 1) ↦ E) :=
  WithLp.toLp 2 (Fin.cons (f 0 ω)
    (fun j : Fin N ↦ f (min (j + 1) t) ω - f (min j t) ω))

/-- Coordinate zero retains the initial value. -/
@[simp]
theorem hilbertSquareFunctionLift_apply_zero (f : ℕ → Ω → E) (N t : ℕ) (ω : Ω) :
    hilbertSquareFunctionLift f N t ω 0 = f 0 ω := by
  simp [hilbertSquareFunctionLift]

/-- A positive coordinate is the corresponding stopped difference. -/
@[simp]
theorem hilbertSquareFunctionLift_apply_succ (f : ℕ → Ω → E) (N t : ℕ) (ω : Ω)
    (j : Fin N) :
    hilbertSquareFunctionLift f N t ω j.succ =
      f (min (j + 1) t) ω - f (min j t) ω := by
  simp [hilbertSquareFunctionLift]

/-- Once a difference has been revealed, its coordinate contains that difference. -/
theorem hilbertSquareFunctionLift_apply_succ_of_lt (f : ℕ → Ω → E) (N t : ℕ) (ω : Ω)
    (j : Fin N) (hj : (j : ℕ) < t) :
    hilbertSquareFunctionLift f N t ω j.succ = f (j + 1) ω - f j ω := by
  simp [Nat.succ_le_of_lt hj, hj.le]

/-- A difference not yet revealed has zero coordinate. -/
theorem hilbertSquareFunctionLift_apply_succ_of_le (f : ℕ → Ω → E) (N t : ℕ) (ω : Ω)
    (j : Fin N) (hj : t ≤ (j : ℕ)) :
    hilbertSquareFunctionLift f N t ω j.succ = 0 := by
  simp [min_eq_right hj, min_eq_right (hj.trans (Nat.le_succ _))]

/-- Initially only coordinate zero is present. -/
@[simp]
theorem hilbertSquareFunctionLift_zero (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    hilbertSquareFunctionLift f N 0 ω = PiLp.single 2 0 (f 0 ω) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- The lift freezes after its prescribed horizon. -/
theorem hilbertSquareFunctionLift_eq_terminal (f : ℕ → Ω → E) {N t : ℕ} (ht : N ≤ t)
    (ω : Ω) : hilbertSquareFunctionLift f N t ω = hilbertSquareFunctionLift f N N ω := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [hilbertSquareFunctionLift_apply_zero]
  · rw [hilbertSquareFunctionLift_apply_succ_of_lt f N t ω j (j.isLt.trans_le ht),
      hilbertSquareFunctionLift_apply_succ_of_lt f N N ω j j.isLt]

/-- Each jump of the lift is a coordinate inclusion of the original jump. -/
theorem hilbertSquareFunctionLift_succ_sub (f : ℕ → Ω → E) {N t : ℕ} (ht : t < N)
    (ω : Ω) :
    hilbertSquareFunctionLift f N (t + 1) ω - hilbertSquareFunctionLift f N t ω =
      PiLp.single 2 (Fin.succ ⟨t, ht⟩) (f (t + 1) ω - f t ω) := by
  ext i
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [hilbertSquareFunctionLift_apply_zero, sub_self, PiLp.single_apply,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ, Nat.zero_ne_add_one, ite_false]
  · by_cases hj : (j : ℕ) = t
    · have heq : j = ⟨t, ht⟩ := Fin.ext hj
      subst j
      rw [hilbertSquareFunctionLift_apply_succ_of_lt f N (t + 1) ω _ (Nat.lt_succ_self t),
        hilbertSquareFunctionLift_apply_succ_of_le f N t ω _ le_rfl]
      simp
    · rcases lt_or_gt_of_ne hj with hj | hj
      · rw [hilbertSquareFunctionLift_apply_succ_of_lt f N (t + 1) ω j
          (hj.trans (Nat.lt_succ_self t)),
          hilbertSquareFunctionLift_apply_succ_of_lt f N t ω j hj]
        simp [Fin.ext_iff, ne_of_lt hj]
      · rw [hilbertSquareFunctionLift_apply_succ_of_le f N (t + 1) ω j
          (Nat.succ_le_of_lt hj),
          hilbertSquareFunctionLift_apply_succ_of_le f N t ω j hj.le]
        simp [Fin.ext_iff, ne_of_gt hj]

end Algebra

section Norm

variable [SeminormedAddCommGroup E]

/-- The lift and the original path have equal jump norms through the horizon. -/
theorem norm_hilbertSquareFunctionLift_succ_sub (f : ℕ → Ω → E) {N t : ℕ} (ht : t < N)
    (ω : Ω) :
    ‖hilbertSquareFunctionLift f N (t + 1) ω - hilbertSquareFunctionLift f N t ω‖ =
      ‖f (t + 1) ω - f t ω‖ := by
  rw [hilbertSquareFunctionLift_succ_sub f ht, PiLp.norm_single]

/-- The squared terminal norm is the sum of the squared norms of the initial value and jumps. -/
theorem norm_hilbertSquareFunctionLift_terminal_sq (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    ‖hilbertSquareFunctionLift f N N ω‖ ^ 2 =
      ‖f 0 ω‖ ^ 2 + ∑ j ∈ range N, ‖f (j + 1) ω - f j ω‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp_rw [hilbertSquareFunctionLift_apply_zero,
    hilbertSquareFunctionLift_apply_succ_of_lt f N N ω _ (Fin.isLt _)]
  exact congrArg (‖f 0 ω‖ ^ 2 + ·) (Fin.sum_univ_eq_sum_range
    (fun j ↦ ‖f (j + 1) ω - f j ω‖ ^ 2) N)

/-- The extended terminal norm of the lift is exactly the existing square function. -/
@[simp]
theorem eNorm_hilbertSquareFunctionLift_terminal (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    ‖hilbertSquareFunctionLift f N N ω‖ₑ = jumpNorm f N 2 ω := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  have hsq := congrArg ENNReal.ofReal (norm_hilbertSquareFunctionLift_terminal_sq f N ω)
  simp only [ENNReal.ofReal_add (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hsq
  exact hsq.trans (by simpa only [ENNReal.rpow_two] using
    (jumpNorm_rpow f N two_ne_zero ω).symm)

/-- At every time the extended norm of the lift is at most the square function at its horizon:
each coordinate of the lift is either zero or the corresponding coordinate at the horizon. -/
theorem eNorm_hilbertSquareFunctionLift_le (f : ℕ → Ω → E) (N t : ℕ) (ω : Ω) :
    ‖hilbertSquareFunctionLift f N t ω‖ₑ ≤ jumpNorm f N 2 ω := by
  rw [← eNorm_hilbertSquareFunctionLift_terminal, eNorm_le_iff_norm_le]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine sum_le_sum fun i _ ↦ Fin.cases (by simp) (fun j ↦ ?_) i
  rcases lt_or_ge (j : ℕ) t with hj | hj
  · rw [hilbertSquareFunctionLift_apply_succ_of_lt f N t ω j hj,
      hilbertSquareFunctionLift_apply_succ_of_lt f N N ω j j.isLt]
  · rw [hilbertSquareFunctionLift_apply_succ_of_le f N t ω j hj, norm_zero,
      zero_pow two_ne_zero]
    exact sq_nonneg _

/-- The square function of a path starting at `0` is the Euclidean norm of its first `n`
increments. -/
theorem jumpNorm_two_eq_ofReal_sqrt (f : ℕ → Ω → E) (n : ℕ) (ω : Ω) (h0 : f 0 ω = 0) :
    jumpNorm f n 2 ω = ENNReal.ofReal √(∑ i : Fin n, ‖f (i + 1) ω - f i ω‖ ^ 2) := by
  rw [← ofReal_norm_toLp_jumpDiff f n two_pos ω, ENNReal.ofReal_ofNat, PiLp.norm_eq_of_L2,
    Fin.sum_univ_succ]
  simp [jumpDiff_zero, jumpDiff_succ, h0]

/-- For every exponent `s ≥ 0`, the jump norm of the path restarted at time `m + 1` from its value
at time `m` is at most the jump norm of the whole path. -/
theorem jumpNorm_restart_le (f : ℕ → Ω → E) {s : ℝ} (hs : 0 ≤ s) {m n : ℕ} (hmn : m + 1 ≤ n)
    (ω : Ω) :
    jumpNorm (fun t ω ↦ f (m + 1 + t) ω - f m ω) (n - (m + 1)) s ω ≤ jumpNorm f n s ω := by
  rw [jumpNorm_eq_sum_jumpTerm, jumpNorm_eq_sum_jumpTerm]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hs)
  have hterm (t : ℕ) : jumpTerm (fun t ω ↦ f (m + 1 + t) ω - f m ω) ω t =
      jumpTerm f ω (m + 1 + t) := by
    cases t with
    | zero => simp only [jumpTerm_zero, add_zero, jumpTerm_succ]
    | succ t =>
      rw [jumpTerm_succ, sub_sub_sub_cancel_right, show m + 1 + (t + 1) = m + 1 + t + 1 by omega,
        jumpTerm_succ]
  simp_rw [hterm]
  have hIco := Finset.sum_Ico_eq_sum_range (fun i ↦ jumpTerm f ω i ^ s) (m + 1) (n + 1)
  rw [show n + 1 - (m + 1) = n - (m + 1) + 1 by omega] at hIco
  rw [← hIco]
  exact Finset.sum_le_sum_of_subset (fun i hi ↦ by simp at hi ⊢; omega)

end Norm

variable [NormedAddCommGroup E] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Lᵖ membership of the original levels through the horizon gives Lᵖ membership of every
level of the lift, at any outer exponent. -/
theorem memLp_hilbertSquareFunctionLift {f : ℕ → Ω → E} {N : ℕ} {p : ℝ≥0∞}
    (hf : ∀ j ≤ N, MemLp (f j) p μ) (t : ℕ) :
    MemLp (hilbertSquareFunctionLift f N t) p μ := by
  refine MemLp.of_eval_piLp fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [hilbertSquareFunctionLift_apply_zero] using hf 0 (Nat.zero_le _)
  · simpa only [hilbertSquareFunctionLift_apply_succ, Pi.sub_def] using
      (hf (min (j + 1) t) ((min_le_left _ _).trans (by omega))).sub
        (hf (min j t) ((min_le_left _ _).trans j.isLt.le))

variable [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
  [SigmaFiniteFiltration μ ℱ]

/-- A square-function lift of a martingale is a martingale in the finite ℓ² sum. -/
theorem _root_.MeasureTheory.Martingale.hilbertSquareFunctionLift {f : ℕ → Ω → E}
    (hf : Martingale f ℱ μ) (N : ℕ) :
    Martingale (TauCeti.hilbertSquareFunctionLift f N) ℱ μ := by
  have hcoord (i : Fin (N + 1)) :
      Martingale (fun t ω ↦ TauCeti.hilbertSquareFunctionLift f N t ω i) ℱ μ := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hf.const_min 0
    · simpa only [hilbertSquareFunctionLift_apply_succ, Pi.sub_def] using
        (hf.const_min (j + 1)).sub (hf.const_min j)
  have had : StronglyAdapted ℱ (TauCeti.hilbertSquareFunctionLift f N) := fun t ↦ by
    have heq : TauCeti.hilbertSquareFunctionLift f N t =
        fun ω ↦ WithLp.toLp 2 (∑ i, Pi.single i
          (TauCeti.hilbertSquareFunctionLift f N t ω i)) := by ext ω i; simp
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
      (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        (continuous_single i).comp_stronglyMeasurable ((hcoord i).stronglyMeasurable t))
  have hint (t : ℕ) : Integrable (TauCeti.hilbertSquareFunctionLift f N t) μ :=
    Integrable.of_eval_piLp fun i ↦ (hcoord i).integrable t
  refine (had.martingale_iff_setIntegral_eq hint).2 fun s t hst A hA ↦ ?_
  ext i
  rw [eval_integral_piLp (fun i ↦ ((hcoord i).integrable s).integrableOn),
    eval_integral_piLp (fun i ↦ ((hcoord i).integrable t).integrableOn)]
  exact (hcoord i).setIntegral_eq hst hA

end TauCeti
