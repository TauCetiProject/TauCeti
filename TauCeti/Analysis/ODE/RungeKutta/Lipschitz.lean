/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.ODE.OneStep.Convergence
public import TauCeti.Analysis.ODE.RungeKutta.Embedded
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Analysis.ODE.RungeKutta.Solvability
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The Lipschitz constant of explicit Runge–Kutta methods

If the field `f` is `L`-Lipschitz in the state, the increment function of an explicit Runge–Kutta
method is Lipschitz in the state, with the constant

  `T.explicitLipschitzConst L |h| = L * ∑ i, |b i| * ((∑ m < s, (|h| L)^m • |A|^m) 𝟙) i`,

where `|A|` is the entrywise absolute value of the matrix of the tableau and `𝟙` the vector with
all entries `1`. This is the hypothesis on the increment function of the convergence theorem
`TauCeti.norm_sub_oneStepSeq_le`, which therefore applies to every explicit Runge–Kutta method.

The differences `d i = ‖k i - k' i‖` of the stage vectors at two points `y` and `y'` satisfy
`d ≤ L ‖y - y'‖ 𝟙 + |h| L |A| d` entrywise. Since `A` is strictly lower triangular, `|A|^s = 0`,
so the vector `w = (∑ m < s, (|h| L |A|)^m) 𝟙 · L ‖y - y'‖` satisfies
`w = L ‖y - y'‖ 𝟙 + |h| L |A| w`, and `d ≤ w` follows stage by stage.

## Main declarations

* `TauCeti.ButcherTableau.explicitLipschitzConst`: the constant above.
* `TauCeti.ButcherTableau.norm_stages_sub_le_of_isExplicit`: the bound on the differences of the
  stage vectors.
* `TauCeti.ButcherTableau.norm_increment_sub_le_of_isExplicit`: the increment function of an
  explicit tableau is Lipschitz in the state with constant `T.explicitLipschitzConst L |h|`.
* `TauCeti.ButcherTableau.monotoneOn_explicitLipschitzConst`: the constant is nondecreasing in
  the step `h ≥ 0`, so its value at `hmax` serves for all steps in `[0, hmax]`.
* `TauCeti.ButcherTableau.explicitLipschitzConst_le_of_sum_abs_le`: if every absolute row sum of
  `A` is at most `α`, the constant is at most `L (∑ i, |b i|) ∑ m < s, (h L α)^m`.
* `TauCeti.ButcherTableau.norm_sub_oneStepSeq_increment_le_of_isExplicit`: the convergence
  theorem for an explicit Runge–Kutta method, with Lipschitz constant
  `T.explicitLipschitzConst L hmax`.
* `TauCeti.ButcherTableau.lipschitzWith_oneStepSeq_of_isExplicit`: on a mesh with steps in
  `[0, hmax]`, the method of an explicit tableau after `N` steps is
  `exp (T.explicitLipschitzConst L hmax (t_N - t₀))`-Lipschitz in the initial value.
* `TauCeti.ButcherTableau.explicitLipschitzConst_eq_of_two_stages`: the constant of a two-stage
  tableau in terms of the entries of `b` and `A`.
* `TauCeti.ButcherTableau.explicitLipschitzConst_explicitEuler` and
  `TauCeti.ButcherTableau.explicitLipschitzConst_heun`: the constant is `L` for the explicit Euler
  method and `L (1 + h L / 2)` for Heun's method.

## References

* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959, 2024, Example 2.3,
  for the constant `L + (h/2) L²` of the explicit midpoint method.
-/

public section

open Finset
open scoped Matrix NNReal

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The **Lipschitz constant of an explicit Runge–Kutta method** with step `h` for a field that is
`L`-Lipschitz in the state:
`L * ∑ i, |b i| * ((∑ m < s, (h L)^m • |A|^m) 𝟙) i`, where `|A|` is the entrywise absolute value of
the matrix of the tableau and `𝟙` the vector with all entries `1`. -/
noncomputable def explicitLipschitzConst (L h : ℝ) : ℝ :=
  L * ∑ i, |T.b i| * ((∑ m ∈ range s, (h * L) ^ m • T.A.map abs ^ m) *ᵥ 1) i

theorem explicitLipschitzConst_def (L h : ℝ) :
    T.explicitLipschitzConst L h =
      L * ∑ i, |T.b i| * ((∑ m ∈ range s, (h * L) ^ m • T.A.map abs ^ m) *ᵥ 1) i :=
  (rfl)

/-- The constant `T.explicitLipschitzConst L h`, expanded as a polynomial in `h L`. -/
theorem explicitLipschitzConst_eq_sum (L h : ℝ) :
    T.explicitLipschitzConst L h =
      L * ∑ i, |T.b i| * ∑ m ∈ range s, (h * L) ^ m * (T.A.map abs ^ m *ᵥ 1) i := by
  simp [explicitLipschitzConst_def, Matrix.sum_mulVec, Matrix.smul_mulVec]

variable {T}

/-- The constant `T.explicitLipschitzConst L h` is nonnegative for `L ≥ 0` and `h ≥ 0`. -/
theorem explicitLipschitzConst_nonneg {L h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) :
    0 ≤ T.explicitLipschitzConst L h := by
  rw [explicitLipschitzConst_eq_sum]
  exact mul_nonneg hL <| sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) <| sum_nonneg fun m _ ↦
    mul_nonneg (pow_nonneg (mul_nonneg hh hL) m) <|
      dotProduct_nonneg_of_nonneg (Matrix.pow_apply_nonneg (fun _ _ ↦ abs_nonneg _) m i)
        fun _ ↦ zero_le_one

variable (T) in
/-- For `L ≥ 0` the constant `T.explicitLipschitzConst L h` is nondecreasing in the step `h ≥ 0`.
-/
theorem monotoneOn_explicitLipschitzConst {L : ℝ} (hL : 0 ≤ L) :
    MonotoneOn (T.explicitLipschitzConst L) (Set.Ici 0) := by
  intro h hh h' _ hhh'
  simp only [explicitLipschitzConst_eq_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ <|
      dotProduct_nonneg_of_nonneg (Matrix.pow_apply_nonneg (fun _ _ ↦ abs_nonneg _) m i)
        fun _ ↦ zero_le_one) (abs_nonneg _)) hL
  exact pow_le_pow_left₀ (mul_nonneg (Set.mem_Ici.mp hh) hL) (mul_le_mul_of_nonneg_right hhh' hL) m

/-- If every absolute row sum `∑ j, |A i j|` is at most `α`, then
`T.explicitLipschitzConst L h ≤ L (∑ i, |b i|) ∑ m < s, (h L α)^m` for `L ≥ 0` and `h ≥ 0`. -/
theorem explicitLipschitzConst_le_of_sum_abs_le {L h α : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hα : ∀ i, ∑ j, |T.A i j| ≤ α) :
    T.explicitLipschitzConst L h ≤ L * (∑ i, |T.b i|) * ∑ m ∈ range s, (h * L * α) ^ m := by
  rw [explicitLipschitzConst_eq_sum, mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum fun m _ ↦ ?_) (abs_nonneg _)) hL
  rw [mul_pow (h * L) α]
  exact mul_le_mul_of_nonneg_left (Matrix.map_abs_pow_mulVec_one_apply_le hα m i)
    (pow_nonneg (mul_nonneg hh hL) m)

/-- The explicit Euler method has Lipschitz constant `L`. -/
@[simp]
theorem explicitLipschitzConst_explicitEuler (L h : ℝ) :
    explicitEuler.explicitLipschitzConst L h = L := by
  simp [explicitLipschitzConst_eq_sum]

/-- The constant `T.explicitLipschitzConst L h` of a two-stage tableau, written out in the
entries of `b` and `A`. -/
theorem explicitLipschitzConst_eq_of_two_stages (T : ButcherTableau 2) (L h : ℝ) :
    T.explicitLipschitzConst L h =
      L * (|T.b 0| * (1 + h * L * (|T.A 0 0| + |T.A 0 1|)) +
        |T.b 1| * (1 + h * L * (|T.A 1 0| + |T.A 1 1|))) := by
  simp [explicitLipschitzConst_eq_sum, sum_range_succ, Fin.sum_univ_two, Matrix.mulVec,
    dotProduct]

/-- Heun's method has Lipschitz constant `L (1 + h L / 2)`. -/
theorem explicitLipschitzConst_heun (L h : ℝ) :
    heun.explicitLipschitzConst L h = L * (1 + h * L / 2) := by
  rw [explicitLipschitzConst_eq_of_two_stages]
  congr 1
  norm_num
  ring

/-! ### The Lipschitz bound -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {L : ℝ≥0}

/-- **Stage differences of an explicit method.** If `f` is `L`-Lipschitz in the state, the stage
vectors of an explicit tableau at two points `y` and `y'` satisfy
`‖k i - k' i‖ ≤ L ((∑ m < s, (|h| L)^m • |A|^m) 𝟙) i ‖y - y'‖`. -/
theorem norm_stages_sub_le_of_isExplicit (hT : T.IsExplicit) (hf : ∀ t, LipschitzWith L (f t))
    (t : ℝ) (y y' : E) (h : ℝ) (i : Fin s) :
    ‖T.stages f t y h i - T.stages f t y' h i‖ ≤
      L * ((∑ m ∈ range s, (|h| * L) ^ m • T.A.map abs ^ m) *ᵥ 1) i * ‖y - y'‖ := by
  set N : Matrix (Fin s) (Fin s) ℝ := (|h| * L) • T.A.map abs with hN
  have hN₀ (i j : Fin s) : 0 ≤ N i j := by
    simp only [hN, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    positivity
  have hNA (i j : Fin s) (hij : i ≤ j) : N i j = 0 := by simp [hN, isExplicit_iff.mp hT i j hij]
  have hpow : ∑ m ∈ range s, (|h| * L) ^ m • T.A.map abs ^ m = ∑ m ∈ range s, N ^ m := by
    simp [hN, smul_pow]
  rw [hpow]
  -- The row sums `u` of `∑ m < s, N^m` solve `u = 𝟙 + N u`.
  obtain ⟨u, hu⟩ : ∃ u : Fin s → ℝ, (∑ m ∈ range s, N ^ m) *ᵥ 1 = u := ⟨_, rfl⟩
  have hu_eq (i : Fin s) : u i = 1 + ∑ j, N i j * u j := by
    have hNs : N ^ s = 0 := by
      simpa using Matrix.pow_card_eq_zero_of_apply_eq_zero_of_le (b := OrderDual.toDual) hNA
    have := congrArg (· *ᵥ (1 : Fin s → ℝ)) (geom_sum_eq_one_add_mul_of_pow_eq_zero hNs)
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hu] at this
    simpa [Matrix.mulVec, dotProduct] using congrFun this i
  rw [hu]
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    set k := T.stages f t y h
    set k' := T.stages f t y' h
    have hk : Function.IsFixedPt (T.stageMap f t y h) k :=
      isStage_iff_isFixedPt.mp hT.isStage_stages
    have hk' : Function.IsFixedPt (T.stageMap f t y' h) k' :=
      isStage_iff_isFixedPt.mp hT.isStage_stages
    calc ‖k i - k' i‖ ≤ L * (‖y - y'‖ + |h| * ‖∑ j, T.A i j • (k j - k' j)‖) := by
          simpa only [hk.eq, hk'.eq] using
            norm_stageMap_apply_sub_stageMap_apply_le (T := T) hf t y y' h k k' i
      _ ≤ L * (‖y - y'‖ + |h| * ∑ j, |T.A i j| * ‖k j - k' j‖) := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (by simp [norm_smul])
      _ = L * ‖y - y'‖ + ∑ j, N i j * ‖k j - k' j‖ := by
          simp only [hN, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_add, mul_sum]
          exact congrArg _ (sum_congr rfl fun j _ ↦ by ring)
      _ ≤ L * ‖y - y'‖ + ∑ j, N i j * (L * u j * ‖y - y'‖) := by
          refine add_le_add le_rfl (sum_le_sum fun j _ ↦ ?_)
          rcases lt_or_ge j i with hji | hij
          · exact mul_le_mul_of_nonneg_left (ih j hji) (hN₀ i j)
          · simp [hNA i j hij]
      _ = L * u i * ‖y - y'‖ := by
          rw [hu_eq i, mul_add, add_mul, mul_one, mul_sum, sum_mul]
          exact congrArg _ (sum_congr rfl fun j _ ↦ by ring)

/-- **Lipschitz constant of an explicit method.** If `f` is `L`-Lipschitz in the state, the
increment function of an explicit tableau satisfies
`‖T.increment f t y h - T.increment f t y' h‖ ≤ T.explicitLipschitzConst L |h| * ‖y - y'‖`. -/
theorem norm_increment_sub_le_of_isExplicit (hT : T.IsExplicit)
    (hf : ∀ t, LipschitzWith L (f t)) (t : ℝ) (y y' : E) (h : ℝ) :
    ‖T.increment f t y h - T.increment f t y' h‖ ≤
      T.explicitLipschitzConst L |h| * ‖y - y'‖ := by
  rw [increment_def, increment_def, ← sum_sub_distrib]
  calc ‖∑ i, (T.b i • T.stages f t y h i - T.b i • T.stages f t y' h i)‖
      ≤ ∑ i, |T.b i| * ‖T.stages f t y h i - T.stages f t y' h i‖ := by
        refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ ↦ ?_)
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, |T.b i| *
          (L * ((∑ m ∈ range s, (|h| * L) ^ m • T.A.map abs ^ m) *ᵥ 1) i * ‖y - y'‖) := by
        gcongr with i
        exact norm_stages_sub_le_of_isExplicit hT hf t y y' h i
    _ = T.explicitLipschitzConst L |h| * ‖y - y'‖ := by
        rw [explicitLipschitzConst_def, mul_sum, sum_mul]
        exact sum_congr rfl fun i _ ↦ by ring

/-- The increment function of an explicit tableau is Lipschitz in the state, with constant
`T.explicitLipschitzConst L |h|`, when `f` is `L`-Lipschitz in the state. -/
theorem lipschitzWith_increment_of_isExplicit (hT : T.IsExplicit)
    (hf : ∀ t, LipschitzWith L (f t)) (t h : ℝ) :
    LipschitzWith (T.explicitLipschitzConst L |h|).toNNReal fun y ↦ T.increment f t y h :=
  LipschitzWith.of_dist_le' fun y y' ↦ by
    simpa only [dist_eq_norm] using norm_increment_sub_le_of_isExplicit hT hf t y y' h

/-- **The convergence theorem for explicit Runge–Kutta methods.** Let `f` be `L`-Lipschitz in the
state, and let the defect of the curve `y` for the method of an explicit tableau be at most
`C s ^ (p + 1)` for steps `s ∈ [0, hmax]` inside `[t₀, b]`. On every mesh with steps in
`[0, hmax]` and last node `t_N ≤ b`, the numerical solution `Y` from `y₀` satisfies
`‖y (t_n) - Y n‖ ≤ gronwallBound ‖y t₀ - y₀‖ (T.explicitLipschitzConst L hmax) (C hmax ^ p)
(t_n - t₀)` for `n ≤ N`. -/
theorem norm_sub_oneStepSeq_increment_le_of_isExplicit (hT : T.IsExplicit)
    (hf : ∀ t, LipschitzWith L (f t)) {y : ℝ → E} {t₀ b hmax C : ℝ} {p N : ℕ} {h : ℕ → ℝ}
    (y₀ : E) (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) (hb : meshNode t₀ h N ≤ b)
    (hdef : ∀ t s, t₀ ≤ t → 0 ≤ s → s ≤ hmax → t + s ≤ b →
      ‖oneStepDefect (T.increment f) y t s‖ ≤ C * s ^ (p + 1))
    {n : ℕ} (hn : n ≤ N) :
    ‖y (meshNode t₀ h n) - oneStepSeq (T.increment f) t₀ h y₀ n‖ ≤
      gronwallBound ‖y t₀ - y₀‖ (T.explicitLipschitzConst L hmax) (C * hmax ^ p)
        (meshNode t₀ h n - t₀) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl := Nat.le_zero.mp hn
    simp [gronwallBound_x0]
  have hmax₀ : 0 ≤ hmax := (hh 0 hN).1.trans (hh 0 hN).2
  have hK := explicitLipschitzConst_nonneg (T := T) L.coe_nonneg hmax₀
  have hΦ (k : ℕ) (hk : k < N) :
      LipschitzWith (T.explicitLipschitzConst L hmax).toNNReal
        fun u ↦ T.increment f (meshNode t₀ h k) u (h k) := by
    refine (lipschitzWith_increment_of_isExplicit hT hf _ _).weaken (Real.toNNReal_le_toNNReal ?_)
    rw [abs_of_nonneg (hh k hk).1]
    exact T.monotoneOn_explicitLipschitzConst L.coe_nonneg (Set.mem_Ici.mpr (hh k hk).1)
      (Set.mem_Ici.mpr hmax₀) (hh k hk).2
  simpa only [Real.coe_toNNReal _ hK] using norm_sub_oneStepSeq_le y₀ hh hb hΦ hdef hn

/-- **Lipschitz dependence on the initial value.** If `f` is `L`-Lipschitz in the state and the
steps lie in `[0, hmax]`, then the value after `N` steps of the method of an explicit tableau is
`exp (T.explicitLipschitzConst L hmax (t_N - t₀))`-Lipschitz in the initial value. -/
theorem lipschitzWith_oneStepSeq_of_isExplicit (hT : T.IsExplicit)
    (hf : ∀ t, LipschitzWith L (f t)) {t₀ hmax : ℝ} {h : ℕ → ℝ} {N : ℕ}
    (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) :
    LipschitzWith
      (Real.exp ((T.explicitLipschitzConst L hmax).toNNReal * (meshNode t₀ h N - t₀))).toNNReal
      fun y₀ ↦ oneStepSeq (T.increment f) t₀ h y₀ N := by
  refine LipschitzWith.of_dist_le' fun y₀ y₀' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine norm_oneStepSeq_sub_oneStepSeq_le (fun n hn ↦ (hh n hn).1) (fun n hn ↦ ?_) y₀ y₀' le_rfl
  refine (lipschitzWith_increment_of_isExplicit hT hf _ _).weaken (Real.toNNReal_le_toNNReal ?_)
  rw [abs_of_nonneg (hh n hn).1]
  exact T.monotoneOn_explicitLipschitzConst L.coe_nonneg (Set.mem_Ici.mpr (hh n hn).1)
    (Set.mem_Ici.mpr ((hh n hn).1.trans (hh n hn).2)) (hh n hn).2

end ButcherTableau

end TauCeti
