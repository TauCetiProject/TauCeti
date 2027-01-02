/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.ODE.RungeKutta.LinearStability
public import TauCeti.Analysis.ODE.RungeKutta.Order.Basic
public import TauCeti.Analysis.ODE.RungeKutta.SecondOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.Taylor.LinearInterpolation

/-!
# Explicit Runge–Kutta stability regions and the order barrier

For an explicit `s`-stage Runge–Kutta tableau `T`, the stage matrix `A` is strictly lower
triangular (`A ^ s = 0`), so its stability function `R z = 1 + z bᵀ (1 - z A)⁻¹ 𝟙` is the
evaluation of the real **stability polynomial**
`T.stabilityPoly = 1 + ∑ m < s, (bᵀ A ^ m 𝟙) X ^ (m + 1)` of degree at most `s`. Applied to
`y' = λ y` in any real vector space, one step multiplies `y` by `T.stabilityPoly.eval (h * λ)`.

This yields two obstructions for explicit methods:

1. **Boundedness and non-A-stability.** `T.stabilityRegion` is bounded (and `T` is not A-stable)
   iff some `bᵀ A ^ m 𝟙` (`m < s`) is nonzero — in particular whenever `∑ i, b i ≠ 0` (including
   consistent methods `∑ i, b i = 1`), since `‖R z‖ → ∞` as `‖z‖ → ∞`.
2. **Explicit order barrier `p ≤ s`.** Along `y' = y`, `y = exp`, the one-step defect is
   `exp t * (exp h - T.stabilityPoly.eval h)`. A defect bound `O(h ^ (p + 1))` as `h → 0⁺` forces
   `T.stabilityPoly.coeff k = 1 / k!` for `k ≤ p`, hence `bᵀ A ^ (k - 1) 𝟙 = 1 / k!` for
   `1 ≤ k ≤ p`, `p ≤ s`, and uniqueness `T.stabilityPoly = ∑ k ≤ s, X ^ k / k!` when `p = s`.

We deduce the barrier for the exponential defect bound (as `h → 0⁺` and uniformly on `[a, b]`),
`HasAutonomousOrder`, `HasLocalOrder`, and `TreeConditions` (tightening `p ≤ 2 s` to `p ≤ s`),
with concrete checks on explicit Euler, Heun, explicit midpoint, RK4, `0`-stage and zero-weight
explicit tableaux, implicit Euler, and the one-stage implicit midpoint method (order `2 > 1 = s`).

## Main declarations and results

* `TauCeti.ButcherTableau.stabilityPoly`: the real stability polynomial of degree at most `s`.
* `TauCeti.ButcherTableau.add_smul_increment_smul_eq_eval_stabilityPoly_smul`: one explicit step on
  `y' = λ y` multiplies by `T.stabilityPoly.eval (h * λ)`.
* `TauCeti.ButcherTableau.isBounded_stabilityRegion_iff_of_isExplicit`,
  `TauCeti.ButcherTableau.isAStable_iff_of_isExplicit`,
  `TauCeti.ButcherTableau.isBounded_stabilityRegion_of_isExplicit`,
  `TauCeti.ButcherTableau.not_isAStable_of_isExplicit`: boundedness and failure of A-stability.
* `TauCeti.ButcherTableau.le_stages_of_oneStepDefect_exp_isBigO`,
  `TauCeti.ButcherTableau.stabilityPoly_eq_of_oneStepDefect_exp_isBigO`,
  `TauCeti.ButcherTableau.not_exists_oneStepDefect_exp_le_of_isExplicit`,
  `TauCeti.ButcherTableau.not_hasAutonomousOrder_of_isExplicit`,
  `TauCeti.ButcherTableau.not_hasLocalOrder_of_isExplicit`,
  `TauCeti.ButcherTableau.not_treeConditions_of_isExplicit`: the explicit order barrier `p ≤ s` and
  uniqueness of the stability polynomial at `p = s`.
* `TauCeti.implicitMidpoint_hasLocalOrder_two`: sharp negative control showing `IsExplicit` is
  essential for the `p ≤ s` barrier.

## References

* J. C. Butcher, *Runge–Kutta methods*, Scholarpedia **2**(9):3147, 2007.
* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959, 2024, Section 3.3.
* E. Süli, *Numerical solution of ordinary differential equations*, University of Oxford, 2022,
  Section 2.5.
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II*, Springer, 1996,
  Section IV.3.
-/

public section

open Asymptotics Finset Filter Matrix Polynomial Set
open scoped ContDiff NNReal Topology

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-! ### The stability polynomial of an explicit tableau -/

/-- The **stability polynomial** `1 + ∑ m < s, (bᵀ A ^ m 𝟙) X ^ (m + 1)` of an `s`-stage Butcher
tableau. For an explicit tableau, evaluating this polynomial at `z : ℂ` gives
`T.stabilityFunction z`. -/
noncomputable def stabilityPoly : ℝ[X] :=
  1 + ∑ m ∈ range s, C (T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1)) * X ^ (m + 1)

theorem stabilityPoly_def :
    T.stabilityPoly = 1 + ∑ m ∈ range s, C (T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1)) * X ^ (m + 1) := (rfl)

/-- The constant term of `T.stabilityPoly` is `1`. -/
@[simp]
theorem coeff_stabilityPoly_zero : T.stabilityPoly.coeff 0 = 1 := by simp [stabilityPoly_def]

/-- For `m < s`, the `(m + 1)`-st coefficient of `T.stabilityPoly` is `bᵀ A ^ m 𝟙`. -/
theorem coeff_stabilityPoly_succ {m : ℕ} (hm : m < s) :
    T.stabilityPoly.coeff (m + 1) = T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) := by
  rw [stabilityPoly_def, coeff_add, coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
    finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Nat.succ_inj]
  rw [sum_ite_eq (range s) m, ite_eq_left_iff]
  exact fun h ↦ absurd (mem_range.mpr hm) h

/-- Every coefficient of `T.stabilityPoly` of degree greater than `s` vanishes. -/
theorem coeff_stabilityPoly_of_gt {k : ℕ} (hk : s < k) : T.stabilityPoly.coeff k = 0 := by
  rw [stabilityPoly_def, coeff_add, coeff_one, ite_eq_right (by omega), zero_add, finsetSum_coeff]
  refine sum_eq_zero fun m hm ↦ ?_
  rw [coeff_C_mul_X_pow, ite_eq_right (by have := mem_range.mp hm; omega)]

/-- The stability polynomial of an `s`-stage tableau has degree at most `s`. -/
theorem natDegree_stabilityPoly_le : T.stabilityPoly.natDegree ≤ s :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ T.coeff_stabilityPoly_of_gt hk

variable {T}

/-- For an explicit tableau, evaluating `T.stabilityPoly` in `ℂ` gives `T.stabilityFunction`. -/
theorem eval_map_stabilityPoly_of_isExplicit (hT : T.IsExplicit) (z : ℂ) :
    (T.stabilityPoly.map (algebraMap ℝ ℂ)).eval z = T.stabilityFunction z := by
  rw [stabilityFunction_eq_of_isExplicit hT, stabilityPoly_def, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_sum, eval_add, eval_one, eval_finsetSum]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow]

/-- For an explicit tableau and real `h`, `T.stabilityFunction h = (T.stabilityPoly.eval h : ℂ)`.
-/
theorem stabilityFunction_ofReal_eq_eval_stabilityPoly (hT : T.IsExplicit) (h : ℝ) :
    T.stabilityFunction h = ((T.stabilityPoly.eval h : ℝ) : ℂ) := by
  rw [stabilityFunction_eq_of_isExplicit hT, stabilityPoly_def, eval_add, eval_one, eval_finsetSum]
  push_cast
  exact congrArg _ (sum_congr rfl fun _ _ ↦ by simp)

/-- For an explicit tableau on the linear field `u ↦ λ • u`, the unique stage vector is the finite
nilpotent series `k i = ∑ m < s, ((h * λ) ^ m * (A ^ m 𝟙) i * λ) • y`. -/
theorem stages_smul_eq_of_isExplicit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hT : T.IsExplicit) (lam : ℝ) (t : ℝ) (y : E) (h : ℝ) :
    T.stages (fun _ u ↦ lam • u) t y h =
      fun i ↦ ∑ m ∈ range s, ((h * lam) ^ m * (T.A ^ m *ᵥ fun _ ↦ 1) i * lam) • y := by
  let k : Fin s → E := fun i ↦
    ∑ m ∈ range s, ((h * lam) ^ m * (T.A ^ m *ᵥ fun _ ↦ 1) i * lam) • y
  have hk : T.IsStage (fun _ u ↦ lam • u) t y h k := isStage_iff.mpr fun i ↦ by
    have hterm : h • ∑ j, T.A i j • k j =
        (∑ m ∈ range s, (h * lam) ^ (m + 1) * (T.A ^ (m + 1) *ᵥ fun _ ↦ 1) i) • y := by
      simp only [k, smul_sum, sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun m _ ↦ ?_
      have hvec : ∑ j, T.A i j * (T.A ^ m *ᵥ fun _ ↦ 1) j = (T.A ^ (m + 1) *ᵥ fun _ ↦ 1) i := by
        rw [pow_succ', ← mulVec_mulVec]; rfl
      simp only [smul_smul, ← sum_smul]
      congr 1
      calc ∑ j, h * (T.A i j * ((h * lam) ^ m * (T.A ^ m *ᵥ fun _ ↦ 1) j * lam))
          = (h * lam) ^ (m + 1) * ∑ j, T.A i j * (T.A ^ m *ᵥ fun _ ↦ 1) j := by
              rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
        _ = (h * lam) ^ (m + 1) * (T.A ^ (m + 1) *ᵥ fun _ ↦ 1) i := by rw [hvec]
    have hshift : 1 + ∑ m ∈ range s, (h * lam) ^ (m + 1) * (T.A ^ (m + 1) *ᵥ fun _ ↦ 1) i =
        ∑ m ∈ range s, (h * lam) ^ m * (T.A ^ m *ᵥ fun _ ↦ 1) i := by
      have hs := sum_range_succ (fun m ↦ (h * lam) ^ m * (T.A ^ m *ᵥ fun _ ↦ 1) i) s
      rw [hT.pow_eq_zero, zero_mulVec, Pi.zero_apply, mul_zero, add_zero, sum_range_succ'] at hs
      simpa [add_comm] using hs
    have hinner : y + h • ∑ j, T.A i j • k j =
        (∑ m ∈ range s, (h * lam) ^ m * (T.A ^ m *ᵥ fun _ ↦ 1) i) • y := by
      calc y + h • ∑ j, T.A i j • k j
          = (1 : ℝ) • y +
              (∑ m ∈ range s, (h * lam) ^ (m + 1) * (T.A ^ (m + 1) *ᵥ fun _ ↦ 1) i) • y := by
              rw [one_smul, hterm]
        _ = _ := by rw [← add_smul, hshift]
    rw [hinner, smul_smul, mul_sum, sum_smul]
    exact sum_congr rfl fun m _ ↦ congrArg (· • y) (by ring)
  exact stages_eq_of_isStage hk fun k' hk' ↦
    (existsUnique_isStage_of_isExplicit hT _ t y h).unique hk' hk

/-- **One explicit step on `y' = λ y`.** In any real vector space, one step of size `h` of an
explicit Runge–Kutta method multiplies `y` by `T.stabilityPoly.eval (h * λ)`. -/
theorem add_smul_increment_smul_eq_eval_stabilityPoly_smul {E : Type*} [AddCommGroup E]
    [Module ℝ E] (hT : T.IsExplicit) (lam t h : ℝ) (y : E) :
    y + h • T.increment (fun _ u ↦ lam • u) t y h = T.stabilityPoly.eval (h * lam) • y := by
  rw [increment_def, stages_smul_eq_of_isExplicit hT, stabilityPoly_def, eval_add, eval_one,
    eval_finsetSum, add_smul, one_smul]
  congr 1
  simp only [smul_sum, sum_smul, smul_smul, eval_mul, eval_C, eval_pow, eval_X, dotProduct,
    sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun i _ ↦ ?_
  congr 1
  ring

/-- **One-step defect on `y' = y`, `y = exp`.** For an explicit tableau, the defect along `exp`
factors as `exp t * (exp h - T.stabilityPoly.eval h)`. -/
theorem oneStepDefect_exp_eq_of_isExplicit (hT : T.IsExplicit) (t h : ℝ) :
    oneStepDefect (T.increment (fun _ u ↦ u)) Real.exp t h =
      Real.exp t * (Real.exp h - T.stabilityPoly.eval h) := by
  have hstep := add_smul_increment_smul_eq_eval_stabilityPoly_smul hT 1 t h (Real.exp t)
  simp only [smul_eq_mul, one_mul, mul_one] at hstep
  rw [oneStepDefect_def, Real.exp_add, sub_sub, smul_eq_mul, hstep]
  ring

/-! ### Boundedness of stability regions for explicit methods -/

variable (T) in
/-- `T.stabilityPoly` has positive degree iff at least one coefficient `bᵀ A ^ m 𝟙` (`m < s`) is
nonzero. -/
theorem degree_stabilityPoly_pos_iff :
    0 < T.stabilityPoly.degree ↔ ∃ m < s, T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) ≠ 0 := by
  constructor
  · intro hdeg
    have hnat : 0 < T.stabilityPoly.natDegree := by
      have hne : T.stabilityPoly ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
      rwa [degree_eq_natDegree hne, Nat.cast_pos] at hdeg
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnat.ne'
    rw [Nat.succ_eq_add_one] at hm
    have hms : m < s := by have := T.natDegree_stabilityPoly_le; omega
    refine ⟨m, hms, ?_⟩
    rw [← T.coeff_stabilityPoly_succ hms, ← hm]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_degree_gt hdeg)
  · rintro ⟨m, hms, hm⟩
    have hcoeff : T.stabilityPoly.coeff (m + 1) ≠ 0 := by rwa [T.coeff_stabilityPoly_succ hms]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos m) (le_degree_of_ne_zero hcoeff)

/-- For an explicit tableau with a nonconstant stability polynomial, `‖R z‖ → ∞` as `‖z‖ → ∞`. -/
theorem tendsto_norm_stabilityFunction_atTop_of_isExplicit (hT : T.IsExplicit)
    (hne : ∃ m < s, T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) ≠ 0) :
    Tendsto (fun z : ℂ ↦ ‖T.stabilityFunction z‖) (cocompact ℂ) atTop := by
  have hdeg : 0 < (T.stabilityPoly.map (algebraMap ℝ ℂ)).degree := by
    rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact T.degree_stabilityPoly_pos_iff.mpr hne
  have hlim := (T.stabilityPoly.map (algebraMap ℝ ℂ)).tendsto_norm_atTop hdeg
    tendsto_norm_cocompact_atTop
  exact hlim.congr fun z ↦ congrArg norm (eval_map_stabilityPoly_of_isExplicit hT z)

/-- For an explicit tableau with a nonconstant stability polynomial, `‖R z‖ > 1` outside some ball
around the origin. -/
theorem exists_norm_stabilityFunction_gt_one_of_isExplicit (hT : T.IsExplicit)
    (hne : ∃ m < s, T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) ≠ 0) :
    ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → 1 < ‖T.stabilityFunction z‖ := by
  have hev := (tendsto_norm_stabilityFunction_atTop_of_isExplicit hT hne).eventually_gt_atTop 1
  rw [← Metric.cobounded_eq_cocompact,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff] at hev
  obtain ⟨R, -, hR⟩ := hev
  exact ⟨R, fun z hz ↦ hR (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)⟩

/-- Every A-stable tableau has an unbounded stability region, since the closed left half-plane is
unbounded. -/
theorem IsAStable.not_isBounded_stabilityRegion (hA : T.IsAStable) :
    ¬Bornology.IsBounded T.stabilityRegion := fun hbdd ↦ by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hbdd
  let z : ℂ := -((|R| + 1 : ℝ) : ℂ)
  have hmem := hR (isAStable_iff.mp hA z (by
    simp only [z, Complex.neg_re, Complex.ofReal_re]; linarith [abs_nonneg R]))
  simp only [z, Metric.mem_closedBall, dist_zero_right, norm_neg, Complex.norm_real,
    Real.norm_eq_abs] at hmem
  linarith [le_abs_self R, le_abs_self (|R| + 1)]

/-- **Exact characterization of bounded stability regions for explicit methods.** An explicit
tableau has a bounded stability region iff some coefficient `bᵀ A ^ m 𝟙` (`m < s`) is nonzero. -/
theorem isBounded_stabilityRegion_iff_of_isExplicit (hT : T.IsExplicit) :
    Bornology.IsBounded T.stabilityRegion ↔
      ∃ m < s, T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) ≠ 0 := by
  constructor
  · intro hbdd
    by_contra h
    push Not at h
    have hA : T.IsAStable := isAStable_iff.mpr fun z _ ↦ by
      rw [mem_stabilityRegion_iff_of_isExplicit hT, stabilityFunction_eq_of_isExplicit hT]
      have hsum : ∑ m ∈ range s, ((T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) : ℝ) : ℂ) * z ^ (m + 1) = 0 :=
        sum_eq_zero fun m hm ↦ by simp [h m (mem_range.mp hm)]
      rw [hsum, add_zero, norm_one]
    exact hA.not_isBounded_stabilityRegion hbdd
  · intro hne
    obtain ⟨R, hR⟩ := exists_norm_stabilityFunction_gt_one_of_isExplicit hT hne
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨R, fun z hz ↦ ?_⟩
    rw [mem_stabilityRegion_iff_of_isExplicit hT] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hgt ↦ (hR z hgt).not_ge hz

/-- **Exact characterization of A-stability for explicit methods.** An explicit tableau is A-stable
iff all coefficients `bᵀ A ^ m 𝟙` (`m < s`) vanish (in which case `R = 1` identically). -/
theorem isAStable_iff_of_isExplicit (hT : T.IsExplicit) :
    T.IsAStable ↔ ∀ m < s, T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) = 0 := by
  constructor
  · intro hA
    by_contra h
    push Not at h
    exact hA.not_isBounded_stabilityRegion ((isBounded_stabilityRegion_iff_of_isExplicit hT).mpr h)
  · intro hzero
    refine isAStable_iff.mpr fun z _ ↦ ?_
    rw [mem_stabilityRegion_iff_of_isExplicit hT, stabilityFunction_eq_of_isExplicit hT]
    have hsum : ∑ m ∈ range s, ((T.b ⬝ᵥ (T.A ^ m *ᵥ fun _ ↦ 1) : ℝ) : ℂ) * z ^ (m + 1) = 0 :=
      sum_eq_zero fun m hm ↦ by simp [hzero m (mem_range.mp hm)]
    rw [hsum, add_zero, norm_one]

/-- If an explicit tableau has nonzero weight sum `∑ i, b i ≠ 0`, its stability region is bounded.
-/
theorem isBounded_stabilityRegion_of_isExplicit_of_sum_ne_zero (hT : T.IsExplicit)
    (hb : ∑ i, T.b i ≠ 0) : Bornology.IsBounded T.stabilityRegion := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hb
  exact (isBounded_stabilityRegion_iff_of_isExplicit hT).mpr ⟨0, hs, by simpa [dotProduct] using hb⟩

/-- **Boundedness of the stability region.** Every explicit Runge–Kutta method whose weights sum
to `1` has a bounded stability region. -/
theorem isBounded_stabilityRegion_of_isExplicit (hT : T.IsExplicit) (hb : ∑ i, T.b i = 1) :
    Bornology.IsBounded T.stabilityRegion :=
  isBounded_stabilityRegion_of_isExplicit_of_sum_ne_zero hT (by simp [hb])

/-- If an explicit tableau has nonzero weight sum `∑ i, b i ≠ 0`, it is not A-stable. -/
theorem not_isAStable_of_isExplicit_of_sum_ne_zero (hT : T.IsExplicit) (hb : ∑ i, T.b i ≠ 0) :
    ¬T.IsAStable := fun hA ↦
  hA.not_isBounded_stabilityRegion (isBounded_stabilityRegion_of_isExplicit_of_sum_ne_zero hT hb)

/-- **Explicit consistent methods are not A-stable.** No explicit Runge–Kutta method with
`∑ i, b i = 1` is A-stable. -/
theorem not_isAStable_of_isExplicit (hT : T.IsExplicit) (hb : ∑ i, T.b i = 1) : ¬T.IsAStable :=
  not_isAStable_of_isExplicit_of_sum_ne_zero hT (by simp [hb])

/-! ### Polynomial approximation to `Real.exp` -/

/-- If a real polynomial `Q` satisfies `Q(h) = O(h ^ (p + 1))` as `h → 0⁺`, then every coefficient
of `Q` of degree at most `p` vanishes. -/
private theorem coeff_eq_zero_of_eval_isBigO_pow {Q : ℝ[X]} {p : ℕ}
    (hQ : (fun h : ℝ ↦ Q.eval h) =O[𝓝[>] 0] fun h ↦ h ^ (p + 1)) :
    ∀ k ≤ p, Q.coeff k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkp
    rcases lt_or_ge Q.natDegree k with hlt | hle
    · exact coeff_eq_zero_of_natDegree_lt hlt
    have hkmem : k ∈ range (Q.natDegree + 1) := mem_range.mpr (Nat.lt_succ_of_le hle)
    have hrest : (fun h : ℝ ↦ Q.eval h - Q.coeff k * h ^ k) =o[𝓝[>] 0] fun h ↦ h ^ k := by
      have hsplit : ∀ h : ℝ, Q.eval h - Q.coeff k * h ^ k =
          ∑ j ∈ (range (Q.natDegree + 1)).erase k, Q.coeff j * h ^ j := fun h ↦ by
        rw [eval_eq_sum_range, sub_eq_iff_eq_add, ← sum_erase_add _ _ hkmem]
      simp_rw [hsplit]
      refine IsLittleO.fun_sum fun j hj ↦ ?_
      rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with hjk | hkj
      · simp [ih j hjk (hjk.le.trans hkp)]
      · exact ((isLittleO_pow_pow hkj).mono nhdsWithin_le_nhds).const_mul_left (Q.coeff j)
    have hQo : (fun h : ℝ ↦ Q.eval h) =o[𝓝[>] 0] fun h ↦ h ^ k :=
      hQ.trans_isLittleO ((isLittleO_pow_pow (by omega)).mono nhdsWithin_le_nhds)
    have hck : (fun h : ℝ ↦ Q.coeff k * h ^ k) =o[𝓝[>] 0] fun h ↦ h ^ k := by
      simpa using hQo.sub hrest
    by_contra hne
    refine isLittleO_irrefl ?_ ((isLittleO_const_mul_left_iff hne).mp hck)
    exact Filter.Eventually.frequently
      (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ pow_ne_zero k hh.ne')

/-- The Taylor polynomial of `Real.exp` of degree `p` approximates `Real.exp` to order `h ^ (p+1)`
near `0`. -/
private theorem exp_sub_taylor_isBigO (p : ℕ) :
    (fun h : ℝ ↦ Real.exp h -
      (∑ j ∈ range (p + 1), C (j.factorial : ℝ)⁻¹ * X ^ j).eval h) =O[𝓝 0]
      fun h ↦ h ^ (p + 1) := by
  refine IsBigO.of_bound (((p + 1).succ : ℝ) / ((p + 1).factorial * ((p + 1 : ℕ) : ℝ))) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have habs : |h| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hh
  have heval : (∑ j ∈ range (p + 1), C (j.factorial : ℝ)⁻¹ * X ^ j).eval h =
      ∑ j ∈ range (p + 1), h ^ j / (j.factorial : ℝ) := by
    simp [eval_finsetSum, div_eq_inv_mul]
  rw [heval, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, mul_comm]
  simpa [Nat.succ_eq_add_one] using Real.exp_bound habs (Nat.succ_pos p)

/-- If a real polynomial `P` approximates `Real.exp` to order `h ^ (p + 1)` as `h → 0⁺`, then its
coefficients up to degree `p` equal `1 / k!`. -/
private theorem coeff_eq_inv_factorial_of_exp_sub_eval_isBigO {P : ℝ[X]} {p : ℕ}
    (hP : (fun h : ℝ ↦ Real.exp h - P.eval h) =O[𝓝[>] 0] fun h ↦ h ^ (p + 1))
    {k : ℕ} (hk : k ≤ p) : P.coeff k = (k.factorial : ℝ)⁻¹ := by
  let Texp : ℝ[X] := ∑ j ∈ range (p + 1), C (j.factorial : ℝ)⁻¹ * X ^ j
  have hQ : (fun h : ℝ ↦ (Texp - P).eval h) =O[𝓝[>] 0] fun h ↦ h ^ (p + 1) :=
    (hP.sub ((exp_sub_taylor_isBigO p).mono nhdsWithin_le_nhds)).congr_left fun h ↦ by
      simp [Texp]
  have hzero := coeff_eq_zero_of_eval_isBigO_pow hQ k hk
  rw [coeff_sub, sub_eq_zero] at hzero
  have hT : Texp.coeff k = (k.factorial : ℝ)⁻¹ := by
    simp only [Texp, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq (range (p + 1)) k, ite_eq_left_iff]
    exact fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) h
  exact hzero.symm.trans hT

/-! ### The explicit Runge–Kutta order barrier -/

/-- If the one-step defect of an explicit tableau on `y' = y`, `y = exp` at `t = 0` is
`O(h ^ (p + 1))` as `h → 0⁺`, then every coefficient of `T.stabilityPoly` up to degree `p` equals
`1 / k!`. -/
theorem coeff_stabilityPoly_eq_inv_factorial_of_oneStepDefect_exp_isBigO (hT : T.IsExplicit)
    {p : ℕ}
    (hO : (fun h : ℝ ↦ oneStepDefect (T.increment (fun _ u ↦ u)) Real.exp 0 h) =O[𝓝[>] 0]
      fun h ↦ h ^ (p + 1))
    {k : ℕ} (hk : k ≤ p) : T.stabilityPoly.coeff k = (k.factorial : ℝ)⁻¹ :=
  coeff_eq_inv_factorial_of_exp_sub_eval_isBigO
    (hO.congr_left fun h ↦ by simp [oneStepDefect_exp_eq_of_isExplicit hT]) hk

/-- If the defect of an explicit tableau on `y' = y`, `y = exp` at `t = 0` is `O(h ^ (p + 1))` as
`h → 0⁺`, then `bᵀ A ^ (k - 1) 𝟙 = 1 / k!` for all `1 ≤ k ≤ p`. -/
theorem dotProduct_pow_mulVec_one_of_oneStepDefect_exp_isBigO (hT : T.IsExplicit) {p : ℕ}
    (hO : (fun h : ℝ ↦ oneStepDefect (T.increment (fun _ u ↦ u)) Real.exp 0 h) =O[𝓝[>] 0]
      fun h ↦ h ^ (p + 1)) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    T.b ⬝ᵥ (T.A ^ (k - 1) *ᵥ fun _ ↦ 1) = 1 / (k.factorial : ℝ) := by
  have hcoeff := coeff_stabilityPoly_eq_inv_factorial_of_oneStepDefect_exp_isBigO hT hO hkp
  rcases lt_or_ge s k with hsk | hks
  · rw [T.coeff_stabilityPoly_of_gt hsk] at hcoeff
    exact absurd hcoeff.symm (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [T.coeff_stabilityPoly_succ (by omega)] at hcoeff
    simpa [one_div] using hcoeff

/-- **Explicit order barrier from `y' = y`.** An explicit `s`-stage tableau with defect
`O(h ^ (p + 1))` along `y' = y`, `y = exp` as `h → 0⁺` satisfies `p ≤ s`. -/
theorem le_stages_of_oneStepDefect_exp_isBigO (hT : T.IsExplicit) {p : ℕ}
    (hO : (fun h : ℝ ↦ oneStepDefect (T.increment (fun _ u ↦ u)) Real.exp 0 h) =O[𝓝[>] 0]
      fun h ↦ h ^ (p + 1)) : p ≤ s := by
  by_contra hlt
  have hcoeff := coeff_stabilityPoly_eq_inv_factorial_of_oneStepDefect_exp_isBigO hT hO
    (by omega : s + 1 ≤ p)
  rw [T.coeff_stabilityPoly_of_gt (Nat.lt_succ_self s)] at hcoeff
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s + 1))) hcoeff.symm

/-- **Uniqueness of the stability polynomial at `p = s`.** An explicit `s`-stage tableau with
defect `O(h ^ (s + 1))` along `y' = y`, `y = exp` has `T.stabilityPoly = ∑ k ≤ s, X ^ k / k!`. -/
theorem stabilityPoly_eq_of_oneStepDefect_exp_isBigO (hT : T.IsExplicit)
    (hO : (fun h : ℝ ↦ oneStepDefect (T.increment (fun _ u ↦ u)) Real.exp 0 h) =O[𝓝[>] 0]
      fun h ↦ h ^ (s + 1)) :
    T.stabilityPoly = ∑ k ∈ range (s + 1), C (k.factorial : ℝ)⁻¹ * X ^ k := by
  ext k
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rcases le_or_gt k s with hks | hsk
  · rw [coeff_stabilityPoly_eq_inv_factorial_of_oneStepDefect_exp_isBigO hT hO hks,
      sum_ite_eq (range (s + 1)) k]
    simp [mem_range.mpr (Nat.lt_succ_of_le hks)]
  · rw [T.coeff_stabilityPoly_of_gt hsk]
    exact (sum_eq_zero fun j hj ↦ ite_eq_right (by have := mem_range.mp hj; omega)).symm

/-- **Uniqueness of the stability function at `p = s`.** Under the hypothesis of
`stabilityPoly_eq_of_oneStepDefect_exp_isBigO`, `T.stabilityFunction z = ∑ k ≤ s, z ^ k / k!`. -/
theorem stabilityFunction_eq_sum_of_oneStepDefect_exp_isBigO (hT : T.IsExplicit)
    (hO : (fun h : ℝ ↦ oneStepDefect (T.increment (fun _ u ↦ u)) Real.exp 0 h) =O[𝓝[>] 0]
      fun h ↦ h ^ (s + 1)) (z : ℂ) :
    T.stabilityFunction z = ∑ k ∈ range (s + 1), z ^ k / (k.factorial : ℂ) := by
  rw [← eval_map_stabilityPoly_of_isExplicit hT,
    stabilityPoly_eq_of_oneStepDefect_exp_isBigO hT hO, Polynomial.map_sum, eval_finsetSum]
  exact sum_congr rfl fun _ _ ↦ by
    simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, div_eq_inv_mul]

/-- A uniform `O(h ^ (p + 1))` defect bound on `[a, b]` (`a < b`) along `exp` gives the `𝓝[>] 0`
asymptotic bound at `t = 0`. -/
private theorem oneStepDefect_exp_isBigO_of_exists_le (hT : T.IsExplicit) {a b : ℝ} (hab : a < b)
    {p : ℕ} (hdef : ∃ C : ℝ, ∀ t h, a ≤ t → 0 ≤ h → t + h ≤ b →
      ‖oneStepDefect (T.increment (fun _ u ↦ u)) Real.exp t h‖ ≤ C * h ^ (p + 1)) :
    (fun h : ℝ ↦ oneStepDefect (T.increment (fun _ u ↦ u)) Real.exp 0 h) =O[𝓝[>] 0]
      fun h ↦ h ^ (p + 1) := by
  obtain ⟨C, hC⟩ := hdef
  refine IsBigO.of_bound (C / Real.exp a) ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with h hh
  have hba := hC a h le_rfl hh.1.le (by linarith [hh.2])
  rw [oneStepDefect_exp_eq_of_isExplicit hT, norm_mul,
    Real.norm_of_nonneg (Real.exp_pos a).le] at hba
  rw [oneStepDefect_exp_eq_of_isExplicit hT, Real.exp_zero, one_mul,
    Real.norm_of_nonneg (pow_nonneg hh.1.le _), div_mul_eq_mul_div,
    le_div_iff₀' (Real.exp_pos a)]
  exact hba

/-- **Explicit order barrier from a uniform defect bound on `[a, b]`.** An explicit `s`-stage
method with uniform `O(h ^ (p + 1))` defect along `exp` on `[a, b]` (`a < b`) has `p ≤ s`. -/
theorem le_stages_of_exists_oneStepDefect_exp_le (hT : T.IsExplicit) {a b : ℝ} (hab : a < b)
    {p : ℕ} (hdef : ∃ C : ℝ, ∀ t h, a ≤ t → 0 ≤ h → t + h ≤ b →
      ‖oneStepDefect (T.increment (fun _ u ↦ u)) Real.exp t h‖ ≤ C * h ^ (p + 1)) : p ≤ s :=
  le_stages_of_oneStepDefect_exp_isBigO hT (oneStepDefect_exp_isBigO_of_exists_le hT hab hdef)

/-- No explicit `s`-stage method achieves a uniform `O(h ^ (p + 1))` defect bound for `p > s`
along `y' = y`, `y = exp` on any nontrivial interval `[a, b]`. -/
theorem not_exists_oneStepDefect_exp_le_of_isExplicit (hT : T.IsExplicit) {a b : ℝ} (hab : a < b)
    {p : ℕ} (hp : s < p) :
    ¬∃ C : ℝ, ∀ t h, a ≤ t → 0 ≤ h → t + h ≤ b →
      ‖oneStepDefect (T.increment (fun _ u ↦ u)) Real.exp t h‖ ≤ C * h ^ (p + 1) :=
  fun hdef ↦ (le_stages_of_exists_oneStepDefect_exp_le hT hab hdef).not_gt hp

/-! ### The order barrier for `HasAutonomousOrder`, `HasLocalOrder`, and `TreeConditions` -/

/-- Autonomous order `p` of an explicit tableau gives `O(h ^ (p + 1))` defect along `exp`. -/
theorem HasAutonomousOrder.oneStepDefect_exp_isBigO_of_isExplicit (hT : T.IsExplicit) {p : ℕ}
    (hord : T.HasAutonomousOrder p) :
    (fun h : ℝ ↦ oneStepDefect (T.increment (fun _ u ↦ u)) Real.exp 0 h) =O[𝓝[>] 0]
      fun h ↦ h ^ (p + 1) := by
  have harg : Continuous fun h : ℝ ↦ ((0 : ℝ), (1 : ℝ), h) := by fun_prop
  have hcont : Continuous fun h : ℝ ↦ T.stages (fun _ (u : ℝ) ↦ u) 0 1 h :=
    (T.continuous_stages_of_isExplicit (f := fun _ (u : ℝ) ↦ u) hT continuous_snd).comp harg
  have hbig := hord.isBigO (F := ℝ) (f := fun u : ℝ ↦ u) (u := Real.exp)
    (k := fun h ↦ T.stages (fun _ (u : ℝ) ↦ u) 0 1 h) contDiff_id
    (Eventually.of_forall Real.hasDerivAt_exp) hcont.continuousAt
    (Eventually.of_forall fun h ↦ by simpa [Real.exp_zero] using hT.isStage_stages)
  exact (hbig.mono nhdsWithin_le_nhds).congr_left fun h ↦ by
    simp [oneStepDefect_def, increment_def, Real.exp_zero, sub_add_eq_sub_sub]

/-- Autonomous order `p` of an explicit tableau implies `bᵀ A ^ (k - 1) 𝟙 = 1 / k!` (`1 ≤ k ≤ p`).
-/
theorem HasAutonomousOrder.dotProduct_pow_mulVec_one_of_isExplicit (hT : T.IsExplicit) {p : ℕ}
    (hord : T.HasAutonomousOrder p) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    T.b ⬝ᵥ (T.A ^ (k - 1) *ᵥ fun _ ↦ 1) = 1 / (k.factorial : ℝ) :=
  dotProduct_pow_mulVec_one_of_oneStepDefect_exp_isBigO hT
    (hord.oneStepDefect_exp_isBigO_of_isExplicit hT) hk1 hkp

/-- **Explicit order barrier (autonomous order).** An explicit `s`-stage method of autonomous order
`p` has `p ≤ s`. -/
theorem le_stages_of_hasAutonomousOrder_of_isExplicit (hT : T.IsExplicit) {p : ℕ}
    (hord : T.HasAutonomousOrder p) : p ≤ s :=
  le_stages_of_oneStepDefect_exp_isBigO hT (hord.oneStepDefect_exp_isBigO_of_isExplicit hT)

/-- An explicit `s`-stage Runge–Kutta method cannot have autonomous order `p > s`. -/
theorem not_hasAutonomousOrder_of_isExplicit (hT : T.IsExplicit) {p : ℕ} (hp : s < p) :
    ¬T.HasAutonomousOrder p :=
  fun hord ↦ (le_stages_of_hasAutonomousOrder_of_isExplicit hT hord).not_gt hp

/-- **Uniqueness of the stability polynomial (autonomous order).** An explicit `s`-stage method of
autonomous order `s` has `T.stabilityPoly = ∑ k ≤ s, X ^ k / k!`. -/
theorem stabilityPoly_eq_of_hasAutonomousOrder_of_isExplicit (hT : T.IsExplicit)
    (hord : T.HasAutonomousOrder s) :
    T.stabilityPoly = ∑ k ∈ range (s + 1), C (k.factorial : ℝ)⁻¹ * X ^ k :=
  stabilityPoly_eq_of_oneStepDefect_exp_isBigO hT (hord.oneStepDefect_exp_isBigO_of_isExplicit hT)

/-- **Uniqueness of the stability function (autonomous order).** An explicit `s`-stage method of
autonomous order `s` has `T.stabilityFunction z = ∑ k ≤ s, z ^ k / k!`. -/
theorem stabilityFunction_eq_sum_of_hasAutonomousOrder_of_isExplicit (hT : T.IsExplicit)
    (hord : T.HasAutonomousOrder s) (z : ℂ) :
    T.stabilityFunction z = ∑ k ∈ range (s + 1), z ^ k / (k.factorial : ℂ) :=
  stabilityFunction_eq_sum_of_oneStepDefect_exp_isBigO hT
    (hord.oneStepDefect_exp_isBigO_of_isExplicit hT) z

/-- Local order `p` of an explicit tableau implies `bᵀ A ^ (k - 1) 𝟙 = 1 / k!` (`1 ≤ k ≤ p`). -/
theorem HasLocalOrder.dotProduct_pow_mulVec_one_of_isExplicit (hT : T.IsExplicit) {p : ℕ}
    (hord : T.HasLocalOrder p) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    T.b ⬝ᵥ (T.A ^ (k - 1) *ᵥ fun _ ↦ 1) = 1 / (k.factorial : ℝ) :=
  hord.hasAutonomousOrder.dotProduct_pow_mulVec_one_of_isExplicit hT hk1 hkp

/-- **Explicit order barrier (local order).** An explicit `s`-stage method of local order `p` has
`p ≤ s`. -/
theorem le_stages_of_hasLocalOrder_of_isExplicit (hT : T.IsExplicit) {p : ℕ}
    (hord : T.HasLocalOrder p) : p ≤ s :=
  le_stages_of_hasAutonomousOrder_of_isExplicit hT hord.hasAutonomousOrder

/-- An explicit `s`-stage Runge–Kutta method cannot have local order `p > s`. -/
theorem not_hasLocalOrder_of_isExplicit (hT : T.IsExplicit) {p : ℕ} (hp : s < p) :
    ¬T.HasLocalOrder p :=
  fun hord ↦ not_hasAutonomousOrder_of_isExplicit hT hp hord.hasAutonomousOrder

/-- **Uniqueness of the stability function (local order).** An explicit `s`-stage method of local
order `s` has `T.stabilityFunction z = ∑ k ≤ s, z ^ k / k!`. -/
theorem stabilityFunction_eq_sum_of_hasLocalOrder_of_isExplicit (hT : T.IsExplicit)
    (hord : T.HasLocalOrder s) (z : ℂ) :
    T.stabilityFunction z = ∑ k ∈ range (s + 1), z ^ k / (k.factorial : ℂ) :=
  stabilityFunction_eq_sum_of_hasAutonomousOrder_of_isExplicit hT hord.hasAutonomousOrder z

/-- **Explicit order barrier (tree conditions).** An explicit `s`-stage tableau satisfying
`T.TreeConditions p` has `p ≤ s` (tightening the general implicit bound `p ≤ 2 s`). -/
theorem le_stages_of_treeConditions_of_isExplicit (hT : T.IsExplicit) {p : ℕ}
    (hTC : T.TreeConditions p) : p ≤ s := by
  by_contra hlt
  have htall := hTC.dotProduct_pow_mulVec_one (by omega : s < p)
  rw [hT.pow_eq_zero, zero_mulVec, dotProduct_zero] at htall
  exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s + 1))) htall.symm

/-- An explicit `s`-stage tableau cannot satisfy `T.TreeConditions p` for any `p > s`. -/
theorem not_treeConditions_of_isExplicit (hT : T.IsExplicit) {p : ℕ} (hp : s < p) :
    ¬T.TreeConditions p :=
  fun hTC ↦ (le_stages_of_treeConditions_of_isExplicit hT hTC).not_gt hp

end ButcherTableau

open ButcherTableau

/-! ### Stability polynomials of named explicit methods -/

/-- The stability polynomial of the explicit Euler method is `1 + X`. -/
@[simp]
theorem stabilityPoly_explicitEuler : explicitEuler.stabilityPoly = 1 + X := by
  simp [stabilityPoly_def, dotProduct]

/-- The stability polynomial of Heun's method is `1 + X + (1 / 2) X ^ 2`. -/
@[simp]
theorem stabilityPoly_heun : heun.stabilityPoly = 1 + X + C (1 / 2 : ℝ) * X ^ 2 := by
  simp only [stabilityPoly_def, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
    dotProduct, Fin.sum_univ_two, heun_A, heun_b, mulVec, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one]
  norm_num
  ring

/-- The stability polynomial of the explicit midpoint method is `1 + X + (1 / 2) X ^ 2`. -/
@[simp]
theorem stabilityPoly_explicitMidpoint :
    explicitMidpoint.stabilityPoly = 1 + X + C (1 / 2 : ℝ) * X ^ 2 := by
  simp only [stabilityPoly_def, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
    dotProduct, Fin.sum_univ_two, explicitMidpoint_A, explicitMidpoint_b, mulVec, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  norm_num
  ring

/-- The stability function of the explicit midpoint method is `1 + z + z ^ 2 / 2`. -/
@[simp]
theorem stabilityFunction_explicitMidpoint (z : ℂ) :
    explicitMidpoint.stabilityFunction z = 1 + z + z ^ 2 / 2 := by
  rw [← eval_map_stabilityPoly_of_isExplicit explicitMidpoint_isExplicit,
    stabilityPoly_explicitMidpoint]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
  ring

/-! ### Sharp negative control: the implicit midpoint method has `s = 1` and order `2` -/

/-- The implicit midpoint tableau is not explicit (`A 0 0 = 1 / 2 ≠ 0`). -/
theorem implicitMidpoint_not_isExplicit : ¬implicitMidpoint.IsExplicit := fun h ↦ by
  have h0 := isExplicit_iff.mp h 0 0 le_rfl
  norm_num [implicitMidpoint_A] at h0

/-- The implicit midpoint tableau satisfies the Butcher tree conditions through order `2`, showing
that `IsExplicit` is essential in `le_stages_of_treeConditions_of_isExplicit` (`2 > 1`). -/
theorem implicitMidpoint_treeConditions_two : implicitMidpoint.TreeConditions 2 :=
  treeConditions_two_iff.mpr ⟨by simp, by norm_num [implicitMidpoint_A, implicitMidpoint_b]⟩

/-- A `C¹` map on a finite-dimensional real normed space is Lipschitz on the unit closed ball. -/
private theorem exists_lipschitzOnWith_closedBall_of_contDiff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → F} (hf : ContDiff ℝ 1 f) (x₀ : F) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.closedBall x₀ 1) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨⟨max B 0, le_max_right _ _⟩,
    (convex_closedBall x₀ 1).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (hf.differentiable (by simp)).differentiableAt)
      fun x hx ↦ ?_⟩
  exact_mod_cast (hB x hx).trans (le_max_left B 0)

/-- Signed midpoint interpolation and midpoint quadrature residuals on `[-δ, δ]`. -/
private theorem midpoint_residuals_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {u u₂ : ℝ → E} {δ h : ℝ} {M₂ M₃ : ℝ≥0}
    (hu : ∀ r ∈ Icc (-δ) δ, HasDerivWithinAt u (f (u r)) (Icc (-δ) δ) r)
    (hu₂ : ∀ r ∈ Icc (-δ) δ, HasDerivWithinAt (fun r ↦ f (u r)) (u₂ r) (Icc (-δ) δ) r)
    (hM₂ : LipschitzOnWith M₂ (fun r ↦ f (u r)) (Icc (-δ) δ))
    (hM₃ : LipschitzOnWith M₃ u₂ (Icc (-δ) δ)) (hδ : 0 ≤ δ) (hh : h ∈ Icc (-δ) δ) :
    ‖u (h / 2) - (1 / 2 : ℝ) • (u 0 + u h)‖ ≤ M₂ * |h| ^ 2 / 8 ∧
      ‖u h - u 0 - h • f (u (h / 2))‖ ≤ M₃ * |h| ^ 3 / 24 := by
  constructor
  · rcases le_or_gt 0 h with h0 | h0
    · simpa [abs_of_nonneg h0] using norm_sub_half_smul_add_le_of_lipschitzOnWith hu hM₂
        (t := 0) (h := h) (neg_nonpos.mpr hδ) h0 (by simpa using hh.2)
    · have h' := norm_sub_half_smul_add_le_of_lipschitzOnWith hu hM₂ (t := h) (h := -h)
        hh.1 (neg_nonneg.mpr h0.le) (by simpa using hδ)
      simpa [abs_of_neg h0, add_comm (u h) (u 0), show h + -h / 2 = h / 2 by ring] using h'
  · rcases le_or_gt 0 h with h0 | h0
    · simpa [abs_of_nonneg h0] using norm_sub_sub_smul_apply_add_half_le_of_lipschitzOnWith hu
        hu₂ hM₃ (t := 0) (h := h) (neg_nonpos.mpr hδ) h0 (by simpa using hh.2)
    · have h' := norm_sub_sub_smul_apply_add_half_le_of_lipschitzOnWith hu hu₂ hM₃
        (t := h) (h := -h) hh.1 (neg_nonneg.mpr h0.le) (by simpa using hδ)
      have heq : u (h + -h) - u h - (-h) • f (u (h + -h / 2)) =
          -(u h - u 0 - h • f (u (h / 2))) := by
        rw [add_neg_cancel, show h + -h / 2 = h / 2 by ring]; module
      rw [heq, norm_neg, ← abs_of_neg h0] at h'
      exact h'

/-- Algebraic contraction step for the implicit midpoint local error on `[-δ, δ]`. -/
private theorem implicitMidpoint_step_bound_on_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {u u₂ : ℝ → E} {k : E} {δ h : ℝ} {L M₂ M₃ : ℝ≥0}
    (hu : ∀ r ∈ Icc (-δ) δ, HasDerivWithinAt u (f (u r)) (Icc (-δ) δ) r)
    (hu₂ : ∀ r ∈ Icc (-δ) δ, HasDerivWithinAt (fun r ↦ f (u r)) (u₂ r) (Icc (-δ) δ) r)
    (hM₂ : LipschitzOnWith M₂ (fun r ↦ f (u r)) (Icc (-δ) δ))
    (hM₃ : LipschitzOnWith M₃ u₂ (Icc (-δ) δ))
    (hf : LipschitzOnWith L f (Metric.closedBall (u 0) 1))
    (hδ : 0 ≤ δ) (hh : h ∈ Icc (-δ) δ) (hu_mem : u (h / 2) ∈ Metric.closedBall (u 0) 1)
    (hk_mem : u 0 + (h / 2) • k ∈ Metric.closedBall (u 0) 1)
    (hk : k = f (u 0 + (h / 2) • k)) (hsmall : |h| * L ≤ 1) :
    ‖u h - (u 0 + h • k)‖ ≤ 2 * (M₃ / 24 + L * M₂ / 8) * |h| ^ 3 := by
  obtain ⟨hP, hR⟩ := midpoint_residuals_on_Icc hu hu₂ hM₂ hM₃ hδ hh
  set D := u h - (u 0 + h • k)
  set P := u (h / 2) - (1 / 2 : ℝ) • (u 0 + u h)
  have hdiff : u (h / 2) - (u 0 + (h / 2) • k) = P + (1 / 2 : ℝ) • D := by
    simp only [D, P]; module
  have hDeq : D = (u h - u 0 - h • f (u (h / 2))) +
      h • (f (u (h / 2)) - f (u 0 + (h / 2) • k)) := by
    rw [← hk]; simp only [D]; module
  have hlip : ‖f (u (h / 2)) - f (u 0 + (h / 2) • k)‖ ≤ L * (M₂ * |h| ^ 2 / 8 + ‖D‖ / 2) := by
    refine (hf.norm_sub_le hu_mem hk_mem).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [hdiff]
    refine (norm_add_le P _).trans (add_le_add hP (le_of_eq ?_))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  have hle : ‖D‖ ≤ M₃ * |h| ^ 3 / 24 + |h| * (L * (M₂ * |h| ^ 2 / 8 + ‖D‖ / 2)) := by
    calc ‖D‖ = ‖(u h - u 0 - h • f (u (h / 2))) +
          h • (f (u (h / 2)) - f (u 0 + (h / 2) • k))‖ := congrArg _ hDeq
      _ ≤ M₃ * |h| ^ 3 / 24 + |h| * (L * (M₂ * |h| ^ 2 / 8 + ‖D‖ / 2)) := by
        refine (norm_add_le _ _).trans (add_le_add hR ?_)
        rw [norm_smul, Real.norm_eq_abs]; gcongr
  nlinarith [norm_nonneg D]

/-- Local Lipschitz regularity of `u`, `f ∘ u`, and `(fderiv f ∘ u) (f ∘ u)` on a symmetric
interval `[-δ, δ]` around `0`. -/
private theorem exists_local_lipschitz_of_smooth_ode {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → F} {u : ℝ → F}
    (hf : ContDiff ℝ ∞ f) (hu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (f (u t)) t) :
    ∃ (δ : ℝ) (L M₂ M₃ : ℝ≥0), 0 < δ ∧ LipschitzOnWith L f (Metric.closedBall (u 0) 1) ∧
      (∀ r ∈ Icc (-δ) δ, HasDerivAt u (f (u r)) r ∧ u r ∈ Metric.closedBall (u 0) 1) ∧
      LipschitzOnWith M₂ (fun r ↦ f (u r)) (Icc (-δ) δ) ∧
      LipschitzOnWith M₃ (fun r ↦ fderiv ℝ f (u r) (f (u r))) (Icc (-δ) δ) := by
  obtain ⟨L, hLf⟩ := exists_lipschitzOnWith_closedBall_of_contDiff (hf.of_le (by simp)) (u 0)
  have hg : ContDiff ℝ 1 fun x ↦ fderiv ℝ f x (f x) :=
    (hf.fderiv_right (m := 1) (by simp)).clm_apply (hf.of_le (by simp))
  obtain ⟨Lg, hLg⟩ := exists_lipschitzOnWith_closedBall_of_contDiff hg (u 0)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (f (u t)) t ∧ u t ∈ Metric.closedBall (u 0) 1 :=
    hu.and (hu.self_of_nhds.continuousAt.eventually (Metric.closedBall_mem_nhds (u 0) zero_lt_one))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set δ := δ₁ / 2 with hδ_def
  have hIcc : ∀ r ∈ Icc (-δ) δ, HasDerivAt u (f (u r)) r ∧ u r ∈ Metric.closedBall (u 0) 1 :=
    fun r hr ↦ hball₁ r (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hr.1, hr.2, hδ₁, hδ_def])
  have hfu_cont : ContinuousOn (fun r ↦ f (u r)) (Icc (-δ) δ) :=
    hf.continuous.comp_continuousOn fun r hr ↦ (hIcc r hr).1.continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfu_cont
  let B₀ : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hLu : LipschitzOnWith B₀ u (Icc (-δ) δ) :=
    (convex_Icc (-δ) δ).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun r hr ↦ (hIcc r hr).1.hasDerivWithinAt) fun r hr ↦ by
        exact_mod_cast (hB r hr).trans (le_max_left B 0)
  exact ⟨δ, L, L * B₀, Lg * B₀, half_pos hδ₁, hLf, hIcc,
    hLf.comp hLu fun r hr ↦ (hIcc r hr).2, hLg.comp hLu fun r hr ↦ (hIcc r hr).2⟩

/-- **Sharp negative control (autonomous order).** The one-stage implicit midpoint method has
autonomous order `2 > 1 = s`, proving that `IsExplicit` cannot be dropped from
`not_hasAutonomousOrder_of_isExplicit`. -/
theorem implicitMidpoint_hasAutonomousOrder_two : implicitMidpoint.HasAutonomousOrder 2 := by
  rw [hasAutonomousOrder_iff]
  intro d f u k hf hu hk hstage
  obtain ⟨δ, L, M₂, M₃, hδ, hLf, hIcc, hM₂, hM₃⟩ := exists_local_lipschitz_of_smooth_ode hf hu
  have hk_mid : ContinuousAt (fun h : ℝ ↦ u 0 + (h / 2) • k h 0) 0 :=
    continuousAt_const.add ((continuousAt_id.div_const 2).smul (continuousAt_pi.mp hk 0))
  have hk_tend : Tendsto (fun h : ℝ ↦ u 0 + (h / 2) • k h 0) (𝓝 0) (𝓝 (u 0)) := by
    simpa using hk_mid.tendsto
  have hk_mem : ∀ᶠ h in 𝓝 (0 : ℝ), u 0 + (h / 2) • k h 0 ∈ Metric.closedBall (u 0) 1 :=
    hk_tend.eventually (Metric.closedBall_mem_nhds (u 0) zero_lt_one)
  have hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), |h| * (L : ℝ) ≤ 1 := by
    have hpos : (0 : ℝ) < ((L : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hpos] with h hh
    have habs : |h| ≤ ((L : ℝ) + 1)⁻¹ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hh
    calc |h| * (L : ℝ) ≤ ((L : ℝ) + 1)⁻¹ * ((L : ℝ) + 1) := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine IsBigO.of_bound (2 * ((M₃ : ℝ) / 24 + (L : ℝ) * (M₂ : ℝ) / 8)) ?_
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ, hstage, hk_mem, hsmall]
    with h hh hst hkm hsm
  have hh2 : h / 2 ∈ Icc (-δ) δ := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hu₂ : ∀ r ∈ Icc (-δ) δ,
      HasDerivWithinAt (fun r ↦ f (u r)) (fderiv ℝ f (u r) (f (u r))) (Icc (-δ) δ) r :=
    fun r hr ↦ ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt r
      (hIcc r hr).1).hasDerivWithinAt
  have hbd := implicitMidpoint_step_bound_on_Icc (fun r hr ↦ (hIcc r hr).1.hasDerivWithinAt) hu₂
    hM₂ hM₃ hLf hδ.le hh (hIcc (h / 2) hh2).2 hkm (implicitMidpoint_isStage_iff.mp hst) hsm
  simpa [Fin.sum_univ_one, implicitMidpoint_b, abs_pow, Real.norm_eq_abs] using hbd

/-- **Sharp negative control (local order).** The one-stage implicit midpoint method has local
order `2 > 1 = s`, proving that `IsExplicit` cannot be dropped from
`not_hasLocalOrder_of_isExplicit`. -/
theorem implicitMidpoint_hasLocalOrder_two : implicitMidpoint.HasLocalOrder 2 := by
  have hc : ∀ i, implicitMidpoint.c i = ∑ j, implicitMidpoint.A i j := by
    intro i; fin_cases i; simp [implicitMidpoint_A, implicitMidpoint_c]
  exact (hasLocalOrder_iff_hasAutonomousOrder hc 2).mpr implicitMidpoint_hasAutonomousOrder_two

/-! ### Concrete checks and negative controls -/

/-- Explicit Euler (`s = 1`): local order `1`, not order `2`, bounded stability region, not
A-stable, and `‖R z‖ → ∞` as `‖z‖ → ∞`. -/
example :
    explicitEuler.HasLocalOrder 1 ∧ ¬explicitEuler.HasAutonomousOrder 2 ∧
      ¬explicitEuler.HasLocalOrder 2 ∧ Bornology.IsBounded explicitEuler.stabilityRegion ∧
      ¬explicitEuler.IsAStable ∧
      Tendsto (fun z : ℂ ↦ ‖explicitEuler.stabilityFunction z‖) (cocompact ℂ) atTop :=
  ⟨hasLocalOrder_one_iff.mpr (by simp),
    not_hasAutonomousOrder_of_isExplicit explicitEuler_isExplicit one_lt_two,
    not_hasLocalOrder_of_isExplicit explicitEuler_isExplicit one_lt_two,
    isBounded_stabilityRegion_of_isExplicit explicitEuler_isExplicit (by simp),
    not_isAStable_of_isExplicit explicitEuler_isExplicit (by simp),
    tendsto_norm_stabilityFunction_atTop_of_isExplicit explicitEuler_isExplicit
      ⟨0, zero_lt_one, by simp [dotProduct]⟩⟩

/-- Heun and explicit midpoint (`s = 2`): neither has local order `3`, and both have bounded
stability regions and fail A-stability. -/
example :
    ¬heun.HasLocalOrder 3 ∧ ¬explicitMidpoint.HasLocalOrder 3 ∧
      Bornology.IsBounded heun.stabilityRegion ∧ ¬heun.IsAStable ∧
      Bornology.IsBounded explicitMidpoint.stabilityRegion ∧ ¬explicitMidpoint.IsAStable :=
  ⟨not_hasLocalOrder_of_isExplicit heun_isExplicit (by decide),
    not_hasLocalOrder_of_isExplicit explicitMidpoint_isExplicit (by decide),
    isBounded_stabilityRegion_of_isExplicit heun_isExplicit (by norm_num [Fin.sum_univ_two]),
    not_isAStable_of_isExplicit heun_isExplicit (by norm_num [Fin.sum_univ_two]),
    isBounded_stabilityRegion_of_isExplicit explicitMidpoint_isExplicit
      (by norm_num [Fin.sum_univ_two]),
    not_isAStable_of_isExplicit explicitMidpoint_isExplicit (by norm_num [Fin.sum_univ_two])⟩

/-- A `0`-stage tableau is explicit, has stability polynomial `1`, stability region `ℂ`
(unbounded, A-stable), and no local order `1`. -/
example (T : ButcherTableau 0) :
    T.IsExplicit ∧ T.stabilityPoly = 1 ∧ T.stabilityRegion = Set.univ ∧
      ¬Bornology.IsBounded T.stabilityRegion ∧ T.IsAStable ∧ ¬T.HasLocalOrder 1 := by
  have hT : T.IsExplicit := isExplicit_iff.mpr fun i ↦ Fin.elim0 i
  refine ⟨hT, by simp [stabilityPoly_def], ?_,
    by simp [isBounded_stabilityRegion_iff_of_isExplicit hT],
    by simp [isAStable_iff_of_isExplicit hT], not_hasLocalOrder_of_isExplicit hT zero_lt_one⟩
  ext z; simp [mem_stabilityRegion_iff_of_isExplicit hT, stabilityFunction_eq_of_isExplicit hT]

/-- Sharpness of `∑ i, b i ≠ 0` for boundedness and non-A-stability: a `1`-stage explicit tableau
with zero weight has `R = 1`, stability region `ℂ`, and is A-stable. -/
example :
    let T : ButcherTableau 1 := ⟨0, 0, 0⟩
    T.IsExplicit ∧ ∑ i, T.b i = 0 ∧ T.stabilityRegion = Set.univ ∧
      ¬Bornology.IsBounded T.stabilityRegion ∧ T.IsAStable := by
  intro T
  have hT : T.IsExplicit := isExplicit_iff.mpr fun i j _ ↦ rfl
  refine ⟨hT, by simp [T], ?_,
    by simp [isBounded_stabilityRegion_iff_of_isExplicit hT, T, dotProduct],
    by simp [isAStable_iff_of_isExplicit hT, T, dotProduct]⟩
  ext z
  simp [mem_stabilityRegion_iff_of_isExplicit hT, stabilityFunction_eq_of_isExplicit hT, T,
    dotProduct]

/-- Sharpness of `IsExplicit` for boundedness of the stability region: `implicitEuler` satisfies
`∑ i, b i = 1`, yet is A-stable and has an unbounded stability region. -/
example :
    ∑ i, implicitEuler.b i = 1 ∧ ¬implicitEuler.IsExplicit ∧
      implicitEuler.IsAStable ∧ ¬Bornology.IsBounded implicitEuler.stabilityRegion :=
  ⟨by simp, fun h ↦ by simpa using isExplicit_iff.mp h 0 0 le_rfl,
    implicitEuler_isAStable, implicitEuler_isAStable.not_isBounded_stabilityRegion⟩

/-- Sharpness of `IsExplicit` for the uniform exponential defect barrier: `implicitMidpoint` has
`s = 1` stage, yet achieves a uniform `O(h ^ 3)` defect bound along `y' = y`, `y = exp` on `[0, 1]`.
-/
example :
    ∃ C : ℝ, ∀ t h, (0 : ℝ) ≤ t → 0 ≤ h → t + h ≤ 1 →
      ‖oneStepDefect (implicitMidpoint.increment (fun _ u ↦ u)) Real.exp t h‖ ≤ C * h ^ 3 := by
  have hy : IsIntegralCurveOn Real.exp (fun _ u ↦ u) (Icc 0 1) :=
    fun r _ ↦ (Real.hasDerivAt_exp r).hasDerivWithinAt
  let M : ℝ≥0 := ⟨Real.exp 1, (Real.exp_pos 1).le⟩
  have hM : LipschitzOnWith M Real.exp (Icc 0 1) :=
    (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun r hr ↦ hy r hr) fun r hr ↦ by
        rw [Real.nnNorm_of_nonneg (Real.exp_pos r).le]
        exact_mod_cast Real.exp_le_exp.mpr hr.2
  refine ⟨((M : ℝ) / 24 + (M : ℝ) / 8) * 2, fun t h ht hh hth ↦ ?_⟩
  have hdef := implicitMidpoint_defect_le (L := 1) hy (fun _ ↦ LipschitzWith.id) hM
    (fun r hr ↦ hy r hr) hM ht hh hth (by norm_num; linarith)
  refine hdef.trans ?_
  simp only [NNReal.coe_one, one_mul]
  rw [div_le_iff₀ (by linarith)]
  have hnonneg : 0 ≤ ((M : ℝ) / 24 + (M : ℝ) / 8) * h ^ 3 :=
    mul_nonneg (by positivity) (pow_nonneg hh 3)
  nlinarith

/-- The implicit midpoint stability function `(1 + h / 2) / (1 - h / 2)` matches `exp h` to
`O(h ^ 3)` near `0`, despite having only `s = 1` stage. -/
example : (fun h : ℝ ↦ Real.exp h - (1 + h / 2) / (1 - h / 2)) =O[𝓝 0] fun h ↦ h ^ 3 := by
  have h1 : (fun h : ℝ ↦ Real.exp h - (1 + h + h ^ 2 / 2)) =O[𝓝 0] fun h ↦ h ^ 3 :=
    (exp_sub_taylor_isBigO 2).congr_left fun h ↦ by
      simp [sum_range_succ, Nat.factorial]; ring
  have h2 : (fun h : ℝ ↦ h ^ 3 * (4 * (1 - h / 2))⁻¹) =O[𝓝 0] fun h ↦ h ^ 3 := by
    have ht : Tendsto (fun h : ℝ ↦ (4 * (1 - h / 2))⁻¹) (𝓝 0) (𝓝 (4⁻¹ : ℝ)) := by
      have hc : ContinuousAt (fun h : ℝ ↦ (4 * (1 - h / 2))⁻¹) 0 :=
        ((continuousAt_const.sub (continuousAt_id.div_const 2)).const_mul 4).inv₀ (by norm_num)
      simpa using hc.tendsto
    simpa using (isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).mul (ht.isBigO_one ℝ)
  refine (h1.sub h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have hne : 1 - h / 2 ≠ 0 := by
    have : |h| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    linarith [(abs_lt.mp this).2]
  have halg : (1 + h / 2) / (1 - h / 2) = (1 + h + h ^ 2 / 2) + h ^ 3 * (4 * (1 - h / 2))⁻¹ := by
    rw [div_eq_iff hne, add_mul, mul_assoc, mul_inv, mul_assoc, inv_mul_cancel₀ hne]
    ring
  linarith

/-- **Classical RK4 (`s = 4`).** Its stability polynomial is `1 + z + z²/2 + z³/6 + z⁴/24`, its
stability region is bounded and not A-stable, and it cannot have order `5`. -/
example :
    let rk4 : ButcherTableau 4 :=
      ⟨!![0, 0, 0, 0; 1 / 2, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 1, 0],
        ![1 / 6, 1 / 3, 1 / 3, 1 / 6], ![0, 1 / 2, 1 / 2, 1]⟩
    rk4.IsExplicit ∧
      (∀ z : ℂ, rk4.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24) ∧
      Bornology.IsBounded rk4.stabilityRegion ∧ ¬rk4.IsAStable ∧
      ¬rk4.HasAutonomousOrder 5 ∧ ¬rk4.HasLocalOrder 5 ∧ ¬rk4.TreeConditions 5 := by
  intro rk4
  have hT : rk4.IsExplicit := isExplicit_iff.mpr (by simp [rk4, Fin.forall_fin_succ])
  have hb : ∑ i, rk4.b i = 1 := by norm_num [rk4, Fin.sum_univ_four]
  have hR : ∀ z : ℂ, rk4.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 := by
    intro z
    rw [stabilityFunction_eq_of_isExplicit hT]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, dotProduct,
      Fin.sum_univ_four, rk4, mulVec, Matrix.mul_apply, pow_succ, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_two, cons_val_three, cons_val_fin_one]
    norm_num
    ring
  exact ⟨hT, hR, isBounded_stabilityRegion_of_isExplicit hT hb,
    not_isAStable_of_isExplicit hT hb, not_hasAutonomousOrder_of_isExplicit hT (by decide),
    not_hasLocalOrder_of_isExplicit hT (by decide),
    not_treeConditions_of_isExplicit hT (by decide)⟩

end TauCeti
