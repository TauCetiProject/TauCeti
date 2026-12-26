/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import TauCeti.Probability.Percolation.TimeConstant
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Probability.ProductMeasure

/-!
# First-passage percolation: the time constant as a seminorm

For i.i.d. nonnegative edge weights of law `ν` on `ℤ^d` (more generally `ι → ℤ` for finite `ι`),
the directional time constant `timeConstantAt ν x = inf_{n ≥ 1} E T(0, n x) / n` extends to
`timeConstantFun ν` on `ι → ℝ` as the limit of `(timeConstantAt ν ⌊n y⌋).toReal / n` with
coordinatewise floor. We prove coordinate sign-flip symmetries, convergence with `O(1/n)` rate, the
bundled `Seminorm` `timeConstantSeminorm ν`, the two-sided norm comparison, the zero-or-norm
dichotomy, and the geometry of `limitShape ν`.

## Main definitions

* `TauCeti.FirstPassage.timeConstantFun`: limit of `(timeConstantAt ν ⌊n y⌋).toReal / n`.
* `TauCeti.FirstPassage.timeConstantSeminorm`: `timeConstantFun ν` as a `Seminorm ℝ (ι → ℝ)`.
* `TauCeti.FirstPassage.limitShape`: closed unit ball `{y : Fin d → ℝ | timeConstantFun ν y ≤ 1}`.

## Main results

* `TauCeti.FirstPassage.timeConstantAt_signFlip`, `TauCeti.FirstPassage.timeConstantFun_signFlip`,
  `TauCeti.FirstPassage.timeConstantFun_comp_equiv`: hyperoctahedral symmetries.
* `TauCeti.FirstPassage.tendsto_timeConstantAt_floor_div`,
  `TauCeti.FirstPassage.abs_timeConstantAt_floor_div_sub_le`,
  `TauCeti.FirstPassage.timeConstantFun_intCast`, `TauCeti.FirstPassage.abs_timeConstantFun_sub_le`:
  convergence with `O(1/n)` rate, lattice agreement, and `ℓ¹`-Lipschitz continuity.
* `TauCeti.FirstPassage.exists_seminorm_eq_timeConstantFun`,
  `TauCeti.FirstPassage.timeConstant_mul_norm_le_timeConstantFun`,
  `TauCeti.FirstPassage.timeConstant_eq_zero_or_timeConstantFun_definite`: seminorm package,
  norm comparison, and zero-or-norm dichotomy on `ℝ^d`.
* `TauCeti.FirstPassage.convex_limitShape`, `TauCeti.FirstPassage.isCompact_limitShape`,
  `TauCeti.FirstPassage.l1Ball_subset_limitShape`,
  `TauCeti.FirstPassage.limitShape_subset_closedBall`: geometry of `limitShape ν`.
* `TauCeti.FirstPassage.timeConstantFun_dirac`, `TauCeti.FirstPassage.timeConstantFun_finOne`:
  constant-weight and one-dimensional formulas.

## References

* A. Auffinger, M. Damron and J. Hanson, *50 years of first-passage percolation*, University
  Lecture Series 68, American Mathematical Society, 2017, Section 2.1, Theorem 2.6, p. 11.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace TauCeti.FirstPassage

/-! ### Coordinate sign-flip symmetries -/

section SignFlip

variable {ι : Type*}

private def flipSite (s : ι → Bool) (x : ι → ℤ) : ι → ℤ := fun i ↦ if s i then x i else -x i

private def flipStep (s : ι → Bool) : ι × Bool → ι × Bool :=
  fun p ↦ (p.fst, if s p.fst then p.snd else !p.snd)

private theorem flipSite_involutive (s : ι → Bool) : Function.Involutive (flipSite s) := fun _ ↦
  funext fun i ↦ by cases h : s i <;> simp [flipSite, h]

private theorem flipSite_neg (s : ι → Bool) (x : ι → ℤ) : flipSite s (-x) = -flipSite s x :=
  funext fun i ↦ by cases h : s i <;> simp [flipSite, h]

private theorem flipSite_add (s : ι → Bool) (x y : ι → ℤ) :
    flipSite s (x + y) = flipSite s x + flipSite s y :=
  funext fun i ↦ by cases h : s i <;> simp [flipSite, h, add_comm]

private theorem flipStep_involutive (s : ι → Bool) : Function.Involutive (flipStep s) :=
  fun ⟨i, _⟩ ↦ Prod.ext rfl (by cases h : s i <;> simp [flipStep, h])

variable [DecidableEq ι]

private def flipEdge (s : ι → Bool) : ι × (ι → ℤ) → ι × (ι → ℤ) :=
  fun e ↦ (e.fst, if s e.fst then flipSite s e.snd else flipSite s e.snd - Pi.single e.fst 1)

private theorem flipSite_single (s : ι → Bool) (i : ι) :
    flipSite s (Pi.single i (1 : ℤ)) = if s i then Pi.single i 1 else -Pi.single i 1 := by
  funext j; by_cases hji : j = i
  · subst hji; cases h : s j <;> simp [flipSite, h]
  · cases s i <;> cases h' : s j <;> simp [flipSite, h', hji]

private theorem flipSite_stepVec (s : ι → Bool) (i : ι) (b : Bool) :
    flipSite s (stepVec i b) = stepVec i (if s i then b else !b) := by
  cases b <;> cases h : s i <;> simp [stepVec_def, h, flipSite_single, flipSite_neg]

private theorem flipEdge_involutive (s : ι → Bool) : Function.Involutive (flipEdge s) := by
  rintro ⟨i, z⟩; refine Prod.ext rfl ?_; cases h : s i <;>
    simp [flipEdge, h, sub_eq_add_neg, flipSite_add, flipSite_neg, flipSite_involutive s z,
      flipSite_single]

private theorem pathEnd_flipStep (s : ι → Bool) (x : ι → ℤ) (p : List (ι × Bool)) :
    pathEnd (flipSite s x) (p.map (flipStep s)) = flipSite s (pathEnd x p) := by
  induction p generalizing x with
  | nil => simp
  | cons a p ih =>
    rcases a with ⟨i, b⟩
    rw [List.map_cons, pathEnd_cons, pathEnd_cons, ← ih, flipSite_add, flipSite_stepVec]; rfl

private theorem pathWeight_flipStep (τ : ι × (ι → ℤ) → ℝ≥0) (s : ι → Bool) (x : ι → ℤ)
    (p : List (ι × Bool)) :
    pathWeight τ (flipSite s x) (p.map (flipStep s)) = pathWeight (τ ∘ flipEdge s) x p := by
  induction p generalizing x with
  | nil => simp
  | cons a p ih =>
    rcases a with ⟨i, b⟩; have htail := ih (x + stepVec i b)
    rw [flipSite_add, flipSite_stepVec] at htail
    rw [List.map_cons, pathWeight_cons, pathWeight_cons]; refine congrArg₂ (· + ·) ?_ htail
    cases hs : s i <;> cases b <;>
      simp [flipStep, flipEdge, hs, sub_eq_add_neg, flipSite_add, flipSite_neg, flipSite_single]

/-- Flipping the signs of any subset of coordinates preserves expected passage times. -/
theorem meanPassageTime_signFlip (ν : Measure ℝ≥0) (s : ι → Bool) (x : ι → ℤ) :
    meanPassageTime ν (fun i ↦ if s i then x i else -x i) = meanPassageTime ν x := by
  change meanPassageTime ν (flipSite s x) = meanPassageTime ν x
  rw [meanPassageTime_def, meanPassageTime_def, ← lintegral_infinitePi_comp_equiv (fun _ ↦ ν)
    (flipEdge_involutive s).toPerm (fun τ ↦ (passageTime τ 0 x : ℝ≥0∞))]
  refine lintegral_congr fun τ ↦ congrArg ENNReal.ofNNReal ?_
  have h0 : flipSite s 0 = 0 := funext fun i ↦ by cases h : s i <;> simp [flipSite, h]
  conv_lhs => rw [← h0]
  rw [passageTime_def, passageTime_def, eq_comm]
  refine ((flipStep_involutive s).toPerm.listEquivOfEquiv.subtypeEquiv fun p ↦ ?_).iInf_congr
    fun p ↦ pathWeight_flipStep τ s 0 p.val
  change pathEnd 0 p = x ↔ pathEnd (flipSite s 0) (p.map (flipStep s)) = flipSite s x
  rw [pathEnd_flipStep, (flipSite_involutive s).injective.eq_iff]

/-- Flipping the signs of any subset of coordinates preserves the directional time constant. -/
theorem timeConstantAt_signFlip (ν : Measure ℝ≥0) (s : ι → Bool) (x : ι → ℤ) :
    timeConstantAt ν (fun i ↦ if s i then x i else -x i) = timeConstantAt ν x := by
  simp only [timeConstantAt_def]
  refine iInf_congr fun n ↦ iInf_congr fun _ ↦ congrArg (· / (n : ℝ≥0∞)) ?_
  rw [show n • (fun i ↦ if s i then x i else -x i) =
    fun i ↦ if s i then (n • x) i else -(n • x) i from funext fun i ↦ by cases h : s i <;> simp [h],
    meanPassageTime_signFlip]

/-- Changing the sign of a single coordinate preserves the directional time constant. -/
@[simp]
theorem timeConstantAt_update_neg (ν : Measure ℝ≥0) (i : ι) (x : ι → ℤ) :
    timeConstantAt ν (Function.update x i (-x i)) = timeConstantAt ν x := by
  convert timeConstantAt_signFlip ν (Function.update (fun _ ↦ true) i false) x using 2
  funext j; by_cases hji : j = i <;> simp [hji]

end SignFlip

/-! ### Lattice bounds and Lipschitz continuity -/

section LatticeBounds

variable {ι : Type*} [DecidableEq ι]

/-- Integer homogeneity of the directional time constant on a countable lattice. -/
theorem timeConstantAt_zsmul [Countable ι] (ν : Measure ℝ≥0) (k : ℤ) (x : ι → ℤ) :
    timeConstantAt ν (k • x) = (k.natAbs : ℝ≥0∞) * timeConstantAt ν x := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [natCast_zsmul, timeConstantAt_nsmul, Int.natAbs_natCast]
  · rw [neg_smul, timeConstantAt_neg, natCast_zsmul, timeConstantAt_nsmul, Int.natAbs_neg,
      Int.natAbs_natCast]

/-- The directional time constant takes the same value on every coordinate axis. -/
theorem timeConstantAt_single_eq (ν : Measure ℝ≥0) (i j : ι) :
    timeConstantAt ν (Pi.single i 1) = timeConstantAt ν (Pi.single j 1) := by
  simpa [Pi.single_comp_equiv] using timeConstantAt_comp_equiv ν (Equiv.swap i j) (Pi.single j 1)

/-- Upper bound on `timeConstantAt ν x` by the `ℓ¹` norm times an axial time constant. -/
theorem timeConstantAt_le_sum_natAbs_mul [Fintype ι] (ν : Measure ℝ≥0) (i₀ : ι) (x : ι → ℤ) :
    timeConstantAt ν x ≤ (∑ i : ι, ((x i).natAbs : ℝ≥0∞)) * timeConstantAt ν (Pi.single i₀ 1) := by
  have hsum (s : Finset ι) : timeConstantAt ν (∑ i ∈ s, x i • Pi.single i (1 : ℤ)) ≤
      ∑ i ∈ s, timeConstantAt ν (x i • Pi.single i (1 : ℤ)) :=
    Finset.induction_on s (by simp) fun a s has ih ↦ by
      rw [Finset.sum_insert has, Finset.sum_insert has]
      exact (timeConstantAt_add_le ν _ _).trans (by gcongr)
  calc timeConstantAt ν x
      = timeConstantAt ν (∑ i : ι, x i • Pi.single i (1 : ℤ)) :=
        congrArg _ (funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply])
    _ ≤ ∑ i : ι, timeConstantAt ν (x i • Pi.single i (1 : ℤ)) := hsum Finset.univ
    _ = ∑ i : ι, ((x i).natAbs : ℝ≥0∞) * timeConstantAt ν (Pi.single i₀ 1) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [timeConstantAt_zsmul, timeConstantAt_single_eq ν i i₀]
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Lower bound on `timeConstantAt ν x` by each coordinate times the axial constant. -/
theorem natAbs_mul_timeConstantAt_single_le [Finite ι] (ν : Measure ℝ≥0) (x : ι → ℤ) (i : ι) :
    ((x i).natAbs : ℝ≥0∞) * timeConstantAt ν (Pi.single i 1) ≤ timeConstantAt ν x := by
  have hdiff : x + -Function.update x i (-x i) = (2 * x i) • Pi.single i (1 : ℤ) :=
    funext fun j ↦ by by_cases hji : j = i <;> simp [hji, two_mul]
  have h2 : (2 : ℝ≥0∞) * (((x i).natAbs : ℝ≥0∞) * timeConstantAt ν (Pi.single i 1)) ≤
      (2 : ℝ≥0∞) * timeConstantAt ν x := calc
    _ = (((2 * x i).natAbs : ℕ) : ℝ≥0∞) * timeConstantAt ν (Pi.single i 1) := by
          rw [Int.natAbs_mul, Nat.cast_mul, mul_assoc]; rfl
    _ = timeConstantAt ν (x + -Function.update x i (-x i)) := by rw [hdiff, timeConstantAt_zsmul]
    _ ≤ timeConstantAt ν x + timeConstantAt ν (-Function.update x i (-x i)) :=
          timeConstantAt_add_le ν _ _
    _ = (2 : ℝ≥0∞) * timeConstantAt ν x := by
          rw [timeConstantAt_neg, timeConstantAt_update_neg, two_mul]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

/-- Finite axial time constant implies finiteness in every lattice direction. -/
theorem timeConstantAt_lt_top_of_single_lt_top [Finite ι] {ν : Measure ℝ≥0} {i₀ : ι}
    (h : timeConstantAt ν (Pi.single i₀ 1) < ∞) (x : ι → ℤ) : timeConstantAt ν x < ∞ := by
  have := Fintype.ofFinite ι
  exact (timeConstantAt_le_sum_natAbs_mul ν i₀ x).trans_lt
    (ENNReal.mul_lt_top (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.natCast_lt_top _) h)

/-- Infinite axial time constant forces `timeConstantAt ν x = ∞` for every nonzero `x`. -/
theorem timeConstantAt_eq_top_of_single_eq_top [Finite ι] {ν : Measure ℝ≥0} {i₀ : ι}
    (h : timeConstantAt ν (Pi.single i₀ 1) = ∞) {x : ι → ℤ} (hx : x ≠ 0) :
    timeConstantAt ν x = ∞ := by
  obtain ⟨i, hi⟩ : ∃ i : ι, x i ≠ 0 := by by_contra h0; push Not at h0; exact hx (funext h0)
  have h1 : (1 : ℝ≥0∞) ≤ ((x i).natAbs : ℝ≥0∞) := by exact_mod_cast Int.natAbs_pos.2 hi
  have hle := natAbs_mul_timeConstantAt_single_le ν x i
  rw [timeConstantAt_single_eq ν i i₀, h] at hle
  exact top_unique <| (one_mul ∞).symm.trans_le <| (mul_le_mul_right h1 ∞).trans hle

private theorem toReal_timeConstantAt_eq_zero_of_top [Finite ι] {ν : Measure ℝ≥0} {i₀ : ι}
    (h : timeConstantAt ν (Pi.single i₀ 1) = ∞) (x : ι → ℤ) : (timeConstantAt ν x).toReal = 0 :=
  (eq_or_ne x 0).elim (fun hx ↦ by simp [hx])
    fun hx ↦ by rw [timeConstantAt_eq_top_of_single_eq_top h hx, ENNReal.toReal_top]

/-- Subadditivity of the real-valued directional time constant on a finite-dimensional lattice. -/
theorem toReal_timeConstantAt_add_le [Finite ι] (ν : Measure ℝ≥0) (a b : ι → ℤ) :
    (timeConstantAt ν (a + b)).toReal ≤
      (timeConstantAt ν a).toReal + (timeConstantAt ν b).toReal := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim (a + b) 0, timeConstantAt_zero, ENNReal.toReal_zero]; positivity
  · rcases eq_or_lt_of_le (le_top : timeConstantAt ν (Pi.single i₀ 1) ≤ ∞) with htop | hfin
    · simp [toReal_timeConstantAt_eq_zero_of_top htop]
    · have ha := (timeConstantAt_lt_top_of_single_lt_top hfin a).ne
      have hb := (timeConstantAt_lt_top_of_single_lt_top hfin b).ne
      rw [← ENNReal.toReal_add ha hb]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, hb⟩) (timeConstantAt_add_le ν a b)

/-- Lipschitz bound on `(timeConstantAt ν ·).toReal` on the integer lattice. -/
theorem abs_toReal_timeConstantAt_sub_le [Fintype ι] (ν : Measure ℝ≥0) (i₀ : ι) (a b : ι → ℤ) :
    |(timeConstantAt ν a).toReal - (timeConstantAt ν b).toReal| ≤
      (timeConstantAt ν (Pi.single i₀ 1)).toReal * ∑ i : ι, |(a i : ℝ) - (b i : ℝ)| := by
  have hle (u v : ι → ℤ) : (timeConstantAt ν u).toReal - (timeConstantAt ν v).toReal ≤
      (timeConstantAt ν (Pi.single i₀ 1)).toReal * ∑ i : ι, |(u i : ℝ) - (v i : ℝ)| := by
    have h1 := add_sub_cancel v u ▸ toReal_timeConstantAt_add_le ν v (u - v)
    rcases eq_or_lt_of_le (le_top : timeConstantAt ν (Pi.single i₀ 1) ≤ ∞) with htop | hfin
    · simp [htop, toReal_timeConstantAt_eq_zero_of_top htop]
    · have hne : (∑ i : ι, (((u - v) i).natAbs : ℝ≥0∞)) ≠ ∞ :=
        (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.natCast_lt_top _).ne
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hne hfin.ne)
        (timeConstantAt_le_sum_natAbs_mul ν i₀ (u - v))
      rw [ENNReal.toReal_mul, mul_comm,
        ENNReal.toReal_sum fun _ _ ↦ ENNReal.natCast_ne_top _] at h
      have h2 : (timeConstantAt ν (u - v)).toReal ≤
          (timeConstantAt ν (Pi.single i₀ 1)).toReal * ∑ i : ι, |(u i : ℝ) - (v i : ℝ)| :=
        h.trans_eq (congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
          rw [ENNReal.toReal_natCast, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
          simp [Int.cast_sub]))
      linarith
  exact abs_sub_le_iff.2 ⟨hle a b, by simpa only [abs_sub_comm] using hle b a⟩

end LatticeBounds

/-! ### Extension to `ι → ℝ` and seminorm properties -/

section Extension

variable {ι : Type*}

private theorem tendsto_natCast_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem abs_floor_sub_self_le (a : ℝ) : |(⌊a⌋ : ℝ) - a| ≤ 1 :=
  abs_le.2 ⟨by linarith [Int.sub_one_lt_floor a], by linarith [Int.floor_le a]⟩

private theorem tendsto_intFloor_div (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * x⌋ : ℝ) / n) atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun n hn ↦ by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      rw [Real.norm_eq_abs, show (⌊(n : ℝ) * x⌋ : ℝ) / n - x =
        ((⌊(n : ℝ) * x⌋ : ℝ) - n * x) / n by field_simp [hn0.ne'], abs_div, abs_of_pos hn0]
      exact (div_le_div_of_nonneg_right (abs_floor_sub_self_le _) hn0.le).trans_eq (one_div _))
    tendsto_natCast_inv

/-- The time constant on `ι → ℝ`, defined as the limit along `atTop` of
`(timeConstantAt ν fun i ↦ ⌊(n : ℝ) * y i⌋).toReal / n`, with coordinatewise floor. -/
noncomputable def timeConstantFun [DecidableEq ι] (ν : Measure ℝ≥0) (y : ι → ℝ) : ℝ :=
  limUnder atTop fun n : ℕ ↦ (timeConstantAt ν fun i ↦ ⌊(n : ℝ) * y i⌋).toReal / n

theorem timeConstantFun_def [DecidableEq ι] (ν : Measure ℝ≥0) (y : ι → ℝ) :
    timeConstantFun ν y =
      limUnder atTop fun n : ℕ ↦ (timeConstantAt ν fun i ↦ ⌊(n : ℝ) * y i⌋).toReal / n := (rfl)

/-- Coordinate equivalences preserve `timeConstantFun`. -/
@[simp]
theorem timeConstantFun_comp_equiv {κ : Type*} [DecidableEq ι] [DecidableEq κ] (ν : Measure ℝ≥0)
    (σ : κ ≃ ι) (y : ι → ℝ) : timeConstantFun ν (y ∘ σ) = timeConstantFun ν y := by
  simp only [timeConstantFun_def]; congr 1; funext n
  exact congrArg (fun a : ℝ≥0∞ ↦ a.toReal / n)
    (timeConstantAt_comp_equiv ν σ fun i ↦ ⌊(n : ℝ) * y i⌋)

variable [DecidableEq ι]

private theorem abs_floor_div_sub_floor_div_le [Fintype ι] (ν : Measure ℝ≥0) (i₀ : ι) (y : ι → ℝ)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    |(timeConstantAt ν fun i ↦ ⌊(n : ℝ) * y i⌋).toReal / n -
        (timeConstantAt ν fun i ↦ ⌊(m : ℝ) * y i⌋).toReal / m| ≤
      (Fintype.card ι : ℝ) * (timeConstantAt ν (Pi.single i₀ 1)).toReal *
        ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
  set a : ι → ℤ := fun i ↦ ⌊(n : ℝ) * y i⌋; set b : ι → ℤ := fun i ↦ ⌊(m : ℝ) * y i⌋
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm; have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum : ∑ i : ι, |((m • a) i : ℝ) - ((n • b) i : ℝ)| ≤ (Fintype.card ι : ℝ) * (m + n) :=
    (Finset.sum_le_sum (g := fun _ ↦ (m : ℝ) + n) fun i _ ↦ by
      simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, a, b]
      rw [show (m : ℝ) * (⌊(n : ℝ) * y i⌋ : ℝ) - (n : ℝ) * (⌊(m : ℝ) * y i⌋ : ℝ) =
        (m : ℝ) * ((⌊(n : ℝ) * y i⌋ : ℝ) - (n : ℝ) * y i) -
        (n : ℝ) * ((⌊(m : ℝ) * y i⌋ : ℝ) - (m : ℝ) * y i) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hm0, abs_of_pos hn0]
      linarith [mul_le_of_le_one_right hm0.le (abs_floor_sub_self_le ((n : ℝ) * y i)),
        mul_le_of_le_one_right hn0.le (abs_floor_sub_self_le ((m : ℝ) * y i))]).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hrew : (timeConstantAt ν a).toReal / n - (timeConstantAt ν b).toReal / m =
      ((timeConstantAt ν (m • a)).toReal - (timeConstantAt ν (n • b)).toReal) /
        ((n : ℝ) * m) := by
    rw [timeConstantAt_nsmul, timeConstantAt_nsmul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]; field_simp [hm0.ne', hn0.ne']
  have hnum := (abs_toReal_timeConstantAt_sub_le ν i₀ (m • a) (n • b)).trans
    (mul_le_mul_of_nonneg_left hsum ENNReal.toReal_nonneg)
  rw [hrew, abs_div, abs_of_pos (mul_pos hn0 hm0)]
  exact (div_le_div_of_nonneg_right hnum (mul_pos hn0 hm0).le).trans_eq (by
    field_simp [hm0.ne', hn0.ne'])

/-- The normalized lattice time constants `(timeConstantAt ν ⌊n y⌋).toReal / n` converge to
`timeConstantFun ν y`. -/
theorem tendsto_timeConstantAt_floor_div [Finite ι] (ν : Measure ℝ≥0) (y : ι → ℝ) :
    Tendsto (fun n : ℕ ↦ (timeConstantAt ν fun i ↦ ⌊(n : ℝ) * y i⌋).toReal / n)
      atTop (𝓝 (timeConstantFun ν y)) := by
  have := Fintype.ofFinite ι
  set u : ℕ → ℝ := fun n ↦ (timeConstantAt ν fun i ↦ ⌊(n : ℝ) * y i⌋).toReal / n
  suffices h : ∃ L, Tendsto u atTop (𝓝 L) by
    obtain ⟨L, hL⟩ := h; rwa [timeConstantFun_def, hL.limUnder_eq]
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, tendsto_const_nhds.congr fun n ↦ by
      simp [u, Subsingleton.elim (fun i : ι ↦ ⌊(n : ℝ) * y i⌋) 0]⟩
  · set C : ℝ := (Fintype.card ι : ℝ) * (timeConstantAt ν (Pi.single i₀ 1)).toReal
    have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    have h0 : Tendsto (fun k : ℕ ↦ 2 * C * ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := 2 * C)).mul (tendsto_natCast_inv.comp (tendsto_add_atTop_nat 1))
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0'
      (s := fun k : ℕ ↦ u (k + 1)) (fun k : ℕ ↦ 2 * C * ((k + 1 : ℕ) : ℝ)⁻¹) (fun k m hkm ↦ by
        rw [Real.dist_eq]
        have hinv : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (Nat.cast_le.2 (Nat.add_le_add_right hkm 1))
        have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hinv ((k + 1 : ℕ) : ℝ)⁻¹) hC
        exact (abs_floor_div_sub_floor_div_le ν i₀ y (Nat.succ_pos m) (Nat.succ_pos k)).trans
          (by linarith)) h0
    exact ⟨L, (tendsto_add_atTop_iff_nat 1).1 hL⟩

/-- Quantitative convergence rate for the defining sequence of `timeConstantFun`. -/
theorem abs_timeConstantAt_floor_div_sub_le [Fintype ι] (ν : Measure ℝ≥0) (i₀ : ι) (y : ι → ℝ)
    {n : ℕ} (hn : 0 < n) :
    |(timeConstantAt ν fun i ↦ ⌊(n : ℝ) * y i⌋).toReal / n - timeConstantFun ν y| ≤
      (Fintype.card ι : ℝ) * (timeConstantAt ν (Pi.single i₀ 1)).toReal / n := by
  set C : ℝ := (Fintype.card ι : ℝ) * (timeConstantAt ν (Pi.single i₀ 1)).toReal
  simpa only [mul_zero, add_zero] using le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := (timeConstantAt ν fun i ↦ ⌊(n : ℝ) * y i⌋).toReal / n)).sub
      (tendsto_timeConstantAt_floor_div ν y)).abs
    (tendsto_const_nhds.add ((tendsto_const_nhds (x := C)).mul tendsto_natCast_inv))
    ((eventually_gt_atTop 0).mono fun m hm ↦ (abs_floor_div_sub_floor_div_le ν i₀ y hm hn).trans_eq
      (by rw [mul_add, div_eq_mul_inv]))

/-- At every lattice point `x`, `timeConstantFun ν` agrees with `(timeConstantAt ν x).toReal`. -/
theorem timeConstantFun_intCast [Finite ι] (ν : Measure ℝ≥0) (x : ι → ℤ) :
    timeConstantFun ν (fun i ↦ (x i : ℝ)) = (timeConstantAt ν x).toReal := by
  refine tendsto_nhds_unique (tendsto_timeConstantAt_floor_div ν _) (tendsto_const_nhds.congr'
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_))
  have hfl : (fun i : ι ↦ ⌊(n : ℝ) * (x i : ℝ)⌋) = n • x := funext fun i ↦ by
    rw [show (n : ℝ) * (x i : ℝ) = (((n : ℤ) * x i : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast]; simp
  dsimp only
  rw [hfl, timeConstantAt_nsmul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn.ne')]

@[simp]
theorem timeConstantFun_zero [Finite ι] (ν : Measure ℝ≥0) : timeConstantFun ν (0 : ι → ℝ) = 0 := by
  rw [show (0 : ι → ℝ) = fun i ↦ ((0 : ι → ℤ) i : ℝ) from funext fun _ ↦ by simp,
    timeConstantFun_intCast]; simp

/-- At every standard basis vector `eᵢ`, `timeConstantFun ν` equals the axial constant. -/
theorem timeConstantFun_single [Finite ι] (ν : Measure ℝ≥0) (i : ι) :
    timeConstantFun ν (Pi.single i (1 : ℝ)) = (timeConstantAt ν (Pi.single i 1)).toReal := by
  rw [show (Pi.single i (1 : ℝ) : ι → ℝ) = fun j ↦ ((Pi.single i (1 : ℤ) : ι → ℤ) j : ℝ) from
    funext fun j ↦ by by_cases hji : j = i <;> simp [hji], timeConstantFun_intCast]

/-- `timeConstantFun ν` is everywhere nonnegative. -/
theorem timeConstantFun_nonneg [Finite ι] (ν : Measure ℝ≥0) (y : ι → ℝ) : 0 ≤ timeConstantFun ν y :=
  ge_of_tendsto' (tendsto_timeConstantAt_floor_div ν y) fun _ ↦
    div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- Lipschitz continuity of `timeConstantFun ν` with respect to the `ℓ¹` norm. -/
theorem abs_timeConstantFun_sub_le [Fintype ι] (ν : Measure ℝ≥0) (i₀ : ι) (y y' : ι → ℝ) :
    |timeConstantFun ν y - timeConstantFun ν y'| ≤
      (timeConstantAt ν (Pi.single i₀ 1)).toReal * ∑ i : ι, |y i - y' i| := by
  refine le_of_tendsto_of_tendsto
    ((tendsto_timeConstantAt_floor_div ν y).sub (tendsto_timeConstantAt_floor_div ν y')).abs
    ((tendsto_finsetSum Finset.univ fun i _ ↦
      ((tendsto_intFloor_div (y i)).sub (tendsto_intFloor_div (y' i))).abs).const_mul _)
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  dsimp only; rw [← sub_div, abs_div, abs_of_pos hn0]
  refine (div_le_div_of_nonneg_right (abs_toReal_timeConstantAt_sub_le ν i₀ _ _) hn0.le).trans_eq ?_
  rw [mul_div_assoc, Finset.sum_div]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [← sub_div, abs_div, abs_of_pos hn0])

/-- `timeConstantFun ν` is continuous on `ι → ℝ`. -/
theorem continuous_timeConstantFun [Finite ι] (ν : Measure ℝ≥0) :
    Continuous (timeConstantFun (ι := ι) ν) := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact continuous_const.congr fun y ↦ by rw [Subsingleton.elim y 0, timeConstantFun_zero]
  · refine (LipschitzWith.of_dist_le_mul (K := NNReal.mk ((Fintype.card ι : ℝ) *
        (timeConstantAt ν (Pi.single i₀ 1)).toReal)
        (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)) fun y y' ↦ ?_).continuous
    have hsum : ∑ i : ι, |y i - y' i| ≤ (Fintype.card ι : ℝ) * dist y y' :=
      (Finset.sum_le_sum fun i _ ↦ by
        simpa only [Real.dist_eq] using dist_le_pi_dist y y' i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    rw [Real.dist_eq, NNReal.coe_mk]
    exact (abs_timeConstantFun_sub_le ν i₀ y y').trans <|
      (mul_le_mul_of_nonneg_left hsum ENNReal.toReal_nonneg).trans_eq (by ring)

private theorem timeConstantFun_natCast_smul [Finite ι] (ν : Measure ℝ≥0) (k : ℕ) (y : ι → ℝ) :
    timeConstantFun ν ((k : ℝ) • y) = k * timeConstantFun ν y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hmul : Tendsto (fun n : ℕ ↦ n * k) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ hn.trans (Nat.le_mul_of_pos_right n hk)⟩
    refine tendsto_nhds_unique (tendsto_timeConstantAt_floor_div ν ((k : ℝ) • y))
      ((((tendsto_timeConstantAt_floor_div ν y).comp hmul).const_mul (k : ℝ)).congr'
        ((eventually_gt_atTop 0).mono fun n hn ↦ ?_))
    have hfl : (fun i ↦ ⌊((n * k : ℕ) : ℝ) * y i⌋) = fun i ↦ ⌊(n : ℝ) * ((k : ℝ) • y) i⌋ :=
      funext fun i ↦ by simp [Nat.cast_mul, mul_assoc]
    dsimp only [Function.comp_apply]; rw [hfl, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.2 hk.ne', Nat.cast_ne_zero.2 hn.ne']

private theorem timeConstantFun_div_natCast [Finite ι] (ν : Measure ℝ≥0) (x : ι → ℤ)
    {n : ℕ} (hn : 0 < n) :
    timeConstantFun ν (fun i ↦ (x i : ℝ) / n) = (timeConstantAt ν x).toReal / n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h := timeConstantFun_natCast_smul ν n (fun i ↦ (x i : ℝ) / n)
  rw [show (n : ℝ) • (fun i ↦ (x i : ℝ) / n) = fun i ↦ (x i : ℝ) from
    funext fun i ↦ by simp [mul_div_cancel₀ _ hn0], timeConstantFun_intCast] at h
  exact eq_div_of_mul_eq hn0 (by linarith)

/-- Subadditivity of `timeConstantFun ν`. -/
theorem timeConstantFun_add_le [Finite ι] (ν : Measure ℝ≥0) (y y' : ι → ℝ) :
    timeConstantFun ν (y + y') ≤ timeConstantFun ν y + timeConstantFun ν y' := by
  have ha := tendsto_pi_nhds.2 fun i : ι ↦ tendsto_intFloor_div (y i)
  have hb := tendsto_pi_nhds.2 fun i : ι ↦ tendsto_intFloor_div (y' i)
  refine le_of_tendsto_of_tendsto (((continuous_timeConstantFun ν).tendsto _).comp (ha.add hb))
    ((((continuous_timeConstantFun ν).tendsto _).comp ha).add
      (((continuous_timeConstantFun ν).tendsto _).comp hb))
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [show (fun i ↦ (⌊(n : ℝ) * y i⌋ : ℝ) / n) + (fun i ↦ (⌊(n : ℝ) * y' i⌋ : ℝ) / n) =
    fun i ↦ (((⌊(n : ℝ) * y i⌋ + ⌊(n : ℝ) * y' i⌋ : ℤ) : ℝ) / n) from
      funext fun i ↦ by simp [add_div],
    timeConstantFun_div_natCast ν _ hn, timeConstantFun_div_natCast ν _ hn,
    timeConstantFun_div_natCast ν _ hn, ← add_div]
  exact div_le_div_of_nonneg_right (toReal_timeConstantAt_add_le ν _ _) (Nat.cast_nonneg n)

/-- Flipping the signs of any subset of coordinates preserves `timeConstantFun ν`. -/
theorem timeConstantFun_signFlip [Finite ι] (ν : Measure ℝ≥0) (s : ι → Bool) (y : ι → ℝ) :
    timeConstantFun ν (fun i ↦ if s i then y i else -y i) = timeConstantFun ν y := by
  let f (z : ι → ℝ) : ι → ℝ := fun i ↦ if s i then z i else -z i
  have hf : Continuous f := continuous_pi fun i ↦ by
    cases hs : s i
    · simp only [f, hs, Bool.false_eq_true, ↓reduceIte]
      exact continuous_neg.comp (continuous_apply i)
    · simp only [f, hs, ↓reduceIte]; exact continuous_apply i
  have ha := tendsto_pi_nhds.2 fun i : ι ↦ tendsto_intFloor_div (y i)
  refine tendsto_nhds_unique
    (((continuous_timeConstantFun ν).tendsto _).comp ((hf.tendsto y).comp ha))
    ((((continuous_timeConstantFun ν).tendsto _).comp ha).congr'
      ((eventually_gt_atTop 0).mono fun n hn ↦ ?_))
  dsimp only [Function.comp_apply]
  rw [show f (fun i ↦ (⌊(n : ℝ) * y i⌋ : ℝ) / n) =
    fun i ↦ (((if s i then ⌊(n : ℝ) * y i⌋ else -⌊(n : ℝ) * y i⌋ : ℤ) : ℝ) / n) from
      funext fun i ↦ by cases h : s i <;> simp [f, h, neg_div],
    timeConstantFun_div_natCast ν _ hn, timeConstantFun_div_natCast ν _ hn,
    timeConstantAt_signFlip]

/-- Multiplying each coordinate by `±1` preserves `timeConstantFun ν`. -/
theorem timeConstantFun_mul_sign [Finite ι] (ν : Measure ℝ≥0) {ε : ι → ℝ} (hε : ∀ i, |ε i| = 1)
    (y : ι → ℝ) : timeConstantFun ν (fun i ↦ ε i * y i) = timeConstantFun ν y := by
  convert timeConstantFun_signFlip ν (fun i ↦ decide (ε i = 1)) y using 2
  funext i; rcases (abs_eq zero_le_one).1 (hε i) with hi | hi <;>
    simp [hi, show (-1 : ℝ) ≠ 1 by norm_num]

/-- Changing the sign of a single coordinate preserves `timeConstantFun ν`. -/
@[simp]
theorem timeConstantFun_update_neg [Finite ι] (ν : Measure ℝ≥0) (i : ι) (y : ι → ℝ) :
    timeConstantFun ν (Function.update y i (-y i)) = timeConstantFun ν y := by
  convert timeConstantFun_signFlip ν (Function.update (fun _ ↦ true) i false) y using 2
  funext j; by_cases hji : j = i <;> simp [hji]

/-- `timeConstantFun ν` is even. -/
@[simp]
theorem timeConstantFun_neg [Finite ι] (ν : Measure ℝ≥0) (y : ι → ℝ) :
    timeConstantFun ν (-y) = timeConstantFun ν y := by
  convert timeConstantFun_signFlip ν (fun _ ↦ false) y using 2; funext i; simp

/-- Absolute homogeneity of `timeConstantFun ν`. -/
theorem timeConstantFun_smul [Finite ι] (ν : Measure ℝ≥0) (r : ℝ) (y : ι → ℝ) :
    timeConstantFun ν (r • y) = |r| * timeConstantFun ν y := by
  refine congrFun (Rat.denseRange_cast.equalizer
    ((continuous_timeConstantFun ν).comp (continuous_id.smul continuous_const))
    (continuous_abs.mul continuous_const) (funext fun q ↦ ?_)) r
  have hden : (0 : ℝ) < q.den := Nat.cast_pos.2 q.pos
  have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by rw [Rat.cast_def, mul_div_cancel₀ _ hden.ne']
  have hnum : timeConstantFun ν ((q.num : ℝ) • y) = |(q.num : ℝ)| * timeConstantFun ν y := by
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg q.num <;>
      simp [hm, timeConstantFun_natCast_smul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  have hmul := timeConstantFun_natCast_smul ν q.den ((q : ℝ) • y)
  rw [smul_smul, hq, hnum] at hmul
  change timeConstantFun ν ((q : ℝ) • y) = |(q : ℝ)| * timeConstantFun ν y
  rw [← mul_right_inj' hden.ne', ← hmul, Rat.cast_def, abs_div, abs_of_pos hden, ← mul_assoc,
    mul_div_cancel₀ _ hden.ne']

/-- `timeConstantFun ν` bundled as a `Seminorm ℝ (ι → ℝ)`. -/
noncomputable def timeConstantSeminorm [Finite ι] (ν : Measure ℝ≥0) : Seminorm ℝ (ι → ℝ) :=
  Seminorm.of (timeConstantFun ν) (timeConstantFun_add_le ν) fun r y ↦ by
    simpa only [Real.norm_eq_abs] using timeConstantFun_smul ν r y

@[simp]
theorem coe_timeConstantSeminorm [Finite ι] (ν : Measure ℝ≥0) :
    ⇑(timeConstantSeminorm (ι := ι) ν) = timeConstantFun ν := (rfl)

end Extension

/-! ### Main theorems on `ℝ^d`, dichotomy, and the limit shape -/

section FinDim

variable {d : ℕ}

/-- On `ℤ^d`, a finite axial time constant implies finiteness in every lattice direction. -/
theorem timeConstantAt_lt_top [NeZero d] {ν : Measure ℝ≥0} (hν : timeConstant (d := d) ν < ∞)
    (x : Fin d → ℤ) : timeConstantAt ν x < ∞ :=
  timeConstantAt_lt_top_of_single_lt_top (timeConstant_def (d := d) ν ▸ hν) x

/-- Quantitative convergence rate on `ℝ^d` in terms of `timeConstant ν`. -/
theorem abs_timeConstantAt_floor_div_sub_le_fin [NeZero d] (ν : Measure ℝ≥0) (y : Fin d → ℝ)
    {n : ℕ} (hn : 0 < n) :
    |(timeConstantAt ν fun i ↦ ⌊(n : ℝ) * y i⌋).toReal / n - timeConstantFun ν y| ≤
      (d : ℝ) * (timeConstant (d := d) ν).toReal / n := by
  simpa only [Fintype.card_fin, timeConstant_def] using
    abs_timeConstantAt_floor_div_sub_le ν (0 : Fin d) y hn

/-- **The time constant is a seminorm.** When `timeConstant ν < ∞` (in particular, whenever
`meanPassageTime ν (Pi.single 0 1) < ∞`), `timeConstantAt ν x` is finite for every `x ∈ ℤ^d`, the
defining limit converges to `timeConstantFun ν y`, `timeConstantFun ν` is a seminorm on `ℝ^d`
agreeing with `timeConstantAt ν` on `ℤ^d`, and it is invariant under coordinate permutations and
single-coordinate sign changes. -/
theorem exists_seminorm_eq_timeConstantFun [NeZero d] (ν : Measure ℝ≥0)
    (hν : timeConstant (d := d) ν < ∞) :
    (∀ x : Fin d → ℤ, timeConstantAt ν x < ∞) ∧
    (∀ y : Fin d → ℝ, Tendsto (fun n : ℕ ↦ (timeConstantAt ν fun i ↦ ⌊(n : ℝ) * y i⌋).toReal / n)
      atTop (𝓝 (timeConstantFun ν y))) ∧
    (∃ p : Seminorm ℝ (Fin d → ℝ), ⇑p = timeConstantFun ν) ∧
    (∀ x : Fin d → ℤ, timeConstantFun ν (fun i ↦ (x i : ℝ)) = (timeConstantAt ν x).toReal) ∧
    (∀ (σ : Equiv.Perm (Fin d)) (y : Fin d → ℝ), timeConstantFun ν (y ∘ σ) = timeConstantFun ν y) ∧
    (∀ (i : Fin d) (y : Fin d → ℝ),
      timeConstantFun ν (Function.update y i (-y i)) = timeConstantFun ν y) :=
  ⟨timeConstantAt_lt_top hν, tendsto_timeConstantAt_floor_div ν,
    ⟨timeConstantSeminorm ν, coe_timeConstantSeminorm ν⟩, timeConstantFun_intCast ν,
    fun σ y ↦ timeConstantFun_comp_equiv ν σ y, timeConstantFun_update_neg ν⟩

/-- **Comparison with the `ℓ∞` and `ℓ¹` norms.** For every `y ∈ ℝ^d`,
`(timeConstant ν).toReal * ‖y‖ ≤ timeConstantFun ν y ≤ (timeConstant ν).toReal * ∑ i, |y i|`. -/
theorem timeConstant_mul_norm_le_timeConstantFun [NeZero d] (ν : Measure ℝ≥0) (y : Fin d → ℝ) :
    (timeConstant (d := d) ν).toReal * ‖y‖ ≤ timeConstantFun ν y ∧
    timeConstantFun ν y ≤ (timeConstant (d := d) ν).toReal * ∑ i, |y i| := by
  refine ⟨?_, by simpa only [timeConstantFun_zero, sub_zero, Pi.zero_apply, timeConstant_def,
      abs_of_nonneg (timeConstantFun_nonneg ν y)] using
    abs_timeConstantFun_sub_le ν (0 : Fin d) y 0⟩
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := timeConstant (d := d) ν)) with h0 | hpos
  · rw [← h0, zero_mul]; exact timeConstantFun_nonneg ν y
  · rw [mul_comm, ← le_div_iff₀ hpos, pi_norm_le_iff_of_nonneg
      (div_nonneg (timeConstantFun_nonneg ν y) hpos.le)]
    intro i; rw [Real.norm_eq_abs, le_div_iff₀ hpos, mul_comm]
    have hdiff : y + -Function.update y i (-y i) = (2 * y i) • Pi.single i (1 : ℝ) :=
      funext fun j ↦ by by_cases hji : j = i <;> simp [hji, two_mul]
    have h2 : 2 * ((timeConstant (d := d) ν).toReal * |y i|) ≤ 2 * timeConstantFun ν y := calc
      _ = |2 * y i| * (timeConstantAt ν (Pi.single i 1)).toReal := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), timeConstantAt_single]; ring
      _ = timeConstantFun ν (y + -Function.update y i (-y i)) := by
            rw [hdiff, timeConstantFun_smul, timeConstantFun_single]
      _ ≤ timeConstantFun ν y + timeConstantFun ν (-Function.update y i (-y i)) :=
            timeConstantFun_add_le ν _ _
      _ = 2 * timeConstantFun ν y := by
            rw [timeConstantFun_neg, timeConstantFun_update_neg, two_mul]
    linarith

/-- If the axial time constant vanishes, then `timeConstantFun ν` vanishes identically. -/
theorem timeConstantFun_eq_zero_of_timeConstant_eq_zero [NeZero d] {ν : Measure ℝ≥0}
    (h0 : timeConstant (d := d) ν = 0) (y : Fin d → ℝ) : timeConstantFun ν y = 0 :=
  le_antisymm (by simpa [h0] using (timeConstant_mul_norm_le_timeConstantFun ν y).right)
    (timeConstantFun_nonneg ν y)

/-- When `(timeConstant ν).toReal > 0`, `timeConstantFun ν` is definite (induces a norm). -/
theorem timeConstantFun_eq_zero_iff [NeZero d] {ν : Measure ℝ≥0}
    (hpos : 0 < (timeConstant (d := d) ν).toReal) {y : Fin d → ℝ} :
    timeConstantFun ν y = 0 ↔ y = 0 :=
  ⟨fun hy ↦ norm_eq_zero.1 <| le_antisymm
    (nonpos_of_mul_nonpos_right (hy ▸ (timeConstant_mul_norm_le_timeConstantFun ν y).left) hpos)
    (norm_nonneg y), fun h ↦ h ▸ timeConstantFun_zero ν⟩

/-- **Zero-or-norm dichotomy.** If `timeConstant ν < ∞`, then either `timeConstant ν = 0` and
`timeConstantFun ν` vanishes identically, or `0 < (timeConstant ν).toReal` and `timeConstantFun ν`
is definite. -/
theorem timeConstant_eq_zero_or_timeConstantFun_definite [NeZero d] {ν : Measure ℝ≥0}
    (hν : timeConstant (d := d) ν < ∞) :
    (timeConstant (d := d) ν = 0 ∧ ∀ y : Fin d → ℝ, timeConstantFun ν y = 0) ∨
    (0 < (timeConstant (d := d) ν).toReal ∧ ∀ y : Fin d → ℝ, timeConstantFun ν y = 0 ↔ y = 0) :=
  (eq_or_ne (timeConstant (d := d) ν) 0).imp
    (fun h0 ↦ ⟨h0, timeConstantFun_eq_zero_of_timeConstant_eq_zero h0⟩)
    (fun hne ↦ have hpos := ENNReal.toReal_pos hne hν.ne
      ⟨hpos, fun _ ↦ timeConstantFun_eq_zero_iff hpos⟩)

/-- The limit shape `{y : Fin d → ℝ | timeConstantFun ν y ≤ 1}` of first-passage percolation. -/
def limitShape (ν : Measure ℝ≥0) : Set (Fin d → ℝ) := {y | timeConstantFun ν y ≤ 1}

theorem mem_limitShape_iff (ν : Measure ℝ≥0) (y : Fin d → ℝ) :
    y ∈ limitShape ν ↔ timeConstantFun ν y ≤ 1 := (Iff.rfl)

/-- The limit shape is the closed unit ball of `timeConstantSeminorm ν`. -/
theorem limitShape_eq_closedBall (ν : Measure ℝ≥0) :
    limitShape (d := d) ν = (timeConstantSeminorm ν).closedBall 0 1 := by ext y; simp [limitShape]

/-- The limit shape is convex. -/
theorem convex_limitShape (ν : Measure ℝ≥0) : Convex ℝ (limitShape (d := d) ν) :=
  limitShape_eq_closedBall ν ▸ (timeConstantSeminorm ν).convex_closedBall 0 1

/-- The limit shape is closed. -/
theorem isClosed_limitShape (ν : Measure ℝ≥0) : IsClosed (limitShape (d := d) ν) :=
  isClosed_le (continuous_timeConstantFun ν) continuous_const

/-- The limit shape is symmetric about the origin. -/
theorem neg_mem_limitShape_iff (ν : Measure ℝ≥0) (y : Fin d → ℝ) :
    -y ∈ limitShape ν ↔ y ∈ limitShape ν := by simp [limitShape]

/-- `limitShape ν` contains the `ℓ¹` ball of radius `((timeConstant ν).toReal)⁻¹`. -/
theorem l1Ball_subset_limitShape [NeZero d] (ν : Measure ℝ≥0) :
    {y : Fin d → ℝ | ∑ i, |y i| ≤ ((timeConstant (d := d) ν).toReal)⁻¹} ⊆
      limitShape (d := d) ν := fun y hy ↦
  (timeConstant_mul_norm_le_timeConstantFun ν y).right.trans <|
    (eq_or_lt_of_le (ENNReal.toReal_nonneg (a := timeConstant (d := d) ν))).elim
      (fun h0 ↦ by rw [← h0, zero_mul]; exact zero_le_one) fun hpos ↦ by
        simpa only [mul_inv_cancel₀ hpos.ne'] using mul_le_mul_of_nonneg_left hy hpos.le

/-- When `(timeConstant ν).toReal > 0`, `limitShape ν` is contained in the `ℓ∞` closed ball of
radius `((timeConstant ν).toReal)⁻¹`. -/
theorem limitShape_subset_closedBall [NeZero d] {ν : Measure ℝ≥0}
    (hpos : 0 < (timeConstant (d := d) ν).toReal) :
    limitShape (d := d) ν ⊆
      Metric.closedBall 0 ((timeConstant (d := d) ν).toReal)⁻¹ := fun y hy ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa only [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_one] using
    mul_le_mul_of_nonneg_left ((timeConstant_mul_norm_le_timeConstantFun ν y).left.trans hy)
      (inv_nonneg.2 hpos.le)

/-- When `(timeConstant ν).toReal > 0`, the limit shape is compact. -/
theorem isCompact_limitShape [NeZero d] {ν : Measure ℝ≥0}
    (hpos : 0 < (timeConstant (d := d) ν).toReal) : IsCompact (limitShape (d := d) ν) :=
  (isCompact_closedBall (0 : Fin d → ℝ) ((timeConstant (d := d) ν).toReal)⁻¹).of_isClosed_subset
    (isClosed_limitShape ν) (limitShape_subset_closedBall hpos)

end FinDim

/-! ### Constant weights and one-dimensional formulas -/

section ConcreteCases

private theorem sum_natAbs_pathEnd_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℤ)
    (p : List (ι × Bool)) : ∑ i : ι, (pathEnd x p i - x i).natAbs ≤ p.length := by
  induction p generalizing x with
  | nil => simp
  | cons a p ih =>
    rcases a with ⟨j, b⟩; have hstep := ih (x + stepVec j b)
    rw [pathEnd_cons, List.length_cons]; dsimp only
    have hcoord (i : ι) : (pathEnd (x + stepVec j b) p i - x i).natAbs ≤
        (pathEnd (x + stepVec j b) p i - (x + stepVec j b) i).natAbs + if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; cases b <;> simp only [Pi.add_apply, stepVec_true, stepVec_false,
          Pi.single_eq_same, Pi.neg_apply, ↓reduceIte] <;> omega
      · cases b <;> simp [stepVec_def, hij]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    omega

/-- For constant weights `c`, `timeConstantAt (Measure.dirac c) x` is `c` times the `ℓ¹` norm
of `x`. -/
@[simp]
theorem timeConstantAt_dirac {d : ℕ} (c : ℝ≥0) (x : Fin d → ℤ) :
    timeConstantAt (Measure.dirac c) x = (∑ i : Fin d, ((x i).natAbs : ℝ≥0∞)) * c := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim x 0]; simp
  · have : NeZero d := ⟨hd.ne'⟩
    refine le_antisymm (by simpa only [timeConstantAt_single, timeConstant_dirac] using
        timeConstantAt_le_sum_natAbs_mul (Measure.dirac c) (0 : Fin d) x)
      ((le_timeConstantAt_iff _).2 fun n hn ↦ ?_)
    rw [meanPassageTime_def, Measure.infinitePi_dirac (fun _ ↦ c),
      lintegral_dirac' _ (measurable_passageTime 0 _).coe_nnreal_ennreal]
    have hlow : ((n * ∑ i : Fin d, (x i).natAbs : ℕ) : ℝ≥0) * c ≤
        passageTime (fun _ ↦ c) 0 (n • x) :=
      le_passageTime (fun _ ↦ c) (exists_pathEnd_eq 0 (n • x)) fun p hp ↦ by
        rw [pathWeight_const]; gcongr; have h := sum_natAbs_pathEnd_sub_le 0 p; rw [hp] at h
        simpa only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, sub_zero, Int.natAbs_mul,
          Int.natAbs_natCast, ← Finset.mul_sum] using h
    have hlow' := ENNReal.coe_le_coe.2 hlow; push_cast at hlow'
    rw [← ENNReal.mul_div_cancel_right (a := (∑ i : Fin d, ((x i).natAbs : ℝ≥0∞)) * c)
      (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n), mul_comm _ (n : ℝ≥0∞)]
    exact ENNReal.div_le_div_right (by simpa only [mul_assoc] using hlow') _

/-- For constant weights `c`, `timeConstantFun (Measure.dirac c) y = c * ∑ i, |y i|`. -/
@[simp]
theorem timeConstantFun_dirac {d : ℕ} (c : ℝ≥0) (y : Fin d → ℝ) :
    timeConstantFun (Measure.dirac c) y = (c : ℝ) * ∑ i : Fin d, |y i| := by
  refine tendsto_nhds_unique (tendsto_timeConstantAt_floor_div _ y)
    (((tendsto_finsetSum Finset.univ fun i _ ↦ (tendsto_intFloor_div (y i)).abs).const_mul
      (c : ℝ)).congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_))
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn; dsimp only
  rw [timeConstantAt_dirac, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.natCast_ne_top _, mul_div_right_comm, mul_comm _ (c : ℝ),
    Finset.sum_div]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [ENNReal.toReal_natCast, abs_div, abs_of_pos hn0, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast]

/-- For constant positive weights `c`, the limit shape is the `ℓ¹` ball of radius `c⁻¹`. -/
theorem limitShape_dirac {d : ℕ} {c : ℝ≥0} (hc : 0 < c) :
    limitShape (d := d) (Measure.dirac c) = {y | ∑ i, |y i| ≤ (c : ℝ)⁻¹} := by
  ext y; simp only [mem_limitShape_iff, timeConstantFun_dirac, Set.mem_ofPred_eq]
  rw [← le_div_iff₀' (NNReal.coe_pos.2 hc), one_div]

private theorem sum_Ico_le_pathWeight_finOne (τ : Fin 1 × (Fin 1 → ℤ) → ℝ≥0) (x : Fin 1 → ℤ)
    (p : List (Fin 1 × Bool)) :
    ∑ k ∈ Finset.Ico (x 0) (pathEnd x p 0), τ (0, fun _ ↦ k) ≤ pathWeight τ x p := by
  induction p generalizing x with
  | nil => simp
  | cons a p ih =>
    rcases a with ⟨i, b⟩; obtain rfl : i = 0 := Fin.eq_zero i
    have htail := ih (x + stepVec (0 : Fin 1) b); rw [pathEnd_cons, pathWeight_cons]
    cases b
    · exact (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (by simp))).trans
        (htail.trans le_add_self)
    · rcases lt_or_ge (x 0) (pathEnd (x + stepVec (0 : Fin 1) true) p 0) with hlt | hge
      · dsimp only
        have hins : Finset.Ico (x 0) (pathEnd (x + stepVec (0 : Fin 1) true) p 0) =
            insert (x 0) (Finset.Ico (x 0 + 1) (pathEnd (x + stepVec (0 : Fin 1) true) p 0)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp),
          show (fun _ : Fin 1 ↦ x 0) = x from funext fun j ↦ by rw [Fin.eq_zero j],
          show x 0 + 1 = (x + stepVec (0 : Fin 1) true) 0 by simp]
        simpa using add_le_add_left htail (τ (0, x))
      · dsimp only; rw [Finset.Ico_eq_empty_of_le hge, Finset.sum_empty]; exact zero_le

/-- In dimension `1`, the axial time constant of a probability law `ν` is its mean weight
`∫⁻ t, t ∂ν`. -/
theorem timeConstant_finOne (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    timeConstant (d := 1) ν = ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  rw [timeConstant_def]
  refine le_antisymm
    ((timeConstantAt_le_meanPassageTime ν _).trans (meanPassageTime_single_le ν 0))
    ((le_timeConstantAt_iff _).2 fun n hn ↦ ?_)
  have hIco : Finset.Ico (0 : ℤ) (n : ℤ) = (Finset.range n).map Nat.castEmbedding := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    exact ⟨fun ⟨h0, _⟩ ↦ ⟨k.toNat, by omega, Int.toNat_of_nonneg h0⟩, fun ⟨_, _, h⟩ ↦ by omega⟩
  have hpt (τ : Fin 1 × (Fin 1 → ℤ) → ℝ≥0) :
      ∑ k ∈ Finset.range n, (τ (0, fun _ : Fin 1 ↦ (k : ℤ)) : ℝ≥0∞) ≤
        passageTime τ 0 (n • Pi.single (0 : Fin 1) 1) := by
    rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe]
    refine le_passageTime τ (exists_pathEnd_eq 0 _) fun p hp ↦ ?_
    have hlow := sum_Ico_le_pathWeight_finOne τ 0 p; rw [hp] at hlow
    simpa only [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, hIco,
      Finset.sum_map, Nat.castEmbedding_apply] using hlow
  have hmean : (n : ℝ≥0∞) * ∫⁻ t, (t : ℝ≥0∞) ∂ν ≤
      meanPassageTime ν (n • Pi.single (0 : Fin 1) 1) := by
    rw [meanPassageTime_def]; refine (le_of_eq ?_).trans (lintegral_mono hpt)
    rw [lintegral_finsetSum (Finset.range n)
      (f := fun k (τ : Fin 1 × (Fin 1 → ℤ) → ℝ≥0) ↦ (τ (0, fun _ : Fin 1 ↦ (k : ℤ)) : ℝ≥0∞))
      fun k _ ↦ (measurable_pi_apply (0, fun _ : Fin 1 ↦ (k : ℤ))).coe_nnreal_ennreal]
    have hterm (k : ℕ) : (∫⁻ τ, (τ (0, fun _ : Fin 1 ↦ (k : ℤ)) : ℝ≥0∞)
        ∂Measure.infinitePi fun _ : Fin 1 × (Fin 1 → ℤ) ↦ ν) = ∫⁻ t, (t : ℝ≥0∞) ∂ν :=
      (measurePreserving_eval_infinitePi (fun _ ↦ ν) (0, fun _ ↦ (k : ℤ))).lintegral_comp
        measurable_coe_nnreal_ennreal
    simp_rw [hterm]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← ENNReal.mul_div_cancel_right (a := ∫⁻ t, (t : ℝ≥0∞) ∂ν)
    (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n), mul_comm _ (n : ℝ≥0∞)]
  exact ENNReal.div_le_div_right hmean _

/-- In dimension `1`, `timeConstantAt ν x = |x 0| * ∫⁻ t, t ∂ν`. -/
theorem timeConstantAt_finOne (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (x : Fin 1 → ℤ) :
    timeConstantAt ν x = ((x 0).natAbs : ℝ≥0∞) * ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  conv_lhs => rw [show x = x 0 • Pi.single (0 : Fin 1) (1 : ℤ) from
    funext fun i ↦ by rw [Fin.eq_zero i]; simp]
  rw [timeConstantAt_zsmul, timeConstantAt_single, timeConstant_finOne]

/-- In dimension `1`, `timeConstantFun ν y = (∫⁻ t, t ∂ν).toReal * |y 0|`. -/
theorem timeConstantFun_finOne (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (y : Fin 1 → ℝ) :
    timeConstantFun ν y = (∫⁻ t, (t : ℝ≥0∞) ∂ν).toReal * |y 0| := by
  have h := timeConstant_mul_norm_le_timeConstantFun ν y
  have hnorm : ‖y‖ = |y 0| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ by rw [Fin.eq_zero i, Real.norm_eq_abs])
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y (0 : Fin 1))
  rw [timeConstant_finOne, hnorm, Fin.sum_univ_one] at h; exact le_antisymm h.right h.left

end ConcreteCases

/-! ### Sharpness and concrete checks -/

section Examples

-- Constant positive weights in `d = 2`: equality at `e₀`, strict lower bound at `e₀ + e₁`.
example (c : ℝ≥0) (hc : 0 < c) :
    (timeConstant (d := 2) (Measure.dirac c)).toReal *
      ‖(Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)‖ =
      timeConstantFun (Measure.dirac c) (Pi.single (0 : Fin 2) (1 : ℝ)) ∧
    (timeConstant (d := 2) (Measure.dirac c)).toReal * ‖(![1, 1] : Fin 2 → ℝ)‖ <
      timeConstantFun (Measure.dirac c) (![1, 1] : Fin 2 → ℝ) := by
  have hnorm1 : ‖(![1, 1] : Fin 2 → ℝ)‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by fin_cases i <;> simp)
    (by simpa using norm_le_pi_norm (![1, 1] : Fin 2 → ℝ) (0 : Fin 2))
  simp only [timeConstant_dirac, ENNReal.coe_toReal, timeConstantFun_dirac, Pi.norm_single,
    norm_one, hnorm1, Fin.sum_univ_two, Pi.single_eq_same, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_one, mul_one]
  norm_num; linarith [NNReal.coe_pos.2 hc]

-- Positivity `(timeConstant ν).toReal > 0` is necessary for definiteness and compactness of
-- `limitShape`: for `ν = Measure.dirac 0`, `timeConstantFun` vanishes and `limitShape = Set.univ`.
example :
    timeConstantFun (Measure.dirac (0 : ℝ≥0)) (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 ∧
    ¬ IsCompact (limitShape (d := 1) (Measure.dirac (0 : ℝ≥0))) := by
  refine ⟨by simp, fun hcomp ↦ ?_⟩
  have huniv : limitShape (d := 1) (Measure.dirac (0 : ℝ≥0)) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ by simp [limitShape]
  obtain ⟨r, hr⟩ := (huniv ▸ hcomp).isBounded.subset_closedBall 0
  have hmem := hr (Set.mem_univ (fun _ : Fin 1 ↦ max r 0 + 1))
  have hge := norm_le_pi_norm (fun _ : Fin 1 ↦ max r 0 + 1) (0 : Fin 1)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hge; linarith [le_max_left r 0]

-- `[IsProbabilityMeasure ν]` is necessary for `timeConstant_finOne`: for `ν = 2 • Measure.dirac 1`,
-- the infinite product measure is `0`, so `timeConstant ν = 0 ≠ 2 = ∫⁻ t, t ∂ν`.
example : let ν : Measure ℝ≥0 := (2 : ℝ≥0∞) • Measure.dirac 1
    timeConstant (d := 1) ν ≠ ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  intro ν
  have hpi : Measure.infinitePi (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ ν) = 0 :=
    TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure fun h ↦ by
      have h1 := (h (0, 0)).measure_univ; simp [ν] at h1
  have htc : timeConstant (d := 1) ν = 0 := nonpos_iff_eq_zero.1 <|
    (timeConstant_def (d := 1) ν ▸ timeConstantAt_le_meanPassageTime ν _).trans_eq
      (by simp [meanPassageTime_def, hpi])
  rw [htc]; simp [ν]

-- Finiteness `timeConstant ν < ∞` is necessary for `exists_seminorm_eq_timeConstantFun` and the
-- dichotomy: in `d = 1`, the St. Petersburg law has infinite mean so `timeConstant ν = ∞`.
example : ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧ timeConstant (d := 1) ν = ∞ ∧
    ¬ (∀ x : Fin 1 → ℤ, timeConstantAt ν x < ∞) := by
  let ν : Measure ℝ≥0 :=
    Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac ((2 : ℝ≥0) ^ n)
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]; simp only [smul_apply, smul_eq_mul, measure_univ,
      mul_one]
    rw [show (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (n + 1))) = (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n by
      rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun n ↦ pow_succ' _ n,
      ENNReal.tsum_geometric]; norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have htc : timeConstant (d := 1) ν = ∞ := by
    rw [timeConstant_finOne ν, lintegral_sum_measure, tsum_congr fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ measurable_coe_nnreal_ennreal, smul_eq_mul,
        ENNReal.coe_pow, ENNReal.coe_ofNat, pow_succ', mul_assoc, ← mul_pow,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, mul_one]]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  refine ⟨ν, hprob, htc, fun hall ↦ lt_irrefl ∞ ?_⟩
  simpa only [← timeConstant_def, htc] using hall (Pi.single (0 : Fin 1) 1)

end Examples

end TauCeti.FirstPassage
