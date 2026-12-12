/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Uniform exponential decay on a compact family of generators

If each generator in a compact family has exponential tending to zero in norm, the
whole family admits one exponential decay estimate. For bounded linear operators this
supplies a uniform decay rate for the frozen fast equations in a slow-fast system,
as in Verhulst, *Methods and Applications of Singular Perturbations*, Theorem 8.2.

At dyadic times the open sets on which the exponential has norm less than a fixed
threshold below one are increasing. Compactness gives a common contraction time.
The semigroup law then extends a bound on the first time interval to the entire half-line.
-/

public section

open Filter NormedSpace Set Topology

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

namespace TauCeti

/-- An exponential bound on the first time interval extends to all nonnegative times if
the exponential at the end of the interval satisfies the bound with prefactor one. -/
theorem norm_exp_smul_le_of_le_on_Icc {a : B} {T C ω : ℝ} (hT : 0 < T)
    (hstep : ‖exp (T • a)‖ ≤ Real.exp (ω * T))
    (hseg : ∀ r ∈ Icc 0 T, ‖exp (r • a)‖ ≤ C * Real.exp (ω * r))
    {t : ℝ} (ht : 0 ≤ t) : ‖exp (t • a)‖ ≤ C * Real.exp (ω * t) := by
  let n := ⌊t / T⌋₊
  let r := t - n * T
  have hr : r ∈ Icc 0 T := by
    dsimp [r, n]
    rw [natCast_floor_eq_intCast_floor (div_nonneg ht hT.le)]
    exact ⟨Int.sub_floor_div_mul_nonneg t hT, (Int.sub_floor_div_mul_lt t hT).le⟩
  have h (k : ℕ) : ‖exp ((r + k * T) • a)‖ ≤ C * Real.exp (ω * (r + k * T)) := by
    induction k with
    | zero => simpa using hseg r hr
    | succ k ih =>
      have hk : r + ((k + 1 : ℕ) : ℝ) * T = (r + k * T) + T := by push_cast; ring
      rw [hk, exp_add_smul, mul_add, Real.exp_add, ← mul_assoc]
      exact norm_mul_le_of_le ih hstep
  simpa [r] using h n

end TauCeti

private theorem exists_dyadic_contraction {S : Set B} (hS : IsCompact S)
    (hstable : ∀ a ∈ S, Tendsto (fun t : ℝ ↦ exp (t • a)) atTop (𝓝 0)) :
    ∃ n : ℕ, ∀ a ∈ S, ‖exp (((2 : ℝ) ^ n) • a)‖ < Real.exp (-1) := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B
  let U (n : ℕ) := {a : B | ‖exp (((2 : ℝ) ^ n) • a)‖ < Real.exp (-1)}
  have hopen (n : ℕ) : IsOpen (U n) := isOpen_lt (by fun_prop) continuous_const
  have hcover : S ⊆ ⋃ n, U n := by
    intro a ha
    have hlim := (hstable a ha).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨n, hn⟩ := (hlim.norm.eventually_lt_const (by simpa using Real.exp_pos (-1))).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hmono : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n a ha
    have hlt : ‖exp (((2 : ℝ) ^ n) • a)‖ < Real.exp (-1) := ha
    have hle : ‖exp (((2 : ℝ) ^ n) • a)‖ ≤ 1 :=
      hlt.le.trans (Real.exp_le_one_iff.mpr (by norm_num))
    simp only [U, mem_ofPred_eq, pow_succ, mul_two, exp_add_smul]
    exact (TauCeti.norm_mul_le_of_norm_le_one_left hle _).trans_lt hlt
  exact hS.elim_directed_cover U hopen hcover hmono.directed_le

/-- Pointwise norm decay of the exponentials of a continuous family of generators on a
compact set gives one positive decay rate and one prefactor for all parameters. -/
theorem IsCompact.exists_norm_exp_smul_le {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {A : X → B} (hA : ContinuousOn A K)
    (hstable : ∀ x ∈ K, Tendsto (fun t : ℝ ↦ exp (t • A x)) atTop (𝓝 0)) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ x ∈ K, ∀ t ≥ 0, ‖exp (t • A x)‖ ≤ C * Real.exp (-γ * t) := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B
  have hS := hK.image_of_continuousOn hA
  obtain ⟨n, hn⟩ := exists_dyadic_contraction hS (by simpa using hstable)
  let T := (2 : ℝ) ^ n
  have hT : 0 < T := by positivity
  -- Bound the weighted exponential over the compact first time interval.
  let f (p : ℝ × B) := Real.exp (T⁻¹ * p.1) • exp (p.1 • p.2)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn
    (s := Icc 0 T ×ˢ (A '' K)) (f := f) (by dsimp [f]; fun_prop)
  refine ⟨max M 1, T⁻¹, lt_max_of_lt_right one_pos, inv_pos.mpr hT, fun x hx t ht ↦ ?_⟩
  have hx' := mem_image_of_mem A hx
  refine TauCeti.norm_exp_smul_le_of_le_on_Icc hT ?_ ?_ ht
  · simpa [T, neg_mul, hT.ne'] using (hn (A x) hx').le
  · intro r hr
    have hf : ‖f (r, A x)‖ = Real.exp (T⁻¹ * r) * ‖exp (r • A x)‖ := by
      simp only [f, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [neg_mul, Real.exp_neg, le_mul_inv_iff₀' (Real.exp_pos _), ← hf]
    exact (hM (r, A x) ⟨hr, hx'⟩).trans (le_max_left M 1)
