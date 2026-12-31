/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Dynamics.Flow.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse
import TauCeti.Dynamics.Flow.Deriv

/-!
# Phase shifts of flow orbit integrals

A phase shift changes an orbit integral by two integrals over intervals of the phase
length, so it changes the integral of a bounded potential by at most twice the phase length
times the bound. Moving from phase `a` to phase `b` changes the orbit integral over `[0, T]` by
the integral of `F ∘ g T - F` along the orbit from `a` to `b`, so the orbit integral strictly
increases along an orbit while `F ∘ g T > F`.

If `F` is the derivative of a function `ψ` along the flow, its orbit integrals are the increments
of `ψ` along the orbits (`Flow.sub_eq_intervalIntegral_of_hasDerivAt`). Rescaling time by `c` and
the integrand by `c` rescales the interval of integration (`Flow.intervalIntegral_comp_timeChange`).

For a positive function `h`, the orbit integral `t ↦ ∫₀ᵗ ds / h(g^s x)` of `1 / h` is the time
change of the flow by `h`. On a compact invariant set it takes every value, with a uniform linear
bound (`Flow.exists_intervalIntegral_inv_eq`).
-/

public section

open MeasureTheory Set

namespace Flow

variable {X : Type*} [TopologicalSpace X] (g : Flow ℝ X)

/-- The integral of `c • F` along the segment `[a, b]` of the time change by `c` is the
integral of `F` along the segment `[c * a, c * b]` of the original flow. -/
theorem intervalIntegral_comp_timeChange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : X → E) (c a b : ℝ) (x : X) :
    ∫ s in a..b, c • F (g.timeChange c s x) = ∫ s in c * a..c * b, F (g s x) := by
  simp only [Flow.timeChange_apply, intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_left (fun s ↦ F (g s x))]

section Real

variable {F : X → ℝ}

/-- Shifting an orbit integral by a phase changes it by at most twice the phase length
times a uniform bound on the potential. -/
theorem abs_sub_intervalIntegral_phase_le (hF : Continuous F) {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) (x : X) (T v : ℝ) :
    |(∫ t in 0..T, F (g t (g v x))) - (∫ t in 0..T, F (g t x))| ≤ 2 * M * |v| := by
  let f (t : ℝ) := F (g t x)
  have hf : Continuous f := hF.comp (g.continuous continuous_id continuous_const)
  have hshift : (∫ t in 0..T, F (g t (g v x))) = ∫ t in v..T + v, f t := by
    simpa only [f, g.map_add, zero_add] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := T) f v)
  rw [hshift, intervalIntegral.integral_interval_sub_interval_comm
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hbound (a b : ℝ) : |∫ t in a..b, f t| ≤ M * |b - a| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
      rw [Real.norm_eq_abs]
      exact hM _
  calc
    _ ≤ |∫ t in v..0, f t| + |∫ t in T + v..T, f t| := abs_sub _ _
    _ ≤ M * |0 - v| + M * |T - (T + v)| := add_le_add (hbound _ _) (hbound _ _)
    _ = _ := by
      rw [zero_sub, abs_neg, show T - (T + v) = -v by ring, abs_neg]
      ring

/-- Along an orbit, the change of the orbit integral `θ y = ∫ t in 0..T, F (g t y)` from phase `a`
to phase `b` is the integral of `F ∘ g T - F` along the orbit from `a` to `b`. -/
theorem intervalIntegral_phase_sub_intervalIntegral_phase (hF : Continuous F) (T a b : ℝ)
    (x : X) :
    (∫ t in 0..T, F (g t (g b x))) - ∫ t in 0..T, F (g t (g a x)) =
      ∫ t in a..b, (F (g T (g t x)) - F (g t x)) := by
  have hc : Continuous fun t ↦ F (g t x) := by fun_prop
  -- Both orbit integrals are integrals of `F` along the orbit of `x` over intervals of length `T`.
  have hshift : ∀ c, ∫ t in 0..T, F (g t (g c x)) = ∫ t in c..c + T, F (g t x) := by
    intro c
    simp_rw [← map_add]
    rw [intervalIntegral.integral_comp_add_right (fun t ↦ F (g t x)) c, zero_add, add_comm]
  have hT : ∫ t in a..b, F (g T (g t x)) = ∫ t in a + T..b + T, F (g t x) := by
    simp_rw [← map_add, add_comm T]
    exact intervalIntegral.integral_comp_add_right (fun t ↦ F (g t x)) T
  rw [hshift b, hshift a, intervalIntegral.integral_interval_sub_interval_comm'
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := fun t ↦ F (g T (g t x)))
      ((by fun_prop : Continuous fun t ↦ F (g T (g t x))).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), hT]

/-- The orbit integral `θ y = ∫ t in 0..T, F (g t y)` strictly increases along an orbit on every
phase interval on which `F ∘ g T > F` along the orbit. -/
theorem intervalIntegral_phase_lt_intervalIntegral_phase (hF : Continuous F) (T : ℝ) {a b : ℝ}
    (x : X) (hab : a < b) (hpos : ∀ t ∈ Icc a b, F (g t x) < F (g T (g t x))) :
    ∫ t in 0..T, F (g t (g a x)) < ∫ t in 0..T, F (g t (g b x)) := by
  rw [← sub_pos, g.intervalIntegral_phase_sub_intervalIntegral_phase hF]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun t ht ↦ sub_pos.2 (hpos t (Ioo_subset_Icc_self ht))) hab

end Real

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : X → E}

/-- If the continuous function `F` is the derivative of `ψ` along the flow, then the orbit integral
of `F` over `[0, T]` is the increment of `ψ` along the orbit. -/
theorem sub_eq_intervalIntegral_of_hasDerivAt (hF : Continuous F) {ψ : X → E}
    (hψ : ∀ x, HasDerivAt (fun t ↦ ψ (g t x)) (F x) 0) (T : ℝ) (x : X) :
    ψ (g T x) - ψ x = ∫ t in 0..T, F (g t x) := by
  have hc : Continuous fun t ↦ F (g t x) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ ψ (g t x))
    (fun t _ ↦ hasDerivAt_apply_flow_iff.2 (hψ (g t x))) (hc.intervalIntegrable _ _),
    g.map_zero_apply]

/-- If the continuous function `F` is the derivative of `ψ` along the flow, then its orbit integral
over a period of a periodic point vanishes. -/
theorem intervalIntegral_eq_zero_of_apply_eq_self_of_hasDerivAt (hF : Continuous F) {ψ : X → E}
    (hψ : ∀ x, HasDerivAt (fun t ↦ ψ (g t x)) (F x) 0) {p : ℝ} {x : X} (hp : g p x = x) :
    ∫ t in (0 : ℝ)..p, F (g t x) = 0 := by
  rw [← g.sub_eq_intervalIntegral_of_hasDerivAt hF hψ p x, hp, sub_self]

end NormedSpace

variable {g} in
/-- On a compact invariant set, the time change `t ↦ ∫₀ᵗ ds / h(g^s x)` by a positive function `h`
takes every value, and takes nonnegative values `τ` at times `t ≥ 0` with `τ ≤ Q t`, for a uniform
constant `Q`. -/
theorem exists_intervalIntegral_inv_eq {h : X → ℝ} {Λ : Set X} (hΛ : IsCompact Λ)
    (hinv : IsInvariant g Λ) (hh : ContinuousOn h Λ) (hpos : ∀ x ∈ Λ, 0 < h x) :
    ∃ Q, 0 < Q ∧ ∀ x ∈ Λ, ∀ τ : ℝ, ∃ t : ℝ,
      (∫ s in 0..t, (h (g s x))⁻¹) = τ ∧ (0 ≤ τ → 0 ≤ t ∧ τ ≤ Q * t) := by
  obtain ⟨b, hb⟩ := hΛ.bddAbove_image hh
  obtain ⟨Q, hQ⟩ := hΛ.bddAbove_image (hh.inv₀ fun x hx ↦ (hpos x hx).ne')
  refine ⟨max Q 1, by positivity, fun x hx τ ↦ ?_⟩
  have hw : Continuous fun s ↦ (h (g s x))⁻¹ :=
    (hh.comp_continuous (g.continuous continuous_id continuous_const) fun s ↦ hinv s hx).inv₀
      fun s ↦ (hpos _ (hinv s hx)).ne'
  obtain ⟨e, -, -, he, he', -⟩ := TauCeti.exists_orderIso_contDiff_inverse_intervalIntegral hw
    (inv_pos.2 (lt_max_of_lt_right one_pos : 0 < max b 1))
    (fun s ↦ inv_anti₀ (hpos _ (hinv s hx))
      ((hb (mem_image_of_mem _ (hinv s hx))).trans (le_max_left _ _))) 0
  refine ⟨e τ, he' τ, fun hτ ↦ ?_⟩
  have he0 : e 0 = 0 := by simpa only [intervalIntegral.integral_same] using he 0
  have ht : 0 ≤ e τ := he0 ▸ e.monotone hτ
  refine ⟨ht, ?_⟩
  calc τ = ∫ s in 0..e τ, (h (g s x))⁻¹ := (he' τ).symm
    _ ≤ ∫ _ in 0..e τ, max Q 1 :=
        intervalIntegral.integral_mono_on ht (hw.intervalIntegrable _ _)
          intervalIntegrable_const fun s _ ↦
            (hQ (mem_image_of_mem _ (hinv s hx))).trans (le_max_left _ _)
    _ = max Q 1 * e τ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

end Flow
