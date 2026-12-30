/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Basic
public import TauCeti.Dynamics.Ergodic.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.SuspensionFlow.Eigenfunction
public import TauCeti.Dynamics.Ergodic.SuspensionFlow.Measure
import TauCeti.Dynamics.Ergodic.Action.Eigenfunction
import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Diagonal
import TauCeti.GroupTheory.Perm.Basic

/-!
# Checks: suspension flows with constant roofs

Checks for the suspension flow of an automorphism `T` under a constant roof `c > 0`
(`TauCeti/Dynamics/Ergodic/SuspensionFlow/Basic.lean`).

* **Any base.** The function `(x, s) ↦ exp(2πis/c)` is an eigenfunction of frequency `1/c`
  (`phase_vadd`), the one given by the solution `g = 1` of the cohomological equation
  (`suspensionEigenfunction_const`), so the flow is not weakly mixing for any nonzero finite
  invariant measure of the base, however mixing `T` is (`not_isWeaklyMixing`).
* **The one-point base.** The flow is the rotation flow on `AddCircle c`: the map `s ↦ [s]` is a
  bijection carrying the suspension measure to Lebesgue measure and the time-`t` map to the rotation
  by `t` (`bijective_toAddCircle`, `measurePreserving_toAddCircle`, `toAddCircle_vadd`).
* **The swap of two points of equal mass, with roof `1`.** At time `1` the flow exchanges the two
  sheets (`one_vadd_swap`), so the space is a single closed orbit of length `2`
  (`isLeast_period_swap`, `exists_vadd_eq_swap`), of total mass `2`
  (`suspensionMeasure_univ_swap`). The flow is ergodic, as the swap is (`ergodicVAdd_swap`). The
  function `g = (1, -1)` solves the cohomological equation at frequency `1/2`
  (`swapSign_swap`), giving the eigenfunction `(x, s) ↦ g x * exp(πis)`
  (`suspensionEigenfunction_swapSign`).
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped Real ENNReal

namespace TauCeti.Examples.SuspensionFlow

open SuspensionSpace

variable {X : Type*} [MeasurableSpace X] {c : ℝ}

/-- A positive constant is a suspension roof over every automorphism. -/
theorem isSuspensionRoof_const (T : X ≃ᵐ X) (hc : 0 < c) : IsSuspensionRoof T fun _ ↦ c :=
  isSuspensionRoof_of_le T measurable_const hc fun _ ↦ le_rfl

variable {T : X ≃ᵐ X} {μ : Measure X}

/-- Under a constant roof the height changes by the elapsed time, up to a multiple of the roof. -/
theorem exists_snd_vadd_eq (hc : 0 < c) (t : ℝ)
    (q : SuspensionSpace (isSuspensionRoof_const T hc)) :
    ∃ n : ℤ, (t +ᵥ q).toProd.2 = q.toProd.2 + t - n * c :=
  ⟨_, by rw [vadd_def, toProd_proj, birkhoffSumInt_const_apply, zsmul_eq_mul]⟩

/-! ### The eigenfunction of a constant roof -/

/-- The function `(x, s) ↦ exp(2πis/c)` on the suspension space under the roof `c`. -/
def phase (hc : 0 < c) (q : SuspensionSpace (isSuspensionRoof_const T hc)) : ℂ :=
  Complex.exp (2 * π * (1 / c : ℝ) * q.toProd.2 * Complex.I)

/-- The phase is an eigenfunction of frequency `1/c`, at every point. -/
theorem phase_vadd (hc : 0 < c) (t : ℝ) (q : SuspensionSpace (isSuspensionRoof_const T hc)) :
    phase hc (t +ᵥ q) = Complex.exp (2 * π * (1 / c : ℝ) * t * Complex.I) * phase hc q := by
  obtain ⟨n, hn⟩ := exists_snd_vadd_eq hc t q
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [phase, phase, hn, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-n, ?_⟩
  push_cast
  field_simp
  ring

/-- Under the roof `c`, the constant `1` solves the cohomological equation at frequency `1/c`. -/
theorem exp_two_pi_one_div_mul_eq_one (hc : 0 < c) :
    Complex.exp (2 * π * (1 / c : ℝ) * c * Complex.I) = 1 := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [← Complex.exp_two_pi_mul_I]
  congr 1
  push_cast
  field_simp

/-- The phase is the eigenfunction given by the solution `1` of the cohomological equation. -/
theorem suspensionEigenfunction_const (hc : 0 < c) :
    suspensionEigenfunction (isSuspensionRoof_const T hc) (1 / c) (fun _ ↦ 1) = phase hc := by
  ext q
  rw [suspensionEigenfunction_apply, phase, mul_one]

theorem measurable_phase (hc : 0 < c) :
    Measurable (phase hc : SuspensionSpace (isSuspensionRoof_const T hc) → ℂ) := by
  unfold phase
  fun_prop

/-- **A suspension flow with a constant roof is not weakly mixing**, for every nonzero finite
invariant measure of the base. -/
theorem not_isWeaklyMixing [IsFiniteMeasure μ] [NeZero μ] (hT : MeasurePreserving T μ μ)
    (hc : 0 < c) :
    ¬ (suspensionProbability (isSuspensionRoof_const T hc) μ).IsWeaklyMixing := by
  have := vaddInvariantMeasure_suspensionProbability (isSuspensionRoof_const T hc) hT
  have hP := isProbabilityMeasure_suspensionProbability (h := isSuspensionRoof_const T hc)
    (integrable_const (μ := μ) c)
  intro h
  refine not_exists_ae_eq_const_of_eigenfunction (one_div_ne_zero hc.ne')
    (fun t ↦ .of_forall fun q ↦ phase_vadd hc t q) (fun h0 ↦ ?_)
    (h.exists_ae_eq_const_of_eigenfunction (measurable_phase hc).aestronglyMeasurable
      fun t ↦ .of_forall fun q ↦ phase_vadd hc t q)
  obtain ⟨q, hq⟩ := h0.exists
  exact Complex.exp_ne_zero _ hq

/-! ### The one-point base -/

/-- The point of the circle `ℝ / cℤ` with the given height. -/
def toAddCircle (hc : 0 < c)
    (q : SuspensionSpace (isSuspensionRoof_const (.refl Unit) hc)) : AddCircle c :=
  (q.toProd.2 : AddCircle c)

/-- Over one point, the suspension flow is the rotation flow on the circle. -/
theorem toAddCircle_vadd (hc : 0 < c) (t : ℝ)
    (q : SuspensionSpace (isSuspensionRoof_const (.refl Unit) hc)) :
    toAddCircle hc (t +ᵥ q) = (t : AddCircle c) + toAddCircle hc q := by
  obtain ⟨n, hn⟩ := exists_snd_vadd_eq hc t q
  rw [toAddCircle, toAddCircle, hn, ← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff]
  exact ⟨-n, by rw [zsmul_eq_mul]; push_cast; ring⟩

/-- Over one point, the suspension space is the circle. -/
theorem bijective_toAddCircle (hc : 0 < c) : Bijective (toAddCircle hc) := by
  have : Fact (0 < c) := ⟨hc⟩
  refine ⟨fun p q hpq ↦ ?_, fun a ↦ ?_⟩
  · rw [toAddCircle, toAddCircle] at hpq
    refine SuspensionSpace.ext (Subsingleton.elim _ _)
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ?_ ?_).1 hpq)
    · simpa using ⟨p.snd_nonneg, p.snd_lt⟩
    · simpa using ⟨q.snd_nonneg, q.snd_lt⟩
  · obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico a
    exact ⟨mk () s hs, by rw [toAddCircle, toProd_mk]⟩

/-- Over one point, the suspension measure is Lebesgue measure on the circle. -/
theorem measurePreserving_toAddCircle [hc : Fact (0 < c)] :
    MeasurePreserving (toAddCircle hc.out)
      (suspensionMeasure (isSuspensionRoof_const (.refl Unit) hc.out) (Measure.dirac ()))
      volume := by
  have hset : {p : Unit × ℝ | 0 ≤ p.2 ∧ p.2 < c} = Prod.snd ⁻¹' Ico 0 c := by
    ext p
    simp
  have hcomp : toAddCircle hc.out = (fun s : ℝ ↦ (s : AddCircle c)) ∘ Prod.snd ∘ toProd := by
    ext q
    simp only [toAddCircle, comp_apply]
  have h₁ : MeasurePreserving toProd
      (suspensionMeasure (isSuspensionRoof_const (.refl Unit) hc.out) (Measure.dirac ()))
      (((Measure.dirac ()).prod volume).restrict (Prod.snd ⁻¹' Ico 0 c)) :=
    ⟨measurable_toProd, by rw [map_toProd_suspensionMeasure, hset]⟩
  have h₂ := (measurePreserving_snd (μ := Measure.dirac ()) (ν := (volume : Measure ℝ)))
    |>.restrict_preimage (measurableSet_Ico (a := 0) (b := c))
  have h₃ := AddCircle.measurePreserving_mk c 0
  rw [zero_add, ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at h₃
  rw [hcomp]
  exact h₃.comp (h₂.comp h₁)

/-! ### The swap of two points -/

/-- The swap of two points, as a measurable automorphism. -/
def swap : Bool ≃ᵐ Bool :=
  .ofInvolutive not Bool.involutive_not measurable_from_top

@[simp]
theorem swap_apply (b : Bool) : swap b = !b :=
  MeasurableEquiv.ofInvolutive_apply _ _ _ b

/-- The roof `1` over the swap. -/
theorem isSuspensionRoof_swap : IsSuspensionRoof swap fun _ ↦ 1 :=
  isSuspensionRoof_const swap one_pos

/-- At time `1` the flow exchanges the two sheets. -/
theorem one_vadd_swap (q : SuspensionSpace isSuspensionRoof_swap) :
    ((1 : ℝ) +ᵥ q).toProd = (!q.toProd.1, q.toProd.2) := by
  rw [vadd_eq_mk (n := 1) (by simpa using ⟨q.snd_nonneg, q.snd_lt⟩)]
  simp only [toProd_mk, birkhoffSumInt_one_apply, zpow_one, add_sub_cancel_right,
    MeasurableEquiv.coe_toEquiv, swap_apply]

/-- Every point has period `2`. -/
theorem two_vadd_swap (q : SuspensionSpace isSuspensionRoof_swap) : (2 : ℝ) +ᵥ q = q := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, add_vadd]
  ext <;> simp [one_vadd_swap]

/-- Any two points are on the same orbit: the suspension space is a single closed orbit. -/
theorem exists_vadd_eq_swap (p q : SuspensionSpace isSuspensionRoof_swap) :
    ∃ t : ℝ, t +ᵥ p = q := by
  -- Every point is reached from the base point over `false`.
  have key (q : SuspensionSpace isSuspensionRoof_swap) :
      ∃ t : ℝ, t +ᵥ base isSuspensionRoof_swap false = q := by
    cases hq : q.toProd.1
    · exact ⟨q.toProd.2, by simpa [hq] using snd_vadd_base q⟩
    · refine ⟨q.toProd.2 + 1, ?_⟩
      rw [add_vadd, roof_vadd_base (h := isSuspensionRoof_swap) false]
      simpa [hq] using snd_vadd_base q
  obtain ⟨s, rfl⟩ := key p
  obtain ⟨t, rfl⟩ := key q
  exact ⟨t - s, by rw [← add_vadd, sub_add_cancel]⟩

/-- The closed orbit over two points of mass `1` has total mass `2`. -/
theorem suspensionMeasure_univ_swap :
    suspensionMeasure isSuspensionRoof_swap Measure.count univ = 2 := by
  rw [suspensionMeasure_univ, lintegral_const, ENNReal.ofReal_one, one_mul, Measure.count_univ]
  simp

/-- The suspension flow of the swap is ergodic, as the swap is. -/
theorem ergodicVAdd_swap :
    ErgodicVAdd ℝ (SuspensionSpace isSuspensionRoof_swap)
      (suspensionProbability isSuspensionRoof_swap Measure.count) := by
  have hswap : ⇑swap = not := funext swap_apply
  have h : Ergodic swap (Measure.count : Measure Bool) := hswap ▸ ergodic_not_count
  exact (ergodicVAdd_suspensionProbability_iff _ h.toMeasurePreserving (integrable_const 1)).2 h

/-- The function `(b, s) ↦ ± exp(πis)`, with sign `+` over `true` and `-` over `false`. -/
def swapPhase (q : SuspensionSpace isSuspensionRoof_swap) : ℂ :=
  (if q.toProd.1 then 1 else -1) * Complex.exp (π * q.toProd.2 * Complex.I)

/-- The function `swapPhase` is an eigenfunction of frequency `1/2`: half the frequency `1` which
the roof `1` gives over every base. -/
theorem swapPhase_vadd (t : ℝ) (q : SuspensionSpace isSuspensionRoof_swap) :
    swapPhase (t +ᵥ q) =
      Complex.exp (2 * π * (1 / 2 : ℝ) * t * Complex.I) * swapPhase q := by
  have hswap (b : Bool) : (if swap.toEquiv b then 1 else -1 : ℂ) = -if b then 1 else -1 := by
    rw [MeasurableEquiv.coe_toEquiv, swap_apply]
    cases b <;> simp
  have hsign (n : ℤ) (b : Bool) : (if (swap.toEquiv ^ n) b then 1 else -1 : ℂ) =
      Complex.exp (n * (π * Complex.I)) * if b then 1 else -1 := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [Equiv.Perm.zpow_add_one_apply, hswap, ih]
      push_cast
      rw [add_mul, Complex.exp_add, one_mul, Complex.exp_pi_mul_I]
      ring
    | pred n ih =>
      have h := hswap ((swap.toEquiv ^ (-(n : ℤ) - 1)) b)
      rw [← Equiv.Perm.zpow_add_one_apply, sub_add_cancel, ih] at h
      rw [← neg_eq_iff_eq_neg.2 h]
      push_cast
      rw [sub_mul, Complex.exp_sub, one_mul, Complex.exp_pi_mul_I]
      ring
  have hexp (n : ℤ) : Complex.exp (n * (π * Complex.I)) *
      Complex.exp (π * (q.toProd.2 + t - n * 1 : ℝ) * Complex.I) =
        Complex.exp (2 * π * (1 / 2 : ℝ) * t * Complex.I) *
          Complex.exp (π * q.toProd.2 * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [swapPhase, swapPhase, vadd_def, toProd_proj, hsign, birkhoffSumInt_const_apply, zsmul_eq_mul]
  linear_combination (if q.toProd.1 then 1 else -1) * hexp _

/-- The function with value `1` at `true` and `-1` at `false`. -/
def swapSign (b : Bool) : ℂ := if b then 1 else -1

/-- The function `swapSign` solves the cohomological equation of the roof `1` at frequency
`1/2`. -/
theorem swapSign_swap (b : Bool) :
    swapSign (swap b) = Complex.exp (2 * π * (1 / 2 : ℝ) * (1 : ℝ) * Complex.I) * swapSign b := by
  have h : (2 * π * (1 / 2 : ℝ) * (1 : ℝ) * Complex.I : ℂ) = π * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I, swap_apply]
  cases b <;> simp [swapSign]

/-- The eigenfunction given by the solution `swapSign` is `swapPhase`. -/
theorem suspensionEigenfunction_swapSign :
    suspensionEigenfunction isSuspensionRoof_swap (1 / 2) swapSign = swapPhase := by
  ext q
  rw [suspensionEigenfunction_apply, swapPhase, swapSign, mul_comm]
  congr 3
  push_cast
  ring

/-- The least period of every point is `2`, so the closed orbit has length `2`. -/
theorem isLeast_period_swap (q : SuspensionSpace isSuspensionRoof_swap) :
    IsLeast {t : ℝ | 0 < t ∧ t +ᵥ q = q} 2 := by
  refine ⟨⟨two_pos, two_vadd_swap q⟩, fun t ⟨ht, htq⟩ ↦ ?_⟩
  have h0 : swapPhase q ≠ 0 :=
    mul_ne_zero (by split_ifs <;> simp) (Complex.exp_ne_zero _)
  -- The eigenfunction `swapPhase` takes the same value at `t +ᵥ q` and `q`.
  have h := swapPhase_vadd t q
  rw [htq, eq_comm, mul_eq_right₀ h0, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hπI : (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  have htn : t = 2 * n := by
    have : (t : ℂ) = 2 * n := mul_right_cancel₀ hπI (by
      push_cast at hn
      linear_combination hn)
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := mod_cast Int.cast_pos.1 hn0
  linarith

end TauCeti.Examples.SuspensionFlow
