/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Basic
public import TauCeti.Dynamics.Ergodic.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.SuspensionFlow.Measure
import TauCeti.Dynamics.Ergodic.Action.Eigenfunction
import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Koopman

/-!
# Checks: suspension flows with constant roofs

Checks for the suspension flow of an automorphism `T` under a constant roof `c > 0`
(`TauCeti/Dynamics/Ergodic/SuspensionFlow/Basic.lean`).

* **Any base.** The function `(x, s) ↦ exp(2πis/c)` is an eigenfunction of frequency `1/c`
  (`phase_vadd`), so the flow is not weakly mixing for any nonzero finite invariant measure of
  the base, however mixing `T` is (`not_isWeaklyMixing`).
* **The one-point base.** The flow is the rotation flow on `AddCircle c`: the map `s ↦ [s]` is a
  bijection carrying the suspension measure to Lebesgue measure and the time-`t` map to the rotation
  by `t` (`bijective_toAddCircle`, `measurePreserving_toAddCircle`, `toAddCircle_vadd`).
* **The swap of two points of equal mass, with roof `1`.** At time `1` the flow exchanges the two
  sheets (`one_vadd_swap`), so the space is a single closed orbit of length `2`
  (`two_vadd_swap`, `exists_vadd_eq_swap`), of total mass `2` (`suspensionMeasure_univ_swap`). The
  flow is ergodic, as the swap is (`ergodicVAdd_swap`).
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

omit [MeasurableSpace X] in
/-- The Birkhoff sums of a constant are its multiples. -/
theorem birkhoffSumInt_const (T : Equiv.Perm X) (n : ℤ) (x : X) :
    birkhoffSumInt T (fun _ ↦ c) n x = n * c := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [birkhoffSumInt_add_one, ih]; push_cast; ring
  | pred n ih =>
    have h := birkhoffSumInt_add_one T (fun _ ↦ c) (-n - 1) x
    rw [sub_add_cancel, ih, ← sub_eq_iff_eq_add] at h
    rw [← h]
    push_cast
    ring

variable {T : X ≃ᵐ X} {μ : Measure X}

/-- Under a constant roof the height changes by the elapsed time, up to a multiple of the roof. -/
theorem exists_snd_vadd_eq (hc : 0 < c) (t : ℝ)
    (q : SuspensionSpace (isSuspensionRoof_const T hc)) :
    ∃ n : ℤ, (t +ᵥ q).toProd.2 = q.toProd.2 + t - n * c :=
  ⟨_, by rw [vadd_def, toProd_proj, birkhoffSumInt_const]⟩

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

theorem measurable_phase (hc : 0 < c) :
    Measurable (phase hc : SuspensionSpace (isSuspensionRoof_const T hc) → ℂ) := by
  unfold phase
  fun_prop

/-- **A suspension flow with a constant roof is not weakly mixing**, whatever its base. -/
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
  · refine SuspensionSpace.ext rfl ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ?_ ?_).1 hpq)
    · simpa using ⟨p.snd_nonneg, p.snd_lt⟩
    · simpa using ⟨q.snd_nonneg, q.snd_lt⟩
  · obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico a
    exact ⟨mk () s hs, by rw [toAddCircle, toProd_mk]⟩

/-- Over one point, the suspension measure is Lebesgue measure on the circle. -/
theorem measurePreserving_toAddCircle [hc : Fact (0 < c)] :
    MeasurePreserving (toAddCircle hc.out)
      (suspensionMeasure (isSuspensionRoof_const (.refl Unit) hc.out) (Measure.dirac ()))
      volume := by
  have h₁ : MeasurePreserving toProd
      (suspensionMeasure (isSuspensionRoof_const (.refl Unit) hc.out) (Measure.dirac ()))
      (((Measure.dirac ()).prod volume).restrict (Prod.snd ⁻¹' Ico 0 c)) :=
    ⟨measurable_toProd, map_toProd_suspensionMeasure⟩
  have h₂ := (measurePreserving_snd (μ := Measure.dirac ()) (ν := (volume : Measure ℝ)))
    |>.restrict_preimage (measurableSet_Ico (a := 0) (b := c))
  have h₃ := AddCircle.measurePreserving_mk c 0
  rw [zero_add, ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at h₃
  exact h₃.comp (h₂.comp h₁)

/-! ### The swap of two points -/

/-- The swap of two points, as a measurable automorphism. -/
def swap : Bool ≃ᵐ Bool where
  toEquiv := Equiv.boolNot
  measurable_toFun := measurable_from_top
  measurable_invFun := measurable_from_top

@[simp]
theorem swap_apply (b : Bool) : swap b = !b := (rfl)

/-- The roof `1` over the swap. -/
theorem isSuspensionRoof_swap : IsSuspensionRoof swap fun _ ↦ 1 :=
  isSuspensionRoof_const swap one_pos

/-- At time `1` the flow exchanges the two sheets. -/
theorem one_vadd_swap (q : SuspensionSpace isSuspensionRoof_swap) :
    ((1 : ℝ) +ᵥ q).toProd = (!q.toProd.1, q.toProd.2) := by
  rw [vadd_eq_mk (n := 1) (by simpa using ⟨q.snd_nonneg, q.snd_lt⟩)]
  simp only [toProd_mk, birkhoffSumInt_one, zpow_one, add_sub_cancel_right]
  rfl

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
      (suspensionProbability isSuspensionRoof_swap Measure.count) :=
  (ergodicVAdd_suspensionProbability_iff _ ergodic_not_count.toMeasurePreserving
    (integrable_const 1)).2 ergodic_not_count

/-- The function `(b, s) ↦ ± exp(πis)`, with sign `+` over `true` and `-` over `false`. -/
def swapPhase (q : SuspensionSpace isSuspensionRoof_swap) : ℂ :=
  (if q.toProd.1 then 1 else -1) * Complex.exp (π * q.toProd.2 * Complex.I)

/-- The function `swapPhase` is an eigenfunction of frequency `1/2`: half the frequency `1` which
the roof `1` gives over every base. -/
theorem swapPhase_vadd (t : ℝ) (q : SuspensionSpace isSuspensionRoof_swap) :
    swapPhase (t +ᵥ q) =
      Complex.exp (2 * π * (1 / 2 : ℝ) * t * Complex.I) * swapPhase q := by
  have hswap (b : Bool) : (if swap.toEquiv b then 1 else -1 : ℂ) = -if b then 1 else -1 := by
    change (if (!b) then 1 else -1 : ℂ) = _
    cases b <;> simp
  have hsign (n : ℤ) (b : Bool) : (if (swap.toEquiv ^ n) b then 1 else -1 : ℂ) =
      Complex.exp (n * (π * Complex.I)) * if b then 1 else -1 := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one, hswap, ih]
      push_cast
      rw [add_mul, Complex.exp_add, one_mul, Complex.exp_pi_mul_I]
      ring
    | pred n ih =>
      have h := hswap ((swap.toEquiv ^ (-(n : ℤ) - 1)) b)
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel, ih] at h
      rw [← neg_eq_iff_eq_neg.2 h]
      push_cast
      rw [sub_mul, Complex.exp_sub, one_mul, Complex.exp_pi_mul_I]
      ring
  rw [swapPhase, swapPhase, vadd_def, toProd_proj, hsign, birkhoffSumInt_const]
  dsimp only
  rw [mul_right_comm, ← Complex.exp_add, mul_left_comm (Complex.exp _),
    ← Complex.exp_add, mul_comm]
  congr 2
  push_cast
  ring

end TauCeti.Examples.SuspensionFlow
