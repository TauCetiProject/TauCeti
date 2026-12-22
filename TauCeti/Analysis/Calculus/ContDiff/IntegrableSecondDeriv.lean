/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
public import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension

/-!
# `C¹` regularity up to the endpoints from an integrable second derivative

Let `f` be continuous on `[a, b]` and twice differentiable in `(a, b)`, with values in a real
Banach space. If the second derivative of `f` is interval integrable on `[a, b]`, then the
first derivative is a primitive of an integrable function in `(a, b)`, so it extends
continuously to `[a, b]`. Hence
`f` is `C¹` on the closed interval, and it is the restriction of a `C¹` function on `ℝ`. The
second derivative may be unbounded near the endpoints.

## Main results

* `ContinuousOn.contDiffOn_one_Icc_of_intervalIntegrable_deriv_deriv`: `f` is `C¹` on `[a, b]`.
* `ContinuousOn.exists_contDiff_one_eqOn_Icc_of_intervalIntegrable_deriv_deriv`: `f` agrees on
  `[a, b]` with a `C¹` function on `ℝ`.
-/

public section

open Set MeasureTheory

namespace ContinuousOn

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {a b : ℝ} {f : ℝ → F}

/-- A function continuous on `[a, b]` and twice differentiable in `(a, b)` whose second
derivative is interval integrable is `C¹` on `[a, b]`. -/
theorem contDiffOn_one_Icc_of_intervalIntegrable_deriv_deriv
    (hc : ContinuousOn f (Icc a b)) (hf : DifferentiableOn ℝ f (Ioo a b))
    (hd : DifferentiableOn ℝ (deriv f) (Ioo a b))
    (hi : IntervalIntegrable (deriv (deriv f)) volume a b) : ContDiffOn ℝ 1 f (Icc a b) := by
  rcases lt_or_ge a b with hab | hba
  swap
  · exact mod_cast TauCeti.contDiffOn_Icc_of_continuous_jet (n := 1) (J := fun _ ↦ f)
      (eqOn_refl _ _) (fun _ _ ↦ hc)
      (fun _ _ x hx ↦ absurd hx (by simp [Ioo_eq_empty (not_lt.2 hba)]))
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set V : ℝ → F := fun t ↦ deriv f ((a + b) / 2) + ∫ s in ((a + b) / 2)..t, deriv (deriv f) s
    with hVdef
  have hV : ContinuousOn V (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hi
      (uIcc_of_le hab.le ▸ Ioo_subset_Icc_self hm)
    rw [uIcc_of_le hab.le] at h
    exact continuousOn_const.add h
  have hVeq : ∀ t ∈ Ioo a b, V t = deriv f t := by
    intro t ht
    have hsub : uIcc ((a + b) / 2) t ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hm ht
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := deriv f)
      (f' := deriv (deriv f)) (a := (a + b) / 2) (b := t)
      (fun s hs ↦ (hd.differentiableAt (isOpen_Ioo.mem_nhds (hsub hs))).hasDerivAt)
      (hi.mono_set (by
        rw [uIcc_of_le hab.le]
        exact hsub.trans Ioo_subset_Icc_self))
    rw [hVdef]
    simp only [hFTC, add_sub_cancel]
  have hfd : ∀ x ∈ Ioo a b, HasDerivAt f (V x) x := by
    intro x hx
    rw [hVeq x hx]
    exact (hf.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  refine mod_cast TauCeti.contDiffOn_Icc_of_continuous_jet (n := 1)
    (J := fun j ↦ if j = 0 then f else V) (by simpa using eqOn_refl _ _) ?_ ?_
  · rintro (_ | j) _
    · simpa using hc
    · simpa using hV
  · intro j hj x hx
    obtain rfl : j = 0 := by omega
    simpa using hfd x hx

/-- A function continuous on `[a, b]` and twice differentiable in `(a, b)` whose second
derivative is interval integrable agrees on `[a, b]` with a `C¹` function on the line. -/
theorem exists_contDiff_one_eqOn_Icc_of_intervalIntegrable_deriv_deriv
    (hc : ContinuousOn f (Icc a b)) (hf : DifferentiableOn ℝ f (Ioo a b))
    (hd : DifferentiableOn ℝ (deriv f) (Ioo a b))
    (hi : IntervalIntegrable (deriv (deriv f)) volume a b) :
    ∃ g : ℝ → F, ContDiff ℝ 1 g ∧ EqOn g f (Icc a b) :=
  mod_cast TauCeti.exists_contDiff_extension_Icc (n := 1) f
    (mod_cast hc.contDiffOn_one_Icc_of_intervalIntegrable_deriv_deriv hf hd hi)

end ContinuousOn
