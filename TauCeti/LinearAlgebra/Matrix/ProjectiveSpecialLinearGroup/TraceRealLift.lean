/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.TraceSq

/-!
# Real lifts of squared trace in `[0, 4)`

An element `g` of `PSL(2, ℂ)` has a lift `A : SL(2, ℂ)` with real trace in `(-2, 2)` exactly when
its squared trace `traceSq g` is a real number in `[0, 4)`. This identifies the noncentral elliptic
trace range directly in terms of `traceSq`, without introducing a separate element
classification.

## Main result

* `TauCeti.exists_lift_trace_eq_ofReal_Ioo_iff_traceSq_Ico`: a lift with real trace in `(-2, 2)`
  exists exactly when `traceSq g` lies in the real interval `[0, 4)`.
-/

public section

noncomputable section

open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- If the square of a complex number is a nonnegative real number, then the number is real. -/
private lemma eq_ofReal_of_mul_self_eq_ofReal {z : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : z * z = (s : ℂ)) : z = (z.re : ℂ) ∧ z.re ^ 2 = s := by
  have hre : z.re * z.re - z.im * z.im = s := by
    have h' := congrArg Complex.re h
    simpa [Complex.mul_re] using h'
  have him : z.re * z.im = 0 := by
    have h' := congrArg Complex.im h
    have h'' : z.re * z.im + z.im * z.re = 0 := by
      simpa [Complex.mul_im] using h'
    nlinarith
  have hz_im : z.im = 0 := by
    rcases mul_eq_zero.mp him with hre0 | him0
    · have hre' := hre
      rw [hre0] at hre'
      have hsq : z.im * z.im = 0 := by
        nlinarith [mul_self_nonneg z.im, hs]
      exact mul_self_eq_zero.mp hsq
    · exact him0
  refine ⟨Complex.ext rfl (by simp [hz_im]), ?_⟩
  nlinarith [hre, hz_im]

/-- An element of `PSL(2, ℂ)` has a lift to `SL(2, ℂ)` with real trace in `(-2, 2)` exactly when
its squared trace is a real number in `[0, 4)`. -/
theorem exists_lift_trace_eq_ofReal_Ioo_iff_traceSq_Ico {g : PSL(2, ℂ)} :
    (∃ A : SL(2, ℂ), (A : PSL(2, ℂ)) = g ∧
      ∃ r : ℝ, (A : Matrix (Fin 2) (Fin 2) ℂ).trace = (r : ℂ) ∧ -2 < r ∧ r < 2) ↔
    ∃ r : ℝ, 0 ≤ r ∧ r < 4 ∧ traceSq g = (r : ℂ) := by
  constructor
  · rintro ⟨A, rfl, r, htr, hlo, hhi⟩
    refine ⟨r ^ 2, by nlinarith, by nlinarith, ?_⟩
    rw [traceSq_mk, htr]
    push_cast
    ring
  · induction g using QuotientGroup.induction_on with | H A =>
    rintro ⟨s, hs0, hs4, htr⟩
    rw [traceSq_mk] at htr
    set z : ℂ := (A : Matrix (Fin 2) (Fin 2) ℂ).trace with hz
    have htr' : z * z = (s : ℂ) := by simpa [sq] using htr
    obtain ⟨hzreal, hzsq⟩ := eq_ofReal_of_mul_self_eq_ofReal hs0 htr'
    have hlt : z.re ^ 2 < 4 := by rw [hzsq]; exact hs4
    have habs : |z.re| < 2 := by
      have h2 : |z.re| ^ 2 < 2 ^ 2 := by
        rw [sq_abs]
        norm_num
        exact hlt
      nlinarith [abs_nonneg z.re]
    refine ⟨A, rfl, z.re, ?_, (abs_lt.mp habs).1, (abs_lt.mp habs).2⟩
    simpa [hz] using hzreal

end Matrix.ProjectiveSpecialLinearGroup

end

end
