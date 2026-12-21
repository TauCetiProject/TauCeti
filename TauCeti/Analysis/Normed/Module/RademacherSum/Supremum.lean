/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
public import TauCeti.Analysis.Normed.Lp.PiLp.Matrix

/-!
# Rademacher moments of finite supremum products

The moment of a random sum in a finite supremum product is bounded by the counting
ℓᵖ norm of the coordinate moments. Thus a common scalar moment estimate costs only
the number of coordinates raised to the reciprocal moment. This is useful for
logarithmic type estimates, where the moment is chosen to grow with the dimension.
-/

public noncomputable section

open scoped ENNReal

namespace TauCeti

variable {ι κ E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [SeminormedAddCommGroup E]

/-- The Rademacher moment in a finite supremum product is at most the counting
ℓᵖ norm of the coordinate moments. -/
theorem rademacherMoment_pi_le_norm_toLp {p : ℝ} (hp : 1 ≤ p) (x : ι → κ → E) :
    rademacherMoment p x ≤
      ‖WithLp.toLp (.ofReal p) (fun j ↦ rademacherMoment p (fun i ↦ x i j))‖ := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [rademacherMoment_eq_mul_norm_toLp hp₀]
  calc
    _ ≤ (2 ^ Fintype.card ι : ℝ) ^ (-(1 / p)) *
        ‖WithLp.toLp (.ofReal p) (fun j ↦
          WithLp.toLp (.ofReal p) (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i j))‖ := by
      simpa only [Finset.sum_apply, Pi.smul_apply] using mul_le_mul_of_nonneg_left
        (PiLp.norm_toLp_pi_le_norm_toLp_flip (p := .ofReal p)
          (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i)) (by positivity)
    _ = _ := by
      simp_rw [rademacherMoment_eq_mul_norm_toLp hp₀]
      let a := (2 ^ Fintype.card ι : ℝ) ^ (-(1 / p))
      have hn := norm_smul a (WithLp.toLp (.ofReal p) (fun j ↦
        ‖WithLp.toLp (.ofReal p) (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i j)‖))
      have ha : 0 ≤ a := by positivity
      rw [Real.norm_of_nonneg ha] at hn
      have hc := PiLp.norm_norm (WithLp.toLp (.ofReal p) (fun j ↦
        WithLp.toLp (.ofReal p) (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i j)))
      rw [hc] at hn
      simpa only [a, ← WithLp.toLp_smul, Pi.smul_def, smul_eq_mul] using hn.symm

end TauCeti
