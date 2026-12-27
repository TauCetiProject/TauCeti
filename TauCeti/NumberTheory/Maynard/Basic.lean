/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import TauCeti.Analysis.Convex.CoordinateSimplex

/-!
# Maynard's variational problem on the unit cube

We use the square-integrable version of Maynard's admissible class. The simplex in
the support condition is `TauCeti.coordinateSimplex (Fin k)`. Averaging in one
coordinate gives `maynardJ` after taking the squared norm. The unused coordinate
of the outer integral can be removed, and relabelling the coordinates relabels
the functionals.

## References

* James Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015),
  Section 4, Propositions 4.1 and 4.2.
-/

@[expose] public noncomputable section

namespace TauCeti.SieveMaynard

open MeasureTheory Set

/-- Integral of the square over the unit cube. -/
def maynardI (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t in Icc (0 : Fin k → ℝ) 1, F t ^ 2

/-- Squared norm of the integral in the `m`-th coordinate. -/
def maynardJ (k : ℕ) (m : Fin k) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t in Icc (0 : Fin k → ℝ) 1, (∫ s in (0 : ℝ)..1, F (Function.update t m s)) ^ 2

/-- Maynard's class of test functions, with square integrability on the cube. -/
def IsMaynardAdmissible (k : ℕ) (F : (Fin k → ℝ) → ℝ) : Prop :=
  (∀ t, t ∉ coordinateSimplex (Fin k) → F t = 0) ∧
    MemLp F 2 (volume.restrict (Icc (0 : Fin k → ℝ) 1)) ∧
    maynardI k F ≠ 0 ∧ ∀ m, maynardJ k m F ≠ 0

/-- Sum of the coordinate functionals divided by the squared norm. -/
def maynardRatio (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  (∑ m, maynardJ k m F) / maynardI k F

/-- Maynard's variational quantity, the supremum over admissible test functions. -/
def maynardM (k : ℕ) : ℝ :=
  sSup {r | ∃ F, IsMaynardAdmissible k F ∧ r = maynardRatio k F}

variable {k : ℕ}

/-- The spare integration variable in the definition of `maynardJ` integrates out. -/
theorem maynardJ_eq_integral_insertNth (m : Fin (k + 1)) (F : (Fin (k + 1) → ℝ) → ℝ) :
    maynardJ (k + 1) m F =
      ∫ t in Icc (0 : Fin k → ℝ) 1, (∫ s in (0 : ℝ)..1, F (m.insertNth s t)) ^ 2 := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  unfold maynardJ
  simp only [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, Pi.zero_apply, Pi.one_apply]
  rw [← (measurePreserving_piFinSuccAbove (fun _ ↦ μ) m).symm.integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.update_insertNth]
  rw [integral_fun_snd (fun t ↦ (∫ s in (0 : ℝ)..1, F (m.insertNth s t)) ^ 2),
    probReal_univ, one_smul]

/-- Relabelling the variables sends the fibre at `e m` to the fibre at `m`. -/
theorem maynardJ_comp_perm (e : Equiv.Perm (Fin k)) (m : Fin k) (F : (Fin k → ℝ) → ℝ) :
    maynardJ k (e m) (fun t ↦ F (t ∘ e)) = maynardJ k m F := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  unfold maynardJ
  simp only [Function.update_comp_equiv, Equiv.symm_apply_apply, ← pi_univ_Icc, volume_pi,
    Measure.restrict_pi_pi, Pi.zero_apply, Pi.one_apply]
  exact (measurePreserving_piCongrLeft (fun _ ↦ μ) e).symm.integral_comp'
    (fun t ↦ (∫ s in (0 : ℝ)..1, F (Function.update t m s)) ^ 2)

/-- All coordinate functionals agree on a symmetric test function. -/
theorem maynardJ_eq_of_symmetric {F : (Fin k → ℝ) → ℝ}
    (hF : ∀ (e : Equiv.Perm (Fin k)) t, F (t ∘ e) = F t) (i j : Fin k) :
    maynardJ k i F = maynardJ k j F := by
  simpa only [Equiv.swap_apply_left, hF] using maynardJ_comp_perm (Equiv.swap j i) j F

/-- The normalizing functional is quadratic under rescaling. -/
theorem maynardI_const_mul (c : ℝ) (F : (Fin k → ℝ) → ℝ) :
    maynardI k (fun t ↦ c * F t) = c ^ 2 * maynardI k F := by
  simp only [maynardI, mul_pow, integral_const_mul]

/-- Each coordinate functional is quadratic under rescaling. -/
theorem maynardJ_const_mul (m : Fin k) (c : ℝ) (F : (Fin k → ℝ) → ℝ) :
    maynardJ k m (fun t ↦ c * F t) = c ^ 2 * maynardJ k m F := by
  simp only [maynardJ, intervalIntegral.integral_const_mul, mul_pow, integral_const_mul]

/-- The variational ratio is unchanged by nonzero rescaling. -/
theorem maynardRatio_const_mul {c : ℝ} (hc : c ≠ 0) (F : (Fin k → ℝ) → ℝ) :
    maynardRatio k (fun t ↦ c * F t) = maynardRatio k F := by
  simp only [maynardRatio, maynardJ_const_mul, maynardI_const_mul, ← Finset.mul_sum,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

end TauCeti.SieveMaynard
