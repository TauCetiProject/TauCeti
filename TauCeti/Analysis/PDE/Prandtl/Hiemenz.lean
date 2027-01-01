/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Planar.Hiemenz
public import TauCeti.Analysis.PDE.Prandtl.Stationary
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Hiemenz flow as a classical Prandtl solution

For the Falkner–Skan parameter one, the similarity variable is the height itself.
Restricting the velocity to the vertical line at streamwise coordinate one recovers
both the profile and its derivative, so the interior equations determine the required
profile regularity. Wall and far-field data are separate conditions.
-/

public section

open Set

namespace TauCeti

/-- A classical Hiemenz flow has a three times continuously differentiable profile
at every positive height. -/
theorem IsStationaryPrandtlSolution.contDiffOn_hiemenz {f : ℝ → ℝ}
    {ν : ℝ} {dpE : ℝ → ℝ}
    (h : IsStationaryPrandtlSolution ν dpE (Ioi 0 ×ˢ Ioi 0)
      (fun z ↦ (z.1 * deriv f z.2, -f z.2))) :
    ContDiffOn ℝ 3 f (Ioi 0) := by
  have hm : MapsTo (Prod.mk (1 : ℝ)) (Ioi (0 : ℝ)) (Ioi 0 ×ˢ Ioi 0) :=
    fun _ hy ↦ ⟨zero_lt_one, hy⟩
  have hw := h.contDiffOn.comp (show ContDiffOn ℝ 1 (Prod.mk (1 : ℝ)) (Ioi (0 : ℝ))
    from by fun_prop) hm
  have hf : ContDiffOn ℝ 1 f (Ioi 0) := by
    simpa only [Function.comp_def, neg_neg] using hw.snd.neg
  have hd : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := by
    simpa only [Function.comp_def, one_mul] using hw.fst
  have hdd : DifferentiableOn ℝ (deriv (deriv f)) (Ioi 0) := by
    intro y hy
    simpa only [one_mul] using (h.differentiableAt_deriv _ (hm hy)).differentiableWithinAt
  have hc : ContinuousOn (deriv (deriv (deriv f))) (Ioi 0) := by
    simpa only [Function.comp_def, one_mul] using
      h.continuousOn_deriv_deriv.comp (by fun_prop) hm
  exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 2) isOpen_Ioi).2
    ⟨hf.differentiableOn one_ne_zero, by simp,
      (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).2
        ⟨hd.differentiableOn one_ne_zero, by simp,
          (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).2
            ⟨hdd, by simp, contDiffOn_zero.mpr hc⟩⟩⟩

/-- With unit viscosity and outer velocity equal to the streamwise coordinate, the
Hiemenz field solves the stationary Prandtl system in the positive quadrant exactly
for interior C³ profiles satisfying the Falkner–Skan equation at parameter one. -/
theorem isStationaryPrandtlSolution_hiemenz_iff (f : ℝ → ℝ) :
    IsStationaryPrandtlSolution 1 (fun x ↦ -x) (Ioi 0 ×ˢ Ioi 0)
      (fun z ↦ (z.1 * deriv f z.2, -f z.2)) ↔
    ContDiffOn ℝ 3 f (Ioi 0) ∧
      ∀ y, 0 < y → iteratedDeriv 3 f y + f y * iteratedDeriv 2 f y + 1 - deriv f y ^ 2 = 0 := by
  constructor
  · intro h
    refine ⟨h.contDiffOn_hiemenz, fun y hy ↦ (hiemenz_momentum_iff f y).mp ?_⟩
    intro x hx
    simpa only [one_mul, neg_neg] using h.momentum (x, y) ⟨hx, hy⟩
  · rintro ⟨hf, he⟩
    have hd : ContDiffOn ℝ 2 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hdd : ContDiffOn ℝ 1 (deriv (deriv f)) (Ioi 0) :=
      hd.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hm : MapsTo Prod.snd (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (Ioi 0) := fun _ hz ↦ hz.2
    refine ⟨isOpen_Ioi.prod isOpen_Ioi, ?_, fun z hz ↦ ?_, ?_, fun z hz ↦ ?_,
      fun z _ ↦ (hiemenz_residuals f z.1 z.2).1⟩
    · exact (contDiffOn_fst.mul ((hd.of_le one_le_two).comp contDiffOn_snd hm)).prodMk
        ((hf.of_le (m := 1) (by norm_num)).comp contDiffOn_snd hm).neg
    · simp only [deriv_const_mul_field']
      exact ((hdd.contDiffAt (isOpen_Ioi.mem_nhds hz.2)).differentiableAt one_ne_zero).const_mul _
    · simp only [deriv_const_mul_field']
      exact continuousOn_fst.mul
        ((hdd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp continuousOn_snd hm)
    · simpa only [one_mul, neg_neg] using (hiemenz_momentum_iff f z.2).mpr (he _ hz.2) z.1 hz.1

end TauCeti
