/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakLaplacianLp
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Data.ENNReal.Inv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2
import TauCeti.Analysis.Sobolev.GraphStep.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Strong solutions of the Navier–Stokes equations

A weak solution `u` of the Navier–Stokes equations on `(a, b)` is *strong*
(`TauCeti.IsNavierStokesStrongSolution`) if its gradient lies in `L^∞(a, b; L²)` and its
Laplacian, in the sense of distributions, lies in `L²(a, b; L²)`. On the whole space a field of
`L²` whose Laplacian lies in `L²` is a field of `H²`, so the strong solutions are the weak
solutions in `L^∞(a, b; H¹) ∩ L²(a, b; H²)`.

In dimension three Sobolev's inequality `‖u‖₆ ≤ C ‖∇u‖₂` puts a strong solution in
`L^∞(a, b; L⁶)`, and so in `L⁴(a, b; L⁶)` on the bounded interval `(a, b)`
(`TauCeti.IsNavierStokesStrongSolution.exists_memLp_four_six`). This is the Prodi–Serrin class
with `(q, r) = (4, 6)`, since `2 / 4 + 3 / 6 = 1`, so weak–strong uniqueness applies to strong
solutions in dimension three.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set TopologicalSpace SolenoidalW1p
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Strong solutions of the Navier–Stokes equations** on `(a, b)`: weak solutions whose gradient
lies in `L^∞(a, b; L²)` and whose Laplacian, in the sense of distributions, lies in
`L²(a, b; L²)`. On the whole space `{u ∈ L² : Δu ∈ L²}` is `H²`, so these are the weak solutions
in `L^∞(a, b; H¹) ∩ L²(a, b; H²)`. -/
structure IsNavierStokesStrongSolution (ν : ℝ) (f : ℝ → Lp E 2 (volume : Measure E))
    (u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) (a b : ℝ)
    (u : ℝ → SolenoidalW1p E 2 (volume : Measure E)) : Prop
    extends IsNavierStokesWeakSolution ν f u₀ a b u where
  /-- The gradient of a strong solution lies in `L^∞(a, b; L²)`. -/
  memLp_weakFDerivL_top :
    MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) ∞ (volume.restrict (Ioo a b))
  /-- The Laplacian of a strong solution lies in `L²(a, b; L²)`. -/
  exists_memLp_laplacian : ∃ L : ℝ → Lp E 2 (volume : Measure E),
    MemLp L 2 (volume.restrict (Ioo a b)) ∧ ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈ (weakLaplacianLp E E 2).graph

namespace WeakDerivStep

/-- Sobolev's inequality `‖u‖₆ ≤ C ‖∇u‖₂` for a field of `H¹(E, E)` in dimension three, in the
form of an interpolation inequality with exponent `θ = 1`. -/
private theorem eLpNorm_prev_six_le (hd : finrank ℝ E = 3)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    eLpNorm (⇑(prev _ u)) 6 volume ≤ sobolevConst (finrank ℝ E) 2 *
      ‖prev _ u‖ₑ ^ (1 - 1 : ℝ) * ‖weakFDeriv _ u‖ₑ ^ (1 : ℝ) := by
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_restrict_coe_opens_top, eLpNorm_restrict_coe_opens_top]
  have h := (hasWeakFDerivOn_base_prev _ u).eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow hd.ge
    (θ := 1) ⟨zero_le_one, le_rfl⟩ (q := 6) (by rw [hd]; norm_num)
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _)
  rwa [ENNReal.rpow_one] at h

/-- Sobolev's embedding `H¹(E, E) → L⁶(E, E)` in dimension three. -/
private def toLpSixL (hd : finrank ℝ E = 3) :
    WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
      Lp E 6 (volume : Measure E) :=
  toLpOfInterpolationL ⟨zero_le_one, le_rfl⟩ (sobolevConst (finrank ℝ E) 2)
    (eLpNorm_prev_six_le hd)

end WeakDerivStep

namespace IsNavierStokesStrongSolution

variable {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}

/-- **A strong solution in dimension three lies in the Prodi–Serrin class `(q, r) = (4, 6)`.** By
Sobolev's inequality `‖u‖₆ ≤ C ‖∇u‖₂`, a strong solution agrees almost everywhere on `(a, b)` with
a function in `L^∞(a, b; L⁶)`, which lies in `L⁴(a, b; L⁶)` because `(a, b)` is bounded. The
exponents satisfy `2 / 4 + 3 / 6 = 1`. -/
theorem exists_memLp_four_six (hd : finrank ℝ E = 3)
    (h : IsNavierStokesStrongSolution ν f u₀ a b u) :
    ∃ w : ℝ → Lp E 6 (volume : Measure E), MemLp w 4 (volume.restrict (Ioo a b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  refine ⟨fun t ↦ WeakDerivStep.toLpSixL hd (subtypeₗᵢ E 2 volume (u t)), ?_,
    .of_forall fun t ↦ ?_⟩
  · refine (h.memLp_weakFDerivL_top.of_le_mul (c := sobolevConst (finrank ℝ E) 2)
      (((WeakDerivStep.toLpSixL hd).continuous.comp
        (subtypeₗᵢ E 2 volume).continuous).comp_aestronglyMeasurable
        h.memLp.aestronglyMeasurable) (.of_forall fun t ↦ ?_)).mono_exponent le_top
    have h6 := WeakDerivStep.norm_toLpOfInterpolationL_apply_le (q := 6)
      (h := WeakDerivStep.eLpNorm_prev_six_le hd) ⟨zero_le_one, le_rfl⟩
      (subtypeₗᵢ E 2 volume (u t))
    rw [sub_self, Real.rpow_zero, mul_one, Real.rpow_one, norm_weakFDeriv_subtypeₗᵢ] at h6
    exact h6
  · rw [← coeFn_prev_subtypeₗᵢ]
    exact (WeakDerivStep.coeFn_toLpOfInterpolationL _ _).symm

end IsNavierStokesStrongSolution

end TauCeti
