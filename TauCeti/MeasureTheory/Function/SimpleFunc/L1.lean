/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Common-partition L¹ norm formulas

The L¹ norm of a linear combination of finitely many integrable simple functions is the
weighted sum of its norms on their common finite partition. The weights are `μ.real` of the
cells. Infinite-mass cells contribute zero, since integrability forces every member of the
family to vanish there. This realizes the norm of their span as a finite weighted ℓ¹ norm,
including for measures that are not σ-finite.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω ι E 𝕜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
  [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- The L¹ norm of a linear combination of simple functions is the weighted sum of its
norms on the cells of their common finite partition. Infinite-mass cells have zero values
for every integrable member of the family. -/
theorem norm_sum_smul_eq_sum_simpleFuncPi_range (f : ι → Lp.simpleFunc E 1 μ) (a : ι → 𝕜) :
    ‖∑ i, a i • (f i : Lp E 1 μ)‖ =
      ∑ z ∈ (SimpleFunc.pi (fun i ↦ Lp.simpleFunc.toSimpleFunc (f i))).range,
        μ.real (SimpleFunc.pi (fun i ↦ Lp.simpleFunc.toSimpleFunc (f i)) ⁻¹' {z}) *
          ‖∑ i, a i • z i‖ := by
  classical
  let F := SimpleFunc.pi (fun i ↦ Lp.simpleFunc.toSimpleFunc (f i))
  have hF : Integrable F μ := integrable_pi_iff.2 fun i ↦ by
    simpa only [F, SimpleFunc.pi_apply] using L1.SimpleFunc.integrable (f i)
  have hrep : ⇑(∑ i, a i • (f i : Lp E 1 μ)) =ᵐ[μ]
      (fun ω ↦ ∑ i, a i • F ω i) := by
    have hclass (i) : (Lp.simpleFunc.memLp (f i)).toLp
        (Lp.simpleFunc.toSimpleFunc (f i)) = (f i : Lp E 1 μ) :=
      (Lp.simpleFunc.toLp_eq_toLp _ _).symm.trans
        (congrArg Subtype.val (Lp.simpleFunc.toLp_toSimpleFunc (f i)))
    simpa only [hclass, F, SimpleFunc.pi_apply] using
      (Lp.coeFn_finsetSum_smul_toLp (s := Finset.univ) (fun i ↦ Lp.simpleFunc.memLp (f i)) a)
  let g : (ι → E) → ℝ := fun z ↦ ‖∑ i, a i • z i‖
  have hg : g 0 = 0 := by simp [g]
  have hm : Integrable (F.map g) μ :=
    ((SimpleFunc.integrable_iff_finMeasSupp.mp hF).map hg).integrable
  calc
    ‖∑ i, a i • (f i : Lp E 1 μ)‖ = ∫ ω, ‖∑ i, a i • F ω i‖ ∂μ :=
      (L1.norm_eq_integral_norm _).trans (integral_congr_ae (hrep.fun_comp norm))
    _ = ∫ ω, F.map g ω ∂μ := by simp only [SimpleFunc.map_apply, g]
    _ = (F.map g).integral μ := (SimpleFunc.integral_eq_integral _ hm).symm
    _ = _ := by simpa only [smul_eq_mul] using F.map_integral g hF hg

end TauCeti
