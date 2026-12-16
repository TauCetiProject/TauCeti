/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Common-partition L¹ norm formulas

The L¹ norm of a linear combination of finitely many integrable simple functions is the
weighted sum of its absolute values on their common finite partition. The weights are the
masses of the cells. This realizes the norm of their span as a finite weighted ℓ¹ norm,
including for measures that are not σ-finite.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Lp.simpleFunc

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]

/-- The L¹ norm of a linear combination of simple functions is the weighted sum of its
absolute values on the cells of their common finite partition. Infinite-mass cells have
zero values for every integrable member of the family. -/
theorem norm_sum_smul_eq_sum_pi (f : ι → Lp.simpleFunc ℝ 1 μ) (a : ι → ℝ) :
    ‖∑ i, a i • (f i : Lp ℝ 1 μ)‖ =
      ∑ z ∈ (SimpleFunc.pi (fun i ↦ toSimpleFunc (f i))).range,
        μ.real (SimpleFunc.pi (fun i ↦ toSimpleFunc (f i)) ⁻¹' {z}) *
          ‖∑ i, a i * z i‖ := by
  classical
  let F := SimpleFunc.pi (fun i ↦ toSimpleFunc (f i))
  have hF : Integrable F μ := integrable_pi_iff.2 fun i ↦ by
    simpa only [F, SimpleFunc.pi_apply] using L1.SimpleFunc.integrable (f i)
  have hrep : (fun ω ↦ ∑ i, a i * F ω i) =ᵐ[μ]
      ⇑(∑ i, a i • (f i : Lp ℝ 1 μ)) := by
    have hi : ∀ᵐ ω ∂μ, ∀ i, toSimpleFunc (f i) ω = (f i : Lp ℝ 1 μ) ω :=
      ae_all_iff.2 fun i ↦ toSimpleFunc_eq_toFun (f i)
    filter_upwards [hi, Lp.coeFn_finsetSum Finset.univ (fun i ↦ a i • (f i : Lp ℝ 1 μ)),
      ae_all_iff.2 (fun i ↦ Lp.coeFn_smul (a i) (f i : Lp ℝ 1 μ))] with ω hi hs ha
    simp only [hs, Finset.sum_apply, ha, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [F, hi i]
  have hint : Integrable (fun ω ↦ ‖∑ i, a i * F ω i‖) μ :=
    (memLp_one_iff_integrable.1
      (Lp.memLp (∑ i, a i • (f i : Lp ℝ 1 μ)))).norm.congr (hrep.fun_comp norm).symm
  have hn : ‖∑ i, a i • (f i : Lp ℝ 1 μ)‖ = ∫ ω, ‖∑ i, a i * F ω i‖ ∂μ := by
    exact (L1.norm_eq_integral_norm _).trans
      (integral_congr_ae (hrep.fun_comp norm).symm)
  let g : (ι → ℝ) → ℝ := fun z ↦ ‖∑ i, a i * z i‖
  have hm : Integrable (F.map g) μ := by
    simpa only [SimpleFunc.coe_map, Function.comp_def, g] using hint
  rw [hn]
  calc
    ∫ ω, ‖∑ i, a i * F ω i‖ ∂μ = ∫ ω, F.map g ω ∂μ := by
      simp only [SimpleFunc.map_apply, g]
    _ = (F.map g).integral μ := (SimpleFunc.integral_eq_integral _ hm).symm
    _ = _ := F.map_integral g hF (by simp [g])

end MeasureTheory.Lp.simpleFunc

