/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Common-partition Lᵖ norm formulas

The `p`-th power of the Lᵖ norm of a linear combination of finitely many simple functions
is the weighted sum of the `p`-th powers of its values on their common finite partition.
The weights are the masses of the cells. This realizes the norm of their span as a finite
weighted ℓᵖ norm, including for measures that are not σ-finite and for vector-valued functions.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Lp.simpleFunc

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞}

/-- The `p`-th power of a finite-exponent Lᵖ norm is the weighted sum of the powers of the
values on the common partition. Infinite-mass cells have zero values for each member. -/
theorem norm_sum_smul_rpow_eq_sum_pi (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (f : ι → Lp.simpleFunc E p μ) (a : ι → 𝕜) :
    ‖∑ i, a i • (f i : Lp E p μ)‖ ^ p.toReal =
      ∑ z ∈ (SimpleFunc.pi (fun i ↦ toSimpleFunc (f i))).range,
        μ.real (SimpleFunc.pi (fun i ↦ toSimpleFunc (f i)) ⁻¹' {z}) *
          ‖∑ i, a i • z i‖ ^ p.toReal := by
  classical
  let F := SimpleFunc.pi (fun i ↦ toSimpleFunc (f i))
  have hF : Integrable F μ := integrable_pi_iff.2 fun i ↦ by
    simpa only [F, SimpleFunc.pi_apply] using
      (SimpleFunc.memLp_iff_integrable hp).mp (Lp.simpleFunc.memLp (f i))
  have hrep : (fun ω ↦ ∑ i, a i • F ω i) =ᵐ[μ]
      ⇑(∑ i, a i • (f i : Lp E p μ)) := by
    have hi : ∀ᵐ ω ∂μ, ∀ i, toSimpleFunc (f i) ω = (f i : Lp E p μ) ω :=
      ae_all_iff.2 fun i ↦ toSimpleFunc_eq_toFun (f i)
    filter_upwards [hi, Lp.coeFn_finsetSum Finset.univ (fun i ↦ a i • (f i : Lp E p μ)),
      ae_all_iff.2 (fun i ↦ Lp.coeFn_smul (a i) (f i : Lp E p μ))] with ω hi hs ha
    simp only [hs, Finset.sum_apply, ha, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [F, hi i]
  let g : (ι → E) → ℝ := fun z ↦ ‖∑ i, a i • z i‖ ^ p.toReal
  have hrep' := hrep.fun_comp (fun x : E ↦ ‖x‖ ^ p.toReal)
  dsimp only [Function.comp_def] at hrep'
  have hint : Integrable (fun ω ↦ g (F ω)) μ :=
    ((Lp.memLp (∑ i, a i • (f i : Lp E p μ))).integrable_norm_rpow hp0 hp).congr hrep'.symm
  have hm : Integrable (F.map g) μ := by
    simpa only [SimpleFunc.coe_map, Function.comp_def, g] using hint
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
  rw [← integral_congr_ae hrep']
  calc
    ∫ ω, ‖∑ i, a i • F ω i‖ ^ p.toReal ∂μ = ∫ ω, F.map g ω ∂μ := by
      simp only [SimpleFunc.map_apply, g]
    _ = (F.map g).integral μ := (SimpleFunc.integral_eq_integral _ hm).symm
    _ = _ := by
      simpa only [smul_eq_mul] using F.map_integral g hF
        (by simp [g, Real.zero_rpow (ENNReal.toReal_pos hp0 hp).ne'])

end MeasureTheory.Lp.simpleFunc

