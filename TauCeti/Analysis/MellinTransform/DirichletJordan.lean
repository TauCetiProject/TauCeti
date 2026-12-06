/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.Analysis.LaplaceTransform.DirichletJordan
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Dirichlet–Jordan pointwise Mellin inversion

At a positive point where a Mellin-integrable function has bounded variation on a neighbourhood,
the symmetric truncations of its inverse Mellin integral converge to the mean of its one-sided
limits. The change of variables `u = -log x` reverses the side of each limit, and the damping
is handled by the bilateral Laplace inversion theorem.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-function*, Chapter III, for truncated
  inversion in the Perron setting.
* `TauCeti.mellin_eq_integral_exp_smul` identifies the Mellin and bilateral Laplace transforms.
-/

public section

open Complex Filter MeasureTheory Real Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Pointwise Mellin inversion at a jump.** If `mellin f` converges absolutely on the line
`Re s = σ` and `f` has bounded variation near `x > 0`, the symmetric truncations of the
inverse integral converge to the mean of the two one-sided limits of `f` at `x`. -/
theorem tendsto_truncated_mellinInv (σ : ℝ) {f : ℝ → E} (hf : MellinConvergent f σ)
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hvar : BoundedVariationOn f (Icc (x - δ) (x + δ))) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π)) •
      ∫ y in -T..T, (x : ℂ) ^ (-(σ + y * I)) • mellin f (σ + y * I)) atTop
      (𝓝 ((1 / 2 : ℝ) • (f.leftLim x + f.rightLim x))) := by
  let u₀ := -Real.log x
  let g := fun u : ℝ ↦ f (Real.exp (-u))
  have hgi : Integrable (fun u : ℝ ↦ Real.exp (-σ * u) • g u) := by
    simpa only [g, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Complex.coe_smul] using (mellinConvergent_iff_integrable_exp_smul f σ).mp hf
  have hexp : Continuous (fun u : ℝ ↦ Real.exp (-u)) := by fun_prop
  have hanti : StrictAnti (fun u : ℝ ↦ Real.exp (-u)) :=
    fun _ _ h ↦ Real.exp_lt_exp.mpr (neg_lt_neg h)
  have hxs : Icc (x - δ) (x + δ) ∈ 𝓝 x := by
    apply Icc_mem_nhds <;> linarith
  have hs : (fun u : ℝ ↦ Real.exp (-u)) ⁻¹' Icc (x - δ) (x + δ) ∈ 𝓝 u₀ :=
    hexp.continuousAt.preimage_mem_nhds (by simpa [u₀, Real.exp_log hx] using hxs)
  obtain ⟨R, hR, hmap⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  rw [Real.closedBall_eq_Icc] at hmap
  have hgvar : BoundedVariationOn g (Icc (u₀ - R) (u₀ + R)) :=
    hvar.comp_antitoneOn (hanti.antitone.antitoneOn _) hmap
  have hl : Tendsto (fun u : ℝ ↦ Real.exp (-u)) (𝓝[<] u₀) (𝓝[>] x) := by
    have hm : MapsTo (fun u : ℝ ↦ Real.exp (-u)) (Iio u₀) (Ioi (Real.exp (-u₀))) :=
      fun u hu ↦ mem_Ioi.mpr (hanti (mem_Iio.mp hu))
    simpa only [u₀, neg_neg, Real.exp_log hx] using
      (hexp.continuousWithinAt (x := u₀)).tendsto_nhdsWithin hm
  have hr : Tendsto (fun u : ℝ ↦ Real.exp (-u)) (𝓝[>] u₀) (𝓝[<] x) := by
    have hm : MapsTo (fun u : ℝ ↦ Real.exp (-u)) (Ioi u₀) (Iio (Real.exp (-u₀))) :=
      fun u hu ↦ mem_Iio.mpr (hanti (mem_Ioi.mp hu))
    simpa only [u₀, neg_neg, Real.exp_log hx] using
      (hexp.continuousWithinAt (x := u₀)).tendsto_nhdsWithin hm
  have hleft : g.leftLim u₀ = f.rightLim x := leftLim_eq_of_tendsto
    ((hvar.tendsto_rightLim_of_mem_nhdsGT (nhdsWithin_le_nhds hxs)).comp hl)
  have hright : g.rightLim u₀ = f.leftLim x := rightLim_eq_of_tendsto
    ((hvar.tendsto_leftLim_of_mem_nhdsLT (nhdsWithin_le_nhds hxs)).comp hr)
  have h := tendsto_truncated_bilateralLaplaceInv σ hgi hR hgvar
  rw [hleft, hright, add_comm (f.rightLim x)] at h
  refine h.congr fun T ↦ ?_
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [mellin_eq_integral_exp_smul, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
  dsimp only [g, u₀]
  congr 2
  push_cast
  ring

end TauCeti
