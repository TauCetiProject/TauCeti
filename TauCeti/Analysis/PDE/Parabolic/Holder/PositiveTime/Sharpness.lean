/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.CauchyPotential
public import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Holder.Trigonometric

/-!
# The weight of the positive-time Schauder estimate is sharp

The positive-time Schauder estimate
(`TauCeti.ParabolicC2HolderSpace.exists_rpow_mul_norm_restrictL_le_euclideanParabolicOperatorL`)
says that for `0 < δ < T` the restriction of `u` to `ℝⁿ × [δ, T]` satisfies

`δ^(1 + α/2) ‖u‖_{2+α,par;[δ,T]} ≤ C (‖P u‖_{α,par} + sup |u(·, 0)|)`.

This file shows that the exponent `1 + α/2` of the weight cannot be lowered, already for the heat
equation. The witnesses are the plane waves `u(x, t) = exp (-t ‖ξ‖²) cos ⟪ξ, x⟫`, which solve the
heat equation with initial values bounded by `1`. Their time derivative
`∂ₜu = -‖ξ‖² exp (-t ‖ξ‖²) cos ⟪ξ, x⟫` changes by `2 ‖ξ‖² exp (-a ‖ξ‖²)` at time `a` over the
spatial distance `π / ‖ξ‖`, half a period, so on every slab `E × [a, b]`

`2 exp (-a ‖ξ‖²) ‖ξ‖^(2 + α) ≤ π^α ‖u‖_{2+α,par;[a,b]}`

(`TauCeti.ParabolicC2HolderSpace.le_pi_rpow_mul_norm_of_coe_eq_exp_neg_mul_cos_inner`).
At the frequency `‖ξ‖² = 1 / δ` the right weight therefore leaves a quantity bounded below
independently of `δ`: on a nontrivial space, for every `0 < δ < T` there is a datum `g` bounded by
`1` whose heat flow satisfies `δ^(1 + α/2) ‖u‖_{2+α,par;[δ,T]} ≥ 2 / (e π^α)`
(`TauCeti.ParabolicC2HolderSpace.exists_le_rpow_mul_norm_restrictL_heatCauchyPotentialL`).
Consequently, for every `γ < 1 + α/2` no constant `C` gives
`δ^γ ‖u‖_{2+α,par;[δ,T]} ≤ C (‖P u‖_{α,par} + sup |u(·, 0)|)` for the heat operator `P` on `ℝⁿ`,
`n ≥ 1`; this is
`TauCeti.ParabolicC2HolderSpace.not_exists_rpow_mul_norm_restrictL_le_euclideanParabolicOperatorL`.

For a Lipschitz datum the same weight leaves the factor `√δ`
(`TauCeti.exists_le_rpow_mul_norm_parabolicC2HolderSpace_heatCauchyPotential_min_norm_one`); the
plane waves show that for merely bounded data nothing is left over.

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser,
  1995, Chapter 5 (Hölder estimates with weights in time near `t = 0`).
* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Chapter 3.
-/

public section

noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Real Set Filter Topology ParabolicSpaceTime
open scoped NNReal RealInnerProductSpace

section PlaneWave

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : ℝ}
  {hab : a < b} {ξ : E}

/-- **The time derivative of a plane wave.** If an element `v` of `C_b^{2+α,1+α/2}(E × [a, b])` is
the plane wave `exp (-t ‖ξ‖²) cos ⟪ξ, x⟫`, then its time derivative field is
`-‖ξ‖² exp (-t ‖ξ‖²) cos ⟪ξ, x⟫`, also at the endpoints of the slab. -/
theorem timeDerivL_slabMk_of_coe_eq_exp_neg_mul_cos_inner (v : ParabolicC2HolderSpace α E ℝ hab)
    (hv : ∀ p, v p = exp (-((p : ParabolicSpaceTime E).time * ‖ξ‖ ^ 2)) *
      cos ⟪ξ, (p : ParabolicSpaceTime E).space⟫) (x : E) (t : Icc a b) :
    timeDerivL v (slabMk x t) = -‖ξ‖ ^ 2 * (exp (-(t * ‖ξ‖ ^ 2)) * cos ⟪ξ, x⟫) := by
  -- On `[a, b]` the time slice through `x` is `s ↦ exp (-s ‖ξ‖²) cos ⟪ξ, x⟫`.
  have h₁ : HasDerivAt (fun s : ℝ ↦ -(s * ‖ξ‖ ^ 2)) (-(1 * ‖ξ‖ ^ 2)) t :=
    ((hasDerivAt_id' (t : ℝ)).mul_const _).neg
  have hd : HasDerivWithinAt (fun s : ℝ ↦ exp (-(s * ‖ξ‖ ^ 2)) * cos ⟪ξ, x⟫)
      (-‖ξ‖ ^ 2 * (exp (-(t * ‖ξ‖ ^ 2)) * cos ⟪ξ, x⟫)) (Icc a b) t := by
    convert (h₁.exp.mul_const (cos ⟪ξ, x⟫)).hasDerivWithinAt using 1
    ring
  have hslice : EqOn (timeExtension hab.le v x)
      (fun s : ℝ ↦ exp (-(s * ‖ξ‖ ^ 2)) * cos ⟪ξ, x⟫) (Icc a b) := fun s hs ↦ by
    refine (timeExtension_of_mem hab.le _ x ⟨s, hs⟩).trans ?_
    rw [hv, time_slabMk, space_slabMk]
  exact (uniqueDiffOn_Icc hab t t.property).eq_deriv _ (v.hasTimeDerivWithinAt x t)
    (hd.congr hslice (hslice t.property))

/-- **The norm of a plane wave on a slab.** An element `v` of `C_b^{2+α,1+α/2}(E × [a, b])` that is
the plane wave `exp (-t ‖ξ‖²) cos ⟪ξ, x⟫` has norm
`‖v‖ ≥ 2 π^(-α) exp (-a ‖ξ‖²) ‖ξ‖^(2 + α)`: at time `a` its time derivative changes by
`2 ‖ξ‖² exp (-a ‖ξ‖²)` over the spatial distance `π / ‖ξ‖`. -/
theorem le_pi_rpow_mul_norm_of_coe_eq_exp_neg_mul_cos_inner (v : ParabolicC2HolderSpace α E ℝ hab)
    (hv : ∀ p, v p = exp (-((p : ParabolicSpaceTime E).time * ‖ξ‖ ^ 2)) *
      cos ⟪ξ, (p : ParabolicSpaceTime E).space⟫) :
    2 * exp (-(a * ‖ξ‖ ^ 2)) * ‖ξ‖ ^ (2 + (α : ℝ)) ≤ π ^ (α : ℝ) * ‖v‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [norm_zero, zero_rpow (by positivity), mul_zero]
    positivity
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set t : Icc a b := ⟨a, left_mem_Icc.2 hab.le⟩
  -- The two points `0` and `y = (π / ‖ξ‖²) ξ` are half a period apart along `ξ`.
  set y : E := (π / ‖ξ‖ ^ 2) • ξ
  have hy : ⟪ξ, y⟫ = π := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hdist : dist (0 : E) y = π / ‖ξ‖ := by
    rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hH := ((timeDerivL v).holderWith_slabMk t).dist_le 0 y
  rw [timeDerivL_slabMk_of_coe_eq_exp_neg_mul_cos_inner v hv,
    timeDerivL_slabMk_of_coe_eq_exp_neg_mul_cos_inner v hv, inner_zero_right, hy, cos_zero,
    cos_pi, hdist, coe_nnNorm, Real.dist_eq] at hH
  -- `hH` reads `2 ‖ξ‖² exp (-a ‖ξ‖²) ≤ ‖∂ₜv‖ (π / ‖ξ‖)^α`.
  have habs : |-‖ξ‖ ^ 2 * (exp (-(a * ‖ξ‖ ^ 2)) * 1) - -‖ξ‖ ^ 2 * (exp (-(a * ‖ξ‖ ^ 2)) * -1)| =
      2 * ‖ξ‖ ^ 2 * exp (-(a * ‖ξ‖ ^ 2)) := by
    rw [show -‖ξ‖ ^ 2 * (exp (-(a * ‖ξ‖ ^ 2)) * 1) - -‖ξ‖ ^ 2 * (exp (-(a * ‖ξ‖ ^ 2)) * -1) =
      -(2 * ‖ξ‖ ^ 2 * exp (-(a * ‖ξ‖ ^ 2))) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [habs, div_rpow pi_pos.le hn.le] at hH
  have hpow : ‖ξ‖ ^ (2 + (α : ℝ)) = ‖ξ‖ ^ 2 * ‖ξ‖ ^ (α : ℝ) := by
    rw [rpow_add hn, rpow_two]
  calc 2 * exp (-(a * ‖ξ‖ ^ 2)) * ‖ξ‖ ^ (2 + (α : ℝ))
      = 2 * ‖ξ‖ ^ 2 * exp (-(a * ‖ξ‖ ^ 2)) * ‖ξ‖ ^ (α : ℝ) := by rw [hpow]; ring
    _ ≤ ‖timeDerivL v‖ * (π ^ (α : ℝ) / ‖ξ‖ ^ (α : ℝ)) * ‖ξ‖ ^ (α : ℝ) := by gcongr
    _ = π ^ (α : ℝ) * ‖timeDerivL v‖ := by field_simp
    _ ≤ π ^ (α : ℝ) * ‖v‖ := by gcongr; exact norm_timeDerivL_le v

end PlaneWave

section HeatFlow

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The weighted norm of a plane wave at the scale `δ`.** On a nontrivial space, for `α ≤ 1` and
`0 < δ < T` there is a datum `g ∈ C_b^{2,α}(E)` bounded by `1`, the plane wave `cos ⟪ξ, ·⟫` with
`‖ξ‖² = 1 / δ`, whose heat flow `u` on `E × [0, T]` satisfies
`δ^(1 + α/2) ‖u‖_{2+α,par;[δ,T]} ≥ 2 / (e π^α)`. The lower bound is independent of `δ`. -/
theorem exists_le_rpow_mul_norm_restrictL_heatCauchyPotentialL [Nontrivial E] (hα : α ≤ 1)
    {T : ℝ} (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ) (hδT : δ < T) :
    ∃ g : CkHolderSpace 2 α E ℝ, (∀ x, |g x| ≤ 1) ∧
      2 / (exp 1 * π ^ (α : ℝ)) ≤ δ ^ (1 + (α : ℝ) / 2) *
        ‖restrictL hδ.le le_rfl hδT (heatCauchyPotentialL hT le_rfl g)‖ := by
  obtain ⟨ξ, hξ⟩ := exists_norm_eq E (inv_nonneg.2 (sqrt_nonneg δ))
  have hξ2 : ‖ξ‖ ^ 2 = δ⁻¹ := by rw [hξ, inv_pow, sq_sqrt hδ.le]
  obtain ⟨g, hg⟩ := CkHolderSpace.exists_coe_eq_cos_inner (k := 2) hα ξ
  refine ⟨g, fun x ↦ by simpa [hg] using abs_cos_le_one ⟪ξ, x⟫, ?_⟩
  set v := restrictL hδ.le le_rfl hδT (heatCauchyPotentialL hT le_rfl g)
  have hv : ∀ p, v p = exp (-((p : ParabolicSpaceTime E).time * ‖ξ‖ ^ 2)) *
      cos ⟪ξ, (p : ParabolicSpaceTime E).space⟫ := fun p ↦ by
    rw [restrictL_apply, heatCauchyPotentialL_apply, hg]
    exact heatCauchyPotential_cos_inner ξ (hδ.le.trans (mem_slab.1 p.property).1) _
  have h := le_pi_rpow_mul_norm_of_coe_eq_exp_neg_mul_cos_inner v hv
  -- At this frequency `exp (-δ ‖ξ‖²) = e⁻¹` and `δ^(1 + α/2) ‖ξ‖^(2 + α) = 1`.
  have hexp : exp (-(δ * ‖ξ‖ ^ 2)) = (exp 1)⁻¹ := by
    rw [hξ2, mul_inv_cancel₀ hδ.ne', exp_neg]
  have hscale : δ ^ (1 + (α : ℝ) / 2) * ‖ξ‖ ^ (2 + (α : ℝ)) = 1 := by
    rw [show (2 + (α : ℝ)) = 2 * (1 + (α : ℝ) / 2) by ring, rpow_mul (norm_nonneg ξ), rpow_two,
      ← mul_rpow hδ.le (sq_nonneg _), hξ2, mul_inv_cancel₀ hδ.ne', one_rpow]
  have hpi : 0 < π ^ (α : ℝ) := rpow_pos_of_pos pi_pos _
  rw [hexp] at h
  rw [div_le_iff₀ (by positivity)]
  calc 2 = 2 * (exp 1)⁻¹ * (δ ^ (1 + (α : ℝ) / 2) * ‖ξ‖ ^ (2 + (α : ℝ))) * exp 1 := by
        rw [hscale]; field_simp
    _ = δ ^ (1 + (α : ℝ) / 2) * (2 * (exp 1)⁻¹ * ‖ξ‖ ^ (2 + (α : ℝ))) * exp 1 := by ring
    _ ≤ δ ^ (1 + (α : ℝ) / 2) * (π ^ (α : ℝ) * ‖v‖) * exp 1 := by gcongr
    _ = δ ^ (1 + (α : ℝ) / 2) * ‖v‖ * (exp 1 * π ^ (α : ℝ)) := by ring

end HeatFlow

section Euclidean

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The weight `δ^(1 + α/2)` cannot be lowered.** On `ℝⁿ`, `n ≥ 1`, for `α ≤ 1`, `T > 0` and every
exponent `γ < 1 + α/2`, there is no constant `C` such that every `u ∈ C_b^{2+α,1+α/2}(ℝⁿ × [0, T])`
with initial values bounded by `M` satisfies, for all `0 < δ < T`,
`δ^γ ‖u‖_{2+α,par;[δ,T]} ≤ C (‖∂ₜu - Δu‖_{α,par} + M)`. So the weight of the positive-time
Schauder estimate
`TauCeti.ParabolicC2HolderSpace.exists_rpow_mul_norm_restrictL_le_euclideanParabolicOperatorL` is
sharp, already for the heat operator. -/
theorem not_exists_rpow_mul_norm_restrictL_le_euclideanParabolicOperatorL [Nonempty ι]
    (hα : α ≤ 1) {T : ℝ≥0} (hT : (0 : ℝ) < T) {γ : ℝ} (hγ : γ < 1 + (α : ℝ) / 2) :
    ¬∃ C : ℝ, ∀ (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT) {M : ℝ},
      (∀ x, |u (slabMk x ⟨0, left_mem_Icc.2 hT.le⟩)| ≤ M) → ∀ {δ : ℝ} (hδ : 0 < δ) (hδT : δ < T),
        δ ^ γ * ‖restrictL hδ.le le_rfl hδT u‖ ≤
          C * (‖euclideanParabolicOperatorL hα
            (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0 u‖ + M) := by
  rintro ⟨C, hC⟩
  set c : ℝ := 2 / (exp 1 * π ^ (α : ℝ))
  have hc : 0 < c := by positivity
  -- For small `δ`, the factor `δ^(γ - (1 + α/2))` lost against the sharp weight exceeds `C / c`.
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C / c < δ ^ (γ - (1 + (α : ℝ) / 2)) ∧ δ < T ∧ 0 < δ :=
    ((tendsto_rpow_neg_nhdsGT_zero (by linarith)).eventually_gt_atTop _).and
      ((eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hT)).and
        self_mem_nhdsWithin)
  obtain ⟨δ, hlt, hδT, hδ⟩ := hev.exists
  obtain ⟨g, hg, hlow⟩ := exists_le_rpow_mul_norm_restrictL_heatCauchyPotentialL
    (E := EuclideanSpace ℝ ι) hα hT hδ hδT
  -- The heat flow of `g` solves the heat equation with initial values bounded by `1`.
  have h0 : ∀ x, |heatCauchyPotentialL hT le_rfl g (slabMk x ⟨0, left_mem_Icc.2 hT.le⟩)| ≤ 1 :=
    fun x ↦ by
      rw [heatCauchyPotentialL_apply, time_slabMk, space_slabMk,
        heatCauchyPotential_of_nonpos _ le_rfl]
      exact hg x
  have hup := hC _ h0 hδ hδT
  rw [euclideanParabolicOperatorL_heatCauchyPotentialL hα hT le_rfl g, norm_zero, zero_add,
    mul_one] at hup
  set v := restrictL hδ.le le_rfl hδT (heatCauchyPotentialL hT le_rfl g)
  have : C < δ ^ γ * ‖v‖ := calc
    C = C / c * c := by field_simp
    _ < δ ^ (γ - (1 + (α : ℝ) / 2)) * c := mul_lt_mul_of_pos_right hlt hc
    _ ≤ δ ^ (γ - (1 + (α : ℝ) / 2)) * (δ ^ (1 + (α : ℝ) / 2) * ‖v‖) := by gcongr
    _ = δ ^ γ * ‖v‖ := by rw [← mul_assoc, ← rpow_add hδ, sub_add_cancel]
  linarith

end Euclidean

end TauCeti.ParabolicC2HolderSpace
