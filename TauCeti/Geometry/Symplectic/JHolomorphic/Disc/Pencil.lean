/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg

/-!
# A pseudoholomorphic disc through a point meeting a set of finite area in a compact set

Let `F` be a finite-dimensional complex inner product space of dimension at least `2`, such as
`ℂ²` for a chart of an almost complex four-manifold, and let `J : F → (F →L[ℝ] F)` be an almost
complex structure of class `C²` near `0`, standard at `0`. Let `Z ⊆ F` have finite
two-dimensional Hausdorff measure near `0`. This file shows that some nonconstant
`J`-holomorphic disc `u` through `0` meets `Z` only in a compact part of its domain: there is
`ρ < 1` with `‖z‖ ≤ ρ` whenever `‖z‖ < 1` and `u z ∈ Z`
(`TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem`). Positive cohomology
assignments (`TauCeti.PositiveCohomologyAssignment`) assign integers exactly to the discs whose
preimage of `Z` is compact, and are positive on the nonconstant pseudoholomorphic ones meeting
`Z`. A disc of this kind through each point of `Z` is what turns that positivity into information
at every point of `Z`. In Taubes's analysis of the large-parameter limits of the Seiberg–Witten
equations, such discs are the input that shows that the zero set of a limit whose integers all
vanish is empty, and they start his reconstruction of a pseudoholomorphic curve from the limit.

The disc is chosen in the pencil of discs through `0` whose first jets span a complex plane.
Take orthonormal `ξ₀, η` and the discs `u_ξ` through `0` with first jets
`ξ(s) = (ξ₀ + s η) / 2`, `|s| < 1/2`, of
`TauCeti.exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_and_apply_smul_eq`.
Their derivatives are close to those of the complex lines `w ↦ w ξ`, and so is their dependence on
the first jet: `Du_ξ - Du_{ξ'}` is within `‖ξ - ξ'‖ / 8` of the derivative of `w ↦ w (ξ - ξ')`.
For the complex lines, the map `(s, z) ↦ z ξ(s)` is antilipschitz on the region `ρ < |z| < ε`,
since `ξ₀` and `η` are orthonormal; the two closeness estimates keep it so for the discs
(`TauCeti.norm_sub_add_mul_norm_sub_le_mul_norm_sub`). Antilipschitz maps do not decrease Hausdorff
measure by more than a constant factor, so the set `S` of parameters `(s, z)` in this region with
`u_{ξ(s)}(z) ∈ Z` has finite two-dimensional Hausdorff measure. By Eilenberg's inequality
(`TauCeti.ae_finite_preimage_prodMk`), for almost every `s` the slice of `S` over `s` is finite:
the disc `u_{ξ(s)}` meets `Z` in finitely many points with `ρ < |z| < ε`. A circle of radius
`ρ₂ ∈ (ρ, ε)` beyond the last of those inside it, at radius `ρ₁ < ρ₂`, then bounds a disc
`w ↦ u_{ξ(s)}(ρ₂ w)` whose preimage of `Z` lies in the closed disc of radius `ρ₁ / ρ₂`.

No closedness of `Z` is needed for this. The disc stays inside any prescribed ball about `0` in
which `Z` has finite measure.

## Main results

* `TauCeti.norm_sub_add_mul_norm_sub_le_mul_norm_sub`: the pencil of discs through `0` with first
  jets `(ξ₀ + s η) / 2` is antilipschitz in `(s, z)` on `ρ ≤ |z| < ε`.
* `TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem`: a nonconstant
  `J`-holomorphic disc through `0` whose preimage of a set `Z` of finite two-dimensional Hausdorff
  measure near `0` lies in a closed disc of radius less than `1`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
* H. Federer, *Geometric Measure Theory*, 2.10.25.
-/

public section

noncomputable section

open Complex Metric Set Filter MeasureTheory Module
open scoped NNReal ENNReal Topology InnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- In the complex span of two orthonormal vectors, the norm controls both coordinates:
`|a| + |b| ≤ 2 ‖a ξ₀ + b η‖`. -/
private theorem norm_add_norm_le_two_mul_norm_smul_add_smul {ξ₀ η : F} (h₀ : ‖ξ₀‖ = 1)
    (hη : ‖η‖ = 1) (h : ⟪ξ₀, η⟫_ℂ = 0) (a b : ℂ) : ‖a‖ + ‖b‖ ≤ 2 * ‖a • ξ₀ + b • η‖ := by
  have hab : ⟪a • ξ₀, b • η⟫_ℂ = 0 := by rw [inner_smul_left, inner_smul_right, h, mul_zero,
    mul_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hab
  rw [norm_smul, norm_smul, h₀, hη, mul_one, mul_one] at hp
  have hsq : (‖a‖ + ‖b‖) ^ 2 ≤ (2 * ‖a • ξ₀ + b • η‖) ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

/-- The first jets `(ξ₀ + s η) / 2` of the pencil have norm at most `1` for unit `ξ₀, η` and
`|s| < 1/2`. -/
private theorem norm_two_inv_smul_add_smul_le {ξ₀ η : F} (h₀ : ‖ξ₀‖ = 1) (hη : ‖η‖ = 1) {s : ℂ}
    (hs : ‖s‖ < 2⁻¹) : ‖(2⁻¹ : ℂ) • (ξ₀ + s • η)‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_ofNat]
  have := (norm_add_le ξ₀ (s • η)).trans_eq (by rw [norm_smul, h₀, hη, mul_one])
  linarith

/-- A radius `ρ₂ ∈ (ρ, ε)` and a radius `ρ₁ ∈ [ρ, ρ₂)` such that no point of a finite set `T ⊆ ℂ`
has norm in `(ρ₁, ρ₂)`. -/
private theorem exists_le_lt_lt_forall_norm_lt_imp_le {T : Set ℂ} (hT : T.Finite) {ρ ε : ℝ}
    (h : ρ < ε) : ∃ ρ₁ ρ₂, ρ ≤ ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ < ε ∧ ∀ z ∈ T, ‖z‖ < ρ₂ → ‖z‖ ≤ ρ₁ := by
  set ρ₂ := (ρ + ε) / 2 with hρ₂
  set N := insert ρ (((hT.image (‖·‖)).toFinset).filter (· < ρ₂))
  have hN : N.Nonempty := Finset.insert_nonempty _ _
  refine ⟨N.max' hN, ρ₂, N.le_max' _ (Finset.mem_insert_self _ _), ?_, by rw [hρ₂]; linarith,
    fun z hz hzρ ↦ N.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.2
      ⟨(Set.Finite.mem_toFinset _).2 ⟨z, hz, rfl⟩, hzρ⟩))⟩
  refine (N.max'_lt_iff hN).2 fun x hx ↦ ?_
  rcases Finset.mem_insert.1 hx with rfl | hx
  · rw [hρ₂]; linarith
  · exact (Finset.mem_filter.1 hx).2

section Pencil

variable {u : F → ℂ → F} {ε κ : ℝ}

/-- If the derivative of `u_ξ` is within `κ` of that of the complex line `w ↦ w ξ` on the disc of
radius `ε`, then `u_ξ - (w ↦ w ξ)` is `κ`-Lipschitz there. -/
private theorem norm_sub_smul_sub_sub_smul_le {ξ : F} (huC : ContDiffOn ℝ 1 (u ξ) (ball 0 ε))
    (hD : ∀ z ∈ ball (0 : ℂ) ε,
      ‖fderiv ℝ (u ξ) z - (ContinuousLinearMap.id ℝ ℂ).smulRight ξ‖ ≤ κ)
    {z z' : ℂ} (hz : z ∈ ball (0 : ℂ) ε) (hz' : z' ∈ ball (0 : ℂ) ε) :
    ‖(u ξ z - z • ξ) - (u ξ z' - z' • ξ)‖ ≤ κ * ‖z - z'‖ := by
  set L := (ContinuousLinearMap.id ℝ ℂ).smulRight ξ
  have hd : ∀ w ∈ ball (0 : ℂ) ε, DifferentiableAt ℝ (fun w ↦ u ξ w - L w) w := fun w hw ↦
    ((huC.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero).sub
      L.differentiableAt
  have h := (convex_ball (0 : ℂ) ε).norm_image_sub_le_of_norm_fderiv_le hd (fun w hw ↦ by
    rw [fderiv_fun_sub ((huC.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero)
      L.differentiableAt, L.fderiv]
    exact hD w hw) hz' hz
  simpa [L] using h

/-- If the first-jet dependence of the derivatives of the discs `u_ξ` is within `‖ξ - ξ'‖ / 8` of
that of the complex lines on the disc of radius `ε`, and the discs pass through `0`, then
`u_ξ(z) - u_{ξ'}(z)` is within `‖ξ - ξ'‖ ‖z‖ / 8` of `z (ξ - ξ')` there. -/
private theorem norm_sub_sub_smul_sub_le {ξ ξ' : F} (huC : ContDiffOn ℝ 1 (u ξ) (ball 0 ε))
    (huC' : ContDiffOn ℝ 1 (u ξ') (ball 0 ε)) (hu0 : u ξ 0 = 0) (hu0' : u ξ' 0 = 0)
    (hjet : ∀ z ∈ ball (0 : ℂ) ε, ‖fderiv ℝ (u ξ) z - fderiv ℝ (u ξ') z -
      (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) ε) :
    ‖u ξ z - u ξ' z - z • (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖ * ‖z‖ := by
  set L := (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ')
  have hdu : ∀ w ∈ ball (0 : ℂ) ε, DifferentiableAt ℝ (u ξ) w := fun w hw ↦
    (huC.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero
  have hdu' : ∀ w ∈ ball (0 : ℂ) ε, DifferentiableAt ℝ (u ξ') w := fun w hw ↦
    (huC'.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero
  have h := (convex_ball (0 : ℂ) ε).norm_image_sub_le_of_norm_fderiv_le
    (f := fun w ↦ u ξ w - u ξ' w - L w)
    (fun w hw ↦ ((hdu w hw).fun_sub (hdu' w hw)).sub L.differentiableAt) (fun w hw ↦ by
      rw [fderiv_fun_sub ((hdu w hw).fun_sub (hdu' w hw)) L.differentiableAt,
        fderiv_fun_sub (hdu w hw) (hdu' w hw), L.fderiv]
      exact hjet w hw) (mem_ball_self (pos_of_mem_ball hz)) hz
  simpa [L, hu0, hu0'] using h

/-- **The pencil of discs through `0` is antilipschitz away from `0`.** Let `ξ₀, η` be orthonormal
and let `u_ξ`, for `‖ξ‖ ≤ 1`, be maps on the disc of radius `ε` through `0`, of class `C¹`, whose
derivatives are within `κ ≤ 1 / 16` of those of the complex lines `w ↦ w ξ`, and whose
first-jet dependence is within `‖ξ - ξ'‖ / 8` of that of the complex lines. Then the pencil
`(s, z) ↦ u_{ξ(s)}(z)` with `ξ(s) = (ξ₀ + s η) / 2` satisfies, for `|s|, |s'| < 1/2`,
`z, z'` in the disc of radius `ε` and `ρ ≤ |z|`,

`|z - z'| + ρ |s - s'| ≤ 16 ‖u_{ξ(s)}(z) - u_{ξ(s')}(z')‖`. -/
theorem norm_sub_add_mul_norm_sub_le_mul_norm_sub {ξ₀ η : F} (h₀ : ‖ξ₀‖ = 1) (hη : ‖η‖ = 1)
    (h : ⟪ξ₀, η⟫_ℂ = 0) (hκ : κ ≤ 16⁻¹)
    (hu : ∀ ξ : F, ‖ξ‖ ≤ 1 → ContDiffOn ℝ 1 (u ξ) (ball 0 ε) ∧ u ξ 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) ε, ‖fderiv ℝ (u ξ) z - (ContinuousLinearMap.id ℝ ℂ).smulRight ξ‖ ≤ κ)
    (hjet : ∀ ξ ξ' : F, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) ε,
      ‖fderiv ℝ (u ξ) z - fderiv ℝ (u ξ') z -
        (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖)
    {s s' : ℂ} (hs : ‖s‖ < 2⁻¹) (hs' : ‖s'‖ < 2⁻¹) {ρ : ℝ} {z z' : ℂ} (hz : z ∈ ball (0 : ℂ) ε)
    (hz' : z' ∈ ball (0 : ℂ) ε) (hρ : ρ ≤ ‖z‖) :
    ‖z - z'‖ + ρ * ‖s - s'‖ ≤
      16 * ‖u ((2⁻¹ : ℂ) • (ξ₀ + s • η)) z - u ((2⁻¹ : ℂ) • (ξ₀ + s' • η)) z'‖ := by
  set ξ := (2⁻¹ : ℂ) • (ξ₀ + s • η)
  set ξ' := (2⁻¹ : ℂ) • (ξ₀ + s' • η)
  have hnorm : ∀ t : ℂ, ‖t‖ < 2⁻¹ → ‖(2⁻¹ : ℂ) • (ξ₀ + t • η)‖ ≤ 1 := fun t ht ↦
    norm_two_inv_smul_add_smul_le h₀ hη ht
  obtain ⟨huC, hu0, -⟩ := hu ξ (hnorm s hs)
  obtain ⟨huC', hu0', hD'⟩ := hu ξ' (hnorm s' hs')
  have hξξ : ξ - ξ' = (2⁻¹ * (s - s')) • η := by simp only [ξ, ξ', mul_smul]; module
  have hnξ : ‖ξ - ξ'‖ = 2⁻¹ * ‖s - s'‖ := by
    rw [hξξ, norm_smul, norm_mul, norm_inv, Complex.norm_ofNat, hη, mul_one]
  -- The error terms: the first-jet dependence at `z` and the closeness of `u_{ξ'}` to its line.
  have hA := norm_sub_sub_smul_sub_le huC huC' hu0 hu0' (hjet ξ ξ' (hnorm s hs) (hnorm s' hs')) hz
  have hB := norm_sub_smul_sub_sub_smul_le huC' hD' hz hz'
  -- The main term is the difference of the complex lines, in coordinates along `ξ₀` and `η`.
  have hmain := norm_add_norm_le_two_mul_norm_smul_add_smul h₀ hη h (z - z')
    (z * (s - s') + (z - z') * s')
  have hsplit : u ξ z - u ξ' z' = (u ξ z - u ξ' z - z • (ξ - ξ')) +
      ((u ξ' z - z • ξ') - (u ξ' z' - z' • ξ')) +
        (2⁻¹ : ℂ) • ((z - z') • ξ₀ + (z * (s - s') + (z - z') * s') • η) := by
    simp only [ξ, ξ']; module
  have hlow : ‖z‖ * ‖s - s'‖ - 2⁻¹ * ‖z - z'‖ ≤ ‖z * (s - s') + (z - z') * s'‖ := by
    have h1 := norm_sub_norm_le (z * (s - s')) (-((z - z') * s'))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul] at h1
    nlinarith [norm_nonneg (z - z')]
  have hfin : ‖(2⁻¹ : ℂ) • ((z - z') • ξ₀ + (z * (s - s') + (z - z') * s') • η)‖ ≤
      ‖u ξ z - u ξ' z'‖ + 8⁻¹ * ‖ξ - ξ'‖ * ‖z‖ + κ * ‖z - z'‖ := by
    rw [show (2⁻¹ : ℂ) • ((z - z') • ξ₀ + (z * (s - s') + (z - z') * s') • η) =
        (u ξ z - u ξ' z') - (u ξ z - u ξ' z - z • (ξ - ξ')) -
          ((u ξ' z - z • ξ') - (u ξ' z' - z' • ξ')) by rw [hsplit]; abel]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl hA)) hB)
  rw [norm_smul, norm_inv, Complex.norm_ofNat] at hfin
  rw [hnξ] at hfin
  nlinarith [norm_nonneg (z - z'), norm_nonneg (s - s'), mul_nonneg (norm_nonneg z)
    (norm_nonneg (s - s')), mul_le_mul_of_nonneg_right hρ (norm_nonneg (s - s')),
    mul_le_mul_of_nonneg_right hκ (norm_nonneg (z - z'))]

/-- A map within `κ` of the complex line `w ↦ w ξ` in `C¹` on the disc of radius `ε`, through `0`,
with `‖ξ‖ ≤ 1`, is bounded by `(1 + κ) ‖z‖` there. -/
private theorem norm_apply_le {ξ : F} (huC : ContDiffOn ℝ 1 (u ξ) (ball 0 ε)) (hu0 : u ξ 0 = 0)
    (hD : ∀ z ∈ ball (0 : ℂ) ε,
      ‖fderiv ℝ (u ξ) z - (ContinuousLinearMap.id ℝ ℂ).smulRight ξ‖ ≤ κ)
    (hξ : ‖ξ‖ ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) ε) : ‖u ξ z‖ ≤ (1 + κ) * ‖z‖ := by
  have h := norm_sub_smul_sub_sub_smul_le huC hD hz (mem_ball_self (pos_of_mem_ball hz))
  rw [hu0, zero_smul, sub_zero, sub_zero, sub_zero] at h
  calc ‖u ξ z‖ = ‖(u ξ z - z • ξ) + z • ξ‖ := by rw [sub_add_cancel]
    _ ≤ κ * ‖z‖ + ‖z‖ * ‖ξ‖ := (norm_add_le _ _).trans (add_le_add h (norm_smul z ξ).le)
    _ ≤ (1 + κ) * ‖z‖ := by nlinarith [norm_nonneg z, mul_le_mul_of_nonneg_left hξ (norm_nonneg z)]

/-- **The parameters of the pencil meeting `Z` form a set of finite area.** Under the hypotheses of
`TauCeti.norm_sub_add_mul_norm_sub_le_mul_norm_sub`, let `0 < ρ ≤ 1` and let `Z` have finite
two-dimensional Hausdorff measure in the ball of radius `r ≥ 2 ε`. Then the parameters `(s, z)`
with `|s| < 1/2` and `ρ < |z| < ε` at which the disc `u_{ξ(s)}` meets `Z` form a set of finite
two-dimensional Hausdorff measure: the pencil is antilipschitz there and maps into that ball. -/
private theorem hausdorffMeasure_setOf_pencil_mem_ne_top [MeasurableSpace F] [BorelSpace F]
    {ξ₀ η : F} (h₀ : ‖ξ₀‖ = 1) (hη : ‖η‖ = 1) (h : ⟪ξ₀, η⟫_ℂ = 0) (hκ : κ ≤ 16⁻¹)
    (hu : ∀ ξ : F, ‖ξ‖ ≤ 1 → ContDiffOn ℝ 1 (u ξ) (ball 0 ε) ∧ u ξ 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) ε, ‖fderiv ℝ (u ξ) z - (ContinuousLinearMap.id ℝ ℂ).smulRight ξ‖ ≤ κ)
    (hjet : ∀ ξ ξ' : F, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) ε,
      ‖fderiv ℝ (u ξ) z - fderiv ℝ (u ξ') z -
        (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖)
    {ρ r : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hεr : 2 * ε ≤ r) {Z : Set F}
    (hZ : μH[2] (Z ∩ ball 0 r) ≠ ∞) :
    μH[2] {p : ℂ × ℂ | ‖p.1‖ < 2⁻¹ ∧ ρ < ‖p.2‖ ∧ ‖p.2‖ < ε ∧
      u ((2⁻¹ : ℂ) • (ξ₀ + p.1 • η)) p.2 ∈ Z} ≠ ∞ := by
  set R := {p : ℂ × ℂ | ‖p.1‖ < 2⁻¹ ∧ ρ < ‖p.2‖ ∧ ‖p.2‖ < ε}
  set f : R → F := fun p ↦ u ((2⁻¹ : ℂ) • (ξ₀ + p.val.1 • η)) p.val.2
  have hf : AntilipschitzWith (Real.toNNReal (16 / ρ)) f := by
    refine AntilipschitzWith.of_le_mul_dist fun p q ↦ ?_
    obtain ⟨hp1, hp2, hp3⟩ := p.property
    obtain ⟨hq1, -, hq3⟩ := q.property
    have key := norm_sub_add_mul_norm_sub_le_mul_norm_sub h₀ hη h hκ hu hjet hp1 hq1
      (mem_ball_zero_iff.2 hp3) (mem_ball_zero_iff.2 hq3) hp2.le
    replace key : ‖p.val.2 - q.val.2‖ + ρ * ‖p.val.1 - q.val.1‖ ≤ 16 * ‖f p - f q‖ := key
    rw [Subtype.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hρ]
    have hmax := max_le_add_of_nonneg (norm_nonneg (p.val.1 - q.val.1))
      (norm_nonneg (p.val.2 - q.val.2))
    nlinarith [norm_nonneg (p.val.1 - q.val.1), norm_nonneg (p.val.2 - q.val.2),
      mul_le_mul_of_nonneg_right hmax hρ.le,
      mul_le_mul_of_nonneg_right hρ1 (norm_nonneg (p.val.2 - q.val.2))]
  have hball : ∀ p : R, f p ∈ ball (0 : F) r := fun p ↦ by
    obtain ⟨hp1, -, hp3⟩ := p.property
    have hξ := norm_two_inv_smul_add_smul_le h₀ hη hp1
    obtain ⟨huC, hu0, hD⟩ := hu _ hξ
    have hb : ‖f p‖ ≤ (1 + κ) * ‖p.val.2‖ := norm_apply_le huC hu0 hD hξ (mem_ball_zero_iff.2 hp3)
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg p.val.2, mul_le_mul_of_nonneg_right hκ (norm_nonneg p.val.2)]
  have hset : {p : ℂ × ℂ | ‖p.1‖ < 2⁻¹ ∧ ρ < ‖p.2‖ ∧ ‖p.2‖ < ε ∧
      u ((2⁻¹ : ℂ) • (ξ₀ + p.1 • η)) p.2 ∈ Z} = Subtype.val '' (f ⁻¹' (Z ∩ ball 0 r)) := by
    ext p
    refine ⟨fun ⟨h1, h2, h3, hZp⟩ ↦ ⟨⟨p, h1, h2, h3⟩, ⟨hZp, hball _⟩, rfl⟩, ?_⟩
    rintro ⟨q, ⟨hZq, -⟩, rfl⟩
    exact ⟨q.property.1, q.property.2.1, q.property.2.2, hZq⟩
  rw [hset, isometry_subtypeVal.hausdorffMeasure_image (Or.inl zero_le_two)]
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.coe_ne_top) hZ)
    (hf.hausdorffMeasure_preimage_le zero_le_two _)

/-- **A disc of the pencil meeting `Z` only inside a smaller circle.** Let `F` have dimension at
least `2`, let `u_ξ`, for `‖ξ‖ ≤ 1`, be `C¹` maps on the disc of radius `ε₀` through `0`, within
`1 / 16` of the complex lines `w ↦ w ξ` in `C¹`, whose first-jet dependence is within
`‖ξ - ξ'‖ / 8` of that of the complex lines, and let `Z` have finite two-dimensional Hausdorff
measure in the ball of radius `r`. Then there are `ε ≤ ε₀` with `2 ε ≤ r`, a nonzero first jet
`‖ξ‖ ≤ 1` and radii `0 ≤ ρ₁ < ρ₂ < ε` such that every `z` with `‖z‖ < ρ₂` and `u_ξ(z) ∈ Z` has
`‖z‖ ≤ ρ₁`. -/
private theorem exists_ne_zero_forall_norm_le_of_mem [FiniteDimensional ℂ F] [MeasurableSpace F]
    [BorelSpace F] (hF : 2 ≤ finrank ℂ F) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hu : ∀ ξ : F, ‖ξ‖ ≤ 1 → ContDiffOn ℝ 1 (u ξ) (ball 0 ε₀) ∧ u ξ 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) ε₀,
        ‖fderiv ℝ (u ξ) z - (ContinuousLinearMap.id ℝ ℂ).smulRight ξ‖ ≤ 16⁻¹)
    (hjet : ∀ ξ ξ' : F, ‖ξ‖ ≤ 1 → ‖ξ'‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) ε₀,
      ‖fderiv ℝ (u ξ) z - fderiv ℝ (u ξ') z -
        (ContinuousLinearMap.id ℝ ℂ).smulRight (ξ - ξ')‖ ≤ 8⁻¹ * ‖ξ - ξ'‖)
    {Z : Set F} {r : ℝ} (hr : 0 < r) (hZ : μH[2] (Z ∩ ball 0 r) ≠ ∞) :
    ∃ ε ≤ ε₀, 2 * ε ≤ r ∧ ∃ ξ : F, ‖ξ‖ ≤ 1 ∧ ξ ≠ 0 ∧ ∃ ρ₁ ρ₂ : ℝ, 0 ≤ ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ < ε ∧
      ∀ z : ℂ, ‖z‖ < ρ₂ → u ξ z ∈ Z → ‖z‖ ≤ ρ₁ := by
  -- An orthonormal pair `ξ₀, η` spanning the first jets of the pencil.
  set b := stdOrthonormalBasis ℂ F
  have h₀ : ‖b ⟨0, by omega⟩‖ = 1 := b.orthonormal.1 _
  have hη : ‖b ⟨1, by omega⟩‖ = 1 := b.orthonormal.1 _
  have h : ⟪b ⟨0, by omega⟩, b ⟨1, by omega⟩⟫_ℂ = 0 := b.orthonormal.2 (by simp [Fin.ext_iff])
  set ξ₀ := b ⟨0, by omega⟩
  set η := b ⟨1, by omega⟩
  -- Shrink the discs to radius `ε = min ε₀ (min (r / 2) 2)`, so that `ρ = ε / 2 ≤ 1`.
  set ε := min ε₀ (min (r / 2) 2)
  have hε : 0 < ε := lt_min hε₀ (lt_min (by positivity) two_pos)
  have hεsub : ball (0 : ℂ) ε ⊆ ball 0 ε₀ := ball_subset_ball (min_le_left _ _)
  have hεr : 2 * ε ≤ r := by linarith [min_le_right ε₀ (min (r / 2) 2), min_le_left (r / 2) 2]
  have hε2 : ε ≤ 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- Almost every disc of the pencil meets `Z` finitely often in `ε / 2 < |z| < ε`.
  have hS : μH[(finrank ℝ ℂ : ℝ)] {p : ℂ × ℂ | ‖p.1‖ < 2⁻¹ ∧ ε / 2 < ‖p.2‖ ∧ ‖p.2‖ < ε ∧
      u ((2⁻¹ : ℂ) • (ξ₀ + p.1 • η)) p.2 ∈ Z} ≠ ∞ := by
    rw [Complex.finrank_real_complex, Nat.cast_ofNat]
    exact hausdorffMeasure_setOf_pencil_mem_ne_top h₀ hη h le_rfl
      (fun ξ hξ ↦ ⟨(hu ξ hξ).1.mono hεsub, (hu ξ hξ).2.1, fun z hz ↦ (hu ξ hξ).2.2 z (hεsub hz)⟩)
      (fun ξ ξ' hξ hξ' z hz ↦ hjet ξ ξ' hξ hξ' z (hεsub hz)) (half_pos hε) (by linarith) hεr hZ
  obtain ⟨s, hs, hfin⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0 : ℂ) (by norm_num : (0 : ℝ) < 2⁻¹)).ne'
    (ae_restrict_of_ae (ae_finite_preimage_prodMk volume hS))
  rw [mem_ball_zero_iff] at hs
  -- Radii `ρ₁ < ρ₂` with no point of that finite set at a norm in `(ρ₁, ρ₂)`.
  obtain ⟨ρ₁, ρ₂, hρρ₁, hρ₁₂, hρ₂ε, hT⟩ :=
    exists_le_lt_lt_forall_norm_lt_imp_le hfin (show ε / 2 < ε by linarith)
  refine ⟨ε, min_le_left _ _, hεr, (2⁻¹ : ℂ) • (ξ₀ + s • η),
    norm_two_inv_smul_add_smul_le h₀ hη hs, fun h0 ↦ ?_, ρ₁, ρ₂, by linarith, hρ₁₂, hρ₂ε,
    fun z hz hzZ ↦ ?_⟩
  · -- The first jet is nonzero, since its coordinate along `ξ₀` is `1 / 2`.
    have := norm_add_norm_le_two_mul_norm_smul_add_smul h₀ hη h 1 s
    rw [one_smul, show ξ₀ + s • η = (2 : ℂ) • ((2⁻¹ : ℂ) • (ξ₀ + s • η)) by simp [smul_smul],
      h0, smul_zero, norm_zero, norm_one] at this
    linarith [norm_nonneg s]
  · by_cases hρz : ε / 2 < ‖z‖
    · exact hT z ⟨hs, hρz, by linarith, hzZ⟩ hz
    · linarith

end Pencil

/-- **A pseudoholomorphic disc through a point meeting a set of finite area in a compact set.** Let
`F` be a finite-dimensional complex inner product space of dimension at least `2` and let
`J : F → (F →L[ℝ] F)` be of class `C²` near `0`, with `J(0) v = i v` and `J(x)² = -1` near `0`,
as for an almost complex structure in coordinates centred at a point where it is standard. Let
`Z ⊆ F` have finite two-dimensional Hausdorff measure in the ball of radius `r > 0` about `0`. Then
there are `R > 1` and a map `u : ℂ → F`, `C¹` on the disc of radius `R`, with `u(0) = 0` and nonzero
first jet `∂ₛu(0)`, solving `∂ₛu + J(u) ∂ₜu = 0` on that disc and mapping it into the ball of
radius `r`, together with `ρ < 1` such that every `z` in the unit disc with `u(z) ∈ Z` has
`‖z‖ ≤ ρ`. So the restriction of `u` to the unit disc is a nonconstant `J`-holomorphic disc
through `0` whose preimage of `Z` lies in a compact subdisc. -/
theorem exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem [FiniteDimensional ℂ F]
    [MeasurableSpace F] [BorelSpace F] (hF : 2 ≤ finrank ℂ F) {J : F → F →L[ℝ] F}
    (hJ : ContDiffAt ℝ 2 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hJJ : ∀ᶠ x in 𝓝 0, ∀ v, J x (J x v) = -v) {Z : Set F} {r : ℝ} (hr : 0 < r)
    (hZ : μH[2] (Z ∩ ball 0 r) ≠ ∞) :
    ∃ R > 1, ∃ u : ℂ → F, ContDiffOn ℝ 1 u (ball 0 R) ∧ u 0 = 0 ∧ fderiv ℝ u 0 1 ≠ 0 ∧
      (∀ z ∈ ball (0 : ℂ) R, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) ∧
      MapsTo u (ball 0 R) (ball 0 r) ∧ ∃ ρ < 1, ∀ z ∈ ball (0 : ℂ) 1, u z ∈ Z → ‖z‖ ≤ ρ := by
  -- The discs `u_ξ` through `0`, within `1/16` of complex lines, and one of them meeting `Z` only
  -- within radius `ρ₁` inside the disc of radius `ρ₂`.
  obtain ⟨ε₀, hε₀, u, hu, -, hjet⟩ :=
    exists_pos_exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_sub_le_and_apply_smul_eq
      hJ hJ0 hJJ (κ := 16⁻¹) (by norm_num)
  obtain ⟨ε, hεε₀, hεr, ξ, hξ, hξ0, ρ₁, ρ₂, hρ₁, hρ₁₂, hρ₂ε, hT⟩ :=
    exists_ne_zero_forall_norm_le_of_mem hF hε₀
      (fun ξ hξ ↦ ⟨(hu ξ hξ).1, (hu ξ hξ).2.1, (hu ξ hξ).2.2.2.2⟩) hjet hr hZ
  obtain ⟨huC, hu0, hu1, heq, hD⟩ := hu ξ hξ
  have hρ₂ : 0 < ρ₂ := by linarith
  have hεsub : ball (0 : ℂ) ε ⊆ ball 0 ε₀ := ball_subset_ball hεε₀
  -- The disc `w ↦ u_ξ(ρ₂ w)`, on the disc of radius `ε / ρ₂ > 1`.
  have hmapsε : MapsTo (fun w : ℂ ↦ ρ₂ • w) (ball 0 (ε / ρ₂)) (ball 0 ε) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ₂.le]
    rw [mem_ball_zero_iff, lt_div_iff₀ hρ₂] at hw
    linarith
  have hmaps := hmapsε.mono_right hεsub
  have hfd : ∀ w ∈ ball (0 : ℂ) (ε / ρ₂), fderiv ℝ (fun w ↦ u ξ (ρ₂ • w)) w =
      (fderiv ℝ (u ξ) (ρ₂ • w)).comp (ρ₂ • ContinuousLinearMap.id ℝ ℂ) := fun w hw ↦
    ((huC.contDiffAt (isOpen_ball.mem_nhds (hmaps hw))).differentiableAt
      one_ne_zero).hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul ρ₂) |>.fderiv
  refine ⟨ε / ρ₂, (one_lt_div hρ₂).2 hρ₂ε, fun w ↦ u ξ (ρ₂ • w),
    huC.comp (contDiff_const_smul ρ₂).contDiffOn hmaps, by simpa using hu0, ?_, fun w hw ↦ ?_,
    fun w hw ↦ ?_, ρ₁ / ρ₂, (div_lt_one hρ₂).2 hρ₁₂, fun w hw hwZ ↦ ?_⟩
  · rw [hfd 0 (mem_ball_self (div_pos (by linarith) hρ₂))]
    simpa [hu1] using smul_ne_zero hρ₂.ne' hξ0
  · rw [hfd w hw]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
      ← smul_add]
    rw [heq _ (hmaps hw), smul_zero]
  · have hb := norm_apply_le (huC.mono hεsub) hu0 (fun z hz ↦ hD z (hεsub hz)) hξ (hmapsε hw)
    rw [mem_ball_zero_iff]
    linarith [mem_ball_zero_iff.1 (hmapsε hw)]
  · -- A point of `Z` on the disc lies within `ρ₁` of `0` in the parameter of `u_ξ`.
    have hz := hT (ρ₂ • w) (by
      rw [norm_smul, Real.norm_of_nonneg hρ₂.le]
      nlinarith [mem_ball_zero_iff.1 hw]) hwZ
    rw [le_div_iff₀ hρ₂, mul_comm]
    rwa [norm_smul, Real.norm_of_nonneg hρ₂.le] at hz

end TauCeti
