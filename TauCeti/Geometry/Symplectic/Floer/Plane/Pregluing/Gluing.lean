/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Error
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton

/-!
# Gluing a Floer cylinder to the end of a PSS plane

Let `u` be a solution of the Floer equation on the positive PSS plane `ℂ`, in the real coordinates
`ℝ × ℝ ≃ ℂ`, whose end, read in the end lift `φ(s, t) = exp (2π (s + i t))`, converges
exponentially to a one-periodic orbit `x`, and let `v` be a Floer cylinder breaking off that end at
`x`. Gluing the broken plane `(u, v)` corrects the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, which is `u` up to the height `R - 1` of the end
and the translate `v(s - 2R, t)` beyond `R + 1`, to an actual solution, by the Newton iteration
for the cylindrical metric `ρ |dw|²` of the plane
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`, for the weight
`ρ = TauCeti.Floer.PSSPlane.cylindricalWeight`, which has bounded geometry, and `2 < p < ∞`). Its
inputs must be uniform in `R`:

* **a small defect**: `ρ^(-1/2) F(w_R)` is `O(e^{-κ R})` in `Lᵖ(ℂ, ρ ds dt)` (in the namespace
  `TauCeti.Floer.PSSPlane`,
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`);
* **a bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded independently of `R`
  (`TauCeti.Floer.PSSPlane.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`),
  which this file proves;
* **uniformly bounded right inverses** of the linearized operator
  `D_{w_R} : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` (`TauCeti.SymplecticForm.floerConformalW1pOperator`),
  which is a hypothesis here.

The main result,
`TauCeti.Floer.PSSPlane.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, is the
resulting conditional gluing theorem: if `D_{w_R}` has right inverses of norm at most `C₁` for every
large `R`, then for every large `R` some `ξ ∈ W^{1,p}(ℂ)` of norm at most `C' e^{-κ R}` makes
`w_R + ξ` a solution of the Floer equation in jet form, read in the orthonormal frame of the
cylindrical metric, almost everywhere on the plane. Unlike the pair of pants, the plane has no
puncture in the real coordinates, so the iteration applies on the whole plane as it stands. Every
PSS plane is the positive plane for the Hamiltonian `ε H(ε t)`
(`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the theorem covers the negative plane as
well.

**The derivative in the end lift.** The derivative in the cylindrical metric and the derivative in
the end lift control each other on the end `s ≥ 0`: the end lift is conformal of scale `λ` with
`1 ≤ λ √ρ ≤ 2π` there (`TauCeti.Floer.PSSPlane.one_le_endLiftScale_mul_sqrt_cylindricalWeight`,
`TauCeti.Floer.PSSPlane.cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift_le`), so
`ρ^(-1/2) ‖∂t w‖ ≤ ‖d(w ∘ φ)‖`
(`TauCeti.Floer.PSSPlane.norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_realChart`), and a
derivative bounded by `B` in the metric gives `‖d(w ∘ φ)‖ ≤ 4π B`
(`TauCeti.Floer.PSSPlane.norm_fderiv_comp_realChart_le`).

**The bound on the derivative.** Below the height `R - 1` the pre-glued plane is `u`, near the pole
included, whose derivative is bounded in the metric by hypothesis. Beyond it, read `w_R` in the end
lift at a point with angular coordinate in `[0, 1)`: there it is the pre-glued map
`TauCeti.Floer.preglue x (u ∘ φ) v R` translated by `R`, whose derivative is bounded independently
of `R` by the convergence of `u ∘ φ` and `v` to `x`
(`TauCeti.Floer.exists_eventually_forall_norm_fderiv_preglue_sub_le`).

## Main results

* `TauCeti.Floer.PSSPlane.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`:
  the `t`-derivative of the pre-glued plane in the cylindrical metric is bounded uniformly in the
  gluing parameter.
* `TauCeti.Floer.PSSPlane.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`:
  given uniformly bounded right inverses of `D_{w_R}` on `W^{1,p}(ℂ)`, the pre-glued plane is
  within `C' e^{-κ R}` of a solution of the Floer equation, for every large `R`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap Real TauCeti.ConformalSobolev
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal NNReal

namespace TauCeti.Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The derivative in the end lift -/

/-- **The `t`-derivative in the cylindrical metric is bounded by the derivative in the end lift.**
At the point `φ(ζ)` of the end of the plane, with `ζ.1 ≥ 0`, the derivative of any map `w` in the
direction `(0, 1)`, measured in the cylindrical metric `ρ |dw|²` of the plane, is at most the
derivative of `w ∘ φ` at `ζ`. -/
theorem norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_realChart (w : ℝ × ℝ → V)
    {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    ‖(√(cylindricalWeight (realChart positive.cylindricalEndLift ζ)))⁻¹ •
        fderiv ℝ w (realChart positive.cylindricalEndLift ζ) (0, 1)‖ ≤
      ‖fderiv ℝ (w ∘ realChart positive.cylindricalEndLift) ζ‖ := by
  by_cases hw : DifferentiableAt ℝ w (realChart positive.cylindricalEndLift ζ)
  swap
  · rw [fderiv_zero_of_not_differentiableAt hw, zero_apply, smul_zero, norm_zero]
    exact norm_nonneg _
  set r := endLiftScale ζ
  set ρ := cylindricalWeight (realChart positive.cylindricalEndLift ζ)
  obtain ⟨y, hy, hyr⟩ := endLiftBandChart.exists_fderiv_chart_eq_zero_one ζ
  rw [endLiftBandChart_chart] at hy
  rw [endLiftBandChart_scale] at hyr
  have heq : fderiv ℝ w (realChart positive.cylindricalEndLift ζ) (0, 1) =
      fderiv ℝ (w ∘ realChart positive.cylindricalEndLift) ζ y := by
    rw [fderiv_comp ζ hw
      ((contDiff_realChart positive.contDiff_cylindricalEndLift (n := 1)).differentiable
        one_ne_zero ζ), ContinuousLinearMap.comp_apply, hy]
  have hr : 0 < r := endLiftScale_pos ζ
  have hρ : 1 ≤ r * √ρ := one_le_endLiftScale_mul_sqrt_cylindricalWeight hζ
  have hsq : 0 < √ρ := Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos _ (mem_univ _))
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsq.le)]
  calc (√ρ)⁻¹ * ‖fderiv ℝ (w ∘ realChart positive.cylindricalEndLift) ζ y‖ ≤
      (√ρ)⁻¹ * (‖fderiv ℝ (w ∘ realChart positive.cylindricalEndLift) ζ‖ * r⁻¹) := by
        gcongr
        exact (le_opNorm _ _).trans (by gcongr)
    _ = ‖fderiv ℝ (w ∘ realChart positive.cylindricalEndLift) ζ‖ / (r * √ρ) := by field_simp
    _ ≤ ‖fderiv ℝ (w ∘ realChart positive.cylindricalEndLift) ζ‖ :=
        div_le_self (norm_nonneg _) hρ

/-- **The derivative in the end lift is bounded by the derivative in the cylindrical metric.** If
the derivative of `w` at the point `φ(ζ)` of the plane is at most `B` in the cylindrical metric
`ρ |dw|²`, then the derivative of `w ∘ φ` at `ζ` is at most `4π B`. -/
theorem norm_fderiv_comp_realChart_le {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w (realChart positive.cylindricalEndLift ζ)) {B : ℝ}
    (hB : ‖(√(cylindricalWeight (realChart positive.cylindricalEndLift ζ)))⁻¹ •
      fderiv ℝ w (realChart positive.cylindricalEndLift ζ)‖ ≤ B) :
    ‖fderiv ℝ (w ∘ realChart positive.cylindricalEndLift) ζ‖ ≤ 4 * π * B := by
  set r := endLiftScale ζ
  set ρ := cylindricalWeight (realChart positive.cylindricalEndLift ζ)
  have hr : 0 < r := endLiftScale_pos ζ
  have hρ0 : 0 < ρ := isWeight_cylindricalWeight.pos _ (mem_univ _)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  -- The area factor `ρ r²` of the metric in the end lift is at most `4π²`, so `r √ρ ≤ 2π`.
  have hρr : r * √ρ ≤ 2 * π := by
    have h := cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift_le positive ζ
    rw [← sq_endLiftScale] at h
    rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_mul hρ0.le, Real.sqrt_sq hr.le] at h
    calc r * √ρ = √ρ * r := mul_comm _ _
      _ ≤ √(4 * π ^ 2) := h
      _ = 2 * π := by
        rw [show (4 : ℝ) * π ^ 2 = (2 * π) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hdw : ‖fderiv ℝ w (realChart positive.cylindricalEndLift ζ)‖ ≤ √ρ * B := by
    have hρpos : 0 < √ρ := Real.sqrt_pos.2 hρ0
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρpos.le)] at hB
    calc ‖fderiv ℝ w (realChart positive.cylindricalEndLift ζ)‖ =
          √ρ * ((√ρ)⁻¹ * ‖fderiv ℝ w (realChart positive.cylindricalEndLift ζ)‖) := by
          field_simp
      _ ≤ √ρ * B := by gcongr
  have hdφ : ‖fderiv ℝ (realChart positive.cylindricalEndLift) ζ‖ ≤ 2 * r := by
    simpa only [endLiftBandChart_chart, endLiftBandChart_scale] using
      endLiftBandChart.norm_fderiv_chart_le ζ
  rw [fderiv_comp ζ hw ((contDiff_realChart positive.contDiff_cylindricalEndLift
    (n := 1)).differentiable one_ne_zero ζ)]
  calc ‖(fderiv ℝ w (realChart positive.cylindricalEndLift ζ)).comp
        (fderiv ℝ (realChart positive.cylindricalEndLift) ζ)‖ ≤
        ‖fderiv ℝ w (realChart positive.cylindricalEndLift ζ)‖ *
          ‖fderiv ℝ (realChart positive.cylindricalEndLift) ζ‖ :=
        opNorm_comp_le _ _
    _ ≤ (√ρ * B) * (2 * r) := by gcongr
    _ = 2 * B * (r * √ρ) := by ring
    _ ≤ 2 * B * (2 * π) := by gcongr
    _ = 4 * π * B := by ring

/-! ### The derivative of the pre-glued plane -/

/-- **The `t`-derivative of the pre-glued plane is bounded uniformly in the gluing parameter.** Let
`u` be differentiable on the plane with derivative at most `B` in the cylindrical metric
`ρ |dw|²`, let `v` be differentiable with derivative at most `B`, of period one in `t`, and let `x`
be a loop of period one with derivative `X`. Suppose that `u ∘ φ` converges to `x` in `C¹` as
`s → ∞`, and `v` to `x` in `C⁰` as `s → -∞`, at an exponential rate, uniformly for `t ∈ [0, 1]`.
Then the `t`-derivative of the pre-glued plane `w_R = preglueEnd x u v R`, measured in the
cylindrical metric, is bounded on the plane by a constant independent of every large gluing
parameter `R`. This is the bound on `ρ^(-1/2) ∂t w` that the Newton iteration
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`) takes. -/
theorem exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le {x X : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ} (hκ : 0 ≤ κ)
    (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1)‖ ≤ B' := by
  -- On the end, `u ∘ φ` is differentiable with derivative at most `4π B`.
  have huφ (ζ : ℝ × ℝ) :
      DifferentiableAt ℝ (u ∘ realChart positive.cylindricalEndLift) ζ ∧
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) ζ‖ ≤ 4 * π * B :=
    ⟨(hu _).comp ζ ((contDiff_realChart positive.contDiff_cylindricalEndLift
      (n := 1)).differentiable one_ne_zero ζ), norm_fderiv_comp_realChart_le (hu _) (huB _)⟩
  obtain ⟨D', hD'⟩ := Floer.exists_eventually_forall_norm_fderiv_preglue_sub_le hx
    (fun ζ _ ↦ (huφ ζ).1) hv hκ (fun ζ _ ↦ (huφ ζ).2) hvB hux hdux hvx
  refine ⟨max B D', ?_⟩
  filter_upwards [hD', eventually_ge_atTop 2] with R hR hR2 z
  rcases lt_or_ge (positive.endCoord (Complex.equivRealProdCLM.symm z)).re (R - 1) with hlt | hge
  · -- Below the neck, the pole included, the pre-glued plane is `u`.
    refine le_max_of_le_left ?_
    rw [(preglueEnd_eventuallyEq_of_lt hlt).fderiv_eq, ← smul_apply]
    refine (le_opNorm _ _).trans ?_
    simpa using huB z
  · -- Beyond it, read `z` in the end lift at a point `ζ` with angular coordinate in `[0, 1)`.
    refine le_max_of_le_right ?_
    have hz : Complex.equivRealProdCLM.symm z ≠ 0 := fun h ↦ by
      rw [h, endCoord_zero, Complex.zero_re] at hge
      linarith
    set ζ := endBandCoord z with hζ
    have hζ1 : ζ.1 = (positive.endCoord (Complex.equivRealProdCLM.symm z)).re := by
      rw [hζ, endBandCoord_apply, endLiftCoord_apply]
    rw [← realChart_positive_endBandCoord hz]
    refine (norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_realChart _
      (by rw [hζ1]; linarith)).trans ?_
    -- In the end lift the pre-glued plane is the translated pre-glued map of `u ∘ φ` and `v`.
    rw [preglueEnd_comp_realChart hxp hvp (by linarith), fderiv_comp_sub]
    exact hR ζ (by rw [hζ1]; exact hge) (Ico_subset_Icc_self (endBandCoord_mem z).2)

/-! ### Gluing -/

variable [FiniteDimensional ℝ V] {H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {r : ℝ} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **Gluing a Floer cylinder to the end of a PSS plane, given uniformly bounded right inverses.**
Let `H` be a jointly `C²` Hamiltonian of period one, and let `(J, K_s, K_t)` be Floer data on the
positive PSS plane which, beyond the height `r` of the end lift `φ(s, t) = exp (2π (s + i t))`, are
a continuous family `J_e(t)` of almost complex structures and the perturbation of the plane for
`H`. Let `u` be a `C¹` solution of the Floer equation on the plane, with `u ∘ φ` converging in `C¹`
at the exponential rate `κ > 0` to a one-periodic orbit `x` of `H`, and let `v` be a `C¹` Floer
cylinder for `(J_e, H)`, of period one in `t`, converging to `x` at the same rate as `s → -∞`; let
the derivatives of `u` in the cylindrical metric `ρ |dw|²` and of `v` be bounded. Let `2 < p < ∞`,
and let the data satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`: `J` is bounded, and the
derivatives `J'` of `J` and `G'` of the zeroth-order term `ρ^(-1/2) G` in the target point are
bounded and Lipschitz in the target point, uniformly on the plane. Suppose that for every large `R`
the linearized operator `D_{w_R} : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` along the pre-glued plane
`w_R = preglueEnd x u v R` has a right inverse of norm at most `C₁`. Then for every large `R` there
is `ξ ∈ W^{1,p}(ℂ)` of norm at most `C' e^{-κ R}` such that `w_R + ξ` solves the Floer equation in
jet form, read in the orthonormal frame of the cylindrical metric, almost everywhere on the
plane. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, r < ζ.1 →
      Ks (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1) ∧
      Kt (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    (hGc : Continuous (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ]
        W1p V univ cylindricalWeight p,
      (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V univ cylindricalWeight p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
          (J z (preglueEnd x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
            (preglueEnd x u v R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) =
          0 := by
  -- The `t`-derivative of `w_R` in the cylindrical metric is bounded uniformly in `R`, and its
  -- defect is `O(e^{-κ R})`, so the smallness condition of the iteration holds for large `R`.
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le hx
    hxp (hu.differentiable one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux
    hvx
  obtain ⟨CF, hCF⟩ := exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le
    ω hH hHs hJeq hK hJe hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx hp.le hpt
  set Λ := ‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
    (2 * K + M * B' + N)
  have hsmall : ∀ᶠ R in atTop, 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R))) < 1 := by
    have h : Tendsto (fun R ↦ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul CF).const_mul (2 * C₁ ^ 2 * Λ)
    exact h.eventually (gt_mem_nhds one_pos)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨2 * C₁ * CF, ?_⟩
  filter_upwards [hB', hCF, hQ, hsmall, eventually_ge_atTop 1] with R hBR ⟨hFm, hFn⟩
    ⟨Q, hQR, hQn⟩ hsm hR1
  -- The pre-glued plane is continuous, hence measurable for the area measure.
  have hw : AEStronglyMeasurable (preglueEnd x u v R) (areaMeasure univ cylindricalWeight) :=
    (contDiff_preglueEnd (n := 0) (contDiff_zero.2 hxc) hxp (hu.of_le (by norm_num))
      (hv.of_le (by norm_num)) hvp hR1).continuous.aestronglyMeasurable
  have hQ0 : 0 ≤ ‖Q‖ := opNorm_nonneg Q
  have hC₁ : 0 ≤ C₁ := hQ0.trans hQn
  have hΛ : 0 ≤ Λ := by
    have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hBR 0)
    positivity
  obtain ⟨ξ, -, hξn, hξ⟩ := SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add
    hasBoundedGeometry_cylindricalWeight hp hpt hJc.continuousOn hGc.continuousOn
    hJ'c.continuousOn hG'c.continuousOn hw hBR hJC hJ hJ'K hJ'L hG hG'K hG'L (fun z ↦ hKs z _)
    (fun z ↦ hKt z _) hQR hFm
    ((by gcongr : 2 * ‖Q‖ ^ 2 * Λ * _ ≤ 2 * C₁ ^ 2 * Λ * (CF * exp (-(κ * R)))).trans_lt hsm)
  refine ⟨ξ, hξn.trans ?_, hξ⟩
  calc 2 * ‖Q‖ * _ ≤ 2 * C₁ * (CF * exp (-(κ * R))) := by gcongr
    _ = 2 * C₁ * CF * exp (-(κ * R)) := by ring

end TauCeti.Floer.PSSPlane
