/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.TotalMass
public import TauCeti.MeasureTheory.Measure.Lebesgue.HalfSqRadius
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Polar coordinates on `ℂ^κ` through the unitary group

Lebesgue measure on `ℂ^κ`, `m = card κ ≥ 1`, is the image of the product of the radial measure
`π ^ m r ^ (m - 1) / (m - 1)! dr` on `(0, ∞)` and a right invariant probability measure `dh` on
the unitary group `U(κ) = Matrix.unitaryGroupOf 1` under `(r, h) ↦ h (√r e_k)`, for any basis
vector `e_k`. In integral form, for every measurable `g ≥ 0` on `ℂ^κ`,

`∫ g(ω) dω = ∫_0^∞ (π ^ m r ^ (m - 1) / (m - 1)!) ∫_{U(κ)} g(h (√r e_k)) dh dr`

(`Matrix.unitaryGroupOf.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single`). Unlike the polar
coordinates "sphere times radius" for a norm, the radial variable is the squared norm
`r = ∑ i, ‖ω i‖ ^ 2`, and the angular part is the image of the measure of the unitary group.
This is the form in which polar coordinates enter the integrals over the unitary groups of the
complex place, and the Haar probability measure of `U(n)` satisfies its hypotheses
(`Matrix.unitaryGroupOf.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single_of_isHaarMeasure`).

## Proof

Every `h ∈ U(κ)` has a determinant of norm one, so `ω ↦ h ω` preserves Lebesgue measure
(`Matrix.unitaryGroupOf.measurePreserving_mulVec`). Averaging over `h` and exchanging the
integrals writes `∫ g` as the integral of `Φ(ω) = ∫ g(h ω) dh`. A unitary matrix carries
`√r e_k` to any vector `ω` of squared norm `r` (`TauCeti.exists_mem_unitaryGroup_mulVec_eq`), and
`Φ` is invariant under right translation of `h`, so `Φ(ω)` depends only on `r`. The law of the
squared norm (`TauCeti.measurePreserving_sum_norm_sq`) then gives the radial density.

## Main results

* `Matrix.unitaryGroupOf.measurePreserving_mulVec`: elements of `unitaryGroupOf A`, for
  invertible `A`, preserve every additive Haar measure on `ℂ^κ`.
* `Matrix.unitaryGroupOf.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single`: polar coordinates
  for a right invariant probability measure on `U(κ)`.
* `Matrix.unitaryGroupOf.isMulRightInvariant_of_isHaarMeasure`: the Haar probability measure of
  `U(n)` is right invariant.
* `Matrix.unitaryGroupOf.lintegral_eq_lintegral_Ioi_lintegral_mulVec_single_of_isHaarMeasure`:
  polar coordinates for the Haar probability measure of `U(n)`.

## Provenance

Adapted from `New.Floors.lintegral_eq_polar` in `src/Lib/DiscreteSeries/Bruhat/ComplexPlace.lean`
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
where the measure on the unitary group is the normalised Haar measure; here any right invariant
probability measure is allowed.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, §VIII.2.
* S. Helgason, *Groups and Geometric Analysis*, Academic Press, 1984, Chapter I, §5.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat Real

namespace Matrix

namespace unitaryGroupOf

section MeasurePreserving

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Unitary matrices preserve Haar measure on `ℂ^κ`.** For an invertible Gram matrix `A`, every
element of `unitaryGroupOf A` has determinant of norm one, so multiplication by it preserves every
additive Haar measure on `κ → ℂ`. -/
theorem measurePreserving_mulVec {A : Matrix κ κ ℂ} (hA : IsUnit A) (h : unitaryGroupOf A)
    (μ : Measure (κ → ℂ)) [μ.IsAddHaarMeasure] :
    MeasurePreserving (fun ω : κ → ℂ ↦ ((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ ω) μ μ := by
  have h_norm : ‖((h : GL κ ℂ) : Matrix κ κ ℂ).det‖ = 1 :=
    norm_det_eq_one_of_mem_unitaryGroupOf hA h.property
  refine ⟨(continuous_const.matrix_mulVec continuous_id).measurable, ?_⟩
  rw [TauCeti.map_mulVec_addHaar_eq_smul fun h0 ↦ by simp [h0] at h_norm]
  simp [h_norm]

end MeasurePreserving

section Polar

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))]
  [BorelSpace (unitaryGroupOf (1 : Matrix κ κ ℂ))]

/-- The action `(h, ω) ↦ h ω` of `U(κ)` on `ℂ^κ` is measurable. -/
private theorem measurable_mulVec_uncurry :
    Measurable fun p : unitaryGroupOf (1 : Matrix κ κ ℂ) × (κ → ℂ) ↦
      ((p.1 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ p.2 :=
  ((continuous_val.comp continuous_fst).matrix_mulVec continuous_snd).measurable

/-- The radial profile `r ↦ ∫ g(h (√r e_k)) dh` of a measurable `g` is measurable. -/
private theorem measurable_lintegral_mulVec_single
    (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) [SFinite μ] (k : κ)
    {g : (κ → ℂ) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun r : ℝ ↦
      ∫⁻ h, g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) ∂μ := by
  refine Measurable.lintegral_prod_right' (f := fun p : ℝ × unitaryGroupOf (1 : Matrix κ κ ℂ) ↦
    g (((p.2 : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√p.1 : ℝ) : ℂ))) (hg.comp ?_)
  exact ((continuous_val.comp continuous_snd).matrix_mulVec
    ((continuous_single k).comp (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp continuous_fst)))).measurable

/-- Averaging over a probability measure on `U(κ)` does not change the integral of `g`:
`∫ ∫ g(h ω) dh dω = ∫ g(ω) dω`, because each `h` preserves Lebesgue measure. -/
private theorem lintegral_lintegral_mulVec
    (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) [IsProbabilityMeasure μ]
    {g : (κ → ℂ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ h, g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ ω) ∂μ = ∫⁻ ω, g ω := by
  have hm : Measurable (Function.uncurry fun ω (h : unitaryGroupOf (1 : Matrix κ κ ℂ)) ↦
      g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ ω)) :=
    hg.comp (measurable_mulVec_uncurry.comp measurable_swap)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [(measurePreserving_mulVec isUnit_one _ volume).lintegral_comp hg, lintegral_const,
    measure_univ, mul_one]

/-- For a right invariant measure on `U(κ)`, the average `∫ g(h ω) dh` depends only on the
squared norm of `ω`: it equals the average at `√r e_k` with `r = ∑ i, ‖ω i‖ ^ 2`. -/
private theorem lintegral_mulVec_eq_lintegral_mulVec_single
    (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ))) [μ.IsMulRightInvariant] (k : κ)
    (g : (κ → ℂ) → ℝ≥0∞) (ω : κ → ℂ) :
    ∫⁻ h, g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ ω) ∂μ =
      ∫⁻ h, g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ
        Pi.single k ((√(∑ i, ‖ω i‖ ^ 2) : ℝ) : ℂ)) ∂μ := by
  set v : κ → ℂ := Pi.single k ((√(∑ i, ‖ω i‖ ^ 2) : ℝ) : ℂ)
  have hv : ∑ i, ‖v i‖ ^ 2 = ∑ i, ‖ω i‖ ^ 2 := by
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [v, hik]) (by simp)]
    simp [v, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖ω i‖)]
  obtain ⟨U, hU, hUv⟩ := TauCeti.exists_mem_unitaryGroup_mulVec_eq hv
  have hU' : star U * 1 * U = 1 := by rw [Matrix.mul_one, Unitary.star_mul_self_of_mem hU]
  let u : unitaryGroupOf (1 : Matrix κ κ ℂ) := ofMatrix isUnit_one U hU'
  have hu : ((u : GL κ ℂ) : Matrix κ κ ℂ) = U := val_ofMatrix isUnit_one U hU'
  rw [← hUv, ← lintegral_mul_right_eq_self
    (fun h : unitaryGroupOf (1 : Matrix κ κ ℂ) ↦ g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ v)) u]
  simp only [Subgroup.coe_mul, Units.val_mul, hu, Matrix.mulVec_mulVec]

variable (μ : Measure (unitaryGroupOf (1 : Matrix κ κ ℂ)))

/-- **Polar coordinates on `ℂ^κ` through the unitary group.** Let `m = card κ`, `k ∈ κ`, and let
`μ` be a right invariant probability measure on `U(κ) = unitaryGroupOf 1`, such as its Haar
probability measure. For every measurable `g ≥ 0` on `ℂ^κ`,

`∫ g(ω) dω = ∫_0^∞ (π ^ m r ^ (m - 1) / (m - 1)!) ∫_{U(κ)} g(h (√r e_k)) dμ(h) dr`.

The radial variable `r` is the squared norm, with the density of
`TauCeti.measurePreserving_sum_norm_sq`. -/
theorem lintegral_eq_lintegral_Ioi_lintegral_mulVec_single [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] (k : κ) {g : (κ → ℂ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω = ∫⁻ r in Ioi 0,
      ENNReal.ofReal (π ^ Fintype.card κ * r ^ (Fintype.card κ - 1) / (Fintype.card κ - 1)!) *
        ∫⁻ h, g (((h : GL κ ℂ) : Matrix κ κ ℂ) *ᵥ Pi.single k ((√r : ℝ) : ℂ)) ∂μ := by
  have : Nonempty κ := ⟨k⟩
  rw [← lintegral_lintegral_mulVec μ hg,
    lintegral_congr (lintegral_mulVec_eq_lintegral_mulVec_single μ k g),
    (TauCeti.measurePreserving_sum_norm_sq (ι := κ)).lintegral_comp
    (measurable_lintegral_mulVec_single μ k hg),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (measurable_lintegral_mulVec_single μ k hg)]
  simp only [Pi.mul_apply]

end Polar

section HaarProbability

variable {n : ℕ} [MeasurableSpace (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ))]
  [BorelSpace (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ))]
  (μ : Measure (unitaryGroupOf (1 : Matrix (Fin n) (Fin n) ℂ)))

/-- **The Haar probability measure of `U(n)` is right invariant.** By uniqueness it is the
Cayley measure divided by `vol U(n)` (`Matrix.unitaryGroupOf.eq_inv_smul_cayleyMeasure_one`), which
is right invariant. -/
theorem isMulRightInvariant_of_isHaarMeasure [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  have := isMulRightInvariant_cayleyMeasure (TauCeti.skewHermitianLebesgue n) isHermitian_one
    isUnit_one
  rw [eq_inv_smul_cayleyMeasure_one μ]
  infer_instance

/-- **Polar coordinates on `ℂⁿ` for the Haar probability measure of `U(n)`.** For `k : Fin n`
and every measurable `g ≥ 0` on `ℂⁿ`,

`∫ g(ω) dω = ∫_0^∞ (π ^ n r ^ (n - 1) / (n - 1)!) ∫_{U(n)} g(h (√r e_k)) dh dr`,

where `dh` is the Haar probability measure of `U(n)`. -/
theorem lintegral_eq_lintegral_Ioi_lintegral_mulVec_single_of_isHaarMeasure
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (k : Fin n) {g : (Fin n → ℂ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, g ω = ∫⁻ r in Ioi 0, ENNReal.ofReal (π ^ n * r ^ (n - 1) / (n - 1)!) *
      ∫⁻ h, g (((h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ
        Pi.single k ((√r : ℝ) : ℂ)) ∂μ := by
  have := isMulRightInvariant_of_isHaarMeasure μ
  simpa only [Fintype.card_fin] using lintegral_eq_lintegral_Ioi_lintegral_mulVec_single μ k hg

end HaarProbability

end unitaryGroupOf

end Matrix
