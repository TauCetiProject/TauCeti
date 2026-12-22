/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.Coordinates
public import TauCeti.Analysis.PDE.Vortex.Dilation.GaugeAdjoint
public import TauCeti.Analysis.PDE.Vortex.Gauge.Sobolev

/-!
# The coupled gauge-fixing row on the Sobolev scale and its dilation

A field `x = (b₁, b₂, p, q)` represents the connection `a = i (b₁ ds + b₂ dt)` and the section
`α = 2 (p + i q)`. At coupling `c`, the plane vortex equation is
`∂bar_a α = 0`, `*iF_a = c (1 - |α|²) / 8` (`TauCeti.Vortex.coupledEquation c`), and the formal
adjoint of the infinitesimal gauge action for the coefficient metric `|δb|² + c |δα|² / 4`
(`TauCeti.Vortex.coupledMetric c`) is the gauge-fixing row
`d₀*_c y = ∂₁ y₀ + ∂₂ y₁ + c (p y₃ - q y₂)` of `TauCeti.Vortex.coupledGaugeFixedOperator c`. On
the normal plane of a pseudoholomorphic curve the equation arises at coupling `c = 2 r`, and the
dilation `w = √(2 r) z` normalizes it to coupling one
(`TauCeti.Vortex.equation_dilateField_inv_sqrt`). This file computes how the realization of
`d₀*_c` on the affine Sobolev field spaces `A_m^(k+1) = x_m + H^(k+1)(ℂ)⁴` transforms under that
dilation.

* **The Sobolev realization.** For `k ≥ 1` and complexified coordinates `y ∈ H^(k+1)(ℂ)⁴` of
  `x_m + y`, `TauCeti.Vortex.sobolevCoupledGaugeAdjoint f m c hk y : H^(k+1)(ℂ)⁴ → H^k(ℂ)`
  (`TauCeti.Analysis.PDE.Vortex.Gauge.Sobolev`) is the bounded operator
  `h ↦ ∂₁ h₀ + ∂₂ h₁ + c ((x_m + y)₂ h₃ - (x_m + y)₃ h₂)`. Its case `c = 1` is the gauge-fixing
  row `TauCeti.Vortex.sobolevGaugeAdjoint` of the normalized equation
  (`TauCeti.Vortex.sobolevCoupledGaugeAdjoint_one`), and on complexified coordinates of real
  fields it computes the pointwise row almost everywhere
  (`TauCeti.Vortex.coeFn_inclusionLp_sobolevCoupledGaugeAdjoint_ae_eq`).
* **Dilation.** For `t > 0`, the dilation `z ↦ t • z` of fields
  (`TauCeti.Vortex.SobolevFieldSpace.dilate`) acts on the coordinates of a variation by
  `h_j ↦ c_j D_t h_j`, where `D_t` is the dilation `u ↦ u (t • ·)` of `H^s(ℂ)`
  (`BesselPotentialSpace.dilate`) and `c_j = ![t, t, 1, 1] j` is the weight of the connection
  components; this is how differences of the coordinates of two fields dilate
  (`TauCeti.Vortex.SobolevFieldSpace.subRef_dilate_sub_subRef_dilate`). Multiplication by a
  coordinate of the field commutes with the dilation up to the same weight
  (`TauCeti.Vortex.SobolevFieldSpace.fieldMulCLM_subRef_dilate`), and each derivative contributes a
  factor `t` (`BesselPotentialSpace.lineDerivCLM_dilate`). Hence the coupled row at coupling
  `t² c`, at the dilated field and on the dilated variation, is `t²` times the dilate of the row at
  coupling `c` (`TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledGaugeAdjoint_subRef_dilate`):

  `d₀*_(t² c)(x(t •)) (c_j D_t h_j) = t² D_t (d₀*_c(x) h)`.

  This is the Sobolev counterpart of the pointwise scaling of the gauge row
  (`TauCeti.Vortex.coupledGaugeFixedOperator_dilateField`). For a field at coupling one, such as
  a plane vortex in the coordinate `w`, its dilate is a field at coupling `t²`, and its gauge row
  there is `t²` times the dilate of the normalized row `sobolevGaugeAdjoint`
  (`TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledGaugeAdjoint_sq_subRef_dilate`); for
  `t = √(2 r)` this compares the gauge-fixing row of the coefficient metric `|b|² + 2 r |δα|² / 4`
  in the physical coordinate with the gauge-fixing row of the plane vortex.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334 (the rescaling to the vortex coordinate).
-/

public section

noncomputable section

open BesselPotentialSpace Complex ContinuousLinearMap MeasureTheory
open scoped BesselPotentialSpace

namespace TauCeti.Vortex

variable {f : ContDiffBump (0 : ℝ)} {m k : ℕ} {t : ℝ}

namespace SobolevFieldSpace

/-! ### Dilation of the coupled gauge-fixing row -/

/-- **Multiplication by a dilated field.** For `t > 0`, multiplying the dilate `w (t • ·)` by the
coordinate `a` of the dilated field `x(t •)` gives the dilate of the product of `w` with the
coordinate `a` of `x`, times the weight `c_a = ![t, t, 1, 1] a` that the dilation puts on the
connection components. -/
theorem fieldMulCLM_subRef_dilate (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (a : Fin 4) (w : H^{(k : ℝ) + 1}(ℂ)) :
    fieldMulCLM f m hk (subRef (dilate ht x)) a
        (BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' w) =
      (![t, t, 1, 1] a : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne' (fieldMulCLM f m hk (subRef x) a w) := by
  have h₀ : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hs : (0 : ℝ) ≤ k := k.cast_nonneg
  -- The coordinates of a field `X` are those of the real field `X - x_m`.
  have hX (X : SobolevFieldSpace f m ((k : ℝ) + 1)) (j : Fin 4) :
      ⇑(inclusionLp h₀ (subRef X j)) =ᵐ[volume]
        fun z ↦ (((⇑X - referenceField f m) z j : ℝ) : ℂ) :=
    (coeFn_inclusionLp_subRef h₀ X j).trans (.of_forall fun z ↦ by simp)
  refine inclusionLp_injective hs (Lp.ext ?_)
  have hR := coeFn_inclusionLp_smul_ae_eq hs (![t, t, 1, 1] a : ℂ)
    ((coeFn_inclusionLp_dilate (hp := ENNReal.one_lt_two) (hp_top := ENNReal.ofNat_ne_top)
      (hc := ht.ne') hs (fieldMulCLM f m hk (subRef x) a w)).trans
      ((Measure.quasiMeasurePreserving_smul volume ht.ne').ae_eq_comp
        (coeFn_inclusionLp_fieldMulCLM_ae_eq_mul (f := f) (m := m) hk (hX x) a w)))
  filter_upwards [coeFn_inclusionLp_fieldMulCLM_ae_eq_mul (f := f) (m := m) hk (hX (dilate ht x)) a
    (BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' w), hR,
    coeFn_inclusionLp_dilate (hp := ENNReal.one_lt_two) (hp_top := ENNReal.ofNat_ne_top)
      (hc := ht.ne') h₀ w] with z hL hR hw
  rw [hL, hR, hw]
  fin_cases a <;> simp [mul_assoc]

/-- **The dilation of the coupled gauge-fixing row.** For `t > 0`, the coupled gauge-fixing row at
coupling `t² c`, at the coordinates of the dilated field `x(t •)` and on the dilated variation
`c_j D_t h_j` (with `c_j = ![t, t, 1, 1] j`), is `t²` times the dilate of the row at coupling `c`
at `x` on `h`: `d₀*_(t² c)(x(t •)) (c_j D_t h_j) = t² D_t (d₀*_c(x) h)`. -/
theorem sobolevCoupledGaugeAdjoint_subRef_dilate (c : ℝ) (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledGaugeAdjoint f m (t ^ 2 * c) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (h j)) =
      ((t ^ 2 : ℝ) : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _
        ht.ne' (sobolevCoupledGaugeAdjoint f m c hk (subRef x) h) := by
  simp only [sobolevCoupledGaugeAdjoint_apply, map_smul, map_add, map_sub,
    fieldMulCLM_subRef_dilate, lineDerivCLM_dilate]
  simp only [Matrix.cons_val]
  push_cast
  module

/-- **The gauge-fixing row of a dilated field at coupling one.** For `t > 0`, the coupled
gauge-fixing row at coupling `t²`, at the coordinates of the dilated field `x(t •)` and on the
dilated variation `c_j D_t h_j`, is `t²` times the dilate of the normalized gauge-fixing row
`sobolevGaugeAdjoint` at `x` on `h`. -/
theorem sobolevCoupledGaugeAdjoint_sq_subRef_dilate (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledGaugeAdjoint f m (t ^ 2) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (h j)) =
      ((t ^ 2 : ℝ) : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _
        ht.ne' (sobolevGaugeAdjoint f m hk (subRef x) h) := by
  simpa using sobolevCoupledGaugeAdjoint_subRef_dilate 1 hk ht x h

end SobolevFieldSpace

end TauCeti.Vortex
