/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.Coordinates
public import TauCeti.Analysis.PDE.Vortex.Dilation.GaugeAdjoint
public import TauCeti.Analysis.PDE.Vortex.Gauge.Sobolev
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# The gauge-fixing row at every coupling on the Sobolev scale, and its dilation factor

A field `x = (b₁, b₂, p, q)` represents the connection `a = i (b₁ ds + b₂ dt)` and the section
`α = 2 (p + i q)`. At coupling `c` the gauge-fixing row of the plane vortex equation is
`d₀*_c y = ∂₁ y₀ + ∂₂ y₁ + c (p y₃ - q y₂)` (row `0` of
`TauCeti.Vortex.coupledGaugeFixedOperator c`), the formal `L²` adjoint of the infinitesimal gauge
action for the coefficient metric `|δb|² + c |δα|² / 4`
(`TauCeti.Vortex.integral_mul_coupledGaugeFixedOperator_apply_zero`). At `c = 2 r = λ²` it is the
operator `d₀,r*` of the gauge slice of Taubes's gluing construction, written in a normal plane of a
pseudoholomorphic curve.

This file realizes `d₀*_c` on the Sobolev scale and computes how it transforms under the dilation
that normalizes the coupling.

* **The Sobolev realization.** For `k ≥ 1` and complexified coordinates `y ∈ H^(k+1)(ℂ)⁴` of a
  field `x_m + y` of `A_m^(k+1)`, `TauCeti.Vortex.sobolevCoupledGaugeAdjoint f m c hk y` is the
  bounded operator `H^(k+1)(ℂ)⁴ → H^k(ℂ)` with the derivatives taken in `H^(k+1)(ℂ)` and the
  coefficients `p`, `q` of `x_m + y` acting by multiplication. At `c = 1` it is
  `TauCeti.Vortex.sobolevGaugeAdjoint` (`sobolevCoupledGaugeAdjoint_one`), and on real coordinates
  it computes `d₀*_c` of the field they represent
  (`TauCeti.Vortex.coeFn_inclusionLp_sobolevCoupledGaugeAdjoint_ae_eq`).
* **The dilation factor.** Pulling back by `z ↦ t • z`, `t > 0`, multiplies the connection
  components of a field by `t` (`TauCeti.Vortex.SobolevFieldSpace.dilate`), so a variation `v`
  with coordinates in `H^(k+1)(ℂ)` is carried to `c_j • D_t (v j)`, where `D_t` is the dilation
  `u ↦ u (t • ·)` of the Bessel-potential spaces (`BesselPotentialSpace.dilate`) and
  `c_j = ![t, t, 1, 1] j`. A derivative of a dilate is `t` times the dilate of the derivative
  (`BesselPotentialSpace.lineDerivCLM_dilate`), and multiplication by a coefficient of the
  dilated field is the dilate of the multiplication by the coefficient of the field, times `c_j`
  (`TauCeti.Vortex.SobolevFieldSpace.fieldMulCLM_subRef_dilate`). Hence

  `d₀*_(t² c) at x(t •) of (c_j • D_t (v j)) = t² • D_t (d₀*_c at x of v)`

  (`TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledGaugeAdjoint_subRef_dilate`), the Sobolev form
  of the pointwise factor `TauCeti.Vortex.coupledGaugeFixedOperator_dilateField` in row `0`. The
  case `c = 1` reads: on the pullback of a normalized vortex field by the dilation `t = √(2r)`, the
  gauge-fixing row at coupling `2r` is `2r` times the dilate of the normalized gauge-fixing row
  `sobolevGaugeAdjoint` (`sobolevCoupledGaugeAdjoint_sq_subRef_dilate`). Together with the
  coefficient metric factor `TauCeti.Vortex.coupledMetric_dilateField` and the Sobolev norm factors
  of `TauCeti.Analysis.PDE.Vortex.Dilation.Coordinates`, these are the gauge-adjoint factors by
  which the rows of the gauge slice in the physical normal coordinate `y` are compared with those
  of the plane vortex in the coordinate `w = √(2r) y`.

## Main declarations

* `TauCeti.Vortex.sobolevCoupledGaugeAdjoint`: the gauge-fixing row at coupling `c` on the Sobolev
  scale.
* `TauCeti.Vortex.coeFn_inclusionLp_sobolevCoupledGaugeAdjoint_ae_eq`: it computes the pointwise
  row.
* `TauCeti.Vortex.SobolevFieldSpace.fieldMulCLM_subRef_dilate`: the coefficients of a dilated
  field.
* `TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledGaugeAdjoint_subRef_dilate`: the dilation factor
  `t²` of the gauge-fixing row, with the coupling multiplied by `t²`.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334 (the gauge slice and the rescaling to the vortex
  coordinate).
-/

public section

noncomputable section

open BesselPotentialSpace Complex ContinuousLinearMap MeasureTheory
open scoped BesselPotentialSpace

namespace TauCeti.Vortex

variable {f : ContDiffBump (0 : ℝ)} {m k : ℕ}

/-! ### The gauge-fixing row at coupling `c` -/

variable (f m) in
/-- **The gauge-fixing row at coupling `c` between Sobolev spaces.** For `k ≥ 1` and complexified
coordinates `y ∈ H^(k+1)(ℂ)⁴`, the complexified row `d₀*_c` of
`TauCeti.Vortex.coupledGaugeFixedOperator c` at `x_m + y`, as a bounded operator
`H^(k+1)(ℂ)⁴ → H^k(ℂ)`: a variation `h` goes to `∂₁ h₀ + ∂₂ h₁ + c ((x_m + y)₂ h₃ - (x_m + y)₃ h₂)`.
At `c = 1` it is `sobolevGaugeAdjoint` (`sobolevCoupledGaugeAdjoint_one`). -/
def sobolevCoupledGaugeAdjoint (c : ℝ) (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] H^{(k : ℝ)}(ℂ) :=
  let D (v : ℂ) (b : Fin 4) : (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] H^{(k : ℝ)}(ℂ) :=
    (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v).comp (proj b)
  let X (a b : Fin 4) : (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] H^{(k : ℝ)}(ℂ) :=
    (fieldMulCLM f m hk y a).comp (proj b)
  D 1 0 + D I 1 + (c : ℂ) • (X 2 3 - X 3 2)

/-- The defining formula of `sobolevCoupledGaugeAdjoint`. -/
@[simp]
theorem sobolevCoupledGaugeAdjoint_apply (c : ℝ) (hk : 1 ≤ k) (y h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledGaugeAdjoint f m c hk y h =
      lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1 (h 0) +
        lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I (h 1) +
        (c : ℂ) • (fieldMulCLM f m hk y 2 (h 3) - fieldMulCLM f m hk y 3 (h 2)) :=
  (rfl)

/-- At coupling one the gauge-fixing row is the adjoint `sobolevGaugeAdjoint` of the gauge
action. -/
@[simp]
theorem sobolevCoupledGaugeAdjoint_one (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledGaugeAdjoint f m 1 hk y = sobolevGaugeAdjoint f m hk y := by
  ext h
  rw [sobolevCoupledGaugeAdjoint_apply, sobolevGaugeAdjoint_apply, ofReal_one, one_smul,
    add_sub_assoc]

/-- **The Sobolev gauge-fixing row at coupling `c` computes the pointwise one.** If the
coordinates of `u` and `w` are almost everywhere those of the real fields `y` and `h`, with the
connection components `h₀` and `h₁` of class `C¹`, then `sobolevCoupledGaugeAdjoint f m c hk u w`
is almost everywhere the row `0` of `coupledGaugeFixedOperator c (x_m + y) h`. -/
theorem coeFn_inclusionLp_sobolevCoupledGaugeAdjoint_ae_eq (c : ℝ) (hk : 1 ≤ k)
    {u w : Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {y h : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ))
    (hw : ∀ a, ⇑(inclusionLp (by positivity) (w a)) =ᵐ[volume] fun z ↦ (h z a : ℂ))
    (hh₀ : ContDiff ℝ 1 fun z ↦ h z 0) (hh₁ : ContDiff ℝ 1 fun z ↦ h z 1) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (sobolevCoupledGaugeAdjoint f m c hk u w))
      =ᵐ[volume] fun z ↦
        (coupledGaugeFixedOperator c (referenceField f m + y) h z 0 : ℂ) := by
  have hd₀ := coeFn_inclusionLp_lineDerivCLM_ae_eq ENNReal.one_lt_two ENNReal.ofNat_ne_top
    k.cast_nonneg hh₀ (hw 0) 1
  have hd₁ := coeFn_inclusionLp_lineDerivCLM_ae_eq ENNReal.one_lt_two ENNReal.ofNat_ne_top
    k.cast_nonneg hh₁ (hw 1) I
  have hX (a b : Fin 4) := coeFn_inclusionLp_fieldMulCLM_ae_eq (f := f) (m := m) hk hu a (hw b)
  rw [sobolevCoupledGaugeAdjoint_apply, map_add, map_add, map_smul, map_sub]
  filter_upwards [Lp.coeFn_add_ae_eq_of_ae_eq (Lp.coeFn_add_ae_eq_of_ae_eq hd₀ hd₁)
    (Lp.coeFn_smul_ae_eq_of_ae_eq (c : ℂ)
      (Lp.coeFn_sub_ae_eq_of_ae_eq (hX 2 3) (hX 3 2)))] with z hz
  rw [hz, coupledGaugeFixedOperator_apply_zero]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-! ### The dilation factor -/

namespace SobolevFieldSpace

variable {t : ℝ}

/-- **The coefficients of a dilated field.** For `k ≥ 1`, `t > 0` and a field `x` of
`A_m^(k+1)`, multiplying the dilate `v (t • ·)` by the coefficient `a` of the dilated field
`x(t •)` gives `c_a` times the dilate of the product of `v` with the coefficient `a` of `x`, where
`c_a = ![t, t, 1, 1] a` is the factor of the connection components. -/
theorem fieldMulCLM_subRef_dilate (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (a : Fin 4) (v : H^{(k : ℝ) + 1}(ℂ)) :
    fieldMulCLM f m hk (subRef (dilate ht x)) a
        (BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' v) =
      (![t, t, 1, 1] a : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne' (fieldMulCLM f m hk (subRef x) a v) := by
  have h₀ : (0 : ℝ) ≤ k + 1 := by positivity
  have hsub (y : SobolevFieldSpace f m ((k : ℝ) + 1)) (j : Fin 4) :
      ⇑(inclusionLp h₀ (subRef y j)) =ᵐ[volume]
        fun z ↦ (((⇑y - referenceField f m) z j : ℝ) : ℂ) :=
    (coeFn_inclusionLp_subRef h₀ y j).trans (.of_forall fun z ↦ by simp)
  -- The product with the coefficient of `x`, evaluated at `t • z`.
  have hx : (fun z ↦ inclusionLp k.cast_nonneg (fieldMulCLM f m hk (subRef x) a v) (t • z))
      =ᵐ[volume] fun z ↦ ((x (t • z) a : ℝ) : ℂ) * inclusionLp h₀ v (t • z) :=
    ((Measure.quasiMeasurePreserving_smul volume ht.ne').ae_eq_comp
      (coeFn_inclusionLp_fieldMulCLM_ae_eq_mul hk (hsub x) a v)).trans
        (.of_forall fun z ↦ by simp)
  refine ext_of_ae_eq_inclusionLp k.cast_nonneg ?_
  rw [map_smul]
  filter_upwards [coeFn_inclusionLp_fieldMulCLM_ae_eq_mul hk (hsub (dilate ht x)) a _,
    coeFn_inclusionLp_dilate (hp := ENNReal.one_lt_two) (hp_top := ENNReal.ofNat_ne_top)
      (hc := ht.ne') h₀ v,
    Lp.coeFn_smul_ae_eq_of_ae_eq (![t, t, 1, 1] a : ℂ)
      ((coeFn_inclusionLp_dilate (hp := ENNReal.one_lt_two) (hp_top := ENNReal.ofNat_ne_top)
        (hc := ht.ne') k.cast_nonneg _).trans hx)] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  fin_cases a <;> simp <;> ring

/-- **The dilation factor of the gauge-fixing row.** For `k ≥ 1`, `t > 0` and a field `x` of
`A_m^(k+1)`, the gauge-fixing row at coupling `t² c` at the dilated field `x(t •)`, applied to the
dilated variation `c_j • v j (t • ·)`, with `c_j = ![t, t, 1, 1] j`, is `t²` times the dilate of
the gauge-fixing row at coupling `c` at `x` applied to `v`. This is the Sobolev form of row `0` of
`TauCeti.Vortex.coupledGaugeFixedOperator_dilateField`. -/
theorem sobolevCoupledGaugeAdjoint_subRef_dilate (c : ℝ) (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (v : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledGaugeAdjoint f m (t ^ 2 * c) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (v j)) =
      ((t ^ 2 : ℝ) : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _
        ht.ne' (sobolevCoupledGaugeAdjoint f m c hk (subRef x) v) := by
  simp only [sobolevCoupledGaugeAdjoint_apply, map_smul, map_add, map_sub, lineDerivCLM_dilate,
    fieldMulCLM_subRef_dilate hk ht, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    smul_smul, ← smul_sub, ← smul_add]
  push_cast
  match_scalars <;> ring

/-- **The gauge-fixing row on the pullback of a normalized field.** For `k ≥ 1`, `t > 0` and a
field `x` of `A_m^(k+1)`, the gauge-fixing row at coupling `t²` at the dilated field `x(t •)`,
applied to the dilated variation `c_j • v j (t • ·)`, is `t²` times the dilate of the normalized
gauge-fixing row `sobolevGaugeAdjoint` at `x` applied to `v`. For `t = √(2r)` the coupling is
`2r`, that of the plane vortex equation on a normal plane before the dilation `w = √(2r) y`. -/
theorem sobolevCoupledGaugeAdjoint_sq_subRef_dilate (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (v : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledGaugeAdjoint f m (t ^ 2) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (v j)) =
      ((t ^ 2 : ℝ) : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _
        ht.ne' (sobolevGaugeAdjoint f m hk (subRef x) v) := by
  simpa only [mul_one, sobolevCoupledGaugeAdjoint_one] using
    sobolevCoupledGaugeAdjoint_subRef_dilate 1 hk ht x v

end SobolevFieldSpace

end TauCeti.Vortex
