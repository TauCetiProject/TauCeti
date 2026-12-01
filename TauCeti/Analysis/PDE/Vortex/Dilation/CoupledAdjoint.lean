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
# The coupled gauge adjoint on the Sobolev scale and its dilation factor

At coupling `c`, the gauge-fixing row of the plane vortex operator is
`d₀*_c h = ∂₁ h₀ + ∂₂ h₁ + c (p h₃ - q h₂)` at the field `x = (b₁, b₂, p, q)`
(`TauCeti.Vortex.coupledGaugeFixedOperator_apply_zero`), the formal adjoint of the infinitesimal
gauge action for the coefficient metric `|δb|² + c |δα|² / 4`
(`TauCeti.Vortex.integral_mul_coupledGaugeFixedOperator_apply_zero`). This file realizes it on the
Sobolev scale, at the field `x_m + y` of `A_m^(k+1)` with complexified coordinates
`y ∈ H^(k+1)(ℂ)⁴`, as a bounded operator `H^(k+1)(ℂ)⁴ → H^k(ℂ)`
(`TauCeti.Vortex.sobolevCoupledGaugeAdjoint`). At `c = 1` it is the gauge adjoint
`TauCeti.Vortex.sobolevGaugeAdjoint` (`TauCeti.Vortex.sobolevCoupledGaugeAdjoint_one`), and on
coordinates of real fields it computes the pointwise row almost everywhere
(`TauCeti.Vortex.coeFn_inclusionLp_sobolevCoupledGaugeAdjoint_ae_eq`).

**The dilation factor.** Pulling a field of `A_m^(k+1)` back by `z ↦ t • z`, `t > 0`,
multiplies its connection components by `t` (`TauCeti.Vortex.SobolevFieldSpace.dilate`); in the
coordinates of `A_m^(k+1)` a variation `h` goes to `(c_j D_t h_j)_j`, where `D_t` is the dilation
`u ↦ u (t • ·)` of `H^s(ℂ)` (`BesselPotentialSpace.dilate`) and `c_j = ![t, t, 1, 1] j`
(`TauCeti.Vortex.SobolevFieldSpace.subRef_dilate`). Two facts compute the operators of the
deformation complex on such dilates:

* derivatives pick up the factor `t`, `∂_v (D_t u) = t D_t (∂_v u)`
  (`BesselPotentialSpace.lineDerivCLM_dilate`);
* multiplication by the coordinate `a` of the dilated field is the dilate of multiplication by
  the coordinate `a` of the field, times `c_a`
  (`TauCeti.Vortex.fieldMulCLM_subRef_dilate`).

So, at the dilated field and on the dilated variation, the gauge-fixing row at coupling `t² c` is
`t²` times the dilate of the gauge-fixing row at coupling `c`:

`d₀*_(t² c) [x(t •)] (c_j D_t h_j)_j = t² D_t (d₀*_c [x] h)`

(`TauCeti.Vortex.sobolevCoupledGaugeAdjoint_subRef_dilate`). This is the Sobolev counterpart of the
pointwise scaling of row `0` in `TauCeti.Vortex.coupledGaugeFixedOperator_dilateField`, and the
factor `t²` is the one by which the coefficient metric at coupling `t² c` of pulled-back variations
exceeds the metric at coupling `c` (`TauCeti.Vortex.coupledMetric_dilateField`). Near a curve the
Seiberg–Witten equations at the large parameter `r` have coupling `2 r` in the normal coordinate
`y`, and the plane vortex equations live in the coordinate `w = √(2 r) y`
(`TauCeti.Vortex.equation_dilateField_inv_sqrt`). With `t = √(2 r)` and `c = 1`, the gauge row at
coupling `2 r` of a vortex pulled back to the coordinate `y` is `2 r` times the dilate of the
normalized gauge adjoint at the vortex
(`TauCeti.Vortex.sobolevCoupledGaugeAdjoint_sq_subRef_dilate`).

## Main declarations

* `TauCeti.Vortex.sobolevCoupledGaugeAdjoint`: the gauge-fixing row at coupling `c` on the
  Sobolev scale.
* `TauCeti.Vortex.coeFn_inclusionLp_fieldMulCLM_subRef_ae_eq`: multiplication by a coordinate of a
  field of `A_m^(k+1)`, almost everywhere.
* `TauCeti.Vortex.fieldMulCLM_subRef_dilate`: multiplication by a coordinate of a dilated field.
* `TauCeti.Vortex.sobolevCoupledGaugeAdjoint_subRef_dilate`: the dilation factor of the coupled
  gauge-fixing row.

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

variable {f : ContDiffBump (0 : ℝ)} {m k : ℕ}

/-! ### The coupled gauge-fixing row on the Sobolev scale -/

variable (f m) in
/-- **The gauge-fixing row at coupling `c` between Sobolev spaces.** For `k ≥ 1` and complexified
coordinates `y ∈ H^(k+1)(ℂ)⁴`, the complexified gauge-fixing row `d₀*_c` of
`TauCeti.Vortex.coupledGaugeFixedOperator c` at `x_m + y`, as a bounded operator
`H^(k+1)(ℂ)⁴ → H^k(ℂ)`: a variation `h` goes to
`∂₁ h₀ + ∂₂ h₁ + c ((x_m + y)₂ h₃ - (x_m + y)₃ h₂)`. At `c = 1` it is `sobolevGaugeAdjoint`
(`sobolevCoupledGaugeAdjoint_one`). -/
def sobolevCoupledGaugeAdjoint (c : ℝ) (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] H^{(k : ℝ)}(ℂ) :=
  let D (v : ℂ) (b : Fin 4) : (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] H^{(k : ℝ)}(ℂ) :=
    (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v).comp (proj b)
  let X (a b : Fin 4) : (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] H^{(k : ℝ)}(ℂ) :=
    (fieldMulCLM f m hk y a).comp (proj b)
  D 1 0 + D I 1 + (c : ℂ) • (X 2 3 - X 3 2)

/-- The defining formula of `sobolevCoupledGaugeAdjoint`. -/
@[simp]
theorem sobolevCoupledGaugeAdjoint_apply (c : ℝ) (hk : 1 ≤ k)
    (y h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledGaugeAdjoint f m c hk y h =
      lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1 (h 0) +
        lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I (h 1) +
        (c : ℂ) • (fieldMulCLM f m hk y 2 (h 3) - fieldMulCLM f m hk y 3 (h 2)) :=
  (rfl)

/-- At coupling `1` the coupled gauge-fixing row is the gauge adjoint `sobolevGaugeAdjoint`. -/
@[simp]
theorem sobolevCoupledGaugeAdjoint_one (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledGaugeAdjoint f m 1 hk y = sobolevGaugeAdjoint f m hk y := by
  ext1 h
  rw [sobolevCoupledGaugeAdjoint_apply, sobolevGaugeAdjoint_apply, ofReal_one, one_smul,
    add_sub_assoc]

/-- **The Sobolev coupled gauge-fixing row computes the pointwise one.** If the coordinates of `u`
and `w` are almost everywhere those of the real fields `y` and `h`, with the connection components
`h₀` and `h₁` of class `C¹`, then `sobolevCoupledGaugeAdjoint f m c hk u w` is almost everywhere
the gauge-fixing row of `coupledGaugeFixedOperator c (x_m + y) h`. -/
theorem coeFn_inclusionLp_sobolevCoupledGaugeAdjoint_ae_eq (c : ℝ) (hk : 1 ≤ k)
    {u w : Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {y h : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ))
    (hw : ∀ a, ⇑(inclusionLp (by positivity) (w a)) =ᵐ[volume] fun z ↦ (h z a : ℂ))
    (hh₀ : ContDiff ℝ 1 fun z ↦ h z 0) (hh₁ : ContDiff ℝ 1 fun z ↦ h z 1) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (sobolevCoupledGaugeAdjoint f m c hk u w))
      =ᵐ[volume] fun z ↦ (coupledGaugeFixedOperator c (referenceField f m + y) h z 0 : ℂ) := by
  have hd₀ := coeFn_inclusionLp_lineDerivCLM_ae_eq ENNReal.one_lt_two ENNReal.ofNat_ne_top
    k.cast_nonneg hh₀ (hw 0) 1
  have hd₁ := coeFn_inclusionLp_lineDerivCLM_ae_eq ENNReal.one_lt_two ENNReal.ofNat_ne_top
    k.cast_nonneg hh₁ (hw 1) I
  have hX (a b : Fin 4) := coeFn_inclusionLp_fieldMulCLM_ae_eq (f := f) (m := m) hk hu a (hw b)
  rw [sobolevCoupledGaugeAdjoint_apply]
  filter_upwards [coeFn_inclusionLp_add_ae_eq _ (coeFn_inclusionLp_add_ae_eq _ hd₀ hd₁)
    (coeFn_inclusionLp_smul_ae_eq _ _ (coeFn_inclusionLp_sub_ae_eq _ (hX 2 3) (hX 3 2)))]
    with z hz
  rw [hz, coupledGaugeFixedOperator_apply_zero]
  simp only [Pi.add_apply, smul_eq_mul]
  push_cast
  ring

/-! ### Multiplication by a coordinate of a field -/

/-- **Multiplication by a coordinate of a field of `A_m^(k+1)`.** For `k ≥ 1` and a continuous
field `y` of `A_m^(k+1)`, multiplying `v ∈ H^(k+1)(ℂ)` by the coordinate `a` of `x_m + subRef y`
is almost everywhere multiplication by the complexified coordinate `y_a`. -/
theorem coeFn_inclusionLp_fieldMulCLM_subRef_ae_eq (hk : 1 ≤ k)
    (y : SobolevFieldSpace f m ((k : ℝ) + 1)) (a : Fin 4) (v : H^{(k : ℝ) + 1}(ℂ)) :
    ⇑(inclusionLp k.cast_nonneg (fieldMulCLM f m hk (SobolevFieldSpace.subRef y) a v))
      =ᵐ[volume] fun z ↦ (y z a : ℂ) * inclusionLp (by positivity) v z := by
  have h₁ : (0 : ℝ) ≤ k + 1 := by positivity
  have hs : (Module.finrank ℝ ℂ : ℝ) < 2 * ((k : ℝ) + 1) :=
    finrank_real_complex_lt_two_mul (by linarith [show (1 : ℝ) ≤ k from mod_cast hk])
  have hr := coeFn_inclusionLp_referenceMulCLM_ae_eq (f := f) (m := m) (k := k) a
    (inclusion (lt_add_one (k : ℝ)).le v)
  rw [inclusionLp_inclusion] at hr
  have hp := coeFn_inclusionLp_mulCLM hs h₁ (SobolevFieldSpace.subRef y a) v
  rw [← inclusionLp_inclusion (lt_add_one (k : ℝ)).le k.cast_nonneg] at hp
  filter_upwards [coeFn_inclusionLp_add_ae_eq _ hr hp,
    SobolevFieldSpace.coeFn_inclusionLp_subRef h₁ y a] with z hz hy
  rw [fieldMulCLM_apply hk hs, hz, hy]
  push_cast
  ring


/-- **Multiplication by a coordinate of a dilated field.** For `k ≥ 1`, `t > 0` and a continuous
field `x` of `A_m^(k+1)`, multiplying the dilate `w (t • ·)` by the coordinate `a` of the dilated
field `x (t •)` is `c_a` times the dilate of `x_a w`, where `c_a = ![t, t, 1, 1] a` is the factor
of the connection components. -/
theorem fieldMulCLM_subRef_dilate (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (a : Fin 4) (w : H^{(k : ℝ) + 1}(ℂ)) :
    fieldMulCLM f m hk (SobolevFieldSpace.subRef (SobolevFieldSpace.dilate ht x)) a
        (BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' w) =
      (![t, t, 1, 1] a : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne' (fieldMulCLM f m hk (SobolevFieldSpace.subRef x) a w) := by
  have h₁ : (0 : ℝ) ≤ k + 1 := by positivity
  refine ext_of_ae_eq_inclusionLp k.cast_nonneg ?_
  have hd := (Measure.quasiMeasurePreserving_smul volume ht.ne').ae_eq_comp
    (coeFn_inclusionLp_fieldMulCLM_subRef_ae_eq hk x a w)
  filter_upwards [coeFn_inclusionLp_fieldMulCLM_subRef_ae_eq hk _ a _,
    coeFn_inclusionLp_dilate h₁ w, coeFn_inclusionLp_smul_ae_eq _ _
    ((coeFn_inclusionLp_dilate k.cast_nonneg _).trans hd)] with z h₂ h₃ h₄
  rw [h₂, h₃, h₄, SobolevFieldSpace.coe_dilate]
  fin_cases a <;> simp [mul_assoc]

/-- **The dilation factor of the coupled gauge-fixing row.** For `k ≥ 1`, `t > 0`, a continuous
field `x` of `A_m^(k+1)` and a variation `h ∈ H^(k+1)(ℂ)⁴`, the gauge-fixing row at coupling
`t² c` of the dilated field `x (t •)`, applied to the dilated variation `(c_j h_j (t • ·))_j` with
`c_j = ![t, t, 1, 1] j`, is `t²` times the dilate of the gauge-fixing row at coupling `c` of `x`
applied to `h`. -/
theorem sobolevCoupledGaugeAdjoint_subRef_dilate (c : ℝ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledGaugeAdjoint f m (t ^ 2 * c) hk
        (SobolevFieldSpace.subRef (SobolevFieldSpace.dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (h j)) =
      ((t ^ 2 : ℝ) : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _
        ht.ne' (sobolevCoupledGaugeAdjoint f m c hk (SobolevFieldSpace.subRef x) h) := by
  simp only [sobolevCoupledGaugeAdjoint_apply, map_smul, lineDerivCLM_dilate,
    fieldMulCLM_subRef_dilate, map_add, map_sub]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ofReal_one, one_smul, smul_add, smul_sub, smul_smul]
  push_cast
  module

/-- **The gauge row at the large parameter.** For `k ≥ 1`, `t > 0`, a continuous field `x` of
`A_m^(k+1)` and a variation `h ∈ H^(k+1)(ℂ)⁴`, the gauge-fixing row at coupling `t²` of the
dilated field `x (t •)`, applied to the dilated variation `(c_j h_j (t • ·))_j` with
`c_j = ![t, t, 1, 1] j`, is `t²` times the dilate of the gauge adjoint `sobolevGaugeAdjoint` of
`x` applied to `h`. For `t = √(2 r)` this compares the gauge row at the coupling `2 r` of the
Seiberg–Witten equations in the coordinate normal to a curve with the gauge adjoint of the plane
vortex in the coordinate `w = √(2 r) y`. -/
theorem sobolevCoupledGaugeAdjoint_sq_subRef_dilate (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledGaugeAdjoint f m (t ^ 2) hk
        (SobolevFieldSpace.subRef (SobolevFieldSpace.dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (h j)) =
      ((t ^ 2 : ℝ) : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _
        ht.ne' (sobolevGaugeAdjoint f m hk (SobolevFieldSpace.subRef x) h) := by
  simpa using sobolevCoupledGaugeAdjoint_subRef_dilate 1 hk ht x h

end TauCeti.Vortex
