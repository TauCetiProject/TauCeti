/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.Coupled.GaugeAdjoint

/-!
# The coupled gauge-fixed vortex operator on the Sobolev scale and its dilation

A field `x = (b₁, b₂, p, q)` represents the connection `a = i (b₁ ds + b₂ dt)` and the section
`α = 2 (p + i q)`. At coupling `c`, the plane vortex equation is
`∂bar_a α = 0`, `*iF_a = c (1 - |α|²) / 8` (`TauCeti.Vortex.coupledEquation c`), and its gauge-fixed
linearization `TauCeti.Vortex.coupledGaugeFixedOperator c` consists of the gauge-fixing row
`d₀*_c`, the formal adjoint of the gauge action for the coefficient metric `|δb|² + c |δα|² / 4`,
followed by the three rows of the first variation `d₁,c` of the coupled equation
(`TauCeti.Vortex.hasDerivAt_coupledEquation`). Only the curvature row of `d₁,c` depends on the
coupling: it is `∂₂ h₀ - ∂₁ h₁ + c (p h₂ + q h₃)`, the variation of `*iF_a - c (1 - |α|²) / 8`,
while the two `∂bar` rows are those of the normalized equation. On the normal plane of a
pseudoholomorphic curve the equation arises at coupling `c = 2 r`, and the dilation `w = √(2 r) z`
normalizes it to coupling one (`TauCeti.Vortex.equation_dilateField_inv_sqrt`).

The gauge-fixing row `d₀*_c` is realized on the affine Sobolev field spaces
`A_m^(k+1) = x_m + H^(k+1)(ℂ)⁴` by `TauCeti.Vortex.sobolevCoupledGaugeAdjoint`, with its dilation
law. This file does the same for the three linearized rows and for the whole operator.

* **The Sobolev realization.** For `k ≥ 1` and complexified coordinates `y ∈ H^(k+1)(ℂ)⁴` of
  `x_m + y`, `TauCeti.Vortex.sobolevCoupledLinearizedEquation f m c hk y` is the bounded operator
  `d₁,c : H^(k+1)(ℂ)⁴ → H^k(ℂ)³`, and
  `TauCeti.Vortex.sobolevScaleCoupledGaugeFixedOperator f m c hk y : H^(k+1)(ℂ)⁴ → H^k(ℂ)⁴` is
  `d₀*_c ⊕ d₁,c`. At `c = 1` they are the operators `TauCeti.Vortex.sobolevLinearizedEquation` and
  `TauCeti.Vortex.sobolevScaleGaugeFixedOperator` of the normalized equation
  (`TauCeti.Vortex.sobolevCoupledLinearizedEquation_one`,
  `TauCeti.Vortex.sobolevScaleCoupledGaugeFixedOperator_one`), and on complexified coordinates of
  real fields they compute the pointwise operator `coupledGaugeFixedOperator c` almost everywhere
  (`TauCeti.Vortex.coeFn_inclusionLp_sobolevCoupledLinearizedEquation_ae_eq`,
  `TauCeti.Vortex.coeFn_inclusionLp_sobolevScaleCoupledGaugeFixedOperator_ae_eq`).
* **Dilation.** For `t > 0`, the dilation `z ↦ t • z` of fields
  (`TauCeti.Vortex.SobolevFieldSpace.dilate`) acts on the coordinates of a variation by
  `h_j ↦ c_j D_t h_j`, where `D_t` is the dilation `u ↦ u (t • ·)` of `H^s(ℂ)`
  (`BesselPotentialSpace.dilate`) and `c_j = ![t, t, 1, 1] j` is the weight of the connection
  components. Each derivative contributes a factor `t` (`BesselPotentialSpace.lineDerivCLM_dilate`)
  and multiplication by a coordinate of the dilated field the weight of that coordinate
  (`TauCeti.Vortex.SobolevFieldSpace.fieldMulCLM_subRef_dilate`). Hence, changing the coupling from
  `c` to `t² c`, the curvature row of `d₁` scales by `t²` and the two `∂bar` rows by `t`
  (`TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledLinearizedEquation_subRef_dilate`):

  `d₁,(t² c)(x(t •)) (c_j D_t h_j) = (t² D_t (d₁,c(x) h)₀, t D_t (d₁,c(x) h)₁, t D_t (d₁,c(x) h)₂)`,

  and the gauge-fixed operator has the row weights `(t², t², t, t)`
  (`TauCeti.Vortex.SobolevFieldSpace.sobolevScaleCoupledGaugeFixedOperator_subRef_dilate`). These
  are the Sobolev counterparts of the pointwise scaling
  `TauCeti.Vortex.coupledGaugeFixedOperator_dilateField`. For a field at coupling one, such as a
  plane vortex in the coordinate `w`, its dilate is a field at coupling `t²`, and its operator
  there is obtained from the normalized operators `sobolevLinearizedEquation` and
  `sobolevScaleGaugeFixedOperator` with these weights
  (`TauCeti.Vortex.SobolevFieldSpace.sobolevCoupledLinearizedEquation_sq_subRef_dilate`,
  `TauCeti.Vortex.SobolevFieldSpace.sobolevScaleCoupledGaugeFixedOperator_sq_subRef_dilate`). For
  `t = √(2 r)` this compares the gauge-fixed operator of the coupled equation in the physical
  coordinate with that of the plane vortex.

## Main definitions

* `TauCeti.Vortex.sobolevCoupledLinearizedEquation`: the linearized coupled vortex equation
  `H^(k+1)(ℂ)⁴ → H^k(ℂ)³`.
* `TauCeti.Vortex.sobolevScaleCoupledGaugeFixedOperator`: the coupled gauge-fixed operator
  `H^(k+1)(ℂ)⁴ → H^k(ℂ)⁴`.

## Main results

* `TauCeti.Vortex.coeFn_inclusionLp_sobolevScaleCoupledGaugeFixedOperator_ae_eq`: on real fields,
  the Sobolev operator computes `coupledGaugeFixedOperator c`.
* `TauCeti.Vortex.SobolevFieldSpace.sobolevScaleCoupledGaugeFixedOperator_subRef_dilate`: the
  dilation law with row weights `(t², t², t, t)`.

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

/-! ### The linearized coupled equation between Sobolev spaces -/

variable (f m) in
/-- **The linearized coupled vortex equation between Sobolev spaces.** For `k ≥ 1` and
complexified coordinates `y ∈ H^(k+1)(ℂ)⁴`, the complexified first variation `d₁,c` of the coupled
equation `TauCeti.Vortex.coupledEquation c` at `x_m + y`, the last three rows of
`TauCeti.Vortex.coupledGaugeFixedOperator c`, as a bounded operator `H^(k+1)(ℂ)⁴ → H^k(ℂ)³`. The
curvature row sends `h` to `∂₂ h₀ - ∂₁ h₁ + c ((x_m + y)₂ h₂ + (x_m + y)₃ h₃)`; the two `∂bar`
rows do not depend on `c` and are those of `TauCeti.Vortex.sobolevLinearizedEquation`, which is
the case `c = 1` (`sobolevCoupledLinearizedEquation_one`). -/
def sobolevCoupledLinearizedEquation (c : ℝ) (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] (Fin 3 → H^{(k : ℝ)}(ℂ)) :=
  pi ![(lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I).comp (proj 0) -
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1).comp (proj 1) +
      (c : ℂ) • ((fieldMulCLM f m hk y 2).comp (proj 2) + (fieldMulCLM f m hk y 3).comp (proj 3)),
    (proj 1).comp (sobolevLinearizedEquation f m hk y),
    (proj 2).comp (sobolevLinearizedEquation f m hk y)]

section apply

variable (c : ℝ) (hk : 1 ≤ k) (y h : Fin 4 → H^{(k : ℝ) + 1}(ℂ))

/-- The curvature row of `sobolevCoupledLinearizedEquation`, the variation of
`*iF_a - c (1 - |α|²) / 8`. -/
@[simp]
theorem sobolevCoupledLinearizedEquation_apply_zero :
    sobolevCoupledLinearizedEquation f m c hk y h 0 =
      lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I (h 0) -
        lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1 (h 1) +
        (c : ℂ) • (fieldMulCLM f m hk y 2 (h 2) + fieldMulCLM f m hk y 3 (h 3)) :=
  (rfl)

/-- The real `∂bar` row of `sobolevCoupledLinearizedEquation` does not depend on the coupling. -/
@[simp]
theorem sobolevCoupledLinearizedEquation_apply_one :
    sobolevCoupledLinearizedEquation f m c hk y h 1 = sobolevLinearizedEquation f m hk y h 1 :=
  (rfl)

/-- The imaginary `∂bar` row of `sobolevCoupledLinearizedEquation` does not depend on the
coupling. -/
@[simp]
theorem sobolevCoupledLinearizedEquation_apply_two :
    sobolevCoupledLinearizedEquation f m c hk y h 2 = sobolevLinearizedEquation f m hk y h 2 :=
  (rfl)

end apply

/-- At coupling one, the linearized coupled equation is the linearized equation
`sobolevLinearizedEquation` of the normalized vortex equation. -/
@[simp]
theorem sobolevCoupledLinearizedEquation_one (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledLinearizedEquation f m 1 hk y = sobolevLinearizedEquation f m hk y := by
  ext1 h
  funext i
  fin_cases i
  · simp [sobolevLinearizedEquation_apply_zero, add_assoc]
  · simp
  · simp

/-- **The Sobolev linearized coupled equation computes the pointwise one.** If the coordinates of
`u` and `w` are almost everywhere those of the real fields `y` and `h`, with `h` of class `C¹`,
then row `i` of `sobolevCoupledLinearizedEquation f m c hk u w` is almost everywhere row `i + 1` of
`coupledGaugeFixedOperator c (x_m + y) h`, the first variation of `coupledEquation c`. -/
theorem coeFn_inclusionLp_sobolevCoupledLinearizedEquation_ae_eq (c : ℝ) (hk : 1 ≤ k)
    {u w : Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {y h : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ))
    (hw : ∀ a, ⇑(inclusionLp (by positivity) (w a)) =ᵐ[volume] fun z ↦ (h z a : ℂ))
    (hh : ContDiff ℝ 1 h) (i : Fin 3) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k) (sobolevCoupledLinearizedEquation f m c hk u w i))
      =ᵐ[volume] fun z ↦ (coupledGaugeFixedOperator c (referenceField f m + y) h z i.succ : ℂ) := by
  have hs : (0 : ℝ) ≤ k := k.cast_nonneg
  have hd := coeFn_inclusionLp_sobolevLinearizedEquation_ae_eq (f := f) (m := m) hk hu hw hh
  fin_cases i
  · have hd₀ (b : Fin 4) (v : ℂ) := coeFn_inclusionLp_lineDerivCLM_ae_eq ENNReal.one_lt_two
      ENNReal.ofNat_ne_top hs (contDiff_euclidean.1 hh b) (hw b) v
    have hX (a b : Fin 4) := coeFn_inclusionLp_fieldMulCLM_ae_eq (f := f) (m := m) hk hu a (hw b)
    rw [Fin.zero_eta, sobolevCoupledLinearizedEquation_apply_zero]
    refine (coeFn_inclusionLp_add_ae_eq hs (coeFn_inclusionLp_sub_ae_eq hs (hd₀ 0 I) (hd₀ 1 1))
      (coeFn_inclusionLp_smul_ae_eq hs _ (coeFn_inclusionLp_add_ae_eq hs (hX 2 2) (hX 3 3)))).trans
      (.of_forall fun z ↦ ?_)
    simp [coupledGaugeFixedOperator_apply, linearizedEquation_apply_zero]
    ring
  · simpa [coupledGaugeFixedOperator_apply] using hd 1
  · simpa [coupledGaugeFixedOperator_apply] using hd 2

/-! ### The coupled gauge-fixed operator between Sobolev spaces -/

variable (f m) in
/-- **The coupled gauge-fixed vortex operator between Sobolev spaces.** For `k ≥ 1` and
complexified coordinates `y ∈ H^(k+1)(ℂ)⁴`, the complexified gauge-fixed operator
`d₀*_c ⊕ d₁,c` (`TauCeti.Vortex.coupledGaugeFixedOperator c`) at `x_m + y`, as a bounded operator
`H^(k+1)(ℂ)⁴ → H^k(ℂ)⁴`: the gauge-fixing row `sobolevCoupledGaugeAdjoint` followed by the three
rows of `sobolevCoupledLinearizedEquation`. At `c = 1` it is `sobolevScaleGaugeFixedOperator`
(`sobolevScaleCoupledGaugeFixedOperator_one`). -/
def sobolevScaleCoupledGaugeFixedOperator (c : ℝ) (hk : 1 ≤ k)
    (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] (Fin 4 → H^{(k : ℝ)}(ℂ)) :=
  pi ![sobolevCoupledGaugeAdjoint f m c hk y,
    (proj 0).comp (sobolevCoupledLinearizedEquation f m c hk y),
    (proj 1).comp (sobolevCoupledLinearizedEquation f m c hk y),
    (proj 2).comp (sobolevCoupledLinearizedEquation f m c hk y)]

section apply

variable (c : ℝ) (hk : 1 ≤ k) (y h : Fin 4 → H^{(k : ℝ) + 1}(ℂ))

/-- The gauge-fixing row of `sobolevScaleCoupledGaugeFixedOperator`. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedOperator_apply_zero :
    sobolevScaleCoupledGaugeFixedOperator f m c hk y h 0 =
      sobolevCoupledGaugeAdjoint f m c hk y h :=
  (rfl)

/-- The curvature row of `sobolevScaleCoupledGaugeFixedOperator`. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedOperator_apply_one :
    sobolevScaleCoupledGaugeFixedOperator f m c hk y h 1 =
      sobolevCoupledLinearizedEquation f m c hk y h 0 :=
  (rfl)

/-- The real `∂bar` row of `sobolevScaleCoupledGaugeFixedOperator`. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedOperator_apply_two :
    sobolevScaleCoupledGaugeFixedOperator f m c hk y h 2 =
      sobolevCoupledLinearizedEquation f m c hk y h 1 :=
  (rfl)

/-- The imaginary `∂bar` row of `sobolevScaleCoupledGaugeFixedOperator`. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedOperator_apply_three :
    sobolevScaleCoupledGaugeFixedOperator f m c hk y h 3 =
      sobolevCoupledLinearizedEquation f m c hk y h 2 :=
  (rfl)

end apply

/-- At coupling one, the coupled gauge-fixed operator is the gauge-fixed operator
`sobolevScaleGaugeFixedOperator` of the normalized vortex equation. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedOperator_one (hk : 1 ≤ k)
    (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevScaleCoupledGaugeFixedOperator f m 1 hk y = sobolevScaleGaugeFixedOperator f m hk y := by
  ext1 h
  funext a
  fin_cases a <;> simp

/-- **The Sobolev coupled gauge-fixed operator computes the pointwise one.** If the coordinates of
`u` and `w` are almost everywhere those of the real fields `y` and `h`, with `h` of class `C¹`,
then `sobolevScaleCoupledGaugeFixedOperator f m c hk u w` is almost everywhere the gauge-fixed
operator `coupledGaugeFixedOperator c (x_m + y) h`. -/
theorem coeFn_inclusionLp_sobolevScaleCoupledGaugeFixedOperator_ae_eq (c : ℝ) (hk : 1 ≤ k)
    {u w : Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {y h : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ))
    (hw : ∀ a, ⇑(inclusionLp (by positivity) (w a)) =ᵐ[volume] fun z ↦ (h z a : ℂ))
    (hh : ContDiff ℝ 1 h) (a : Fin 4) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k)
        (sobolevScaleCoupledGaugeFixedOperator f m c hk u w a))
      =ᵐ[volume] fun z ↦ (coupledGaugeFixedOperator c (referenceField f m + y) h z a : ℂ) := by
  have hd := coeFn_inclusionLp_sobolevCoupledLinearizedEquation_ae_eq (f := f) (m := m) c hk hu
    hw hh
  fin_cases a
  · simpa using coeFn_inclusionLp_sobolevCoupledGaugeAdjoint_ae_eq (f := f) (m := m) c hk hu hw
      (contDiff_euclidean.1 hh 0) (contDiff_euclidean.1 hh 1)
  · simpa using hd 0
  · simpa using hd 1
  · simpa using hd 2

namespace SobolevFieldSpace

/-! ### Dilation of the coupled gauge-fixed operator -/

/-- **The dilation of the linearized coupled equation.** For `t > 0`, the linearized coupled
equation at coupling `t² c`, at the coordinates of the dilated field `x(t •)` and on the dilated
variation `c_j D_t h_j` (with `c_j = ![t, t, 1, 1] j`), is the dilate of the linearized equation
at coupling `c` at `x` on `h`, with its curvature row multiplied by `t²` and its two `∂bar` rows by
`t`. -/
theorem sobolevCoupledLinearizedEquation_subRef_dilate (c : ℝ) (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledLinearizedEquation f m (t ^ 2 * c) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (h j)) =
      fun i ↦ (![t ^ 2, t, t] i : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne'
          (sobolevCoupledLinearizedEquation f m c hk (subRef x) h i) := by
  funext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      sobolevCoupledLinearizedEquation_apply_zero, sobolevCoupledLinearizedEquation_apply_one,
      sobolevCoupledLinearizedEquation_apply_two, sobolevLinearizedEquation_apply_one,
      sobolevLinearizedEquation_apply_two, map_smul, map_add, map_sub, fieldMulCLM_subRef_dilate,
      lineDerivCLM_dilate] <;>
    simp only [Matrix.cons_val] <;>
    push_cast <;>
    module

/-- **The dilation of the coupled gauge-fixed operator.** For `t > 0`, the coupled gauge-fixed
operator at coupling `t² c`, at the coordinates of the dilated field `x(t •)` and on the dilated
variation `c_j D_t h_j` (with `c_j = ![t, t, 1, 1] j`), is the dilate of the operator at coupling
`c` at `x` on `h`, with its gauge-fixing and curvature rows multiplied by `t²` and its two `∂bar`
rows by `t`. This is the Sobolev counterpart of `coupledGaugeFixedOperator_dilateField`. -/
theorem sobolevScaleCoupledGaugeFixedOperator_subRef_dilate (c : ℝ) (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevScaleCoupledGaugeFixedOperator f m (t ^ 2 * c) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (h j)) =
      fun a ↦ (![t ^ 2, t ^ 2, t, t] a : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne'
          (sobolevScaleCoupledGaugeFixedOperator f m c hk (subRef x) h a) := by
  have hd := sobolevCoupledLinearizedEquation_subRef_dilate c hk ht x h
  funext a
  fin_cases a
  · simpa using sobolevCoupledGaugeAdjoint_subRef_dilate c hk ht x h
  · simpa using congrFun hd 0
  · simpa using congrFun hd 1
  · simpa using congrFun hd 2

/-- **The linearized coupled equation of a dilated field at coupling one.** For `t > 0`, the
linearized coupled equation at coupling `t²`, at the coordinates of the dilated field `x(t •)` and
on the dilated variation `c_j D_t h_j`, is the dilate of the normalized linearized equation
`sobolevLinearizedEquation` at `x` on `h`, with row weights `(t², t, t)`. -/
theorem sobolevCoupledLinearizedEquation_sq_subRef_dilate (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevCoupledLinearizedEquation f m (t ^ 2) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (h j)) =
      fun i ↦ (![t ^ 2, t, t] i : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne' (sobolevLinearizedEquation f m hk (subRef x) h i) := by
  simpa using sobolevCoupledLinearizedEquation_subRef_dilate 1 hk ht x h

/-- **The coupled gauge-fixed operator of a dilated field at coupling one.** For `t > 0`, the
coupled gauge-fixed operator at coupling `t²`, at the coordinates of the dilated field `x(t •)` and
on the dilated variation `c_j D_t h_j`, is the dilate of the normalized gauge-fixed operator
`sobolevScaleGaugeFixedOperator` at `x` on `h`, with row weights `(t², t², t, t)`. For
`t = √(2 r)` this compares the gauge-fixed operator at coupling `2 r` in the physical coordinate
with that of the plane vortex equation. -/
theorem sobolevScaleCoupledGaugeFixedOperator_sq_subRef_dilate (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (h : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevScaleCoupledGaugeFixedOperator f m (t ^ 2) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (h j)) =
      fun a ↦ (![t ^ 2, t ^ 2, t, t] a : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne' (sobolevScaleGaugeFixedOperator f m hk (subRef x) h a) := by
  simpa using sobolevScaleCoupledGaugeFixedOperator_subRef_dilate 1 hk ht x h

end SobolevFieldSpace

end TauCeti.Vortex
