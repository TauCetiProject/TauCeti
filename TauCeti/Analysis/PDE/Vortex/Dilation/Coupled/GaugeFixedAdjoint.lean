/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.Coupled.GaugeFixedOperator
import TauCeti.Analysis.Sobolev.BesselPotential.LineDeriv

/-!
# The formal adjoint of the coupled gauge-fixed vortex operator on the Sobolev scale

A field `x = (b₁, b₂, p, q)` represents the connection `a = i (b₁ ds + b₂ dt)` and the section
`α = 2 (p + i q)`. At coupling `c` the gauge-fixed linearization `L_c`
(`TauCeti.Vortex.coupledGaugeFixedOperator c`) of the plane vortex equation
`∂bar_a α = 0`, `*iF_a = c (1 - |α|²) / 8` has, for the coefficient metric
`|δb|² + c |δα|² / 4` (`TauCeti.Vortex.coupledMetric c`) on the variations and on the target
alike, the formal adjoint `L_c^†` (`TauCeti.Vortex.coupledGaugeFixedAdjoint c`). On the normal
plane of a pseudoholomorphic curve the equation arises at coupling `c = 2 r = λ²`, and the inverse
of `L_c L_c^†` is the one controlled by the rescaled norms of Taubes's gluing construction. The
operator `L_c` is realized on the affine Sobolev field spaces `A_m^(k+1) = x_m + H^(k+1)(ℂ)⁴` by
`TauCeti.Vortex.sobolevScaleCoupledGaugeFixedOperator`. This file does the same for `L_c^†`.

* **The Sobolev realization.** For `k ≥ 1` and complexified coordinates `y ∈ H^(k+1)(ℂ)⁴` of
  `x_m + y`, `TauCeti.Vortex.sobolevScaleCoupledGaugeFixedAdjoint f m c hk y` is the bounded
  operator `L_c^† : H^(k+1)(ℂ)⁴ → H^k(ℂ)⁴`. Its two connection rows are
  `-∂₁ η₀ - ∂₂ η₁ + c (p η₃ - q η₂)` and `-∂₂ η₀ + ∂₁ η₁ - c (p η₂ + q η₃)`, and its two section
  rows, which do not depend on `c`, are those of the normalized adjoint
  `TauCeti.Vortex.gaugeFixedAdjoint`. On complexified coordinates of real fields it computes the
  pointwise operator `coupledGaugeFixedAdjoint c` almost everywhere
  (`TauCeti.Vortex.coeFn_inclusionLp_sobolevScaleCoupledGaugeFixedAdjoint_ae_eq`).
* **Duality.** When the coordinates `y` are real, `L_c` and `L_c^†` are adjoint for the `L²`
  pairing weighted by the coefficient metric, `⟨L_c h, η⟩_c = ⟨h, L_c^† η⟩_c` with the weights
  `(1, 1, c, c)` on the four coordinates, for all `h, η ∈ H^(k+1)(ℂ)⁴`
  (`TauCeti.Vortex.sum_mul_inner_sobolevScaleCoupledGaugeFixedOperator_eq`). Derivatives are
  skew-adjoint on `H^(k+1)(ℂ)`
  (`BesselPotentialSpace.inner_inclusionLp_lineDerivCLM_right_eq_neg_left`), and multiplication by
  a real coordinate of the field is self-adjoint
  (`TauCeti.Vortex.inner_inclusionLp_fieldMulCLM_right_eq_left`). This is the Sobolev counterpart
  of the pointwise Green identity `TauCeti.Vortex.coupledMetric_coupledGaugeFixedOperator_eq`.
* **Dilation.** For `t > 0`, the dilation `z ↦ t • z` of fields
  (`TauCeti.Vortex.SobolevFieldSpace.dilate`) acts on the coordinates of a variation by
  `η_j ↦ c_j D_t η_j`, where `D_t` is the dilation `u ↦ u (t • ·)` of `H^s(ℂ)`
  (`BesselPotentialSpace.dilate`) and `c_j = ![t, t, 1, 1] j`. Changing the coupling from `c` to
  `t² c`, the adjoint has the row weights `(t², t², t, t)` of the operator
  (`TauCeti.Vortex.SobolevFieldSpace.sobolevScaleCoupledGaugeFixedAdjoint_subRef_dilate`):

  `L_(t² c)^†(x(t •)) (c_j D_t η_j) = (t² D_t (L_c^† η)₀, t² D_t (L_c^† η)₁, t D_t (L_c^† η)₂,
    t D_t (L_c^† η)₃)`.

  This is the Sobolev counterpart of the pointwise scaling
  `TauCeti.Vortex.coupledGaugeFixedAdjoint_dilateField`. For a field at coupling one, such as a
  plane vortex in the coordinate `w`, its dilate is a field at coupling `t²`
  (`TauCeti.Vortex.SobolevFieldSpace.sobolevScaleCoupledGaugeFixedAdjoint_sq_subRef_dilate`); for
  `t = √(2 r)` this compares the adjoint of the coupled operator in the physical coordinate with
  that of the plane vortex.

## Main definitions

* `TauCeti.Vortex.sobolevScaleCoupledGaugeFixedAdjoint`: the formal adjoint of the coupled
  gauge-fixed operator, `H^(k+1)(ℂ)⁴ → H^k(ℂ)⁴`.

## Main results

* `TauCeti.Vortex.coeFn_inclusionLp_sobolevScaleCoupledGaugeFixedAdjoint_ae_eq`: on real fields, the
  Sobolev operator computes `coupledGaugeFixedAdjoint c`.
* `TauCeti.Vortex.sum_mul_inner_sobolevScaleCoupledGaugeFixedOperator_eq`: it is the adjoint of
  `sobolevScaleCoupledGaugeFixedOperator` for the `L²` pairing of the coefficient metric.
* `TauCeti.Vortex.SobolevFieldSpace.sobolevScaleCoupledGaugeFixedAdjoint_subRef_dilate`: the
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

/-! ### The coupled adjoint between Sobolev spaces -/

variable (f m) in
/-- **The formal adjoint of the coupled gauge-fixed operator between Sobolev spaces.** For
`k ≥ 1` and complexified coordinates `y ∈ H^(k+1)(ℂ)⁴`, the complexified formal adjoint `L_c^†`
(`TauCeti.Vortex.coupledGaugeFixedAdjoint c`) at `x_m + y`, as a bounded operator
`H^(k+1)(ℂ)⁴ → H^k(ℂ)⁴`. Writing `X_a` for multiplication by the coordinate `a` of `x_m + y`, it
sends `η` to
`(-∂₁ η₀ - ∂₂ η₁ + c (X₂ η₃ - X₃ η₂), -∂₂ η₀ + ∂₁ η₁ - c (X₂ η₂ + X₃ η₃),
  -∂₁ η₂ - ∂₂ η₃ - X₁ η₂ + X₀ η₃ - X₃ η₀ + X₂ η₁,
  -∂₁ η₃ + ∂₂ η₂ - X₀ η₂ - X₁ η₃ + X₂ η₀ + X₃ η₁)`.
It acts on complexified coordinates and is distinct from the realization
`TauCeti.Vortex.sobolevGaugeFixedAdjoint : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)` of the normalized adjoint with an
`L∞` coefficient. -/
def sobolevScaleCoupledGaugeFixedAdjoint (c : ℝ) (hk : 1 ≤ k) (y : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] (Fin 4 → H^{(k : ℝ)}(ℂ)) :=
  let D (v : ℂ) (b : Fin 4) : (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] H^{(k : ℝ)}(ℂ) :=
    (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v).comp (proj b)
  let X (a b : Fin 4) : (Fin 4 → H^{(k : ℝ) + 1}(ℂ)) →L[ℂ] H^{(k : ℝ)}(ℂ) :=
    (fieldMulCLM f m hk y a).comp (proj b)
  pi ![-D 1 0 - D I 1 + (c : ℂ) • (X 2 3 - X 3 2),
    -D I 0 + D 1 1 - (c : ℂ) • (X 2 2 + X 3 3),
    -D 1 2 - D I 3 - X 1 2 + X 0 3 - X 3 0 + X 2 1,
    -D 1 3 + D I 2 - X 0 2 - X 1 3 + X 2 0 + X 3 1]

section apply

variable (c : ℝ) (hk : 1 ≤ k) (y η : Fin 4 → H^{(k : ℝ) + 1}(ℂ))

/-- The first connection row of `sobolevScaleCoupledGaugeFixedAdjoint`. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedAdjoint_apply_zero :
    sobolevScaleCoupledGaugeFixedAdjoint f m c hk y η 0 =
      -lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1 (η 0) -
        lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I (η 1) +
        (c : ℂ) • (fieldMulCLM f m hk y 2 (η 3) - fieldMulCLM f m hk y 3 (η 2)) :=
  (rfl)

/-- The second connection row of `sobolevScaleCoupledGaugeFixedAdjoint`. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedAdjoint_apply_one :
    sobolevScaleCoupledGaugeFixedAdjoint f m c hk y η 1 =
      -lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I (η 0) +
        lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1 (η 1) -
        (c : ℂ) • (fieldMulCLM f m hk y 2 (η 2) + fieldMulCLM f m hk y 3 (η 3)) :=
  (rfl)

/-- The real section row of `sobolevScaleCoupledGaugeFixedAdjoint`, which does not depend on the
coupling. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedAdjoint_apply_two :
    sobolevScaleCoupledGaugeFixedAdjoint f m c hk y η 2 =
      -lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1 (η 2) -
        lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I (η 3) -
        fieldMulCLM f m hk y 1 (η 2) + fieldMulCLM f m hk y 0 (η 3) -
        fieldMulCLM f m hk y 3 (η 0) + fieldMulCLM f m hk y 2 (η 1) :=
  (rfl)

/-- The imaginary section row of `sobolevScaleCoupledGaugeFixedAdjoint`, which does not depend on
the coupling. -/
@[simp]
theorem sobolevScaleCoupledGaugeFixedAdjoint_apply_three :
    sobolevScaleCoupledGaugeFixedAdjoint f m c hk y η 3 =
      -lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top 1 (η 3) +
        lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top I (η 2) -
        fieldMulCLM f m hk y 0 (η 2) - fieldMulCLM f m hk y 1 (η 3) +
        fieldMulCLM f m hk y 2 (η 0) + fieldMulCLM f m hk y 3 (η 1) :=
  (rfl)

end apply

/-- **The Sobolev coupled adjoint computes the pointwise one.** If the coordinates of `u` and `w`
are almost everywhere those of the real fields `y` and `η`, with `η` of class `C¹`, then
`sobolevScaleCoupledGaugeFixedAdjoint f m c hk u w` is almost everywhere the formal adjoint
`coupledGaugeFixedAdjoint c (x_m + y) η`. -/
theorem coeFn_inclusionLp_sobolevScaleCoupledGaugeFixedAdjoint_ae_eq (c : ℝ) (hk : 1 ≤ k)
    {u w : Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {y η : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ))
    (hw : ∀ a, ⇑(inclusionLp (by positivity) (w a)) =ᵐ[volume] fun z ↦ (η z a : ℂ))
    (hη : ContDiff ℝ 1 η) (a : Fin 4) :
    ⇑(inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k)
        (sobolevScaleCoupledGaugeFixedAdjoint f m c hk u w a))
      =ᵐ[volume] fun z ↦ (coupledGaugeFixedAdjoint c (referenceField f m + y) η z a : ℂ) := by
  have hs : (0 : ℝ) ≤ k := k.cast_nonneg
  have hd (b : Fin 4) (v : ℂ) := coeFn_inclusionLp_lineDerivCLM_ae_eq ENNReal.one_lt_two
    ENNReal.ofNat_ne_top hs (contDiff_euclidean.1 hη b) (hw b) v
  have hX (a b : Fin 4) := coeFn_inclusionLp_fieldMulCLM_ae_eq (f := f) (m := m) hk hu a (hw b)
  fin_cases a
  · rw [Fin.zero_eta, sobolevScaleCoupledGaugeFixedAdjoint_apply_zero]
    refine (coeFn_inclusionLp_add_ae_eq hs (coeFn_inclusionLp_sub_ae_eq hs
      (coeFn_inclusionLp_neg_ae_eq hs (hd 0 1)) (hd 1 I))
      (coeFn_inclusionLp_smul_ae_eq hs _ (coeFn_inclusionLp_sub_ae_eq hs (hX 2 3) (hX 3 2)))).trans
      (.of_forall fun z ↦ ?_)
    simp only [coupledGaugeFixedAdjoint_apply_zero]
    push_cast
    ring
  · rw [Fin.mk_one, sobolevScaleCoupledGaugeFixedAdjoint_apply_one]
    refine (coeFn_inclusionLp_sub_ae_eq hs (coeFn_inclusionLp_add_ae_eq hs
      (coeFn_inclusionLp_neg_ae_eq hs (hd 0 I)) (hd 1 1))
      (coeFn_inclusionLp_smul_ae_eq hs _ (coeFn_inclusionLp_add_ae_eq hs (hX 2 2) (hX 3 3)))).trans
      (.of_forall fun z ↦ ?_)
    simp only [coupledGaugeFixedAdjoint_apply_one]
    push_cast
    ring
  · simp only [Fin.reduceFinMk]
    rw [sobolevScaleCoupledGaugeFixedAdjoint_apply_two]
    have hD := coeFn_inclusionLp_sub_ae_eq hs (coeFn_inclusionLp_neg_ae_eq hs (hd 2 1)) (hd 3 I)
    refine (coeFn_inclusionLp_add_ae_eq hs (coeFn_inclusionLp_sub_ae_eq hs
      (coeFn_inclusionLp_add_ae_eq hs (coeFn_inclusionLp_sub_ae_eq hs hD (hX 1 2)) (hX 0 3))
      (hX 3 0)) (hX 2 1)).trans (.of_forall fun z ↦ ?_)
    simp only [coupledGaugeFixedAdjoint_apply, PiLp.add_apply, gaugeFixedAdjoint_apply_two,
      Matrix.cons_val, add_zero]
    push_cast
    ring
  · simp only [Fin.reduceFinMk]
    rw [sobolevScaleCoupledGaugeFixedAdjoint_apply_three]
    have hD := coeFn_inclusionLp_add_ae_eq hs (coeFn_inclusionLp_neg_ae_eq hs (hd 3 1)) (hd 2 I)
    refine (coeFn_inclusionLp_add_ae_eq hs (coeFn_inclusionLp_add_ae_eq hs
      (coeFn_inclusionLp_sub_ae_eq hs (coeFn_inclusionLp_sub_ae_eq hs hD (hX 0 2)) (hX 1 3))
      (hX 2 0)) (hX 3 1)).trans (.of_forall fun z ↦ ?_)
    simp only [coupledGaugeFixedAdjoint_apply, PiLp.add_apply, gaugeFixedAdjoint_apply_three,
      Matrix.cons_val, add_zero]
    push_cast
    ring

/-! ### Duality -/

/-- **The coupled adjoint is the `L²` adjoint of the coupled operator for the coefficient
metric.** If the coordinates of `u` are almost everywhere those of the real field `y`, then for all
`h, η ∈ H^(k+1)(ℂ)⁴`, `⟨L_c h, η⟩_c = ⟨h, L_c^† η⟩_c`, where `⟨·, ·⟩_c` is the sum of the `L²`
inner products of the four coordinates with the weights `(1, 1, c, c)` of the coefficient metric
`coupledMetric c`, on the target of `L_c` as on its domain. -/
theorem sum_mul_inner_sobolevScaleCoupledGaugeFixedOperator_eq (c : ℝ) (hk : 1 ≤ k)
    {u : Fin 4 → H^{(k : ℝ) + 1}(ℂ)} {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ∀ a, ⇑(inclusionLp (by positivity) (u a)) =ᵐ[volume] fun z ↦ (y z a : ℂ))
    (h η : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    ∑ a, (![1, 1, c, c] a : ℂ) *
        inner ℂ (inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k)
          (sobolevScaleCoupledGaugeFixedOperator f m c hk u h a))
          (inclusionLp (by positivity) (η a)) =
      ∑ a, (![1, 1, c, c] a : ℂ) *
        inner ℂ (inclusionLp (by positivity) (h a))
          (inclusionLp (k.cast_nonneg : (0 : ℝ) ≤ k)
            (sobolevScaleCoupledGaugeFixedAdjoint f m c hk u η a)) := by
  simp only [Fin.sum_univ_four, Matrix.cons_val, sobolevScaleCoupledGaugeFixedOperator_apply_zero,
    sobolevScaleCoupledGaugeFixedOperator_apply_one,
    sobolevScaleCoupledGaugeFixedOperator_apply_two,
    sobolevScaleCoupledGaugeFixedOperator_apply_three, sobolevCoupledGaugeAdjoint_apply,
    sobolevCoupledLinearizedEquation_apply_zero, sobolevCoupledLinearizedEquation_apply_one,
    sobolevCoupledLinearizedEquation_apply_two, sobolevLinearizedEquation_apply_one,
    sobolevLinearizedEquation_apply_two, sobolevScaleCoupledGaugeFixedAdjoint_apply_zero,
    sobolevScaleCoupledGaugeFixedAdjoint_apply_one, sobolevScaleCoupledGaugeFixedAdjoint_apply_two,
    sobolevScaleCoupledGaugeFixedAdjoint_apply_three, map_add, map_sub, map_neg, map_smul,
    inner_add_left, inner_sub_left, inner_smul_left, inner_add_right,
    inner_sub_right, inner_neg_right, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_one,
    inner_inclusionLp_lineDerivCLM_right_eq_neg_left k.cast_nonneg,
    inner_inclusionLp_fieldMulCLM_right_eq_left hk hu]
  ring

namespace SobolevFieldSpace

/-! ### Dilation of the coupled adjoint -/

/-- **The dilation of the coupled adjoint.** For `t > 0`, the formal adjoint of the coupled
gauge-fixed operator at coupling `t² c`, at the coordinates of the dilated field `x(t •)` and on
the dilated variation `c_j D_t η_j` (with `c_j = ![t, t, 1, 1] j`), is the dilate of the adjoint at
coupling `c` at `x` on `η`, with its two connection rows multiplied by `t²` and its two section
rows by `t`. This is the Sobolev counterpart of `coupledGaugeFixedAdjoint_dilateField`. -/
theorem sobolevScaleCoupledGaugeFixedAdjoint_subRef_dilate (c : ℝ) (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (η : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevScaleCoupledGaugeFixedAdjoint f m (t ^ 2 * c) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (η j)) =
      fun a ↦ (![t ^ 2, t ^ 2, t, t] a : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne'
          (sobolevScaleCoupledGaugeFixedAdjoint f m c hk (subRef x) η a) := by
  funext a
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      sobolevScaleCoupledGaugeFixedAdjoint_apply_zero,
      sobolevScaleCoupledGaugeFixedAdjoint_apply_one,
      sobolevScaleCoupledGaugeFixedAdjoint_apply_two,
      sobolevScaleCoupledGaugeFixedAdjoint_apply_three,
      map_smul, map_add, map_sub, map_neg, fieldMulCLM_subRef_dilate, lineDerivCLM_dilate] <;>
    simp only [Matrix.cons_val] <;>
    push_cast <;>
    module

/-- **The coupled adjoint of a dilated field at coupling one.** For `t > 0`, the formal adjoint at
coupling `t²`, at the coordinates of the dilated field `x(t •)` and on the dilated variation
`c_j D_t η_j`, is the dilate of the adjoint at coupling one at `x` on `η`, with row weights
`(t², t², t, t)`. For `t = √(2 r)` this compares the adjoint of the gauge-fixed operator at
coupling `2 r` in the physical coordinate with that of the plane vortex equation. -/
theorem sobolevScaleCoupledGaugeFixedAdjoint_sq_subRef_dilate (hk : 1 ≤ k) (ht : 0 < t)
    (x : SobolevFieldSpace f m ((k : ℝ) + 1)) (η : Fin 4 → H^{(k : ℝ) + 1}(ℂ)) :
    sobolevScaleCoupledGaugeFixedAdjoint f m (t ^ 2) hk (subRef (dilate ht x))
        (fun j ↦ (![t, t, 1, 1] j : ℂ) •
          BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two ENNReal.ofNat_ne_top _ ht.ne' (η j)) =
      fun a ↦ (![t ^ 2, t ^ 2, t, t] a : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top _ ht.ne'
          (sobolevScaleCoupledGaugeFixedAdjoint f m 1 hk (subRef x) η a) := by
  simpa using sobolevScaleCoupledGaugeFixedAdjoint_subRef_dilate 1 hk ht x η

end SobolevFieldSpace

end TauCeti.Vortex
