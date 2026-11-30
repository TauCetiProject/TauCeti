/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.Sobolev
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.FieldTopology
public import TauCeti.Analysis.Sobolev.BesselPotential.Dilation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Dilations in the coordinates of the affine Sobolev field space

The continuous framed degree-`m` plane vortex fields of `A_m^s = x_m + H^s(ℂ; ℝ⁴)` form the
topological space `TauCeti.Vortex.SobolevFieldSpace f m s`, whose topology is that of the four
coordinates of `x - x_m` in the complex Bessel-potential space `H^s(ℂ)`
(`TauCeti.Vortex.SobolevFieldSpace.subRef`). Pulling a field back by the dilation `z ↦ t • z`,
`t > 0`, maps `A_m^s` to itself (`TauCeti.Vortex.dilateFramedField`): it composes each component
with the dilation and multiplies the two connection components `b₁, b₂` by `t`. This file computes
the dilation in these coordinates and the Sobolev norm factors it introduces.

* **Dilation of the continuous fields.** For `t > 0`, `x ↦ dilateField t x` is a map
  `TauCeti.Vortex.SobolevFieldSpace.dilate` of the continuous fields of `A_m^s`, with
  `dilate t (dilate t' x) = dilate (t * t') x`.
* **Coordinates.** For `s ≥ 0` the coordinates of the dilated field are
  `subRef (dilate t x) j = c_j • D_t (subRef x j) + subRef (dilate t x_m) j`, where `D_t` is the
  dilation `u ↦ u (t • ·)` of `H^s(ℂ)` (`BesselPotentialSpace.dilate`), `c_j = ![t, t, 1, 1] j`
  is the factor of the connection components, and the last term, the coordinates of the dilated
  reference field `x_m(t •)`, is constant: `x_m(t •) - x_m` is a compactly supported smooth field
  (`TauCeti.Vortex.SobolevFieldSpace.subRef_dilate`). So in the coordinates of `A_m^s` the dilation
  is a continuous affine map, and the dilation is a homeomorphism of `A_m^s`
  (`TauCeti.Vortex.SobolevFieldSpace.dilateHomeomorph`).
* **Norm factors.** Differences of coordinates are dilated linearly
  (`TauCeti.Vortex.SobolevFieldSpace.subRef_dilate_sub_subRef_dilate`). Since the plane has real
  dimension `2`, the two-sided bound of the `H^s` norm of a dilate gives, for every coordinate `j`,

  `c_j² t⁻² min 1 (t^(2s)) ‖u_j‖² ≤ ‖c_j D_t u_j‖² ≤ c_j² t⁻² max 1 (t^(2s)) ‖u_j‖²`

  for the difference `u_j = subRef x j - subRef y j` of two fields
  (`TauCeti.Vortex.SobolevFieldSpace.norm_subRef_dilate_sub_subRef_dilate_sq_le`,
  `TauCeti.Vortex.SobolevFieldSpace.le_norm_subRef_dilate_sub_subRef_dilate_sq`). The factor
  `t⁻²` is the change of area, `t^(2s)` the scaling of `s` derivatives and `c_j² = t²` on the
  connection components the weight of the connection one-form.

For the large parameter `r` of the Seiberg–Witten equations, the plane vortex equations arise in the
coordinate `w = √(2r) y` normal to a curve (`TauCeti.Vortex.equation_dilateField_inv_sqrt`), so
these are the factors by which a field of `A_m^s` in the vortex coordinate `w` and its pullback to
the physical coordinate `y`, the dilation by `t = √(2r)`, are compared in the same Sobolev norm.

## Main declarations

* `TauCeti.Vortex.SobolevFieldSpace.reference`: the reference field `x_m` as a continuous field of
  `A_m^s`, with coordinates `0`.
* `TauCeti.Vortex.SobolevFieldSpace.dilate`: the dilation of a continuous field of `A_m^s`.
* `TauCeti.Vortex.SobolevFieldSpace.subRef_dilate`: its coordinates.
* `TauCeti.Vortex.SobolevFieldSpace.norm_subRef_dilate_sub_subRef_dilate_sq_le`,
  `TauCeti.Vortex.SobolevFieldSpace.le_norm_subRef_dilate_sub_subRef_dilate_sq`: the norm factors.
* `TauCeti.Vortex.SobolevFieldSpace.dilateHomeomorph`: the dilation as a homeomorphism of `A_m^s`.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334 (the rescaling to the vortex coordinate).
-/

public section

noncomputable section

open MeasureTheory Module BesselPotentialSpace
open scoped BesselPotentialSpace ENNReal

namespace TauCeti.Vortex

namespace SobolevFieldSpace

variable {f : ContDiffBump (0 : ℝ)} {m : ℕ} {s t t' : ℝ}

/-! ### The reference field -/

variable (f m s) in
/-- **The reference field `x_m` as a continuous field of `A_m^s`**, the base point of the
coordinates of `A_m^s` (`SobolevFieldSpace.subRef_reference`). -/
def reference : SobolevFieldSpace f m s :=
  ⟨referenceField f m, referenceField_mem_framedFieldSpace f m s,
    (contDiff_referenceField f m).continuous⟩

@[simp]
theorem coe_reference : ⇑(reference f m s) = referenceField f m :=
  (rfl)

/-- The coordinates of the reference field vanish. -/
@[simp]
theorem subRef_reference (h : 0 ≤ s) (j : Fin 4) : subRef (reference f m s) j = 0 := by
  rw [subRef_eq_iff h, map_zero, toLp_zero]
  exact (Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)).trans (.of_forall fun z ↦ by simp)

/-! ### Dilation of the continuous fields -/

/-- **Dilation of the continuous fields of `A_m^s`.** For `t > 0`, the pullback `dilateField t x`
of a continuous field `x` of `A_m^s` by `z ↦ t • z`, which multiplies the connection components
by `t`, is a continuous field of `A_m^s`. -/
def dilate (ht : 0 < t) (x : SobolevFieldSpace f m s) : SobolevFieldSpace f m s :=
  ⟨dilateField t x, dilateField_mem_framedFieldSpace ht x.mem_framedFieldSpace, by
    have hc (i : Fin 4) : Continuous fun z ↦ x (t • z) i :=
      ((EuclideanSpace.proj i).continuous.comp x.continuous).comp (continuous_const_smul t)
    have hc' (i : Fin 4) : Continuous fun z ↦ t * x (t • z) i := continuous_const.mul (hc i)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · simpa using hc' 0
    · simpa using hc' 1
    · simpa using hc 2
    · simpa using hc 3⟩

@[simp]
theorem coe_dilate (ht : 0 < t) (x : SobolevFieldSpace f m s) : ⇑(dilate ht x) = dilateField t x :=
  (rfl)

/-- As an element of `A_m^s`, the dilate of `x` is `TauCeti.Vortex.dilateFramedField`. -/
@[simp]
theorem toFramedFieldSpace_dilate (ht : 0 < t) (x : SobolevFieldSpace f m s) :
    (dilate ht x).toFramedFieldSpace = dilateFramedField ht x.toFramedFieldSpace :=
  Subtype.ext (by simp)

/-- Successive dilations multiply their factors. -/
@[simp]
theorem dilate_dilate (ht : 0 < t) (ht' : 0 < t') (x : SobolevFieldSpace f m s) :
    dilate ht' (dilate ht x) = dilate (mul_pos ht' ht) x :=
  ext (by simp)

/-- The dilation by `1` is the identity. -/
@[simp]
theorem dilate_one (x : SobolevFieldSpace f m s) : dilate one_pos x = x :=
  ext (by simp)

/-! ### Coordinates and norm factors -/

/-- **The coordinates of a dilated field.** For `s ≥ 0` and `t > 0`, the coordinate `j` of
`x(t •) - x_m` in `H^s(ℂ)` is `c_j` times the dilate `u ↦ u (t • ·)` of the coordinate `j` of
`x - x_m`, plus the coordinate `j` of the dilated reference field, where `c_j = t` on the
connection components `j = 0, 1` and `c_j = 1` on the section components `j = 2, 3`. -/
theorem subRef_dilate (h : 0 ≤ s) (ht : 0 < t) (x : SobolevFieldSpace f m s) (j : Fin 4) :
    subRef (dilate ht x) j =
      (![t, t, 1, 1] j : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top s ht.ne' (subRef x j) + subRef (dilate ht (reference f m s)) j := by
  rw [subRef_eq_iff h, toLp_inclusion]
  -- The `L²` function of the dilated coordinate is the coordinate of `x - x_m` at `t • z`.
  have hx : (fun z ↦ inclusionLp h (subRef x j) (t • z)) =ᵐ[volume]
      fun z ↦ ((x (t • z) j - referenceField f m (t • z) j : ℝ) : ℂ) :=
    (Measure.quasiMeasurePreserving_smul volume ht.ne').ae_eq_comp
      (toLp_inclusion h (subRef x j) ▸ coeFn_toLp_inclusion_subRef h x j)
  have hr := toLp_inclusion h (subRef (dilate ht (reference f m s)) j) ▸
    coeFn_toLp_inclusion_subRef h (dilate ht (reference f m s)) j
  refine (coeFn_inclusionLp_add_ae_eq h (coeFn_inclusionLp_smul_ae_eq h _
    ((coeFn_inclusionLp_dilate h (subRef x j)).trans hx)) hr).trans (.of_forall fun z ↦ ?_)
  fin_cases j <;> simp <;> ring

/-- **Differences of coordinates are dilated linearly.** For `s ≥ 0` and `t > 0`, the difference
of the coordinates `j` of two dilated fields is `c_j` times the dilate of the difference of their
coordinates, with `c_j = ![t, t, 1, 1] j`. -/
theorem subRef_dilate_sub_subRef_dilate (h : 0 ≤ s) (ht : 0 < t) (x y : SobolevFieldSpace f m s)
    (j : Fin 4) :
    subRef (dilate ht x) j - subRef (dilate ht y) j =
      (![t, t, 1, 1] j : ℂ) • BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
        ENNReal.ofNat_ne_top s ht.ne' (subRef x j - subRef y j) := by
  rw [subRef_dilate h ht x, subRef_dilate h ht y, map_sub, smul_sub, add_sub_add_right_eq_sub]

/-- **Upper norm factor of a dilation.** For `s ≥ 0` and `t > 0`, the coordinates `j` of two
dilated fields satisfy
`‖x(t •)ⱼ - y(t •)ⱼ‖²_{H^s} ≤ c_j² t⁻² max 1 (t^(2s)) ‖xⱼ - yⱼ‖²_{H^s}`, with
`c_j = ![t, t, 1, 1] j`. -/
theorem norm_subRef_dilate_sub_subRef_dilate_sq_le (h : 0 ≤ s) (ht : 0 < t)
    (x y : SobolevFieldSpace f m s) (j : Fin 4) :
    ‖subRef (dilate ht x) j - subRef (dilate ht y) j‖ ^ 2 ≤
      ![t, t, 1, 1] j ^ 2 * (t ^ 2)⁻¹ * max 1 (t ^ (2 * s)) * ‖subRef x j - subRef y j‖ ^ 2 := by
  have hD := norm_dilate_sq_le (E := ℂ) (F := ℂ) (hp := ENNReal.one_lt_two)
    (hp_top := ENNReal.ofNat_ne_top) (hc := ht.ne') (subRef x j - subRef y j)
  rw [Complex.finrank_real_complex, abs_of_pos (pow_pos ht 2), abs_of_pos ht] at hD
  rw [subRef_dilate_sub_subRef_dilate h ht, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_assoc (_ ^ 2), mul_assoc (_ ^ 2)]
  gcongr

/-- **Lower norm factor of a dilation.** For `s ≥ 0` and `t > 0`, the coordinates `j` of two
dilated fields satisfy
`c_j² t⁻² min 1 (t^(2s)) ‖xⱼ - yⱼ‖²_{H^s} ≤ ‖x(t •)ⱼ - y(t •)ⱼ‖²_{H^s}`, with
`c_j = ![t, t, 1, 1] j`. -/
theorem le_norm_subRef_dilate_sub_subRef_dilate_sq (h : 0 ≤ s) (ht : 0 < t)
    (x y : SobolevFieldSpace f m s) (j : Fin 4) :
    ![t, t, 1, 1] j ^ 2 * (t ^ 2)⁻¹ * min 1 (t ^ (2 * s)) * ‖subRef x j - subRef y j‖ ^ 2 ≤
      ‖subRef (dilate ht x) j - subRef (dilate ht y) j‖ ^ 2 := by
  have hD := min_mul_norm_sq_le_norm_dilate_sq (E := ℂ) (F := ℂ) (hp := ENNReal.one_lt_two)
    (hp_top := ENNReal.ofNat_ne_top) (hc := ht.ne') (subRef x j - subRef y j)
  rw [Complex.finrank_real_complex, abs_of_pos (pow_pos ht 2), abs_of_pos ht] at hD
  rw [subRef_dilate_sub_subRef_dilate h ht, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_assoc (_ ^ 2), mul_assoc (_ ^ 2)]
  gcongr

/-! ### The dilation as a homeomorphism -/

/-- For `s ≥ 0` and `t > 0`, the dilation of the continuous fields of `A_m^s` is continuous: in the
coordinates of `A_m^s` it is a continuous affine map (`SobolevFieldSpace.subRef_dilate`). -/
theorem continuous_dilate (h : 0 ≤ s) (ht : 0 < t) :
    Continuous (dilate (f := f) (m := m) (s := s) ht) := by
  refine continuous_induced_rng.2 (continuous_pi fun j ↦ ?_)
  rw [Function.comp_def, funext fun x ↦ subRef_dilate h ht x j]
  exact ((continuous_const_smul _).comp ((BesselPotentialSpace.dilate ℂ ENNReal.one_lt_two
    ENNReal.ofNat_ne_top s ht.ne').continuous.comp
      ((continuous_apply j).comp continuous_subRef))).add continuous_const

/-- **Dilation as a homeomorphism of `A_m^s`.** For `s ≥ 0` and `t > 0`, the dilation of the
continuous fields of `A_m^s` by `t`, with inverse the dilation by `t⁻¹`. -/
def dilateHomeomorph (h : 0 ≤ s) (ht : 0 < t) :
    SobolevFieldSpace f m s ≃ₜ SobolevFieldSpace f m s where
  toFun := dilate ht
  invFun := dilate (inv_pos.2 ht)
  left_inv x := ext (by simp [inv_mul_cancel₀ ht.ne'])
  right_inv x := ext (by simp [mul_inv_cancel₀ ht.ne'])
  continuous_toFun := continuous_dilate h ht
  continuous_invFun := continuous_dilate h (inv_pos.2 ht)

@[simp]
theorem coe_dilateHomeomorph (h : 0 ≤ s) (ht : 0 < t) :
    ⇑(dilateHomeomorph (f := f) (m := m) h ht) = dilate ht :=
  (rfl)

@[simp]
theorem coe_dilateHomeomorph_symm (h : 0 ≤ s) (ht : 0 < t) :
    ⇑(dilateHomeomorph (f := f) (m := m) h ht).symm = dilate (inv_pos.2 ht) :=
  (rfl)

end SobolevFieldSpace

end TauCeti.Vortex
