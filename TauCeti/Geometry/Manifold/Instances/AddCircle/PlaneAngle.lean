/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle.Circle
public import TauCeti.Analysis.Normed.Module.Ball.Opens
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic

/-!
# The angle of a point of the plane, modulo a period

For a real `T`, the angle of a point `v = (x, y)` of the plane modulo `T`
(`TauCeti.planeAngle T v`) is the class in `AddCircle T` of `T / (2π)` times the argument of the
complex number `z = x + y i`, the angular coordinate of `v` in Mathlib's `polarCoord`. For `T = 2π`
it is the argument of `z` read in `ℝ / 2πℤ`. For
`T ≠ 0` and `v ≠ 0` it is the unique angle `θ` whose point `exp (2π i θ / T)` on the unit circle
(`AddCircle.toCircle`) is the direction `z / |z|` of `v`
(`TauCeti.toCircle_planeAngle`, `TauCeti.planeAngle_eq_iff`). So a nowhere vanishing vector field
`V` on a manifold, read in the plane, has the angle function `θ = planeAngle T ∘ V`, with

`V / |V| = (cos (2π θ / T), sin (2π θ / T))`.

The plane angle vanishes exactly on the positive horizontal half-axis
(`TauCeti.planeAngle_eq_zero_iff`), and it does not change when `v` is multiplied by a positive
real (`TauCeti.planeAngle_smul`); two nonzero vectors have the same plane angle exactly when
they are positive multiples of each other (`TauCeti.planeAngle_eq_planeAngle_iff`).

Unlike the argument itself, which jumps along the negative half-axis, the plane angle modulo `T`
is `C^n` on the whole punctured plane for every `n`, for `T > 0`
(`TauCeti.contMDiffOn_planeAngle`): on `ℝ² ∖ {0}` it is the normalization `v ↦ z / |z|` onto the
unit circle followed by the inverse of the diffeomorphism `toCircle : AddCircle T ≃ S¹`
(`AddCircle.diffeomorphCircle`). Composing with it therefore turns nowhere vanishing `C^n` maps
into the plane into `C^n` maps into the circle.

## Main definitions

* `TauCeti.planeAngle T v`: the plane angle of `v ∈ ℝ²`, as a point of `AddCircle T`.

## Main results

* `TauCeti.toCircle_planeAngle`, `TauCeti.planeAngle_eq_iff`: for `v ≠ 0`, the plane angle is the
  angle whose point on the unit circle is the direction of `v`.
* `TauCeti.planeAngle_eq_zero_iff`: the plane angle of `v ≠ 0` vanishes exactly when `v` is a
  positive multiple of `(1, 0)`.
* `TauCeti.planeAngle_smul`: the plane angle is invariant under positive rescaling.
* `TauCeti.planeAngle_eq_planeAngle_iff`: nonzero vectors have the same plane angle exactly when
  they are positively proportional.
* `TauCeti.contMDiffOn_planeAngle`: the plane angle is `C^n` on the punctured plane.
-/

public section

noncomputable section

open Set Complex
open scoped Manifold ContDiff Real

namespace TauCeti

variable (T : ℝ)

/-- The **plane angle** of a point `v = (x, y)` of the plane modulo `T`: the class in
`AddCircle T` of `T / (2π)` times the argument of `x + y i`. For `T ≠ 0` and `v ≠ 0` it is the
angle whose point `exp (2π i θ / T)` on the unit circle is the direction of `v`
(`TauCeti.planeAngle_eq_iff`); at the origin it is `0`. -/
def planeAngle (v : ℝ × ℝ) : AddCircle T :=
  ((T / (2 * π) * arg (equivRealProd.symm v) : ℝ) : AddCircle T)

/-- The plane angle of `v` is the class of `T / (2π)` times the argument of `v₁ + v₂ i`. -/
theorem planeAngle_def (v : ℝ × ℝ) :
    planeAngle T v = ((T / (2 * π) * arg (equivRealProd.symm v) : ℝ) : AddCircle T) :=
  (rfl)

/-- The plane angle of the origin is `0`. -/
@[simp]
theorem planeAngle_zero : planeAngle T 0 = 0 := by
  simp [planeAngle_def]

variable {T}

/-- **The plane angle is the direction of `v` on the unit circle**: for `T ≠ 0` and `v ≠ 0`, the
point `exp (2π i θ / T)` of the plane angle `θ` of `v` is `z / |z|`, for `z = v₁ + v₂ i`. -/
theorem toCircle_planeAngle (hT : T ≠ 0) {v : ℝ × ℝ} (hv : v ≠ 0) :
    (AddCircle.toCircle (planeAngle T v) : ℂ) =
      equivRealProd.symm v / (‖equivRealProd.symm v‖ : ℂ) := by
  have hz : equivRealProd.symm v ≠ 0 := equivRealProdLm.symm.map_ne_zero_iff.2 hv
  rw [planeAngle_def, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), mul_comm]
  -- `z = |z| exp (i arg z)`, once the factors `2π / T` and `T / (2π)` cancel.
  convert norm_mul_exp_arg_mul_I (equivRealProd.symm v) using 4
  push_cast
  field_simp

/-- **Characterization of the plane angle**: for `T ≠ 0` and `v ≠ 0`, an angle `θ` is the plane
angle of `v` exactly when its point `exp (2π i θ / T)` on the unit circle is the direction
`z / |z|` of `v`, for `z = v₁ + v₂ i`. -/
theorem planeAngle_eq_iff (hT : T ≠ 0) {v : ℝ × ℝ} (hv : v ≠ 0) {θ : AddCircle T} :
    planeAngle T v = θ ↔
      (AddCircle.toCircle θ : ℂ) = equivRealProd.symm v / (‖equivRealProd.symm v‖ : ℂ) := by
  rw [← toCircle_planeAngle hT hv, ← Circle.ext_iff, (AddCircle.injective_toCircle hT).eq_iff,
    eq_comm]

/-- **The plane angle vanishes on the positive horizontal half-axis, and only there**: for `T ≠ 0`
and `v ≠ 0`, the plane angle of `v` is `0` exactly when `v` is a positive multiple of `(1, 0)`. -/
theorem planeAngle_eq_zero_iff (hT : T ≠ 0) {v : ℝ × ℝ} (hv : v ≠ 0) :
    planeAngle T v = 0 ↔ v.2 = 0 ∧ 0 < v.1 := by
  have hn : 0 < ‖equivRealProd.symm v‖ := norm_pos_iff.2 (equivRealProdLm.symm.map_ne_zero_iff.2 hv)
  -- The angle is `0` exactly when `z = |z|`, read on real and imaginary parts.
  rw [planeAngle_eq_iff hT hv, AddCircle.toCircle_zero, Circle.coe_one, eq_comm,
    div_eq_one_iff_eq (ofReal_ne_zero.2 hn.ne'), Complex.ext_iff]
  suffices v.1 = ‖equivRealProd.symm v‖ ∧ v.2 = 0 ↔ v.2 = 0 ∧ 0 < v.1 by simpa using this
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1 ▸ hn⟩, fun ⟨h2, h1⟩ ↦ ⟨by simp [h2, abs_of_pos h1], h2⟩⟩

/-- The plane angle of the horizontal unit vector `(1, 0)` is `0`. -/
@[simp]
theorem planeAngle_one_zero : planeAngle T (1, 0) = 0 := by
  simp [planeAngle_def]

/-- **The plane angle is invariant under positive rescaling**: `v` and `r • v` have the same plane
angle for `r > 0`. -/
theorem planeAngle_smul {r : ℝ} (hr : 0 < r) (v : ℝ × ℝ) :
    planeAngle T (r • v) = planeAngle T v := by
  have h : equivRealProd.symm (r • v) = (r : ℂ) * equivRealProd.symm v := by
    apply Complex.ext <;> simp
  rw [planeAngle_def, planeAngle_def, h, arg_ofReal_mul hr]

/-- **Two nonzero vectors have the same plane angle exactly when they are positively
proportional**: for `T ≠ 0`, `v ≠ 0` and `w ≠ 0`, the plane angles of `v` and `w` agree exactly
when `w = r • v` for some `r > 0`. -/
theorem planeAngle_eq_planeAngle_iff (hT : T ≠ 0) {v w : ℝ × ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    planeAngle T v = planeAngle T w ↔ ∃ r : ℝ, 0 < r ∧ w = r • v := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr, hrw⟩ ↦ by rw [hrw, planeAngle_smul hr]⟩
  have hzv : equivRealProd.symm v ≠ 0 := equivRealProdLm.symm.map_ne_zero_iff.2 hv
  have hzw : equivRealProd.symm w ≠ 0 := equivRealProdLm.symm.map_ne_zero_iff.2 hw
  have hnv : (‖equivRealProd.symm v‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hzv)
  have hnw : (‖equivRealProd.symm w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hzw)
  -- Equal angles give equal directions `z / |z|` on the unit circle.
  have hd : equivRealProd.symm v / (‖equivRealProd.symm v‖ : ℂ) =
      equivRealProd.symm w / (‖equivRealProd.symm w‖ : ℂ) := by
    rw [← toCircle_planeAngle hT hv, ← toCircle_planeAngle hT hw, h]
  refine ⟨‖equivRealProd.symm w‖ / ‖equivRealProd.symm v‖,
    div_pos (norm_pos_iff.2 hzw) (norm_pos_iff.2 hzv), equivRealProd.symm.injective ?_⟩
  have hs : equivRealProd.symm ((‖equivRealProd.symm w‖ / ‖equivRealProd.symm v‖) • v) =
      ((‖equivRealProd.symm w‖ / ‖equivRealProd.symm v‖ : ℝ) : ℂ) * equivRealProd.symm v := by
    apply Complex.ext <;> simp
  rw [div_eq_div_iff hnv hnw] at hd
  rw [hs]
  push_cast
  field_simp
  linear_combination -hd

attribute [local instance] finrank_real_complex_fact'

variable [Fact (0 < T)]

/-- **The plane angle is smooth on the punctured plane**: for `T > 0` and every `n`, the plane
angle `ℝ² → AddCircle T` is `C^n` on the complement of the origin, including along the negative
horizontal half-axis, where the argument itself jumps. -/
theorem contMDiffOn_planeAngle (n : ℕ∞ω) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) n (planeAngle T) {0}ᶜ := by
  -- The radial projection of `ℂ ∖ {0}` onto the unit circle `Circle`.
  let u : puncturedSpace ℂ → Circle := fun z ↦
    ⟨NormedSpace.normalize (z : ℂ), mem_sphere_zero_iff_norm.2
      (NormedSpace.norm_normalize_eq_one_iff.2 (mem_puncturedSpace.mp z.property))⟩
  have hu : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) n u := contMDiff_normalize_sphere
  -- Followed by the inverse of `toCircle`, it is the angle of `z`, read in `ℝ²`.
  have heq (z : puncturedSpace ℂ) :
      (AddCircle.diffeomorphCircle T n).symm (u z) = planeAngle T (equivRealProd z) := by
    have hz : equivRealProd (z : ℂ) ≠ 0 :=
      equivRealProdLm.map_ne_zero_iff.2 (mem_puncturedSpace.mp z.property)
    refine ((planeAngle_eq_iff (Fact.out : 0 < T).ne' hz).2 ?_).symm
    rw [← AddCircle.coe_diffeomorphCircle T n, Diffeomorph.apply_symm_apply,
      Equiv.symm_apply_apply, div_eq_inv_mul, ← ofReal_inv, ← real_smul]
    simp only [u, NormedSpace.normalize]
  have hC : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) n fun z : puncturedSpace ℂ ↦ planeAngle T (equivRealProd z) :=
    ((AddCircle.diffeomorphCircle T n).symm.contMDiff.comp hu).congr fun z ↦ (heq z).symm
  -- Read on `ℝ²` through the linear identification `ℝ² ≃ ℂ`.
  intro v hv
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) n (fun z ↦ planeAngle T (equivRealProd z))
      (equivRealProd.symm v) :=
    (contMDiffAt_subtype_iff (U := puncturedSpace ℂ)
      (x := ⟨_, mem_puncturedSpace.mpr (equivRealProdLm.symm.map_ne_zero_iff.2 hv)⟩)).mp (hC _)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) n (fun v ↦ equivRealProd.symm v) v :=
    equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.congr_of_eventuallyEq
      (.of_forall fun w ↦ (equivRealProd_symm_apply w).trans (equivRealProdCLM_symm_apply w).symm)
  have h3 := h1.comp v h2
  simp only [Function.comp_def, Equiv.apply_symm_apply] at h3
  exact h3.contMDiffWithinAt

end TauCeti
