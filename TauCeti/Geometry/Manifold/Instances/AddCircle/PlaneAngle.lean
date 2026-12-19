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
real (`TauCeti.planeAngle_smul`).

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

/-- The complex number `v₁ + v₂ i` of a nonzero point `v` of the plane is nonzero. -/
private theorem equivRealProd_symm_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : equivRealProd.symm v ≠ 0 :=
  fun h ↦ hv <| by
    have h' := congrArg equivRealProd h
    rwa [Equiv.apply_symm_apply, equivRealProd_apply, zero_re, zero_im, Prod.mk_zero_zero] at h'

/-- **The plane angle is the direction of `v` on the unit circle**: for `T ≠ 0` and `v ≠ 0`, the
point `exp (2π i θ / T)` of the plane angle `θ` of `v` is `z / |z|`, for `z = v₁ + v₂ i`. -/
theorem toCircle_planeAngle (hT : T ≠ 0) {v : ℝ × ℝ} (hv : v ≠ 0) :
    (AddCircle.toCircle (planeAngle T v) : ℂ) =
      equivRealProd.symm v / (‖equivRealProd.symm v‖ : ℂ) := by
  have hz : (‖equivRealProd.symm v‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (norm_ne_zero_iff.2 (equivRealProd_symm_ne_zero hv))
  have harg : ((2 * π / T * (T / (2 * π) * arg (equivRealProd.symm v)) : ℝ) : ℂ) =
      arg (equivRealProd.symm v) := by
    congr 1
    field_simp
  rw [planeAngle_def, AddCircle.toCircle_apply_mk, Circle.coe_exp, eq_div_iff hz, harg, mul_comm]
  exact norm_mul_exp_arg_mul_I _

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
  have hz : (‖equivRealProd.symm v‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (norm_ne_zero_iff.2 (equivRealProd_symm_ne_zero hv))
  have hre : (equivRealProd.symm v).re = v.1 := by simp
  have him : (equivRealProd.symm v).im = v.2 := by simp
  rw [planeAngle_eq_iff hT hv, AddCircle.toCircle_zero, Circle.coe_one, eq_comm,
    div_eq_one_iff_eq hz, Complex.ext_iff, ofReal_re, ofReal_im, hre, him]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1 ▸ norm_pos_iff.2 (equivRealProd_symm_ne_zero hv)⟩
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    rw [← (abs_re_eq_norm.2 (him.trans h2)), hre, abs_of_pos h1]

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
    have hz : equivRealProd (z : ℂ) ≠ 0 := fun h ↦ mem_puncturedSpace.mp z.property <| by
      rw [← equivRealProd.symm_apply_apply (z : ℂ), h, equivRealProd_symm_apply, Prod.fst_zero,
        Prod.snd_zero, ofReal_zero, zero_mul, add_zero]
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
      (x := ⟨_, mem_puncturedSpace.mpr (equivRealProd_symm_ne_zero hv)⟩)).mp (hC _)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) n (fun v ↦ equivRealProdCLM.symm v) v :=
    equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt
  have h3 := h1.comp v h2
  simp only [Function.comp_def, Equiv.apply_symm_apply] at h3
  exact h3.contMDiffWithinAt

end TauCeti
