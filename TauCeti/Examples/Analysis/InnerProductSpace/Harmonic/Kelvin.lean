/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Kelvin
public import TauCeti.Analysis.PDE.GreenFunction.Ball
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Projection
import TauCeti.Geometry.Euclidean.Inversion

/-!
# The Kelvin transform of a quadratic harmonic function and of the Poisson kernel

Write `x* = x / ‖x‖²` for the inversion of `x` in the unit sphere of a real inner product space of
dimension `n`, and `K[f](x) = ‖x‖ ^ (2 - n) f(x*)` for the Kelvin transform
(`TauCeti.kelvinTransform`).

* **The factor `‖x‖ ^ (2 - n)` is needed outside dimension two.** For orthogonal `a` and `b` the
  quadratic function `u = ⟪a, ·⟫ ⟪b, ·⟫`, which on `ℝⁿ` with `a = e₁` and `b = e₂` is `x₁ x₂`, is
  harmonic, and so is `K[u]` away from the origin
  (`TauCeti.Examples.Kelvin.harmonicOnNhd_kelvinTransform_inner_mul_inner`). The composite
  `x ↦ u(x*)` has the Laplacian `4 (2 - n) ‖x‖⁻⁶ u(x)`
  (`TauCeti.Examples.Kelvin.laplacian_inner_mul_inner_inversion`), so for `a, b ≠ 0` it is harmonic
  away from the origin only when `n = 2`
  (`TauCeti.Examples.Kelvin.harmonicOnNhd_inner_mul_inner_inversion_iff`).
* **The Poisson kernel is odd under the Kelvin transform.** The Poisson kernel
  `P(x, ζ) = (1 - ‖x‖²) / (n ωₙ ‖x - ζ‖ⁿ)` of the unit ball, with `‖ζ‖ = 1`, satisfies
  `K[P(·, ζ)] = -P(·, ζ)` away from the origin
  (`TauCeti.Examples.Kelvin.kelvinTransform_ballPoissonKernel`).

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137, 2001,
  Chapter 4, p. 61 and formula (4.3).
-/

public section

namespace TauCeti.Examples.Kelvin

open EuclideanGeometry InnerProductSpace Laplacian Metric Module Set
open scoped RealInnerProductSpace

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a b : E}

/-- For orthogonal `a` and `b`, the quadratic function `⟪a, ·⟫ ⟪b, ·⟫` is harmonic. -/
theorem harmonicAt_inner_mul_inner (hab : ⟪a, b⟫ = 0) (x : E) :
    HarmonicAt (fun y : E ↦ ⟪a, y⟫ * ⟪b, y⟫) x :=
  ⟨((innerSL ℝ a).contDiff.mul (innerSL ℝ b).contDiff).contDiffAt, .of_forall fun y ↦ by simp [hab]⟩

/-- For orthogonal `a` and `b`, the Kelvin transform of `⟪a, ·⟫ ⟪b, ·⟫` is harmonic away from the
origin, in every dimension. -/
theorem harmonicOnNhd_kelvinTransform_inner_mul_inner (hab : ⟪a, b⟫ = 0) :
    HarmonicOnNhd (kelvinTransform fun y : E ↦ ⟪a, y⟫ * ⟪b, y⟫) {0}ᶜ :=
  fun _ hx ↦ (harmonicAt_inner_mul_inner hab _).kelvinTransform hx

/-- **The Laplacian without the Kelvin factor.** The composite of `u = ⟪a, ·⟫ ⟪b, ·⟫` with the
inversion `x* = x / ‖x‖²` satisfies
`Δ (u(x*)) = 2 ⟪a, b⟫ ‖x‖⁻⁴ + 4 (2 - n) ‖x‖⁻⁶ u(x)`, where `n` is the dimension. At the origin both
sides are `0`. -/
theorem laplacian_inner_mul_inner_inversion (a b x : E) :
    Δ (fun y : E ↦ ⟪a, inversion 0 1 y⟫ * ⟪b, inversion 0 1 y⟫) x =
      2 * ⟪a, b⟫ * (‖x‖ ^ 4)⁻¹ +
        4 * (2 - finrank ℝ E) * (‖x‖ ^ 6)⁻¹ * (⟪a, x⟫ * ⟪b, x⟫) := by
  rcases eq_or_ne x 0 with rfl | hx
  · -- The composite is homogeneous of degree `-2`, so its second derivative at the origin is `0`.
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ E)) 0]
    rw [iteratedFDeriv_at_zero_eq_zero_of_homogeneous (p := -2) (j := 2) (fun t ht y ↦ ?_)
      (by norm_num)]
    · simp
    · simp only [inversion_zero_smul, real_inner_smul_right, smul_eq_mul,
        Real.rpow_neg ht.le, Real.rpow_two]
      ring
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hι : fderiv ℝ (inversion (0 : E) 1) x =
      (‖x‖⁻¹ ^ 2) • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E) := by
    simp [fderiv_inversion]
  have hd (z v : E) : fderiv ℝ (fun y : E ↦ ⟪a, y⟫ * ⟪b, y⟫) z v =
      ⟪a, z⟫ * ⟪b, v⟫ + ⟪b, z⟫ * ⟪a, v⟫ := by
    have h : HasFDerivAt (fun y : E ↦ ⟪a, y⟫ * ⟪b, y⟫) _ z :=
      (innerSL ℝ a).hasFDerivAt.mul (innerSL ℝ b).hasFDerivAt
    simp [h.fderiv]
  have h4 : ‖x‖ ^ (-4 : ℝ) = (‖x‖ ^ 4)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg x)]
    norm_cast
  have hu : ContDiffAt ℝ 2 (fun y : E ↦ ⟪a, y⟫ * ⟪b, y⟫) (inversion 0 1 x) :=
    ((innerSL ℝ a).contDiff.mul (innerSL ℝ b).contDiff).contDiffAt
  rw [hu.laplacian_fun_comp_of_fderiv_eq_smul (contDiffAt_inversion hx) hι,
    laplacian_inner_mul_inner, hd, laplacian_inversion_zero_one hx, h4]
  simp only [inversion_def, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    real_inner_smul_right, smul_eq_mul]
  field_simp
  ring

/-- **The factor `‖x‖ ^ (2 - n)` of the Kelvin transform is needed.** For nonzero orthogonal `a` and
`b`, the composite of the harmonic function `⟪a, ·⟫ ⟪b, ·⟫` with the inversion in the unit sphere is
harmonic away from the origin exactly in dimension two. -/
theorem harmonicOnNhd_inner_mul_inner_inversion_iff (ha : a ≠ 0) (hb : b ≠ 0) (hab : ⟪a, b⟫ = 0) :
    HarmonicOnNhd (fun y : E ↦ ⟪a, inversion 0 1 y⟫ * ⟪b, inversion 0 1 y⟫) {0}ᶜ ↔
      finrank ℝ E = 2 := by
  refine ⟨fun h ↦ ?_, fun hE ↦ ?_⟩
  · -- At `a + b` the function `⟪a, ·⟫ ⟪b, ·⟫` takes the value `‖a‖² ‖b‖² ≠ 0`.
    have hva : ⟪a, a + b⟫ = ‖a‖ ^ 2 := by simp [inner_add_right, hab]
    have hvb : ⟪b, a + b⟫ = ‖b‖ ^ 2 := by simp [inner_add_right, real_inner_comm, hab]
    have hne : a + b ≠ 0 := by
      intro h0
      rw [h0, inner_zero_right] at hva
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 ha) hva.symm
    have h0 := (h _ hne).2.self_of_nhds
    rw [laplacian_inner_mul_inner_inversion, hab, hva, hvb, Pi.zero_apply] at h0
    have hn : (2 - finrank ℝ E : ℝ) = 0 := by simpa [ha, hb, hne] using h0
    exact_mod_cast (sub_eq_zero.1 hn).symm
  · have h := harmonicOnNhd_kelvinTransform_inner_mul_inner hab
    simpa [funext (kelvinTransform_apply _), hE] using h

end Quadratic

/-- **The Poisson kernel under the Kelvin transform.** For `ζ` on the unit sphere and `x ≠ 0`, the
Poisson kernel `P(x, ζ) = (1 - ‖x‖²) / (n ωₙ ‖x - ζ‖ⁿ)` of the unit ball satisfies
`K[P(·, ζ)](x) = -P(x, ζ)`, that is, `P(x, ζ) = -‖x‖ ^ (2 - n) P(x / ‖x‖², ζ)`. -/
theorem kelvinTransform_ballPoissonKernel {n : ℕ} {x ζ : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hζ : ‖ζ‖ = 1) :
    kelvinTransform (fun y ↦ ballPoissonKernel n y ζ) x = -ballPoissonKernel n x ζ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ.trans_ne one_ne_zero)
  have hdist : ‖inversion 0 1 x - ζ‖ = ‖x - ζ‖ / ‖x‖ := by
    have h := dist_inversion_inversion hx hζ0 1
    rw [inversion_of_mem_sphere (mem_sphere_zero_iff_norm.2 hζ)] at h
    simpa [dist_eq_norm, hζ, div_eq_inv_mul] using h
  rw [kelvinTransform_apply, ballPoissonKernel_def, ballPoissonKernel_def, hdist,
    norm_inversion_zero_one, finrank_euclideanSpace_fin, Real.rpow_sub hx', Real.rpow_two,
    Real.rpow_natCast, smul_eq_mul, div_pow]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp
  ring

end TauCeti.Examples.Kelvin
