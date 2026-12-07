/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Metric
public import TauCeti.Analysis.PDE.Vortex.Divisor.Symmetry
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.WeakKernel
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import TauCeti.Analysis.Complex.RigidMotion
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.AffineIsometry
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.PDE.Vortex.FramedGauge.Linearization
import TauCeti.RingTheory.Polynomial.DegreeLT
import TauCeti.RingTheory.Polynomial.SymmetricPower

/-!
# Translation and rotation laws of the kernel frame and the `L²` metric of plane vortices

For `c ∈ ℂᵐ`, `m ≥ 1`, let `y_c` be the normalized plane vortex whose zero divisor has the
symmetric coordinates `c` (`TauCeti.Vortex.normalizedVortex`), let
`E_c : ker L_{y_c} ≃ ℂᵐ` be the divisor coordinates on the kernel of its gauge-fixed operator
(`TauCeti.Vortex.normalizedVortexKernelEquiv`), `F_c : v ↦ [E_c⁻¹ v]` the kernel frame with values
in `L²(ℂ; ℝ⁴)` (`TauCeti.Vortex.normalizedVortexKernelFrame`) and
`g_c(v, w) = ⟪F_c v, F_c w⟫` the `L²` metric of the kernel bundle in divisor coordinates
(`TauCeti.Vortex.normalizedVortexKernelMetric`). The normalized vortices move with the symmetries
of the plane up to explicit framed gauges (`TauCeti.Analysis.PDE.Vortex.Divisor.Symmetry`):

* `y_(c^u) = u⁻ᵐ · R_u y_c` for a rotation `u` (`TauCeti.Vortex.normalizedVortex_rotateCoeff`),
  where `c^u = TauCeti.Vortex.rotateCoeff u c` are the coefficients of `u⁻ᵐ P_c(u ·)`;
* `y_(c + a) = h · T_a y_c` for a translation `a`
  (`TauCeti.Vortex.normalizedVortex_translateCoeff`),
  where `c + a = TauCeti.Polynomial.translateCoeff a c` are the coefficients of `P_c(· + a)` and
  `h` is the normalizing translation gauge (`TauCeti.Vortex.normalizingTranslationGauge`).

This file shows that the kernel frames, the divisor coordinates and the metric move in the same
way, so that the moving kernel bundle over the divisor space, with its metric, is equivariant
under the rigid motions of the plane.

**Divisor variations.** A kernel element `y` of `L_x` has divisor variation `R` at the zero
divisor `D` of `x` when `P_D α_y = α_x (P_D G + R)` for a continuous `G`
(`TauCeti.Vortex.IsDivisorVariation`), where `α` denotes the section and `P_D = ∏_{a ∈ D} (X - a)`.
This relation is preserved by the symmetries:

* a gauge transformation `u` of `x` together with the linear gauge action of `u` on `y` keeps `D`
  and `R`, since `α_y` and `α_x` are both multiplied by `u`
  (`TauCeti.Vortex.IsDivisorVariation.gaugeTransform`);
* translating `x` and `y` by `a` moves `D` by `-a` and replaces `R` by `R(· + a)`
  (`TauCeti.Vortex.IsDivisorVariation.translateField`);
* rotating `x` and `y` by `u` multiplies `D` by `u⁻¹` and replaces `R` by `u⁻ᵐ R(u ·)`, with
  `m` the degree of `D`, since `∏_{a ∈ D} (w - u⁻¹ a) = u⁻ᵐ P_D(u w)`
  (`TauCeti.Vortex.IsDivisorVariation.rotateField`).

The gauge-fixed kernel itself moves with the field: gauge transformations, translations and
rotations of `x` carry `gaugeFixedKernel x` into the kernel at the moved field
(`TauCeti.Vortex.gaugeLinearAction_mem_gaugeFixedKernel`,
`TauCeti.Vortex.translateField_mem_gaugeFixedKernel`,
`TauCeti.Vortex.rotateField_mem_gaugeFixedKernel`).

**The divisor coordinates.** Since `E_c` is characterized by divisor variations
(`TauCeti.Vortex.normalizedVortexKernelEquiv_eq_iff`), the kernel field with rotated coordinates
is the rotated kernel field in the changed line frame, and the kernel field with translated
coordinates is the translated kernel field transformed by `h`:

`E_(c^u)⁻¹ (v^u) = u⁻ᵐ · R_u (E_c⁻¹ v)`,  `E_(c + a)⁻¹ (Λ_a v) = h · T_a (E_c⁻¹ v)`

(`TauCeti.Vortex.coe_normalizedVortexKernelEquiv_symm_rotateCoeff`,
`TauCeti.Vortex.coe_normalizedVortexKernelEquiv_symm_translateCoeff`). Here `v^u = rotateCoeff u v`
are the coefficients of `u⁻ᵐ R_v(u ·)` (`TauCeti.Vortex.coe_degreeLTEquiv_symm_rotateCoeff`), and
`Λ_a v` are the coefficients of `R_v(· + a)`, the image of `v` under the Taylor automorphism
`Polynomial.taylorLinearEquiv a m` of the polynomials of degree less than `m`: the linear part of
the affine map `c ↦ c + a`.

**The frame and the metric.** On `L²`, the rotation acts by the rigid motion
`Lp.rigidMotionₗᵢ` of the rotation followed by the constant change of line frame `u⁻ᵐ`, and the
translation by the rigid motion of the translation followed by the gauge action `gaugeLp` of `h`.
All of these are linear isometries of `L²(ℂ; ℝ⁴)`, so

`F_(c^u) (v^u) = u⁻ᵐ · R_u (F_c v)`,  `F_(c + a) (Λ_a v) = h · T_a (F_c v)`

(`TauCeti.Vortex.normalizedVortexKernelFrame_rotateCoeff`,
`TauCeti.Vortex.normalizedVortexKernelFrame_translateCoeff`), and the `L²` metric on the moduli
space of vortices is invariant under the rigid motions of the plane:

`g_(c^u)(v^u, w^u) = g_c(v, w)`,  `g_(c + a)(Λ_a v, Λ_a w) = g_c(v, w)`

(`TauCeti.Vortex.normalizedVortexKernelMetric_rotateCoeff`,
`TauCeti.Vortex.normalizedVortexKernelMetric_translateCoeff`). The kernel coordinates `κ_c`, the
orthogonal left inverse of `F_c`, move in the same way,
`κ_(c^u) (u⁻ᵐ · R_u f) = (κ_c f)^u` and `κ_(c + a) (h · T_a f) = Λ_a (κ_c f)`
(`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_rotateCoeff`,
`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_translateCoeff`), since the
moves are isometries carrying the kernel at `y_c` onto the kernel at the moved vortex. These laws
move the bundle charts of the kernel bundle, and their bounds over a compact window of divisors,
to every translate and rotation of the window.

## Main results

* `TauCeti.Vortex.IsDivisorVariation.gaugeTransform`,
  `TauCeti.Vortex.IsDivisorVariation.translateField`,
  `TauCeti.Vortex.IsDivisorVariation.rotateField`: divisor variations under the symmetries.
* `TauCeti.Vortex.coe_normalizedVortexKernelEquiv_symm_rotateCoeff`,
  `TauCeti.Vortex.coe_normalizedVortexKernelEquiv_symm_translateCoeff`: the rotation and
  translation laws of the divisor coordinates.
* `TauCeti.Vortex.normalizedVortexKernelFrame_rotateCoeff`,
  `TauCeti.Vortex.normalizedVortexKernelFrame_translateCoeff`: the laws of the kernel frame.
* `TauCeti.Vortex.normalizedVortexKernelMetric_rotateCoeff`,
  `TauCeti.Vortex.normalizedVortexKernelMetric_translateCoeff`: the invariance of the `L²` metric.
* `TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_rotateCoeff`,
  `TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_translateCoeff`: the laws of
  the kernel coordinates.

## References

* T. M. Samols, *Vortex scattering*, Comm. Math. Phys. 145 (1992), 149–179 (the `L²` metric on
  the moduli space of vortices).
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial
open TauCeti.Polynomial
open scoped ContDiff

namespace TauCeti.Vortex

/-! ### Divisor variations under the symmetries -/

section DivisorVariation

variable {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {D : Multiset ℂ} {R : ℂ[X]}

/-- The linear gauge action multiplies the section of a variation by the gauge. -/
@[simp]
theorem sectionValue_gaugeLinearAction (u : ℂ → Circle) (y : ℂ → EuclideanSpace ℝ (Fin 4))
    (z : ℂ) : sectionValue (gaugeLinearAction u y) z = (u z : ℂ) * sectionValue y z := by
  apply Complex.ext <;> simp [sectionValue_apply, gaugeLinearAction_apply] <;> ring

/-- Moving the points of `D` by `-a` translates the polynomial `P_D = ∏_{b ∈ D} (X - b)`. -/
private theorem eval_prod_map_sub_X_sub_C (D : Multiset ℂ) (a w : ℂ) :
    ((D.map (· - a)).map fun b ↦ X - C b).prod.eval w =
      (D.map fun b ↦ X - C b).prod.eval (w + a) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons b D ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul] at ih ⊢
    rw [ih]
    simp only [eval_sub, eval_X, eval_C]
    ring

/-- Multiplying the points of `D` by `u⁻¹` rotates the polynomial `P_D = ∏_{b ∈ D} (X - b)`:
`P_{u⁻¹ D}(w) = u⁻ᵐ P_D(u w)` with `m` the cardinality of `D`. -/
private theorem eval_prod_map_inv_mul_X_sub_C (D : Multiset ℂ) (u : Circle) (w : ℂ) :
    ((D.map ((u : ℂ)⁻¹ * ·)).map fun b ↦ X - C b).prod.eval w =
      (u : ℂ)⁻¹ ^ Multiset.card D * (D.map fun b ↦ X - C b).prod.eval (u * w) := by
  have hu := Circle.coe_ne_zero u
  induction D using Multiset.induction_on with
  | empty => simp
  | cons b D ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, Multiset.card_cons] at ih ⊢
    rw [ih]
    simp only [eval_sub, eval_X, eval_C]
    linear_combination (-(w * ((u : ℂ)⁻¹ ^ Multiset.card D *
      (D.map fun b ↦ X - C b).prod.eval (u * w)))) * inv_mul_cancel₀ hu

/-- **Divisor variations are gauge invariant.** Transforming the field by a gauge `u` and the
variation by the linear gauge action of `u` keeps the divisor variation. -/
theorem IsDivisorVariation.gaugeTransform (h : IsDivisorVariation x y D R) (u : ℂ → Circle) :
    IsDivisorVariation (gaugeTransform u x) (gaugeLinearAction u y) D R := by
  obtain ⟨G, hG, hxy⟩ := isDivisorVariation_iff.1 h
  refine isDivisorVariation_iff.2 ⟨G, hG, fun w ↦ ?_⟩
  rw [sectionValue_gaugeLinearAction, sectionValue_gaugeTransform, mul_left_comm, hxy w]
  ring

/-- **Divisor variations under translations.** Translating the field and the variation by `a`
moves the divisor by `-a` and translates the divisor variation: `R` becomes `R(· + a)`. -/
theorem IsDivisorVariation.translateField (h : IsDivisorVariation x y D R) (a : ℂ) :
    IsDivisorVariation (translateField a x) (translateField a y) (D.map (· - a)) (taylor a R) := by
  obtain ⟨G, hG, hxy⟩ := isDivisorVariation_iff.1 h
  refine isDivisorVariation_iff.2
    ⟨fun w ↦ G (w + a), hG.comp (continuous_id.add continuous_const), fun w ↦ ?_⟩
  have hP := eval_prod_map_sub_X_sub_C D a w
  rw [sectionValue_translateField, sectionValue_translateField, hP, hxy (w + a), taylor_eval]

/-- **Divisor variations under rotations.** Rotating the field and the variation by `u` multiplies
the divisor by `u⁻¹` and rotates the divisor variation: `R` becomes `u⁻ᵐ R(u ·)`, where `m` is the
degree of the divisor. -/
theorem IsDivisorVariation.rotateField (h : IsDivisorVariation x y D R) (u : Circle) :
    IsDivisorVariation (rotateField u x) (rotateField u y) (D.map ((u : ℂ)⁻¹ * ·))
      (C ((u : ℂ)⁻¹ ^ Multiset.card D) * R.comp (C (u : ℂ) * X)) := by
  obtain ⟨G, hG, hxy⟩ := isDivisorVariation_iff.1 h
  refine isDivisorVariation_iff.2
    ⟨fun w ↦ G (u * w), hG.comp (continuous_const.mul continuous_id), fun w ↦ ?_⟩
  have hP := eval_prod_map_inv_mul_X_sub_C D u w
  rw [sectionValue_rotateField, sectionValue_rotateField, hP, mul_assoc, hxy (u * w), eval_mul,
    eval_C, eval_comp, eval_mul, eval_C, eval_X]
  ring

end DivisorVariation

/-! ### The gauge-fixed kernel under the symmetries -/

section Kernel

variable {x y : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- **The gauge-fixed kernel is gauge covariant.** For a smooth gauge `u`, the linear gauge
action of `u` carries the kernel of `L_x` into the kernel of `L_{u · x}`. -/
theorem gaugeLinearAction_mem_gaugeFixedKernel {u : ℂ → Circle}
    (hu : ContDiff ℝ 2 fun z ↦ (u z : ℂ)) (hy : y ∈ gaugeFixedKernel x) :
    gaugeLinearAction u y ∈ gaugeFixedKernel (gaugeTransform u x) := by
  obtain ⟨hy, hy₂, hyk⟩ := mem_gaugeFixedKernel.1 hy
  have hc := contDiff_gaugeLinearAction hu hy
  refine mem_gaugeFixedKernel.2 ⟨hc, hy₂.of_le hc.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ (norm_gaugeLinearAction u y z).le), fun z ↦ ?_⟩
  rw [gaugeFixedOperator_gaugeTransform (hu.differentiable (by simp) z) x
    (((contDiff_piLp _).1 hy 2).differentiable (by simp) z)
    (((contDiff_piLp _).1 hy 3).differentiable (by simp) z),
    gaugeLinearAction_apply_eq_gaugeFrame, hyk z, map_zero]

/-- **The gauge-fixed kernel moves with translations.** Translating a kernel element of `L_x`
by `a` gives a kernel element of `L` at the translated field. -/
theorem translateField_mem_gaugeFixedKernel (a : ℂ) (hy : y ∈ gaugeFixedKernel x) :
    translateField a y ∈ gaugeFixedKernel (translateField a x) := by
  obtain ⟨hy, hy₂, hyk⟩ := mem_gaugeFixedKernel.1 hy
  have hT : translateField a y = y ∘ (· + a) := funext fun z ↦ translateField_apply a y z
  exact mem_gaugeFixedKernel.2 ⟨contDiff_translateField a hy,
    hT ▸ hy₂.comp_measurePreserving (measurePreserving_add_right volume a),
    fun z ↦ by rw [gaugeFixedOperator_translateField, hyk]⟩

/-- **The gauge-fixed kernel moves with rotations.** Rotating a kernel element of `L_x` by `u`
gives a kernel element of `L` at the rotated field. -/
theorem rotateField_mem_gaugeFixedKernel (u : Circle) (hy : y ∈ gaugeFixedKernel x) :
    rotateField u y ∈ gaugeFixedKernel (rotateField u x) := by
  obtain ⟨hy, hy₂, hyk⟩ := mem_gaugeFixedKernel.1 hy
  have hc := contDiff_rotateField u hy
  have hmp := (u.rigidMotion 0).measurePreserving_addHaar (volume : Measure ℂ)
  refine mem_gaugeFixedKernel.2 ⟨hc, (hy₂.comp_measurePreserving hmp).of_le
    hc.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_), fun z ↦ ?_⟩
  · rw [rotateField_apply_eq_fieldRotation, LinearIsometryEquiv.norm_map, Function.comp_apply,
      Circle.rigidMotion_apply, add_zero]
  · rw [gaugeFixedOperator_rotateField (((contDiff_piLp _).1 hy 0).differentiable (by simp) _)
      (((contDiff_piLp _).1 hy 1).differentiable (by simp) _),
      rotateTarget_apply_eq_targetRotation, hyk, map_zero]

end Kernel

/-! ### The divisor coordinates -/

section DivisorCoordinates

variable {m : ℕ}

/-- The polynomial with the rotated coefficients `rotateCoeff u v` is `u⁻ᵐ R_v(u ·)`, where `R_v`
is the polynomial of degree less than `m` with coefficients `v`. -/
theorem coe_degreeLTEquiv_symm_rotateCoeff (u : Circle) (v : Fin m → ℂ) :
    ((degreeLTEquiv ℂ m).symm (rotateCoeff u v) : ℂ[X]) =
      C ((u : ℂ)⁻¹ ^ m) * ((degreeLTEquiv ℂ m).symm v : ℂ[X]).comp (C (u : ℂ) * X) := by
  ext n
  rw [coeff_C_mul, comp_C_mul_X_coeff]
  rcases lt_or_ge n m with hn | hn
  · have h₁ := congrFun ((degreeLTEquiv ℂ m).apply_symm_apply (rotateCoeff u v)) ⟨n, hn⟩
    have h₂ := congrFun ((degreeLTEquiv ℂ m).apply_symm_apply v) ⟨n, hn⟩
    rw [degreeLTEquiv_apply] at h₁ h₂
    rw [h₁, h₂, rotateCoeff_apply]
    have hu : ((u : ℂ)) ^ m = (u : ℂ) ^ n * (u : ℂ) ^ (m - n) := by
      rw [← pow_add, Nat.add_sub_cancel' hn.le]
    have hu₀ := Circle.coe_ne_zero u
    rw [inv_pow, hu]
    field_simp
  · have hv := mem_degreeLT.1 ((degreeLTEquiv ℂ m).symm v).property
    have hr := mem_degreeLT.1 ((degreeLTEquiv ℂ m).symm (rotateCoeff u v)).property
    rw [coeff_eq_zero_of_degree_lt (hr.trans_le (by exact_mod_cast hn)),
      coeff_eq_zero_of_degree_lt (hv.trans_le (by exact_mod_cast hn)), zero_mul, mul_zero]

variable (hm : 0 < m)

/-- **The rotation law of the divisor coordinates.** The kernel field at `y_(c^u)` with the
rotated divisor coordinates `v^u = rotateCoeff u v` is the rotation by `u` of the kernel field at
`y_c` with divisor coordinates `v`, in the line frame changed by `u⁻ᵐ`:
`E_(c^u)⁻¹ (v^u) = u⁻ᵐ · R_u (E_c⁻¹ v)`. -/
theorem coe_normalizedVortexKernelEquiv_symm_rotateCoeff (u : Circle) (c v : Fin m → ℂ) :
    ((normalizedVortexKernelEquiv hm (rotateCoeff u c)).symm (rotateCoeff u v) :
        ℂ → EuclideanSpace ℝ (Fin 4)) =
      gaugeLinearAction (fun _ ↦ u⁻¹ ^ m)
        (rotateField u ((normalizedVortexKernelEquiv hm c).symm v)) := by
  set k := (normalizedVortexKernelEquiv hm c).symm v
  have hk : gaugeLinearAction (fun _ ↦ u⁻¹ ^ m) (rotateField u k) ∈
      gaugeFixedKernel (normalizedVortex (rotateCoeff u c)) := by
    rw [normalizedVortex_rotateCoeff]
    exact gaugeLinearAction_mem_gaugeFixedKernel contDiff_const
      (rotateField_mem_gaugeFixedKernel u k.property)
  suffices h : (normalizedVortexKernelEquiv hm (rotateCoeff u c)).symm (rotateCoeff u v) =
      ⟨_, hk⟩ from congrArg Subtype.val h
  rw [LinearEquiv.symm_apply_eq, eq_comm, normalizedVortexKernelEquiv_eq_iff]
  have h := ((isDivisorVariation_normalizedVortexKernelEquiv_symm hm c v).rotateField
    u).gaugeTransform fun _ ↦ u⁻¹ ^ m
  rw [← normalizedVortex_rotateCoeff] at h
  convert h using 1
  · rw [coeffEquiv_symm_rotateCoeff, Sym.coe_map]
  · rw [coe_degreeLTEquiv_symm_rotateCoeff, Sym.card_coe]

/-- **The translation law of the divisor coordinates.** The kernel field at `y_(c + a)` whose
divisor coordinates are those of the translated polynomial `R_v(· + a)` is the translate by `a` of
the kernel field at `y_c` with divisor coordinates `v`, transformed by the normalizing translation
gauge `h`: `E_(c + a)⁻¹ (Λ_a v) = h · T_a (E_c⁻¹ v)`. -/
theorem coe_normalizedVortexKernelEquiv_symm_translateCoeff (a : ℂ) (c v : Fin m → ℂ) :
    ((normalizedVortexKernelEquiv hm (translateCoeff a c)).symm
        (degreeLTEquiv ℂ m (taylorLinearEquiv a m ((degreeLTEquiv ℂ m).symm v))) :
        ℂ → EuclideanSpace ℝ (Fin 4)) =
      gaugeLinearAction (normalizingTranslationGauge a c)
        (translateField a ((normalizedVortexKernelEquiv hm c).symm v)) := by
  set k := (normalizedVortexKernelEquiv hm c).symm v
  have hk : gaugeLinearAction (normalizingTranslationGauge a c) (translateField a k) ∈
      gaugeFixedKernel (normalizedVortex (translateCoeff a c)) := by
    rw [normalizedVortex_translateCoeff]
    exact gaugeLinearAction_mem_gaugeFixedKernel
      (((mem_framedGaugeGroup _).1 (normalizingTranslationGauge_mem_framedGaugeGroup a c)).1.of_le
        (by simp)) (translateField_mem_gaugeFixedKernel a k.property)
  suffices h : (normalizedVortexKernelEquiv hm (translateCoeff a c)).symm
      (degreeLTEquiv ℂ m (taylorLinearEquiv a m ((degreeLTEquiv ℂ m).symm v))) = ⟨_, hk⟩ from
    congrArg Subtype.val h
  rw [LinearEquiv.symm_apply_eq, eq_comm, normalizedVortexKernelEquiv_eq_iff,
    LinearEquiv.symm_apply_apply, taylorLinearEquiv_apply_coe]
  have h := ((isDivisorVariation_normalizedVortexKernelEquiv_symm hm c v).translateField
    a).gaugeTransform (normalizingTranslationGauge a c)
  rw [← normalizedVortex_translateCoeff] at h
  convert h using 2
  · rw [Sym.coeffEquiv_symm_translateCoeff, Sym.coe_map]
  · rfl

end DivisorCoordinates

/-! ### The kernel frame and the metric -/

section Frame

variable {m : ℕ} (hm : 0 < m)

/-- **The rotation law of the kernel frame.** The kernel frame at `y_(c^u)` on the rotated divisor
coordinates `v^u = rotateCoeff u v` is the kernel frame at `y_c` on `v`, moved by the rotation `u`
of the plane and the change of line frame by `u⁻ᵐ`: `F_(c^u) (v^u) = u⁻ᵐ · R_u (F_c v)`. -/
theorem normalizedVortexKernelFrame_rotateCoeff (u : Circle) (c v : Fin m → ℂ) :
    normalizedVortexKernelFrame hm (rotateCoeff u c) (rotateCoeff u v) =
      (gaugeFrame (u⁻¹ ^ m)).compLpₗᵢ 2 volume
        (Lp.rigidMotionₗᵢ volume 2 (fieldRotation u) (u.rigidMotion 0)
          (normalizedVortexKernelFrame hm c v)) := by
  set k := (normalizedVortexKernelEquiv hm c).symm v
  have hmp := (u.rigidMotion 0).measurePreserving_addHaar (volume : Measure ℂ)
  refine Lp.ext ?_
  filter_upwards [coeFn_gaugeFixedKernelToLp
      ((normalizedVortexKernelEquiv hm (rotateCoeff u c)).symm (rotateCoeff u v)),
    (gaugeFrame (u⁻¹ ^ m)).coeFn_compLpₗᵢ (p := 2) (μ := volume)
      (Lp.rigidMotionₗᵢ volume 2 (fieldRotation u) (u.rigidMotion 0)
        (normalizedVortexKernelFrame hm c v)),
    Lp.coeFn_rigidMotionₗᵢ (fieldRotation u) (u.rigidMotion 0)
      (normalizedVortexKernelFrame hm c v),
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_gaugeFixedKernelToLp k)] with z h₁ h₂ h₃ h₄
  rw [normalizedVortexKernelFrame_apply, h₁, coe_normalizedVortexKernelEquiv_symm_rotateCoeff,
    h₂, h₃, normalizedVortexKernelFrame_apply]
  simp only [Function.comp_apply] at h₄
  rw [h₄, gaugeLinearAction_apply_eq_gaugeFrame, rotateField_apply_eq_fieldRotation,
    Circle.rigidMotion_apply, add_zero]

/-- **The translation law of the kernel frame.** The kernel frame at `y_(c + a)` on the
coordinates `Λ_a v` of the translated polynomial `R_v(· + a)` is the kernel frame at `y_c` on `v`,
moved by the translation `a` of the plane and the normalizing translation gauge `h`, here bundled
as a continuous map: `F_(c + a) (Λ_a v) = h · T_a (F_c v)`. -/
theorem normalizedVortexKernelFrame_translateCoeff (a : ℂ) (c v : Fin m → ℂ) {h : C(ℂ, Circle)}
    (hh : ⇑h = normalizingTranslationGauge a c) :
    normalizedVortexKernelFrame hm (translateCoeff a c)
        (degreeLTEquiv ℂ m (taylorLinearEquiv a m ((degreeLTEquiv ℂ m).symm v))) =
      gaugeLp volume h
        (Lp.rigidMotionₗᵢ volume 2 (.refl ℝ _) ((1 : Circle).rigidMotion a)
          (normalizedVortexKernelFrame hm c v)) := by
  have hmp := ((1 : Circle).rigidMotion a).measurePreserving_addHaar (volume : Measure ℂ)
  refine Lp.ext ?_
  filter_upwards [coeFn_gaugeFixedKernelToLp
      ((normalizedVortexKernelEquiv hm (translateCoeff a c)).symm
        (degreeLTEquiv ℂ m (taylorLinearEquiv a m ((degreeLTEquiv ℂ m).symm v)))),
    coeFn_gaugeLp h (Lp.rigidMotionₗᵢ volume 2 (.refl ℝ _) ((1 : Circle).rigidMotion a)
      (normalizedVortexKernelFrame hm c v)),
    Lp.coeFn_rigidMotionₗᵢ (.refl ℝ (EuclideanSpace ℝ (Fin 4))) ((1 : Circle).rigidMotion a)
      (normalizedVortexKernelFrame hm c v),
    hmp.quasiMeasurePreserving.ae_eq_comp
      (coeFn_gaugeFixedKernelToLp ((normalizedVortexKernelEquiv hm c).symm v))] with z h₁ h₂ h₃ h₄
  rw [normalizedVortexKernelFrame_apply, h₁, coe_normalizedVortexKernelEquiv_symm_translateCoeff,
    h₂, gaugeLinearAction_apply_eq_gaugeFrame, gaugeLinearAction_apply_eq_gaugeFrame, h₃, hh,
    normalizedVortexKernelFrame_apply]
  simp only [Function.comp_apply, Circle.rigidMotion_apply, Circle.coe_one, one_mul] at h₄ ⊢
  rw [h₄, translateField_apply]
  rfl

/-- Intertwining two operators with continuous left inverses by a linear equivalence of the
source and a linear isometry equivalence of the target intertwines their orthogonal left
inverses: if `L' ∘ Λ = G ∘ L`, then `L'⁺ ∘ G = Λ ∘ L⁺`. -/
private theorem orthogonalLeftInverse_apply_of_apply_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {L L' : E →L[ℝ] F} (hL : L.HasLeftInverse) (hL' : L'.HasLeftInverse) (Λ : E ≃ₗ[ℝ] E)
    (G : F ≃ₗᵢ[ℝ] F)
    (h : ∀ v, L' (Λ v) = G (L v)) (f : F) :
    L'.orthogonalLeftInverse (G f) = Λ (L.orthogonalLeftInverse f) := by
  have hsplit : G f =
      L' (Λ (L.orthogonalLeftInverse f)) + G (f - L (L.orthogonalLeftInverse f)) := by
    rw [h, ← map_add, add_sub_cancel]
  rw [hsplit, map_add, ContinuousLinearMap.orthogonalLeftInverse_apply_self hL',
    ContinuousLinearMap.orthogonalLeftInverse_apply_eq_zero hL' fun x ↦ ?_, add_zero]
  obtain ⟨y, rfl⟩ := Λ.surjective x
  rw [h, LinearIsometryEquiv.inner_map_map,
    ContinuousLinearMap.inner_apply_sub_apply_orthogonalLeftInverse_eq_zero hL]

/-- **The `L²` metric is rotation invariant.** The `L²` metric of the vortex kernel bundle at the
rotated divisor `c^u`, on the rotated divisor coordinates, is the metric at `c`:
`g_(c^u)(v^u, w^u) = g_c(v, w)`. -/
theorem normalizedVortexKernelMetric_rotateCoeff (u : Circle) (c v w : Fin m → ℂ) :
    normalizedVortexKernelMetric hm (rotateCoeff u c) (rotateCoeff u v) (rotateCoeff u w) =
      normalizedVortexKernelMetric hm c v w := by
  simp only [normalizedVortexKernelMetric_apply, normalizedVortexKernelFrame_rotateCoeff,
    LinearIsometryEquiv.inner_map_map]

/-- **The `L²` metric is translation invariant.** The `L²` metric of the vortex kernel bundle at
the translated divisor `c + a`, on the coordinates of the translated polynomials, is the metric
at `c`: `g_(c + a)(Λ_a v, Λ_a w) = g_c(v, w)`. -/
theorem normalizedVortexKernelMetric_translateCoeff (a : ℂ) (c v w : Fin m → ℂ) :
    normalizedVortexKernelMetric hm (translateCoeff a c)
        (degreeLTEquiv ℂ m (taylorLinearEquiv a m ((degreeLTEquiv ℂ m).symm v)))
        (degreeLTEquiv ℂ m (taylorLinearEquiv a m ((degreeLTEquiv ℂ m).symm w))) =
      normalizedVortexKernelMetric hm c v w := by
  have hc := ((mem_framedGaugeGroup _).1
    (normalizingTranslationGauge_mem_framedGaugeGroup a c)).1.continuous
  let h : C(ℂ, Circle) := ⟨normalizingTranslationGauge a c,
    continuous_induced_rng.2 hc⟩
  simp only [normalizedVortexKernelMetric_apply,
    normalizedVortexKernelFrame_translateCoeff hm a c _ (h := h) rfl,
    LinearIsometryEquiv.inner_map_map]

/-- **The rotation law of the kernel coordinates.** The kernel coordinates `κ_c`, the orthogonal
left inverse of the kernel frame `F_c`, move with the rotations as the frame does: the kernel
coordinates at `y_(c^u)` of the moved field `u⁻ᵐ · R_u f` are the rotated kernel coordinates of
`f` at `y_c`, `κ_(c^u) (u⁻ᵐ · R_u f) = (κ_c f)^u`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_rotateCoeff (u : Circle)
    (c : Fin m → ℂ) (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) :
    (normalizedVortexKernelFrame hm (rotateCoeff u c)).orthogonalLeftInverse
        ((gaugeFrame (u⁻¹ ^ m)).compLpₗᵢ 2 volume
          (Lp.rigidMotionₗᵢ volume 2 (fieldRotation u) (u.rigidMotion 0) f)) =
      rotateCoeff u ((normalizedVortexKernelFrame hm c).orthogonalLeftInverse f) := by
  let Λ : (Fin m → ℂ) ≃ₗ[ℝ] (Fin m → ℂ) :=
    { toFun := rotateCoeff u
      invFun := rotateCoeff u⁻¹
      map_add' := fun v w ↦ funext fun i ↦ by simp [add_div]
      map_smul' := fun t v ↦ funext fun i ↦ by simp [mul_div_assoc]
      left_inv := fun v ↦ by rw [← rotateCoeff_mul, mul_inv_cancel, rotateCoeff_one]
      right_inv := fun v ↦ by rw [← rotateCoeff_mul, inv_mul_cancel, rotateCoeff_one] }
  exact orthogonalLeftInverse_apply_of_apply_eq (hasLeftInverse_normalizedVortexKernelFrame hm c)
    (hasLeftInverse_normalizedVortexKernelFrame hm _) Λ
    ((Lp.rigidMotionₗᵢ volume 2 (fieldRotation u) (u.rigidMotion 0)).trans
      ((gaugeFrame (u⁻¹ ^ m)).compLpₗᵢ 2 volume))
    (normalizedVortexKernelFrame_rotateCoeff hm u c) f

/-- **The translation law of the kernel coordinates.** The kernel coordinates `κ_c`, the
orthogonal left inverse of the kernel frame `F_c`, move with the translations as the frame does:
the kernel coordinates at `y_(c + a)` of the moved field `h · T_a f` are the coordinates `Λ_a` of
the translated polynomial of the kernel coordinates of `f` at `y_c`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_translateCoeff (a : ℂ) (c : Fin m → ℂ)
    {h : C(ℂ, Circle)} (hh : ⇑h = normalizingTranslationGauge a c)
    (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) :
    (normalizedVortexKernelFrame hm (translateCoeff a c)).orthogonalLeftInverse
        (gaugeLp volume h (Lp.rigidMotionₗᵢ volume 2 (.refl ℝ _) ((1 : Circle).rigidMotion a) f)) =
      degreeLTEquiv ℂ m (taylorLinearEquiv a m ((degreeLTEquiv ℂ m).symm
        ((normalizedVortexKernelFrame hm c).orthogonalLeftInverse f))) :=
  orthogonalLeftInverse_apply_of_apply_eq (hasLeftInverse_normalizedVortexKernelFrame hm c)
    (hasLeftInverse_normalizedVortexKernelFrame hm _)
    ((((degreeLTEquiv ℂ m).symm.trans (taylorLinearEquiv a m)).trans
      (degreeLTEquiv ℂ m)).restrictScalars ℝ)
    ((Lp.rigidMotionₗᵢ volume 2 (.refl ℝ _) ((1 : Circle).rigidMotion a)).trans (gaugeLp volume h))
    (fun v ↦ normalizedVortexKernelFrame_translateCoeff hm a c v hh) f

end Frame

end TauCeti.Vortex
