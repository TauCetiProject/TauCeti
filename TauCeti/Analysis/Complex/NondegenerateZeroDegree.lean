/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.Loop
import Mathlib.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic
import TauCeti.Topology.Circle.Degree.Disc
import TauCeti.Topology.Circle.Normalize

/-!
# The degree of a planar map around a nondegenerate zero

Let `f : ℂ → ℂ` vanish at `c` and have there a real derivative `L` with `det L ≠ 0`. For every
small radius `r > 0`, the *boundary direction map* `u ζ = f (c + r ζ) / ‖f (c + r ζ)‖` of `f` on the
circle of radius `r` about `c` has degree `sign (det L)`
(`HasFDerivAt.eventually_degree_toBasedLoop_eq_sign_det`): `f` winds once counterclockwise around
`0` when it preserves orientation at `c`, and once clockwise when it reverses it. So the index of a
nondegenerate zero, defined by the sign of the Jacobian, is the winding number of the zero.

The proof compares degrees by Rouché's principle (dog on a leash): if `‖f ζ - g ζ‖ < ‖g ζ‖` on the
circle, the direction maps of `f` and `g` have the same degree
(`Circle.degree_toBasedLoop_eq_of_norm_sub_lt`). Near `c`, `f (c + r ζ)` differs from
`L (r ζ)` by `o(r)`, while `‖L (r ζ)‖` is at least `r` times the minimal stretch of `L`, which is
positive. So `f` has the degree of `L` (`Circle.degree_toBasedLoop_eq_sign_det`). Writing
`L z = z a + conj z b` with its Wirtinger parts, `det L = |a|² - |b|²`: when `det L > 0`, `L` is
within `|a|` of `z ↦ z a`, whose direction map `ζ ↦ (a / |a|) ζ` has degree `1`, and when
`det L < 0`, `L` is within `|b|` of `z ↦ conj z b`, whose direction map `ζ ↦ (b / |b|) ζ⁻¹` has
degree `-1` (`ContinuousMap.circleDegree_inv`; `TauCeti.exists_norm_sub_smulRight_lt_of_det_pos`,
`TauCeti.exists_norm_sub_smulRight_conjCLE_lt_of_det_neg`).

Read in a chart and a frame, this is the planar step in identifying the index of a nondegenerate
zero of a vector field on a surface (`TauCeti.zeroSign`, the sign of the Jacobian) with the degree
of the loop of directions of the field around the zero. That degree is what Chern's proof of the
Gauss–Bonnet theorem evaluates by integrating an angle form
(`TauCeti.integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_two_pi_mul_degree`).

## Main results

* `Circle.degree_toBasedLoop_eq_sign_det`: the direction map `ζ ↦ L ζ / ‖L ζ‖` of a real-linear
  map `L` of the plane has degree `sign (det L)`.
* `HasFDerivAt.eventually_degree_toBasedLoop_eq_sign_det`: around a zero with invertible
  derivative `L`, the boundary direction maps on small circles have degree `sign (det L)`.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6 (the index of a nondegenerate zero is the sign of the determinant).
* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
-/

public section

noncomputable section

open ComplexConjugate Filter Topology

namespace Circle

/-- **The degree of a linear map of the plane.** The direction map `ζ ↦ L ζ / ‖L ζ‖` of a
real-linear map `L : ℂ → ℂ` on the unit circle has degree `sign (det L)`: `1` if `L` preserves
orientation and `-1` if it reverses it. When `det L = 0` there is no direction map, since `L`
vanishes at a point of the circle. -/
theorem degree_toBasedLoop_eq_sign_det {L : ℂ →L[ℝ] ℂ} {u : C(Circle, Circle)}
    (hu : ∀ ζ : Circle, (u ζ : ℂ) = L ζ / ‖L ζ‖) :
    degree u.toBasedLoop = SignType.sign L.det := by
  -- On the unit circle, `L` is within `‖L - M‖` of `M`, for any real-linear `M`.
  have hle (M : ℂ →L[ℝ] ℂ) (ζ : Circle) : ‖L ζ - M ζ‖ ≤ ‖L - M‖ := by
    simpa using (L - M).le_opNorm ζ
  rcases lt_trichotomy L.det 0 with hneg | h0 | hpos
  · -- `L` is close to `z ↦ conj z c`, whose direction map `ζ ↦ (c / ‖c‖) ζ⁻¹` has degree `-1`.
    obtain ⟨c, hc⟩ := TauCeti.exists_norm_sub_smulRight_conjCLE_lt_of_det_neg hneg
    have hdir : (exp (Complex.arg c) : ℂ) = c / ‖c‖ :=
      (coe_exp _).trans (Complex.exp_arg_mul_I (norm_pos_iff.1 ((norm_nonneg _).trans_lt hc)))
    let v : C(Circle, Circle) :=
      ContinuousMap.const Circle (exp (Complex.arg c)) * (Homeomorph.inv Circle).toContinuousMap
    have hv (ζ : Circle) :
        (v ζ : ℂ) = (Complex.conjCLE.toContinuousLinearMap.smulRight c) ζ /
          ‖(Complex.conjCLE.toContinuousLinearMap.smulRight c) ζ‖ := by
      simp only [v, ContinuousMap.mul_apply, ContinuousMap.const_apply,
        Homeomorph.coe_toContinuousMap, Homeomorph.coe_inv, coe_mul, hdir, coe_inv_eq_conj,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        smul_eq_mul, norm_mul, Complex.norm_conj, norm_coe, one_mul]
      ring
    rw [degree_toBasedLoop_eq_of_norm_sub_lt hu hv fun ζ ↦ (hle _ ζ).trans_lt (by simpa using hc),
      degree_toBasedLoop, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_inv]
    simp [hneg]
  · -- `L` is not injective, so it vanishes at the direction `z / ‖z‖` of some `z ≠ 0`, where the
    -- direction map would have to be `0 / ‖0‖ = 0`.
    obtain ⟨z, hLz, hz⟩ : ∃ z, L z = 0 ∧ z ≠ 0 := by
      by_contra! h
      refine (LinearMap.isUnit_iff_isUnit_det (L : ℂ →ₗ[ℝ] ℂ)).1 ((Module.End.isUnit_iff _).2 ?_)
        |>.ne_zero h0
      have hinj : Function.Injective (L : ℂ →ₗ[ℝ] ℂ) := (injective_iff_map_eq_zero L).2 h
      exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    have hdir : (exp (Complex.arg z) : ℂ) = (‖z‖⁻¹ : ℝ) • z := by
      rw [coe_exp, Complex.exp_arg_mul_I hz, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
    have h := hu (exp (Complex.arg z))
    rw [hdir, L.map_smul, hLz, smul_zero, zero_div] at h
    exact absurd h (coe_ne_zero _)
  · -- `L` is close to `z ↦ z c`, whose direction map `ζ ↦ (c / ‖c‖) ζ` has degree `1`.
    obtain ⟨c, hc⟩ := TauCeti.exists_norm_sub_smulRight_lt_of_det_pos hpos
    have hdir : (exp (Complex.arg c) : ℂ) = c / ‖c‖ :=
      (coe_exp _).trans (Complex.exp_arg_mul_I (norm_pos_iff.1 ((norm_nonneg _).trans_lt hc)))
    let v : C(Circle, Circle) :=
      ContinuousMap.const Circle (exp (Complex.arg c)) * ContinuousMap.id Circle
    have hv (ζ : Circle) :
        (v ζ : ℂ) = ((ContinuousLinearMap.id ℝ ℂ).smulRight c) ζ /
          ‖((ContinuousLinearMap.id ℝ ℂ).smulRight c) ζ‖ := by
      simp only [v, ContinuousMap.mul_apply, ContinuousMap.const_apply, ContinuousMap.id_apply,
        coe_mul, hdir, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, norm_mul, norm_coe, one_mul]
      ring
    rw [degree_toBasedLoop_eq_of_norm_sub_lt hu hv fun ζ ↦ (hle _ ζ).trans_lt (by simpa using hc),
      degree_toBasedLoop, ContinuousMap.circleDegree_mul]
    simp [hpos]

end Circle

/-- **The degree around a nondegenerate zero is the sign of the Jacobian.** Let `f : ℂ → ℂ` vanish
at `c` and have a real derivative `L` there with `det L ≠ 0`. Then for every small `r > 0`, every
boundary direction map `u ζ = f (c + r ζ) / ‖f (c + r ζ)‖` on the circle of radius `r` about `c`
has degree `sign (det L)`. Such direction maps exist for small `r` when `f` is continuous near `c`,
since `f` has no zero near `c` other than `c` (`HasFDerivAt.eventually_ne`). -/
theorem HasFDerivAt.eventually_degree_toBasedLoop_eq_sign_det {f : ℂ → ℂ} {c : ℂ}
    {L : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f L c) (hfc : f c = 0) (hL : L.det ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ u : C(Circle, Circle),
      (∀ ζ : Circle, (u ζ : ℂ) = f (c + r * ζ) / ‖f (c + r * ζ)‖) →
        Circle.degree u.toBasedLoop = SignType.sign L.det := by
  -- `L` is injective, so it stretches every vector by at least its minimal stretch `m > 0`.
  have hinj : Function.Injective L :=
    ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hL.isUnit)).injective
  set m := (L : ℂ →ₗ[ℝ] ℂ).minimalStretch
  have hm : 0 < m := (LinearMap.minimalStretch_pos_iff _).2 hinj
  have hLm (z : ℂ) : m * ‖z‖ ≤ ‖L z‖ := (L : ℂ →ₗ[ℝ] ℂ).minimalStretch_mul_norm_le_norm_apply z
  -- Near `c`, `f (c + z)` is within `(m / 2) ‖z‖` of `L z`, hence closer to `L z` than `L z` is
  -- to `0`.
  obtain ⟨δ, hδ, hfδ⟩ := Metric.eventually_nhds_iff.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hf).def (half_pos hm))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr, hrδ⟩ u hu
  have hclose (ζ : Circle) : ‖f (c + r * ζ) - L (r * ζ)‖ < ‖L (r * ζ)‖ := by
    have hnorm : ‖(r : ℂ) * ζ‖ = r := by simp [abs_of_pos hr]
    have h := hfδ (y := (r : ℂ) * ζ) (by rwa [dist_zero_right, hnorm])
    rw [hfc, sub_zero, hnorm] at h
    have h' := hLm ((r : ℂ) * ζ)
    rw [hnorm] at h'
    linarith [mul_pos hm hr]
  -- The direction map of `ζ ↦ L (r ζ)` is that of `L`, whose degree is `sign (det L)`.
  let v := ContinuousMap.normalizeToCircle ⟨fun ζ : Circle ↦ L ζ, by fun_prop⟩
    fun ζ ↦ (map_ne_zero_iff L hinj).2 (Circle.coe_ne_zero ζ)
  have hv (ζ : Circle) : (v ζ : ℂ) = L (r * ζ) / ‖L (r * ζ)‖ := by
    have hrL : L ((r : ℂ) * ζ) = (r : ℂ) * L ζ := by
      rw [← Complex.real_smul, L.map_smul, Complex.real_smul]
    rw [ContinuousMap.coe_normalizeToCircle_apply, ContinuousMap.coe_mk, hrL, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.ofReal_mul,
      mul_div_mul_left _ _ (by exact_mod_cast hr.ne')]
  rw [Circle.degree_toBasedLoop_eq_of_norm_sub_lt hu hv hclose]
  exact Circle.degree_toBasedLoop_eq_sign_det fun ζ ↦
    ContinuousMap.coe_normalizeToCircle_apply _ _ _
