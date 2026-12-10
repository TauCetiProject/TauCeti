/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.CircleFamily
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Orientation.TopForm

/-!
# The orientation of the family of positive-period circles

The total family `C = {(p, x) : p > 0, x ∈ AddCircle p}` (`TauCeti.CircleFamily`) carries the
nowhere-vanishing total form `dp ∧ η` (`TauCeti.CircleFamily.totalForm`), the wedge of the
differential of the period with the time form `η` of the family. Its orientation
`TauCeti.CircleFamily.orientation` is the one on which `dp ∧ η` is positive.

This orientation is compatible with the positive orientations of the individual circles
(`AddCircle.orientation`), on which the time form `dt_p` is positive, and with the real cover.

* **Base followed by fiber.** At a point of the circle of period `p`, a tangent basis whose second
  vector is tangent to that circle, the image of `w ∈ T AddCircle p`, is positive exactly when
  `dp(b₀) * dt_p(w) > 0`. So a basis made of a vector increasing the period followed by a positive
  tangent vector of the circle is positive.
* **The real cover.** The covering map `Q(p, t) = (p, [t]_p)` from `ℝ_{>0} × ℝ` sends a basis
  `(v, w)` to a positive basis exactly when `v.1 * w.2 - w.1 * v.2 > 0`, that is, exactly when
  `(v, w)` is positive for the coordinate orientation `dp ∧ dt` of `ℝ_{>0} × ℝ`. So `Q` preserves
  orientation from the product of the standard orientations of `ℝ_{>0}`
  (`TauCeti.CircleFamily.periodOrientation`) and of `ℝ`.
* **The normalization.** Read through the normalization `N(p, x) = (p, D_(p,1) x)` onto
  `ℝ_{>0} × AddCircle 1`, the total form at a point of period `p` is `p` times the coordinate area
  form (`TauCeti.CircleFamily.eval₂_totalForm_eq_mul`). Since `p > 0`, `N` preserves orientation,
  to the product of the standard orientation of `ℝ_{>0}` and the positive orientation of
  `AddCircle 1`.
* **The oriented atlas.** The charts of the family are those of `ℝ_{>0} × AddCircle 1` after `N`,
  so its coordinate changes preserve orientation, and every chart carries the orientation of the
  family to the orientation of `ℝ × ℝ` of the standard frame. Hence the orientation of the family
  is the orientation of its oriented atlas.

The restrictions of these laws to open subsets of the family are in
`TauCeti.Geometry.Manifold.Orientation.CircleFamily.Opens`.

## Main declarations

* `TauCeti.CircleFamily.orientation`: the orientation of the family on which `dp ∧ η` is positive.
* `TauCeti.CircleFamily.orientation_eq_orientationAt_orientation_iff`: a tangent basis is positive
  exactly when the total form is positive on it.
* `TauCeti.CircleFamily.orientation_eq_orientationAt_orientation_iff_of_mfderiv_mk`: the base
  direction followed by a fiber direction.
* `TauCeti.CircleFamily.orientation_eq_orientationAt_orientation_iff_of_mfderiv_representative`:
  the images of tangent bases of the real cover.
* `TauCeti.CircleFamily.periodOrientation`: the standard orientation of the half-line of periods.
* `TauCeti.CircleFamily.isOrientationPreservingAt_normalization`,
  `TauCeti.CircleFamily.isOrientationPreservingAt_representative`: the normalization and the real
  cover preserve orientation.
* `TauCeti.CircleFamily.instHasGroupoidOrientationPreservingGroupoid`,
  `TauCeti.CircleFamily.isOrientationPreservingAt_chartAt`,
  `TauCeti.CircleFamily.orientation_eq_isOrientedAtlas_orientation`: the oriented atlas of the
  family and its orientation.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 15 (orientations from nonvanishing top forms).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace CircleFamily

/-- The **positive orientation** of the family of positive-period circles: the orientation on which
the nowhere-vanishing total form `dp ∧ η` is positive. -/
protected def orientation : Manifold.Orientation (𝓘(ℝ).prod 𝓘(ℝ)) CircleFamily (Fin 2) :=
  Manifold.Orientation.ofTopForm (by simp) totalForm.val (totalForm.isSmoothForm.of_le zero_le)
    totalForm_apply_ne_zero

/-- A tangent basis of the family is positive for `TauCeti.CircleFamily.orientation` exactly when
the total form `dp ∧ η` is positive on it. -/
theorem orientation_eq_orientationAt_orientation_iff {z : CircleFamily}
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z)) :
    b.orientation = CircleFamily.orientation.orientationAt z ↔ 0 < totalForm.val z b :=
  Manifold.Orientation.orientation_eq_orientationAt_ofTopForm_iff _ _ _ b

/-- A tangent basis is positive for the orientation of the family when it is positive for the
total form, read as a pair of tangent vectors. -/
private theorem orientation_eq_orientationAt_orientation_iff_eval₂ {z : CircleFamily}
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z)) :
    b.orientation = CircleFamily.orientation.orientationAt z ↔
      0 < SmoothBundleForm.eval₂ totalForm z (b 0) (b 1) := by
  have hb : (⇑b : Fin 2 → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) = ![b 0, b 1] :=
    (FinVec.etaExpand_eq _).symm
  rw [orientation_eq_orientationAt_orientation_iff, SmoothBundleForm.eval₂_apply, ← hb]

/-- **Base followed by fiber.** At a point `x` of the circle of period `p`, a tangent basis whose
second vector is the image of a tangent vector `w` of `AddCircle p` is positive exactly when
`dp(b₀) * dt_p(w) > 0`. -/
theorem orientation_eq_orientationAt_orientation_iff_of_mfderiv_mk {p : PositivePeriod}
    {x : AddCircle (p : ℝ)} (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) (mk p x)))
    {w : TangentSpace 𝓘(ℝ) x} (hb : b 1 = mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (mk p) x w) :
    b.orientation = CircleFamily.orientation.orientationAt (mk p x) ↔
      0 < mextDeriv (RoughForm.ofFunction (𝓘(ℝ).prod 𝓘(ℝ))
          fun z : CircleFamily ↦ (z.period : ℝ)) (mk p x) ![b 0] *
        (AddCircle.timeForm (p : ℝ)).val x ![w] := by
  rw [orientation_eq_orientationAt_orientation_iff_eval₂, hb, eval₂_totalForm_mfderiv_mk]

/-- **The real cover.** The covering map `Q(p, t) = (p, [t]_p)` sends a tangent basis `(v, w)` of
`ℝ_{>0} × ℝ` to a positive basis exactly when `v.1 * w.2 - w.1 * v.2 > 0`, that is, exactly when
`(v, w)` is positive for the coordinate area form `dp ∧ dt`. -/
theorem orientation_eq_orientationAt_orientation_iff_of_mfderiv_representative
    {y : PositivePeriod × ℝ}
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) (representative y)))
    {v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) y}
    (hv : b 0 = mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) representative y v)
    (hw : b 1 = mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) representative y w) :
    b.orientation = CircleFamily.orientation.orientationAt (representative y) ↔
      0 < v.1 * w.2 - w.1 * v.2 := by
  rw [orientation_eq_orientationAt_orientation_iff_eval₂, hv, hw,
    eval₂_totalForm_mfderiv_representative]

/-! ### The normalized coordinates and the real cover -/

/-- The **standard orientation of the half-line of periods** `ℝ_{>0}`: the restriction of the
orientation of `ℝ` in which `1` is positive. -/
def periodOrientation : Manifold.Orientation 𝓘(ℝ) PositivePeriod (Fin 1) :=
  (Manifold.Orientation.model (I := 𝓘(ℝ)) (Module.Basis.singleton (Fin 1) ℝ).orientation
    (by simp)).restrict _

/-- At every period, whose tangent line is read as `ℝ`, the standard orientation of `ℝ_{>0}` is the
orientation of `ℝ` in which `1` is positive. -/
@[simp]
theorem orientationAt_periodOrientation (p : PositivePeriod) :
    periodOrientation.orientationAt p = (Module.Basis.singleton (Fin 1) ℝ).orientation := by
  have h := Manifold.Orientation.map_orientationAt_restrict
    (Manifold.Orientation.model (I := 𝓘(ℝ)) (Module.Basis.singleton (Fin 1) ℝ).orientation
      (by simp)) _ p
  rw [Manifold.Orientation.orientationAt_model] at h
  -- The tangent lines of `ℝ_{>0}` and of `ℝ` are identified by the identity of `ℝ`.
  have hrefl :
      (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p).toLinearEquiv = LinearEquiv.refl ℝ ℝ :=
    LinearEquiv.ext (Manifold.tangentSpaceOpenEquiv_apply p)
  rw [hrefl] at h
  exact (Equiv.ext_iff.mp (_root_.Orientation.map_refl (R := ℝ) (M := ℝ) (Fin 1)) _).symm.trans
    h

/-- At every point of `ℝ_{>0} × AddCircle 1`, whose tangent spaces are read as `ℝ × ℝ`, the product
of the standard orientation of `ℝ_{>0}` and the positive orientation of the unit-period circle is
the orientation of the standard frame `((1, 0), (0, 1))`. -/
theorem orientationAt_periodOrientation_prod_orientation (z : PositivePeriod × AddCircle (1 : ℝ)) :
    (periodOrientation.prod (AddCircle.orientation 1)).orientationAt z =
      (Module.Basis.finTwoProd ℝ).orientation := by
  rw [Manifold.Orientation.orientationAt_prod, orientationAt_periodOrientation,
    AddCircle.orientationAt_orientation]
  exact _root_.Orientation.prod_singleton_orientation

/-- At every point of the real cover `ℝ_{>0} × ℝ`, the product of the standard orientations of the
two factors is the orientation of the standard frame `((1, 0), (0, 1))`. -/
theorem orientationAt_periodOrientation_prod_model (y : PositivePeriod × ℝ) :
    (periodOrientation.prod (Manifold.Orientation.model (I := 𝓘(ℝ))
        (Module.Basis.singleton (Fin 1) ℝ).orientation (by simp))).orientationAt y =
      (Module.Basis.finTwoProd ℝ).orientation := by
  rw [Manifold.Orientation.orientationAt_prod, orientationAt_periodOrientation,
    Manifold.Orientation.orientationAt_model]
  exact _root_.Orientation.prod_singleton_orientation

/-- **The normalization preserves orientation.** The normalization
`N(p, x) = (p, D_(p,1) x)` preserves orientation, from the orientation of the family to the
product of the standard orientation of `ℝ_{>0}` and the positive orientation of `AddCircle 1`. -/
theorem isOrientationPreservingAt_normalization (n : ℕ∞ω) (z : CircleFamily) :
    Manifold.Orientation.IsOrientationPreservingAt CircleFamily.orientation
      (periodOrientation.prod (AddCircle.orientation 1)) (normalization n) z := by
  rw [coe_normalization n ∞]
  -- Pull the standard frame of `ℝ × ℝ` back along the derivative of the normalization.
  set e := (normalization ∞).mfderivToContinuousLinearEquiv (by simp) z
  let b' : Module.Basis (Fin 2) ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) (normalization ∞ z)) :=
    Module.Basis.finTwoProd ℝ
  have hbb' (i : Fin 2) : mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) (normalization ∞) z
      ((b'.map e.symm.toLinearEquiv) i) = b' i := by
    rw [Module.Basis.map_apply, ← Diffeomorph.mfderivToContinuousLinearEquiv_coe _ (by simp)]
    exact e.apply_symm_apply (b' i)
  refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_basis _ b' hbb').mpr
    ⟨fun _ ↦ (orientationAt_periodOrientation_prod_orientation _).symm, fun _ ↦ ?_⟩
  -- On this frame the total form is `p * (1 * 1 - 0 * 0) > 0`.
  have h0 : b' 0 = ((1 : ℝ), (0 : ℝ)) := Module.Basis.finTwoProd_zero ℝ
  have h1 : b' 1 = ((0 : ℝ), (1 : ℝ)) := Module.Basis.finTwoProd_one ℝ
  rw [orientation_eq_orientationAt_orientation_iff_eval₂, eval₂_totalForm_eq_mul ∞, hbb', hbb',
    h0, h1]
  have hp : (0 : ℝ) < z.period := z.period.property
  simpa using hp

/-- **The real cover preserves orientation.** The covering map `Q(p, t) = (p, [t]_p)` preserves
orientation, from the product of the standard orientations of `ℝ_{>0}` and `ℝ` to the orientation
of the family. -/
theorem isOrientationPreservingAt_representative (y : PositivePeriod × ℝ) :
    Manifold.Orientation.IsOrientationPreservingAt
      (periodOrientation.prod (Manifold.Orientation.model (I := 𝓘(ℝ))
        (Module.Basis.singleton (Fin 1) ℝ).orientation (by simp)))
      CircleFamily.orientation representative y := by
  -- Push the standard frame of `ℝ × ℝ` forward along the derivative of the covering map.
  set e := (isLocalDiffeomorph_representative ∞).mfderivToContinuousLinearEquiv (by simp) y
  let b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) y) := Module.Basis.finTwoProd ℝ
  have hbb' (i : Fin 2) : mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) representative y (b i) =
      (b.map e.toLinearEquiv) i := by
    rw [Module.Basis.map_apply,
      ← IsLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe _ (by simp : (∞ : ℕ∞ω) ≠ 0)]
    -- Both sides apply the equivalence `e`, once through its coercion to a linear map.
    rfl
  refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_basis b _ hbb').mpr
    ⟨fun _ ↦ ?_, fun _ ↦ (orientationAt_periodOrientation_prod_model y).symm⟩
  -- On the images of `(1, 0)` and `(0, 1)` the total form is `1 * 1 - 0 * 0 > 0`.
  refine (orientation_eq_orientationAt_orientation_iff_of_mfderiv_representative _
    (hbb' 0).symm (hbb' 1).symm).mpr ?_
  have h0 : b 0 = ((1 : ℝ), (0 : ℝ)) := Module.Basis.finTwoProd_zero ℝ
  have h1 : b 1 = ((0 : ℝ), (1 : ℝ)) := Module.Basis.finTwoProd_one ℝ
  rw [h0, h1]
  norm_num

/-! ### The oriented atlas -/

/-- The coordinate changes of the family preserve orientation: its charts are the products of the
charts of `ℝ_{>0}` and of `AddCircle 1`, precomposed with the normalization, so its coordinate
changes are those of `ℝ_{>0} × AddCircle 1`. -/
instance instHasGroupoidOrientationPreservingGroupoid :
    HasGroupoid CircleFamily (orientationPreservingGroupoid (𝓘(ℝ).prod 𝓘(ℝ))) :=
  normalizationHomeomorph.pullback_hasGroupoid _

/-- Every chart of the family preserves orientation, from the orientation of the family to the
orientation of `ℝ × ℝ` in which the standard frame `((1, 0), (0, 1))` is positive. -/
theorem isOrientationPreservingAt_chartAt (z : CircleFamily) :
    Manifold.Orientation.IsOrientationPreservingAt CircleFamily.orientation
      (Manifold.Orientation.model (I := 𝓘(ℝ).prod 𝓘(ℝ)) (Module.Basis.finTwoProd ℝ).orientation
        (by simp))
      (chartAt (ModelProd ℝ ℝ) z) z := by
  set w := normalization ∞ z
  -- The chart at `z` is the chart of `ℝ_{>0} × AddCircle 1` at `w = N z` after `N`.
  have hN (q : CircleFamily) : normalizationHomeomorph q = normalization ∞ q :=
    Prod.ext (by simp) (by simp)
  have hchart : ⇑(chartAt (ModelProd ℝ ℝ) z) = chartAt (ModelProd ℝ ℝ) w ∘ normalization ∞ := by
    funext q
    rw [Homeomorph.pullbackChartedSpace_chartAt, Homeomorph.transOpenPartialHomeomorph_apply]
    simp only [Function.comp_apply, hN, w]
  -- The derivative of a chart at its own centre is the identity of the model.
  have hD (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) w) :
      mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) (chartAt (ModelProd ℝ ℝ) w) w v = v := by
    rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ w)]
    exact tangentCoordChange_self (I := 𝓘(ℝ).prod 𝓘(ℝ)) (z := w) (v := (v : ℝ × ℝ))
      (mem_extChartAt_source w)
  -- So the chart at `w` carries the product orientation, the standard one, to the model.
  have hw : Manifold.Orientation.IsOrientationPreservingAt
      (periodOrientation.prod (AddCircle.orientation 1))
      (Manifold.Orientation.model (I := 𝓘(ℝ).prod 𝓘(ℝ)) (Module.Basis.finTwoProd ℝ).orientation
        (by simp))
      (chartAt (ModelProd ℝ ℝ) w) w := by
    refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ _ w
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) (ContinuousLinearMap.ext fun v ↦ (hD v).symm)).2 ?_
    rw [orientationAt_periodOrientation_prod_orientation, Manifold.Orientation.orientationAt_model]
    exact Equiv.ext_iff.mp (_root_.Orientation.map_refl (R := ℝ) (M := ℝ × ℝ) (Fin 2)) _
  rw [hchart]
  exact hw.comp (isOrientationPreservingAt_normalization ∞ z)

/-- **The oriented atlas of the family.** The orientation of the family is the orientation of its
oriented atlas, in which every chart carries the tangent orientation to the orientation of `ℝ × ℝ`
of the standard frame `((1, 0), (0, 1))`. -/
theorem orientation_eq_isOrientedAtlas_orientation {n : ℕ∞ω} [NeZero n] :
    CircleFamily.orientation =
      (isOrientedAtlas_atlas (𝓘(ℝ).prod 𝓘(ℝ)) n CircleFamily).orientation
        (Module.Basis.finTwoProd ℝ).orientation (by simp) :=
  ((isOrientedAtlas_atlas _ n CircleFamily).orientation_eq_of_isOrientationPreservingAt _ _
    fun z ↦ ⟨chartAt _ z, chart_mem_atlas _ z, mem_chart_source _ z,
      isOrientationPreservingAt_chartAt z⟩).symm

end CircleFamily

end TauCeti
