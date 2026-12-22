/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Geometry.Diffeomorphism.Sphere
public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# The Klein bottle

The Klein bottle is the quotient of the cylinder `ℝ × S¹` by `(t + 1, z) ∼ (t, conj z)`, the smooth
mapping torus of complex conjugation of the unit circle `S¹ ⊆ ℂ` (`TauCeti.KleinBottle`). Writing
`z = e^{iθ}`, it is `([0, 1] × S¹) / ((1, e^{iθ}) ∼ (0, e^{-iθ}))`. As a smooth mapping torus it is
a smooth surface modelled on `𝓘(ℝ).prod (𝓡 1)`, whose charts are those of the cylinder pushed
forward along the quotient map `(t, z) ↦ [t, z]`, a smooth local diffeomorphism
(`TauCeti.SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk`).

Conjugation is the restriction to the circle of the linear isometry `Complex.conjLIE`
(`TauCeti.conjCircleDiffeomorph`), whose underlying function is `TauCeti.conjSphere`. It fixes
the two points `1` and `-1`, so the orbits of the suspension flow through `[0, 1]` and `[0, -1]`
close up after one turn.

## Main definitions

* `TauCeti.conjCircleDiffeomorph`: complex conjugation of the unit circle.
* `TauCeti.KleinBottle`: the Klein bottle, the mapping torus of `TauCeti.conjCircleDiffeomorph`.
* `TauCeti.KleinBottle.mk`: the class `[t, z]` of a point of the cylinder.
* `TauCeti.KleinBottle.mkAngle`: the point `[t, e^{iθ}]`, in angular coordinates.
* `TauCeti.KleinBottle.angleCover`: the angular cover `(θ, t) ↦ [t, e^{iθ}]` from the plane.

## Main results

* `TauCeti.mfderiv_conjCircleDiffeomorph_one`: conjugation acts by `-1` on the tangent line of the
  circle at its fixed point `1`.
* `TauCeti.KleinBottle.mkAngle_add_one`: the seam `[t + 1, θ] = [t, -θ]`.
* `TauCeti.KleinBottle.mkAngle_eq_mkAngle_iff_of_mem_Ioo`: a point `[t, θ]` with `0 < θ < π` has a
  unique angle in `(0, π)` and a unique class `[t] ∈ ℝ / 2ℤ`.
* `TauCeti.KleinBottle.isLocalDiffeomorph_angleCover`,
  `TauCeti.KleinBottle.angleCover_eq_angleCover_iff`: the angular cover is a surjective smooth
  local diffeomorphism, whose fibres are the orbits of the deck transformations
  `(θ, t) ↦ ((-1) ^ k (θ + 2πm), t + k)`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotients by discrete group actions).
-/

public section

noncomputable section

open Metric Module
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

/-- **Complex conjugation of the unit circle** `S¹ ⊆ ℂ`, as a smooth diffeomorphism: the
restriction of the linear isometry `Complex.conjLIE`. -/
abbrev conjCircleDiffeomorph : sphere (0 : ℂ) 1 ≃ₘ⟮𝓡 1, 𝓡 1⟯ sphere (0 : ℂ) 1 :=
  Complex.conjLIE.unitSphereDiffeomorph ∞

/-- As a function, complex conjugation of the unit circle is `TauCeti.conjSphere`. -/
theorem coe_conjCircleDiffeomorph : ⇑conjCircleDiffeomorph = conjSphere :=
  funext fun z ↦ Subtype.ext (by simp)

/-- Complex conjugation fixes the point `1` of the unit circle. -/
@[simp]
theorem conjCircleDiffeomorph_one : conjCircleDiffeomorph 1 = 1 :=
  Subtype.ext (by simp [Metric.unitSphere.coe_one])

/-- Complex conjugation fixes the point `-1` of the unit circle. -/
@[simp]
theorem conjCircleDiffeomorph_neg_one : conjCircleDiffeomorph (-1) = -1 :=
  Subtype.ext (by simp [Metric.unitSphere.coe_one])

/-- Complex conjugation inverts a point of the circle group, read on the unit sphere of `ℂ`; in
particular it sends `e^{iθ}` to `e^{-iθ}` (`Circle.exp_neg`). -/
@[simp]
theorem conjCircleDiffeomorph_homeomorphSphere (z : Circle) :
    conjCircleDiffeomorph (Circle.homeomorphSphere z) = Circle.homeomorphSphere z⁻¹ :=
  Subtype.ext (by
    rw [coe_conjCircleDiffeomorph, coe_conjSphere, Circle.coe_homeomorphSphere_apply,
      Circle.coe_homeomorphSphere_apply, Circle.coe_inv_eq_conj])

/-- **Complex conjugation reverses the tangent line of the circle at its fixed point `1`**: its
differential there is `-1`. Read in `ℂ`, the tangent line at `1` is the imaginary axis, which
conjugation negates. -/
@[simp]
theorem mfderiv_conjCircleDiffeomorph_one (w : TangentSpace (𝓡 1) (1 : sphere (0 : ℂ) 1)) :
    mfderiv (𝓡 1) (𝓡 1) conjCircleDiffeomorph 1 w = -w := by
  have hcoe : ⇑conjCircleDiffeomorph = LinearIsometryEquiv.unitSphereEquiv Complex.conjLIE :=
    LinearIsometryEquiv.coe_unitSphereDiffeomorph _
  rw [hcoe]
  have h := LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv (n := 1) (k := 1)
    Complex.conjLIE 1 w
  have hfix : LinearIsometryEquiv.unitSphereEquiv Complex.conjLIE (1 : sphere (0 : ℂ) 1) = 1 :=
    hcoe ▸ conjCircleDiffeomorph_one
  rw [hfix] at h
  -- Read in `ℂ`, the tangent vector `w` at `1` is orthogonal to `1`, so it is imaginary and
  -- conjugation negates it.
  have hw : mvfderiv (𝓡 1) ((↑) : sphere (0 : ℂ) 1 → ℂ) 1 w ∈
      (ℝ ∙ ((1 : sphere (0 : ℂ) 1) : ℂ))ᗮ :=
    range_mvfderiv_subtypeVal (n := 1) (1 : sphere (0 : ℂ) 1) ▸ LinearMap.mem_range_self _ w
  generalize hz : mvfderiv (𝓡 1) ((↑) : sphere (0 : ℂ) 1 → ℂ) 1 w = z at h hw
  have hre : z.re = 0 := by
    have := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw
    rwa [Complex.inner, Metric.unitSphere.coe_one, map_one, mul_one] at this
  apply injective_mvfderiv_subtypeVal_sphere (n := 1) (1 : sphere (0 : ℂ) 1)
  rw [map_neg, hz]
  refine h.trans (Complex.ext ?_ ?_) <;> simp [hre]

/-- The **Klein bottle**: the quotient of the cylinder `ℝ × S¹` by `(t + 1, z) ∼ (t, conj z)`, the
smooth mapping torus of complex conjugation of the unit circle. -/
abbrev KleinBottle : Type :=
  SmoothMappingTorus conjCircleDiffeomorph

namespace KleinBottle

/-- The class `[t, z]` in the Klein bottle of a point `(t, z)` of the cylinder `ℝ × S¹`. -/
abbrev mk (t : ℝ) (z : sphere (0 : ℂ) 1) : KleinBottle :=
  SmoothMappingTorus.mk _ t z

/-! ### Angular coordinates -/

section Angle

open Real Set Function

/-- The point `[t, e^{iθ}]` of the Klein bottle. -/
def mkAngle (t θ : ℝ) : KleinBottle :=
  mk t (Circle.homeomorphSphere (Circle.exp θ))

theorem mkAngle_def (t θ : ℝ) : mkAngle t θ = mk t (Circle.homeomorphSphere (Circle.exp θ)) :=
  (rfl)

/-- The projection of `[t, e^{iθ}]` to the base circle `ℝ / ℤ` is `t`. -/
@[simp]
theorem proj_mkAngle (t θ : ℝ) :
    SmoothMappingTorus.proj conjCircleDiffeomorph (mkAngle t θ) = t :=
  SmoothMappingTorus.proj_mk _ t _

/-- **The seam of the Klein bottle**: `[t + 1, θ] = [t, -θ]`. -/
theorem mkAngle_add_one (t θ : ℝ) : mkAngle (t + 1) θ = mkAngle t (-θ) := by
  rw [mkAngle_def, mkAngle_def, mk, mk, SmoothMappingTorus.mk_add_one,
    conjCircleDiffeomorph_homeomorphSphere, Circle.exp_neg]

/-- The seam read backwards: `[t - 1, -θ] = [t, θ]`. -/
theorem mkAngle_sub_one_neg (t θ : ℝ) : mkAngle (t - 1) (-θ) = mkAngle t θ := by
  rw [← mkAngle_add_one, sub_add_cancel]

/-- Going twice around the base returns to the same point: `[t + 2, θ] = [t, θ]`. -/
theorem periodic_mkAngle (θ : ℝ) : Periodic (fun t ↦ mkAngle t θ) 2 := fun t ↦ by
  beta_reduce
  rw [show t + 2 = t + 1 + 1 by ring, mkAngle_add_one, mkAngle_add_one, neg_neg]

/-- Moving the base coordinate by an integer `k` multiplies the angle by `(-1) ^ k`:
`[t + k, θ] = [t, (-1) ^ k θ]`. -/
theorem mkAngle_add_intCast (t θ : ℝ) (k : ℤ) :
    mkAngle (t + k) θ = mkAngle t ((-1) ^ k * θ) := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · rw [(even_two_mul m).neg_one_zpow, one_mul, Int.cast_mul, Int.cast_two, mul_comm (2 : ℝ)]
    exact (periodic_mkAngle θ).int_mul m t
  · rw [(odd_two_mul_add_one m).neg_one_zpow, neg_one_mul, Int.cast_add, Int.cast_mul,
      Int.cast_two, Int.cast_one, ← add_assoc, mkAngle_add_one, mul_comm (2 : ℝ)]
    exact (periodic_mkAngle (-θ)).int_mul m t

/-- The angle is defined modulo `2π`. -/
theorem mkAngle_add_two_pi (t θ : ℝ) : mkAngle t (θ + 2 * π) = mkAngle t θ := by
  rw [mkAngle, mkAngle, Circle.periodic_exp θ]

/-- The angle is defined modulo integer multiples of `2π`: `[t, θ + 2πm] = [t, θ]`. -/
theorem mkAngle_add_intCast_mul_two_pi (t θ : ℝ) (m : ℤ) :
    mkAngle t (θ + m * (2 * π)) = mkAngle t θ := by
  rw [mkAngle, mkAngle, Circle.periodic_exp.int_mul m θ]

/-- The map `(θ, t) ↦ [t, e^{iθ}]` from the cover `ℝ × ℝ` is continuous. -/
theorem continuous_mkAngle : Continuous fun x : ℝ × ℝ ↦ mkAngle x.2 x.1 :=
  (SmoothMappingTorus.continuous_uncurry_mk conjCircleDiffeomorph).comp
    (continuous_snd.prodMk
      (Circle.homeomorphSphere.continuous.comp (Circle.exp.continuous.comp continuous_fst)))

/-- Every point of the Klein bottle is `[t, e^{iθ}]` for some `t` and some `0 ≤ θ ≤ π`: an angle
in `(-π, 0)` is moved across the seam. -/
theorem exists_mkAngle_eq (x : KleinBottle) : ∃ t, ∃ θ ∈ Icc 0 π, mkAngle t θ = x := by
  obtain ⟨⟨t, z⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective conjCircleDiffeomorph x
  set θ := Complex.arg (Circle.homeomorphSphere.symm z : ℂ)
  have hz : mkAngle t θ = mk t z := by
    rw [mkAngle, Circle.exp_arg, Homeomorph.apply_symm_apply]
  rcases le_or_gt 0 θ with hθ | hθ
  · exact ⟨t, θ, ⟨hθ, Complex.arg_le_pi _⟩, hz⟩
  · have hπ := Complex.neg_pi_lt_arg (Circle.homeomorphSphere.symm z : ℂ)
    refine ⟨t - 1, -θ, ⟨by linarith, by linarith⟩, ?_⟩
    rw [mkAngle_sub_one_neg, hz, uncurry_apply_pair]

/-- **The representatives of a point off the circles `θ = 0` and `θ = π`.** Two points `[s, θ]`
and `[s', θ']` with angles in `(0, π)` agree exactly when `θ = θ'` and `s - s'` is an even
integer, that is, `s` and `s'` agree in `ℝ / 2ℤ`: moving `s` by an odd integer crosses the seam,
which reflects the angle into `(-π, 0)`. -/
theorem mkAngle_eq_mkAngle_iff_of_mem_Ioo {s s' θ θ' : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hθ' : θ' ∈ Ioo 0 π) :
    mkAngle s θ = mkAngle s' θ' ↔ θ = θ' ∧ (s : AddCircle (2 : ℝ)) = s' := by
  constructor
  · intro heq
    have hproj := congrArg (SmoothMappingTorus.proj conjCircleDiffeomorph) heq
    simp only [proj_mkAngle] at hproj
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hproj)
    rw [zsmul_eq_mul, mul_one] at hk
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · have hs : s = s' + m * 2 := by push_cast at hk; linarith
      have hper : mkAngle (s' + m * 2) θ = mkAngle s' θ := (periodic_mkAngle θ).int_mul m s'
      rw [hs, hper] at heq
      have hcos := congrArg (fun x ↦ ((x : sphere (0 : ℂ) 1) : ℂ).re)
        (SmoothMappingTorus.mk_injective conjCircleDiffeomorph s' heq)
      simp only [Circle.coe_homeomorphSphere_exp_re] at hcos
      refine ⟨injOn_cos (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hθ') hcos,
        QuotientAddGroup.eq_iff_sub_mem.2
          (AddSubgroup.mem_zmultiples_iff.2 ⟨m, by rw [zsmul_eq_mul, hs]; ring⟩)⟩
    · exfalso
      have hs : s = s' + 1 + m * 2 := by push_cast at hk; linarith
      have hper : mkAngle (s' + 1 + m * 2) θ = mkAngle (s' + 1) θ :=
        (periodic_mkAngle θ).int_mul m _
      rw [hs, hper, mkAngle_add_one] at heq
      have hsin := congrArg (fun x ↦ ((x : sphere (0 : ℂ) 1) : ℂ).im)
        (SmoothMappingTorus.mk_injective conjCircleDiffeomorph s' heq)
      simp only [Circle.coe_homeomorphSphere_exp_im, sin_neg] at hsin
      linarith [sin_pos_of_mem_Ioo hθ, sin_pos_of_mem_Ioo hθ']
  · rintro ⟨rfl, hs⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hs)
    rw [zsmul_eq_mul] at hk
    have hper : mkAngle (s' + k * 2) θ = mkAngle s' θ := (periodic_mkAngle θ).int_mul k s'
    rw [← hper, show s = s' + k * 2 by linarith]

/-! #### The angular cover -/

/-- **The angular cover of the Klein bottle**: the map `(θ, t) ↦ [t, e^{iθ}]` from the plane of
angular coordinates. -/
def angleCover (x : ℝ × ℝ) : KleinBottle :=
  mkAngle x.2 x.1

@[simp]
theorem angleCover_apply (x : ℝ × ℝ) : angleCover x = mkAngle x.2 x.1 :=
  (rfl)

/-- The angular cover is a smooth local diffeomorphism: it is the swap `(θ, t) ↦ (t, θ)`, followed
by `Circle.exp` on the second factor and the quotient map of the mapping torus. -/
theorem isLocalDiffeomorph_angleCover :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) ∞ angleCover := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  intro x
  -- `Circle.homeomorphSphere` is the identity on underlying complex numbers, and the circle is a
  -- manifold through the charts of the unit sphere of `ℂ`.
  have hexp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞
      (fun θ ↦ Circle.homeomorphSphere (Circle.exp θ)) x.1 := by
    rw [show (fun θ ↦ Circle.homeomorphSphere (Circle.exp θ)) =
        fun θ ↦ (⟨Circle.exp θ, (Circle.exp θ).property⟩ : sphere (0 : ℂ) 1) from
      funext fun θ ↦ Subtype.ext (Circle.coe_homeomorphSphere_apply _)]
    exact isLocalDiffeomorphAt_circleExp x.1
  have h₁ := (Diffeomorph.prodComm 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞).isLocalDiffeomorph x
  have h₂ := ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph x.2).prodMap hexp
  have h₃ := SmoothMappingTorus.isLocalDiffeomorph_uncurry_mk (n := ∞) conjCircleDiffeomorph
    (x.2, Circle.homeomorphSphere (Circle.exp x.1))
  have hp : angleCover = uncurry (SmoothMappingTorus.mk conjCircleDiffeomorph) ∘
      (Prod.map (Diffeomorph.refl 𝓘(ℝ) ℝ ∞) fun θ ↦ Circle.homeomorphSphere (Circle.exp θ)) ∘
        Diffeomorph.prodComm 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ :=
    funext fun ⟨θ, t⟩ ↦ by simp [mkAngle_def]
  rw [hp]
  exact IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := h₂))
    (hg := h₃)

/-- Every point of the Klein bottle is in the image of the angular cover. -/
theorem angleCover_surjective : Surjective angleCover := fun y ↦ by
  obtain ⟨t, θ, -, rfl⟩ := exists_mkAngle_eq y
  exact ⟨(θ, t), rfl⟩

/-- The deck transformations of the angular cover: `(θ, t) ↦ ((-1) ^ k (θ + 2πm), t + k)` for
integers `k` and `m`. -/
theorem angleCover_deck (k m : ℤ) (x : ℝ × ℝ) :
    angleCover ((-1) ^ k * (x.1 + m * (2 * π)), x.2 + k) = angleCover x := by
  rw [angleCover_apply, angleCover_apply, mkAngle_add_intCast, ← mul_assoc, ← mul_zpow]
  simp [mkAngle_add_intCast_mul_two_pi]

/-- **The fibres of the angular cover** are the orbits of its deck transformations:
`[t, θ] = [t', θ']` exactly when `(θ', t') = ((-1) ^ k (θ + 2πm), t + k)` for some integers `k` and
`m`. -/
theorem angleCover_eq_angleCover_iff {x y : ℝ × ℝ} :
    angleCover x = angleCover y ↔
      ∃ k m : ℤ, y = ((-1) ^ k * (x.1 + m * (2 * π)), x.2 + k) := by
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · have hproj := congrArg (SmoothMappingTorus.proj conjCircleDiffeomorph) hxy
    simp only [angleCover_apply, proj_mkAngle] at hproj
    obtain ⟨k, hk⟩ :=
      AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hproj.symm)
    rw [zsmul_eq_mul, mul_one] at hk
    have hy : y.2 = x.2 + k := by linarith
    rw [angleCover_apply, angleCover_apply, hy, mkAngle_add_intCast, mkAngle_def,
      mkAngle_def] at hxy
    have hexp := Circle.homeomorphSphere.injective
      (SmoothMappingTorus.mk_injective conjCircleDiffeomorph x.2 hxy)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp.symm
    refine ⟨k, m, Prod.ext ?_ hy⟩
    calc y.1 = (-1) ^ k * ((-1) ^ k * y.1) := by simp [← mul_assoc, ← mul_zpow]
      _ = (-1) ^ k * (x.1 + m * (2 * π)) := by rw [hm]
  · rintro ⟨k, m, rfl⟩
    exact (angleCover_deck k m x).symm

/-- A deck transformation `(θ, t) ↦ ((-1) ^ k (θ + 2πm), t + k)` of the angular cover has
derivative `(v_θ, v_t) ↦ ((-1) ^ k v_θ, v_t)`. -/
theorem hasFDerivAt_deck (k m : ℤ) (x : ℝ × ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ ↦ ((-1) ^ k * (y.1 + m * (2 * π)), y.2 + k))
      (((-1 : ℝ) ^ k • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  have h := (((-1 : ℝ) ^ k • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt (x := x) |>.add_const
      ((-1) ^ k * (m * (2 * π)), (k : ℝ))
  convert h using 1
  ext y
  · simp [mul_add]
  · simp

end Angle

end KleinBottle

end TauCeti
