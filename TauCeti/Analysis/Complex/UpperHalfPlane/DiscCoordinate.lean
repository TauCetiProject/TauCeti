/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import TauCeti.Algebra.Field.LinearFractional
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.Complex.UpperLogContinuity

/-!
# The disc coordinate centred at a point of the upper half-plane

For `z ∈ ℍ`, the Cayley transform `τ ↦ (τ - z) / (τ - conj z)` is a bijection from the upper
half-plane onto the open unit disc sending `z` to `0`, with inverse
`w ↦ (z - conj z * w) / (1 - w)`; its modulus is `tanh (d / 2)` for the
hyperbolic distance `d` to `z`. In this coordinate every matrix of positive determinant fixing
`z` is a rotation of the disc about `0`: if `g • z = z`, then
`discCoordinate z (g • τ) = conj (denom g z) / denom g z * discCoordinate z τ`. This is the
special case of the equivariance
`discCoordinate (g • z) (g • τ) = conj (denom g z) / denom g z * discCoordinate z τ`, which holds
for every matrix of positive determinant.

This is the local linearizing coordinate at a point with nontrivial stabilizer: the multiplier
`conj (denom g z) / denom g z` is a complex number of modulus one, and it is exactly the
derivative `Matrix.ProjectiveSpecialLinearGroup.smulDeriv` of `τ ↦ g • τ` at its fixed
point `z`.

Because the modulus of the disc coordinate is `tanh` of half the hyperbolic distance to `z`, the
hyperbolic discs about `z` are precisely the preimages of the Euclidean discs about `0`.

## Main declarations

* `UpperHalfPlane.discCoordinate`: the Cayley transform centred at `z`.
* `UpperHalfPlane.discCoordinate_eq_zero_iff` and `UpperHalfPlane.discCoordinate_injective`.
* `UpperHalfPlane.norm_discCoordinate`: the modulus of the disc coordinate is
  `tanh (dist τ z / 2)`, so the coordinate takes values in the unit disc.
* `UpperHalfPlane.mdifferentiable_discCoordinate` and
  `UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm`: the coordinate and its explicit
  inverse are holomorphic.
* `UpperHalfPlane.hasDerivAt_discCoordinateHomeomorph_symm`: the derivative of the explicit
  inverse.
* `UpperHalfPlane.continuousWithinAt_log_discCoordinateHomeomorph_symm`: continuity of the
  logarithm from inside the disc, including the negative-real branch via
  `Filter.Tendsto.clog_of_im_nonneg`.
* `UpperHalfPlane.discCoordinateHomeomorph`: the disc coordinate as a homeomorphism `ℍ ≃ₜ 𝔻`,
  with explicit inverse, and `UpperHalfPlane.range_discCoordinate`: its range is the open unit
  disc.
* `UpperHalfPlane.mem_ball_iff_norm_discCoordinate_lt` and
  `UpperHalfPlane.image_discCoordinate_ball`: the hyperbolic disc of radius `ε` about `z` is
  carried onto the Euclidean disc of radius `tanh (ε / 2)` about `0`.
* `UpperHalfPlane.discCoordinate_smul`: a matrix of positive determinant carries the disc
  coordinate centred at `z` to the one centred at `g • z` up to the multiplier
  `conj (denom g z) / denom g z`, by the displacement formulas
  `UpperHalfPlane.coe_smul_sub_coe_smul` and `UpperHalfPlane.coe_smul_sub_conj_smul`.
* `UpperHalfPlane.discCoordinate_smul_of_smul_eq_self`: a matrix of positive determinant
  fixing `z` acts in the disc coordinate by multiplication by `conj (denom g z) / denom g z`,
  with the `SL(2, ℝ)` specialization
  `UpperHalfPlane.discCoordinate_specialLinearGroup_smul_of_smul_eq_self` and the effective
  projective form `UpperHalfPlane.discCoordinate_psl_smul_of_smul_eq_self`.
* `UpperHalfPlane.coe_smul_sub_conj_of_smul_eq_self`: for such a matrix,
  `g • τ - conj z = det g * (τ - conj z) / (denom g τ * conj (denom g z))`, with the
  `SL(2, ℝ)` specialization `UpperHalfPlane.coe_specialLinearGroup_smul_sub_conj_of_smul_eq_self`.

## References

* S. Katok, *Fuchsian Groups*, University of Chicago Press, 1992, §§1.1 and 2.1.
* H. Farkas and I. Kra, *Riemann Surfaces*, 2nd ed., Springer, 1992, Chapter I §4.
-/

public section

noncomputable section

open scoped Manifold MatrixGroups ComplexConjugate Complex.UnitDisc

namespace UpperHalfPlane

/-- The disc coordinate centred at `z`: the Cayley transform `τ ↦ (τ - z) / (τ - conj z)`, which
maps the upper half-plane injectively into the unit disc and sends `z` to `0`. -/
def discCoordinate (z τ : ℍ) : ℂ :=
  ((τ : ℂ) - z) / ((τ : ℂ) - conj (z : ℂ))

theorem discCoordinate_def (z τ : ℍ) :
    discCoordinate z τ = ((τ : ℂ) - z) / ((τ : ℂ) - conj (z : ℂ)) := (rfl)

/-- The denominator of the disc coordinate does not vanish: `conj z` lies in the lower
half-plane. -/
theorem coe_sub_conj_ne_zero (z τ : ℍ) : (τ : ℂ) - conj (z : ℂ) ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im, coe_im] at h'
  linarith [τ.im_pos, z.im_pos]

/-- The disc coordinate centred at `z` vanishes exactly at its centre `z`. -/
@[simp]
theorem discCoordinate_eq_zero_iff {z τ : ℍ} : discCoordinate z τ = 0 ↔ τ = z := by
  rw [discCoordinate_def, div_eq_zero_iff, or_iff_left (coe_sub_conj_ne_zero z τ), sub_eq_zero,
    UpperHalfPlane.ext_iff]

@[simp]
theorem discCoordinate_self (z : ℍ) : discCoordinate z z = 0 :=
  discCoordinate_eq_zero_iff.mpr rfl

/-- The disc coordinate centred at any point is injective on the upper half-plane. -/
theorem discCoordinate_injective (z : ℍ) : Function.Injective (discCoordinate z) := by
  intro τ σ h
  rw [discCoordinate_def, discCoordinate_def,
    div_eq_div_iff (coe_sub_conj_ne_zero z τ) (coe_sub_conj_ne_zero z σ)] at h
  have hz : (z : ℂ) - conj (z : ℂ) ≠ 0 := by
    simpa using coe_sub_conj_ne_zero z z
  have h' : ((τ : ℂ) - σ) * ((z : ℂ) - conj (z : ℂ)) = 0 := by
    linear_combination h
  exact UpperHalfPlane.ext (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hz))

/-- The modulus of the disc coordinate centred at `z` is `tanh (d / 2)`, where `d` is the
hyperbolic distance to `z`. -/
theorem norm_discCoordinate (z τ : ℍ) : ‖discCoordinate z τ‖ = Real.tanh (dist τ z / 2) := by
  rw [tanh_half_dist, discCoordinate_def, norm_div, Complex.dist_eq, Complex.dist_eq]

/-- The disc coordinate takes values in the open unit disc. -/
theorem norm_discCoordinate_lt_one (z τ : ℍ) : ‖discCoordinate z τ‖ < 1 := by
  rw [norm_discCoordinate]
  exact Real.tanh_lt_one _

/-- The imaginary part of the inverse disc coordinate `(z - conj z * w) / (1 - w)` is
`im z * (1 - |w| ^ 2) / |1 - w| ^ 2`. -/
private theorem im_discCoordinateInv (z : ℍ) (w : 𝔻) :
    (((z : ℂ) - conj (z : ℂ) * w) / (1 - w)).im =
      z.im * (1 - Complex.normSq (w : ℂ)) / Complex.normSq (1 - w) := by
  rw [Complex.div_im]
  simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im,
    Complex.sub_re, Complex.mul_re, Complex.one_re, coe_im, coe_re, Complex.normSq_apply]
  ring

/-- The inverse disc coordinate takes values in the upper half-plane. -/
theorem im_discCoordinateInv_pos (z : ℍ) (w : 𝔻) :
    0 < (((z : ℂ) - conj (z : ℂ) * w) / (1 - w)).im := by
  rw [im_discCoordinateInv]
  exact div_pos (mul_pos z.im_pos (sub_pos.mpr w.normSq_lt_one))
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr w.coe_ne_one.symm))

/-- The disc coordinate centred at `z` is continuous. -/
@[fun_prop]
theorem continuous_discCoordinate (z : ℍ) : Continuous (discCoordinate z) :=
  Continuous.div (by fun_prop) (by fun_prop) (coe_sub_conj_ne_zero z)

/-- The disc coordinate centred at `z` is holomorphic. -/
theorem mdifferentiable_discCoordinate (z : ℍ) : MDiff (discCoordinate z) := by
  exact (mdifferentiable_coe.sub mdifferentiable_const).div
    (mdifferentiable_coe.sub mdifferentiable_const) (coe_sub_conj_ne_zero z)

/-- The explicit inverse of the disc coordinate is holomorphic on the open unit disc. -/
theorem analyticOnNhd_discCoordinateHomeomorph_symm (z : ℍ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w))
      (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro w hw
  have hw1 : w ≠ 1 := by
    intro h
    rw [h, Metric.mem_ball, dist_zero_right, norm_one] at hw
    exact lt_irrefl 1 hw
  exact (((differentiableAt_const (z : ℂ)).sub
      ((differentiableAt_const (conj (z : ℂ))).mul differentiableAt_id)).div
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
      (sub_ne_zero.mpr hw1.symm)).differentiableWithinAt

/-- The explicit inverse `w ↦ (z - conj z * w) / (1 - w)` of the disc coordinate has derivative
`(z - conj z) / (1 - w) ^ 2` at every `w ≠ 1`. -/
theorem hasDerivAt_discCoordinateHomeomorph_symm (z : ℍ) {w : ℂ} (hw : w ≠ 1) :
    HasDerivAt (fun w : ℂ ↦ ((z : ℂ) - conj (z : ℂ) * w) / (1 - w))
      (((z : ℂ) - conj (z : ℂ)) / (1 - w) ^ 2) w := by
  have h := (((hasDerivAt_id' w).const_mul (conj (z : ℂ))).const_sub (z : ℂ)).div
    ((hasDerivAt_id' w).const_sub 1) (sub_ne_zero.mpr hw.symm)
  convert h using 1
  ring

/-- The principal logarithm of the inverse disc coordinate is continuous from
inside the disc away from the two points corresponding to the strip ends. -/
theorem continuousWithinAt_log_discCoordinateHomeomorph_symm (z : ℍ) {w : ℂ}
    (hw₁ : w ≠ 1) (hw₀ : w ≠ (z : ℂ) / conj (z : ℂ)) :
    ContinuousWithinAt (fun v : ℂ ↦ Complex.log (((z : ℂ) - conj (z : ℂ) * v) / (1 - v)))
      (Metric.ball 0 1) w := by
  have hz : conj (z : ℂ) ≠ 0 := by
    simpa using z.ne_zero
  have hnum : (z : ℂ) - conj (z : ℂ) * w ≠ 0 := by
    intro h
    apply hw₀
    exact (eq_div_iff hz).2 (by simpa [mul_comm] using (sub_eq_zero.mp h).symm)
  have hc := (hasDerivAt_discCoordinateHomeomorph_symm z hw₁).continuousAt
  apply hc.continuousWithinAt.tendsto.clog_of_im_nonneg _
    (div_ne_zero hnum (sub_ne_zero.mpr hw₁.symm))
  exact eventually_nhdsWithin_of_forall fun v hv ↦
    (z.im_discCoordinateInv_pos (Complex.UnitDisc.mk v (mem_ball_zero_iff.1 hv))).le

/-- The disc coordinate centred at `z` as a homeomorphism between the upper half-plane and the
open unit disc `𝔻`, with inverse `w ↦ (z - conj z * w) / (1 - w)`. Both directions are
holomorphic, by `UpperHalfPlane.mdifferentiable_discCoordinate` and
`UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm`. -/
def discCoordinateHomeomorph (z : ℍ) : ℍ ≃ₜ 𝔻 where
  toFun τ := .mk (discCoordinate z τ) (norm_discCoordinate_lt_one z τ)
  invFun w := ⟨((z : ℂ) - conj (z : ℂ) * w) / (1 - w), im_discCoordinateInv_pos z w⟩
  left_inv τ := by
    have hτ := coe_sub_conj_ne_zero z τ
    have hz := coe_sub_conj_ne_zero z z
    ext
    simp only [Complex.UnitDisc.coe_mk, discCoordinate_def]
    rw [div_eq_iff]
    · field_simp
      ring
    · rw [one_sub_div hτ]
      exact div_ne_zero (by simpa using hz) hτ
  right_inv w := by
    have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr w.coe_ne_one.symm
    have hz := coe_sub_conj_ne_zero z z
    ext
    simp only [Complex.UnitDisc.coe_mk, discCoordinate_def]
    rw [div_sub' h1, div_sub' h1, div_div_div_cancel_right₀ h1, div_eq_iff]
    · ring
    · convert hz using 1
      ring
  continuous_toFun :=
    Complex.UnitDisc.isEmbedding_coe.continuous_iff.mpr (continuous_discCoordinate z)
  continuous_invFun :=
    Continuous.upperHalfPlaneMk
      (Continuous.div (by fun_prop) (by fun_prop)
        fun w ↦ sub_ne_zero.mpr w.coe_ne_one.symm) _

@[simp]
theorem coe_discCoordinateHomeomorph_apply (z τ : ℍ) :
    (discCoordinateHomeomorph z τ : ℂ) = discCoordinate z τ :=
  (rfl)

@[simp]
theorem coe_discCoordinateHomeomorph_symm_apply (z : ℍ) (w : 𝔻) :
    ((discCoordinateHomeomorph z).symm w : ℂ) = ((z : ℂ) - conj (z : ℂ) * w) / (1 - w) :=
  (rfl)

/-- The rational inverse of the disc coordinate, as a complex-valued function. -/
noncomputable def discCoordinateInv (z : ℍ) (t : ℂ) : ℂ :=
  ((z : ℂ) - conj (z : ℂ) * t) / (1 - t)

/-- The rational formula for the inverse disc coordinate. -/
theorem discCoordinateInv_apply (z : ℍ) (t : ℂ) :
    discCoordinateInv z t = ((z : ℂ) - conj (z : ℂ) * t) / (1 - t) := by
  simp only [discCoordinateInv]

/-- The rational inverse agrees with the inverse of the disc homeomorphism on its domain. -/
theorem discCoordinateInv_eq_symm (z : ℍ) (t : Complex.UnitDisc) :
    discCoordinateInv z t = ((discCoordinateHomeomorph z).symm t : ℂ) :=
  (coe_discCoordinateHomeomorph_symm_apply z t).symm

/-- The rational inverse evaluates to the original point at its disc coordinate. -/
@[simp]
theorem discCoordinateInv_discCoordinate (z w : ℍ) :
    discCoordinateInv z (discCoordinate z w) = (w : ℂ) := by
  simpa only [coe_discCoordinateHomeomorph_apply, Homeomorph.symm_apply_apply] using
    discCoordinateInv_eq_symm z (discCoordinateHomeomorph z w)

/-- The inverse chart formula at a complex point of the open unit disc. -/
theorem discCoordinateInv_eq_symm_mk (z : ℍ) {t : ℂ} (ht : ‖t‖ < 1) :
    discCoordinateInv z t = ((discCoordinateHomeomorph z).symm (.mk t ht) : ℂ) := by
  simpa only [Complex.UnitDisc.coe_mk] using discCoordinateInv_eq_symm z (.mk t ht)

/-- The inverse coordinate is holomorphic on the open unit disc. -/
theorem analyticOnNhd_discCoordinateInv (z : ℍ) :
    AnalyticOnNhd ℂ (discCoordinateInv z) (Metric.ball 0 1) := by
  rw [funext (discCoordinateInv_apply z)]
  exact analyticOnNhd_discCoordinateHomeomorph_symm z

/-- The inverse coordinate is analytic at every point of the open unit disc. -/
theorem analyticAt_discCoordinateInv (z : ℍ) {t : ℂ} (ht : ‖t‖ < 1) :
    AnalyticAt ℂ (discCoordinateInv z) t :=
  analyticOnNhd_discCoordinateInv z t (by simpa using ht)

/-- The derivative of the inverse coordinate away from its pole at one. -/
theorem hasDerivAt_discCoordinateInv (z : ℍ) {t : ℂ} (ht : t ≠ 1) :
    HasDerivAt (discCoordinateInv z) (((z : ℂ) - conj (z : ℂ)) / (1 - t) ^ 2) t := by
  rw [funext (discCoordinateInv_apply z)]
  exact hasDerivAt_discCoordinateHomeomorph_symm z ht

/-- The inverse chart takes the disc origin to its center. -/
@[simp]
theorem discCoordinateInv_zero (z : ℍ) : discCoordinateInv z 0 = (z : ℂ) := by
  simp [discCoordinateInv_apply]

/-- The disc coordinate recovers the point of the unit disc it came from. -/
@[simp]
theorem discCoordinate_discCoordinateHomeomorph_symm (z : ℍ) (w : 𝔻) :
    discCoordinate z ((discCoordinateHomeomorph z).symm w) = w :=
  congrArg ((↑) : 𝔻 → ℂ) ((discCoordinateHomeomorph z).apply_symm_apply w)

/-- The disc coordinate recovers its input after the inverse chart on the open unit disc. -/
theorem discCoordinate_ofComplex_discCoordinateInv (z : ℍ) {t : ℂ} (ht : ‖t‖ < 1) :
    discCoordinate z (ofComplex (discCoordinateInv z t)) = t := by
  rw [discCoordinateInv_eq_symm_mk z ht, ofComplex_apply,
    discCoordinate_discCoordinateHomeomorph_symm, Complex.UnitDisc.coe_mk]

/-- The range of the disc coordinate centred at any point is the open unit disc. -/
theorem range_discCoordinate (z : ℍ) : Set.range (discCoordinate z) = Metric.ball 0 1 := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨τ, rfl⟩
    exact mem_ball_zero_iff.mpr (norm_discCoordinate_lt_one z τ)
  · lift w to 𝔻 using mem_ball_zero_iff.mp hw
    exact ⟨(discCoordinateHomeomorph z).symm w,
      congrArg ((↑) : 𝔻 → ℂ) ((discCoordinateHomeomorph z).apply_symm_apply w)⟩

/-- A point lies in the hyperbolic disc of radius `ε` about `z` exactly when its disc coordinate
has modulus less than `tanh (ε / 2)`. -/
theorem mem_ball_iff_norm_discCoordinate_lt {z τ : ℍ} {ε : ℝ} :
    τ ∈ Metric.ball z ε ↔ ‖discCoordinate z τ‖ < Real.tanh (ε / 2) := by
  rw [Metric.mem_ball, norm_discCoordinate, Real.tanh_lt_tanh_iff]
  constructor <;> intro h <;> linarith

/-- **The disc coordinate carries hyperbolic discs to Euclidean discs**: the hyperbolic disc of
radius `ε` about `z` is mapped onto the Euclidean disc of radius `tanh (ε / 2)` about `0`. -/
theorem image_discCoordinate_ball (z : ℍ) (ε : ℝ) :
    discCoordinate z '' Metric.ball z ε = Metric.ball 0 (Real.tanh (ε / 2)) := by
  ext u
  simp only [Set.mem_image, mem_ball_zero_iff]
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact mem_ball_iff_norm_discCoordinate_lt.mp hτ
  · obtain ⟨τ, rfl⟩ : u ∈ Set.range (discCoordinate z) := by
      rw [range_discCoordinate]
      exact mem_ball_zero_iff.mpr (hu.trans (Real.tanh_lt_one _))
    exact ⟨τ, mem_ball_iff_norm_discCoordinate_lt.mpr hu, rfl⟩

/-- **A matrix of positive determinant is a rotation between disc coordinates**: the disc
coordinate of `g • τ` centred at `g • z` is that of `τ` centred at `z`, multiplied by the
unimodular multiplier `conj (denom g z) / denom g z`, independent of `τ`. -/
theorem discCoordinate_smul {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val) (z τ : ℍ) :
    discCoordinate (g • z) (g • τ) = conj (denom g z) / denom g z * discCoordinate z τ := by
  have hj := denom_ne_zero g z
  have hjc : conj (denom g z) ≠ 0 := (map_ne_zero _).mpr hj
  have hjτ := denom_ne_zero g τ
  have hτ := coe_sub_conj_ne_zero z τ
  have hD : ((g.det.val : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdet.ne'
  rw [discCoordinate_def, discCoordinate_def, coe_smul_sub_coe_smul hdet,
    coe_smul_sub_conj_smul hdet]
  field_simp

/-- **The displacement from `conj z` under a matrix of positive determinant fixing `z`.** Such a
matrix also fixes `conj z` as a Möbius transformation of `ℂ`, so the displacement of `g • τ` from
`conj z` is that of `τ` scaled by `det g / (denom g τ * conj (denom g z))`. This is the factor by
which the weight-`k` automorphy factor and the denominator `τ - conj z` of the disc coordinate
interact. -/
theorem coe_smul_sub_conj_of_smul_eq_self {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val) {z : ℍ}
    (hg : g • z = z) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) - conj (z : ℂ) =
      g.det.val * ((τ : ℂ) - conj (z : ℂ)) / (denom g τ * conj (denom g z)) := by
  simpa only [hg] using coe_smul_sub_conj_smul hdet z τ

/-- **A matrix of positive determinant fixing `z` is a rotation in the disc coordinate centred
at `z`**, by the unimodular multiplier `conj (denom g z) / denom g z`.

Positive determinant is what makes the Möbius transformation holomorphic; the determinant
itself cancels, since it scales the displacements from `z` and from `conj z` alike. -/
theorem discCoordinate_smul_of_smul_eq_self {g : GL (Fin 2) ℝ} (hdet : 0 < g.det.val) {z : ℍ}
    (hg : g • z = z) (τ : ℍ) :
    discCoordinate z (g • τ) = conj (denom g z) / denom g z * discCoordinate z τ := by
  simpa only [hg] using discCoordinate_smul hdet z τ

/-- **An element of `SL(2, ℝ)` fixing `z` is a rotation in the disc coordinate centred at `z`**,
by the unimodular multiplier `conj (denom g z) / denom g z`: the determinant-one case of
`UpperHalfPlane.discCoordinate_smul_of_smul_eq_self`. -/
theorem discCoordinate_specialLinearGroup_smul_of_smul_eq_self {g : SL(2, ℝ)} {z : ℍ}
    (hg : g • z = z) (τ : ℍ) :
    discCoordinate z (g • τ) = conj (denom g z) / denom g z * discCoordinate z τ := by
  rw [← Matrix.SpecialLinearGroup.toGL_smul]
  exact discCoordinate_smul_of_smul_eq_self (by simp)
    (by rwa [Matrix.SpecialLinearGroup.toGL_smul]) τ

/-- The rotation at a special-linear fixed point multiplies the disc coordinate by the inverse
square of the automorphy denominator. -/
theorem discCoordinate_specialLinearGroup_smul_eq_inv_denom_sq_mul (g : SL(2, ℝ))
    (z : ℍ) (hz : g • z = z) (w : ℍ) :
    discCoordinate z (g • w) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z)⁻¹ ^ 2 * discCoordinate z w := by
  rw [discCoordinate_specialLinearGroup_smul_of_smul_eq_self hz,
    ← Matrix.SpecialLinearGroup.mapGL_self_eq_toGL,
    Matrix.SpecialLinearGroup.conj_denom_eq_inv_of_smul_eq_self hz]
  simp only [div_eq_mul_inv, pow_two]

/-- **The displacement from `conj z` under an element of `SL(2, ℝ)` fixing `z`**: the
determinant-one case of `UpperHalfPlane.coe_smul_sub_conj_of_smul_eq_self`, in which the
automorphy factor at `z` is unimodular, so that its conjugate is its inverse. -/
theorem coe_specialLinearGroup_smul_sub_conj_of_smul_eq_self {g : SL(2, ℝ)} {z : ℍ}
    (hg : g • z = z) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) - conj (z : ℂ) =
      ((τ : ℂ) - conj (z : ℂ)) * (denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ)⁻¹ *
        denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z := by
  set G := Matrix.SpecialLinearGroup.mapGL ℝ g
  have hG : G • z = z := by rwa [MulAction.compHom_smul_def] at hg
  rw [show g • τ = G • τ from MulAction.compHom_smul_def _ _ _,
    coe_smul_sub_conj_of_smul_eq_self (by simp [G]) hG,
    Matrix.SpecialLinearGroup.conj_denom_eq_inv_of_smul_eq_self hg]
  simp only [G, Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, Complex.ofReal_one, one_mul]
  rw [div_eq_mul_inv, mul_inv, inv_inv, mul_assoc]

/-- **An element of `PSL(2, ℝ)` fixing `z` is a rotation in the disc coordinate centred at
`z`**, by its derivative `Matrix.ProjectiveSpecialLinearGroup.smulDeriv` at `z`, which is a
complex number of modulus one. This is the linearization of a point stabilizer of the effective
projective action. -/
theorem discCoordinate_psl_smul_of_smul_eq_self {q : PSL(2, ℝ)} {z : ℍ} (hq : q • z = z) (τ : ℍ) :
    discCoordinate z (q • τ) =
      Matrix.ProjectiveSpecialLinearGroup.smulDeriv q z * discCoordinate z τ := by
  induction q using QuotientGroup.induction_on with | _ g =>
  have hsl : g • z = z := by rwa [pslMk_smul] at hq
  have hgl : Matrix.SpecialLinearGroup.mapGL ℝ g • z = z := by
    rwa [MulAction.compHom_smul_def] at hsl
  rw [pslMk_smul, MulAction.compHom_smul_def,
    discCoordinate_smul_of_smul_eq_self (by simp) hgl,
    Matrix.SpecialLinearGroup.smulDeriv_coe]
  congr 1
  rw [Matrix.SpecialLinearGroup.conj_denom_eq_inv_of_smul_eq_self hsl, div_eq_mul_inv, ← mul_inv,
    ← sq]

end UpperHalfPlane
