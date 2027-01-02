/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.PDE.Vortex.Deformation
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Algebra.Group.Action.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Euclidean.Four
import TauCeti.Analysis.PDE.Vortex.Zeros
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Smooth framed gauge transformations of plane vortex fields

The smooth framed gauge group consists of all smooth circle-valued maps on the plane tending
to one at infinity. There is no condition at a finite base point. Its charge-one action is
`(a, α) ↦ (a - u⁻¹ du, u α)`, in the real coordinates of `Vortex.equation`.

The action is free and preserves the equation, the energy density `energyDensity` and the end phase
framing. It agrees with the existing real-phase action. The logarithmic derivative is expressed
without choosing a real phase. This permits gauges whose phase tends to zero too slowly to lie in an
unweighted Sobolev space. The smooth group here is not a Banach completion.

A function `g` that is smooth near infinity and tends to one is made positive near infinity by a
smooth framed gauge (`TauCeti.Vortex.exists_framedGaugeGroup_mul_eq_norm`). The gauge is `v / |v|`
for `v = 1 + χ (conj g - 1)`, with `χ` a cutoff equal to one outside a large disc, so no logarithm
of the phase is chosen. When `g` is smooth and nowhere zero on the whole plane, the gauge
`exp (-i arg g) = |g| / g` makes it positive everywhere
(`TauCeti.Vortex.exp_neg_arg_mem_framedGaugeGroup`).

The linear part `gaugeLinearAction` fixes the connection variation and rotates its section
variation. At each point it is the linear isometry `TauCeti.Vortex.gaugeFrame (u z)` of `ℝ⁴`,
which depends continuously on the gauge in operator norm
(`TauCeti.Vortex.continuous_gaugeFrame`). This file provides its composition, inverse, pointwise
norm, inner product, support, vanishing and regularity laws, the affine increment and difference
identities, and the derivative of the gauge action in field directions. The gauge's real and
imaginary derivatives and the section-coordinate Leibniz rules are expressed through `gaugeForm`,
for use by the deformation operators in
`FramedGauge.Linearization`.

A gauge carries `x` to `y` exactly when its logarithmic derivative is the difference of their
connection forms and it carries the section of `x` to that of `y`
(`TauCeti.Vortex.gaugeTransform_eq_iff`). Since `du = i u Im (u⁻¹ du)`, a differentiable gauge is
one order smoother than its logarithmic derivative
(`TauCeti.Vortex.contDiff_coe_of_contDiff_gaugeForm`). Two fields satisfying the holomorphicity
rows `∂bar_a α = 0` whose sections satisfy `α_x = g α_y` for a real function `g` have, where `g` is
differentiable and `α_y ≠ 0`, connections with `g (a_x - a_y) = i (∂₁g dt - ∂₂g ds)`. So `g`
determines `a_x - a_y` where moreover `g ≠ 0`, and where `g > 0` it is `i ⋆d log g`
(`TauCeti.Vortex.smul_connectionDifferenceCLM_eq_of_sectionValue_eq_ofReal_mul`).

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Birkhäuser, 1980, Chapter III.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex ComplexConjugate Filter
open scoped Topology ContDiff RealInnerProductSpace

/-- Smooth circle-valued gauges tending to one at infinity, with no base-point condition. -/
def framedGaugeGroup : Subgroup (ℂ → Circle) where
  carrier := {u | ContDiff ℝ ∞ (fun z ↦ (u z : ℂ)) ∧ Tendsto u (cocompact ℂ) (𝓝 1)}
  one_mem' := ⟨contDiff_const, tendsto_const_nhds⟩
  mul_mem' := by
    rintro u v ⟨hu, htu⟩ ⟨hv, htv⟩
    exact ⟨hu.mul hv, by simpa only [Pi.mul_def, one_mul] using htu.mul htv⟩
  inv_mem' := by
    rintro u ⟨hu, htu⟩
    exact ⟨Circle.contDiff_coe_inv hu, by simpa only [Pi.inv_def, inv_one] using htu.inv⟩

/-- Membership in the smooth framed group is precisely smoothness and the end condition. -/
@[simp]
theorem mem_framedGaugeGroup (u : ℂ → Circle) :
    u ∈ framedGaugeGroup ↔
      ContDiff ℝ ∞ (fun z ↦ (u z : ℂ)) ∧ Tendsto u (cocompact ℂ) (𝓝 1) := Iff.rfl

/-- A gauge of the smooth framed group is differentiable. -/
theorem differentiable_of_mem_framedGaugeGroup {u : ℂ → Circle} (hu : u ∈ framedGaugeGroup) :
    Differentiable ℝ fun z ↦ (u z : ℂ) :=
  ((mem_framedGaugeGroup u).1 hu).1.differentiable (by simp)

/-- A gauge of the smooth framed group composed with a translation is again in the smooth
framed group. -/
theorem comp_add_mem_framedGaugeGroup {u : ℂ → Circle} (hu : u ∈ framedGaugeGroup) (a : ℂ) :
    (fun w ↦ u (w + a)) ∈ framedGaugeGroup := by
  obtain ⟨hs, ht⟩ := (mem_framedGaugeGroup u).1 hu
  exact (mem_framedGaugeGroup _).2 ⟨hs.comp (contDiff_id.add contDiff_const),
    ht.comp (Homeomorph.addRight a).map_cocompact.le⟩

/-- A gauge of the smooth framed group composed with multiplication by a nonzero constant, such
as a rotation, is again in the smooth framed group. -/
theorem comp_mul_mem_framedGaugeGroup {u : ℂ → Circle} (hu : u ∈ framedGaugeGroup) {c : ℂ}
    (hc : c ≠ 0) : (fun w ↦ u (c * w)) ∈ framedGaugeGroup := by
  obtain ⟨hs, ht⟩ := (mem_framedGaugeGroup u).1 hu
  exact (mem_framedGaugeGroup _).2 ⟨hs.comp (contDiff_const.mul contDiff_id),
    ht.comp (Filter.tendsto_cocompact_mul_left₀ hc)⟩

/-- The real one-form `Im(u⁻¹ du)`. Multiplication by `i` recovers the imaginary connection
increment; for a circle-valued map the inverse is complex conjugation. -/
def gaugeForm (u : ℂ → Circle) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  imCLM ∘L (ContinuousLinearMap.mul ℝ ℂ (conj (u z : ℂ))) ∘L
    fderiv ℝ (fun w ↦ (u w : ℂ)) z

@[simp]
theorem gaugeForm_apply (u : ℂ → Circle) (z v : ℂ) :
    gaugeForm u z v = (conj (u z : ℂ) * fderiv ℝ (fun w ↦ (u w : ℂ)) z v).im := (rfl)

/-- The charge-one gauge action on the coordinates `a = i(b₁ ds + b₂ dt)`,
`α = 2(p + i q)`. -/
def gaugeTransform (u : ℂ → Circle) (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[x z 0 - gaugeForm u z 1, x z 1 - gaugeForm u z I,
    (u z : ℂ).re * x z 2 - (u z : ℂ).im * x z 3,
    (u z : ℂ).im * x z 2 + (u z : ℂ).re * x z 3]

/-- Coordinate formula for the action, without choosing a logarithm of the gauge. -/
theorem gaugeTransform_apply (u : ℂ → Circle) (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeTransform u x z =
      !₂[x z 0 - gaugeForm u z 1, x z 1 - gaugeForm u z I,
        (u z : ℂ).re * x z 2 - (u z : ℂ).im * x z 3,
        (u z : ℂ).im * x z 2 + (u z : ℂ).re * x z 3] := (rfl)

/-- The **gauge frame** of a unit complex number `c`: the linear isometry of `ℝ⁴` that fixes the
first two coordinates and multiplies the complex coordinate `v₂ + i v₃` by `c`. It is
`rotation c` on the second factor of `ℂ × ℂ`, read in the real coordinates
`complexProdToEuclideanFour`. The linear gauge action of `u : ℂ → U(1)` is `gaugeFrame (u z)` at
each point `z` (`gaugeLinearAction_apply_eq_gaugeFrame`). -/
def gaugeFrame (c : Circle) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  complexProdToEuclideanFour.symm.trans
    ((LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ ℂ) (rotation c)).trans
      complexProdToEuclideanFour)

/-- Coordinate formula for the gauge frame. -/
theorem gaugeFrame_apply (c : Circle) (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFrame c v = !₂[v 0, v 1, (c : ℂ).re * v 2 - (c : ℂ).im * v 3,
      (c : ℂ).im * v 2 + (c : ℂ).re * v 3] := by
  ext i
  fin_cases i <;> simp [gaugeFrame]
  ring

/-- The trivial gauge frame is the identity. -/
@[simp]
theorem gaugeFrame_one : gaugeFrame 1 = LinearIsometryEquiv.refl ℝ _ := by
  ext v : 1
  simp only [gaugeFrame, map_one, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.withLpProdCongr_apply, LinearIsometryEquiv.coe_refl,
    LinearIsometryEquiv.coe_one, id_eq]
  exact complexProdToEuclideanFour.apply_symm_apply v

/-- The gauge frames compose as the gauges multiply. -/
theorem gaugeFrame_mul (c d : Circle) :
    gaugeFrame (c * d) = (gaugeFrame d).trans (gaugeFrame c) := by
  ext v : 1
  simp only [gaugeFrame, map_mul, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.withLpProdCongr_apply, LinearIsometryEquiv.coe_refl,
    LinearIsometryEquiv.coe_mul, id_eq, LinearIsometryEquiv.symm_apply_apply,
    Function.comp_apply, WithLp.toLp_fst, WithLp.toLp_snd]

/-- The inverse of a gauge frame is the gauge frame of the inverse gauge. -/
@[simp]
theorem gaugeFrame_symm (c : Circle) : (gaugeFrame c).symm = gaugeFrame c⁻¹ := by
  ext v : 1
  simp only [gaugeFrame, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.withLpProdCongr_symm_apply,
    LinearIsometryEquiv.withLpProdCongr_apply, rotation_symm]
  -- The two sides differ only in `(LinearIsometryEquiv.refl ℝ ℂ).symm` against
  -- `LinearIsometryEquiv.refl ℝ ℂ` on the first factor; these agree by definition, and Mathlib
  -- has no rewrite lemma for the inverse of `LinearIsometryEquiv.refl`.
  rfl

/-- The linear part of a charge-one gauge transformation. On variations it fixes the
connection and rotates the section; on the gauge-fixed target it fixes the two real rows
and rotates the complex row. -/
def gaugeLinearAction (u : ℂ → Circle) :
    Module.End ℝ (ℂ → EuclideanSpace ℝ (Fin 4)) where
  toFun y z := gaugeFrame (u z) (y z)
  map_add' y v := funext fun z ↦ map_add (gaugeFrame (u z)) (y z) (v z)
  map_smul' c y := funext fun z ↦ map_smul (gaugeFrame (u z)) c (y z)

/-- The linear gauge action applies the gauge frame of `u z` to the value at `z`. -/
theorem gaugeLinearAction_apply_eq_gaugeFrame (u : ℂ → Circle)
    (y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeLinearAction u y z = gaugeFrame (u z) (y z) := (rfl)

/-- Coordinate formula for the linear gauge action. -/
theorem gaugeLinearAction_apply (u : ℂ → Circle) (y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeLinearAction u y z = !₂[y z 0, y z 1,
      (u z : ℂ).re * y z 2 - (u z : ℂ).im * y z 3,
      (u z : ℂ).im * y z 2 + (u z : ℂ).re * y z 3] :=
  gaugeFrame_apply _ _

@[simp]
theorem gaugeLinearAction_one (y : ℂ → EuclideanSpace ℝ (Fin 4)) :
    gaugeLinearAction 1 y = y := by
  ext z : 1
  simp [gaugeLinearAction_apply_eq_gaugeFrame]

/-- Successive linear gauge actions multiply their gauges. No regularity is needed. -/
theorem gaugeLinearAction_mul (u v : ℂ → Circle) (y : ℂ → EuclideanSpace ℝ (Fin 4)) :
    gaugeLinearAction (u * v) y = gaugeLinearAction u (gaugeLinearAction v y) := by
  ext z : 1
  simp [gaugeLinearAction_apply_eq_gaugeFrame, gaugeFrame_mul]

/-- The inverse gauge undoes the linear action. -/
@[simp]
theorem gaugeLinearAction_inv_gaugeLinearAction (u : ℂ → Circle)
    (y : ℂ → EuclideanSpace ℝ (Fin 4)) :
    gaugeLinearAction u⁻¹ (gaugeLinearAction u y) = y := by
  rw [← gaugeLinearAction_mul, inv_mul_cancel, gaugeLinearAction_one]

/-- The linear action also undoes the inverse gauge. -/
@[simp]
theorem gaugeLinearAction_gaugeLinearAction_inv (u : ℂ → Circle)
    (y : ℂ → EuclideanSpace ℝ (Fin 4)) :
    gaugeLinearAction u (gaugeLinearAction u⁻¹ y) = y := by
  rw [← gaugeLinearAction_mul, mul_inv_cancel, gaugeLinearAction_one]

/-- The linear gauge action is a pointwise isometry for the coefficient metrics of both
the field variations and the gauge-fixed target. -/
@[simp]
theorem norm_gaugeLinearAction (u : ℂ → Circle) (y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    ‖gaugeLinearAction u y z‖ = ‖y z‖ := by
  rw [gaugeLinearAction_apply_eq_gaugeFrame, LinearIsometryEquiv.norm_map]

/-- Pointwise vanishing is preserved in both directions. -/
@[simp]
theorem gaugeLinearAction_eq_zero_iff (u : ℂ → Circle)
    (y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeLinearAction u y z = 0 ↔ y z = 0 := by
  rw [← norm_eq_zero, norm_gaugeLinearAction, norm_eq_zero]

/-- Smooth gauges preserve the regularity of variations, without differentiating a
connection increment. -/
theorem contDiff_gaugeLinearAction {n : WithTop ℕ∞} {u : ℂ → Circle}
    (hu : ContDiff ℝ n (fun z ↦ (u z : ℂ))) {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : ContDiff ℝ n y) : ContDiff ℝ n (gaugeLinearAction u y) := by
  have hr := reCLM.contDiff.comp hu
  have hi := imCLM.contDiff.comp hu
  have hc (i : Fin 4) : ContDiff ℝ n (fun z ↦ y z i) := (contDiff_piLp _).mp hy i
  apply (contDiff_piLp _).mpr
  intro i
  fin_cases i <;> simp only [gaugeLinearAction_apply, PiLp.toLp_apply]
  · exact hc 0
  · exact hc 1
  · exact (hr.mul (hc 2)).sub (hi.mul (hc 3))
  · exact (hi.mul (hc 2)).add (hr.mul (hc 3))

/-- The linear gauge action preserves the pointwise inner product. -/
@[simp]
theorem inner_gaugeLinearAction (u : ℂ → Circle) (y w : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    ⟪gaugeLinearAction u y z, gaugeLinearAction u w z⟫ = ⟪y z, w z⟫ := by
  simp only [gaugeLinearAction_apply_eq_gaugeFrame, LinearIsometryEquiv.inner_map_map]

/-- The linear gauge action preserves compact support. -/
theorem hasCompactSupport_gaugeLinearAction (u : ℂ → Circle) {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hy : HasCompactSupport y) : HasCompactSupport (gaugeLinearAction u y) :=
  hy.mono fun z hz ↦ by simpa [Function.mem_support] using hz

/-- The gauge frame depends continuously on the gauge, in operator norm. -/
theorem continuous_gaugeFrame :
    Continuous fun c : Circle ↦
      (gaugeFrame c : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  refine continuous_clm_apply.2 fun v ↦ ?_
  simp only [LinearIsometryEquiv.coe_coe'', gaugeFrame_apply]
  refine (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ ?_
  fin_cases i <;> fun_prop

/-- The logarithmic derivative of a product is the sum of the logarithmic derivatives. -/
theorem gaugeForm_mul {u v : ℂ → Circle} {z : ℂ}
    (hu : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z)
    (hv : DifferentiableAt ℝ (fun w ↦ (v w : ℂ)) z) :
    gaugeForm (u * v) z = gaugeForm u z + gaugeForm v z := by
  ext a
  have hu1 : conj (u z : ℂ) * (u z : ℂ) = 1 := by
    simp [← Circle.coe_inv_eq_conj]
  have hv1 : conj (v z : ℂ) * (v z : ℂ) = 1 := by
    simp [← Circle.coe_inv_eq_conj]
  simp only [gaugeForm_apply, Pi.mul_apply, Circle.coe_mul, fderiv_fun_mul hu hv,
    add_apply, smul_apply, smul_eq_mul, map_mul]
  have h : conj (u z : ℂ) * conj (v z : ℂ) *
      (fderiv ℝ (fun w ↦ (u w : ℂ)) z a * (v z : ℂ) +
        (u z : ℂ) * fderiv ℝ (fun w ↦ (v w : ℂ)) z a) =
      conj (u z : ℂ) * fderiv ℝ (fun w ↦ (u w : ℂ)) z a +
        conj (v z : ℂ) * fderiv ℝ (fun w ↦ (v w : ℂ)) z a := by
    linear_combination
      (conj (v z : ℂ) * fderiv ℝ (fun w ↦ (v w : ℂ)) z a) * hu1 +
      (conj (u z : ℂ) * fderiv ℝ (fun w ↦ (u w : ℂ)) z a) * hv1
  simpa only [Complex.add_im, mul_comm (v z : ℂ), add_comm] using congrArg Complex.im h

@[simp]
theorem gaugeForm_one (z : ℂ) : gaugeForm 1 z = 0 := by
  ext v
  simp

/-- A constant gauge has vanishing logarithmic derivative. -/
@[simp]
theorem gaugeForm_const (c : Circle) (z : ℂ) : gaugeForm (fun _ ↦ c) z = 0 := by
  ext v
  simp

/-- **A constant gauge is a change of the line frame**: it acts on a field by the gauge frame at
every point. -/
@[simp]
theorem gaugeTransform_const_apply (c : Circle) (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeTransform (fun _ ↦ c) x z = gaugeFrame c (x z) := by
  rw [gaugeTransform_apply, gaugeForm_const, gaugeFrame_apply]
  simp

/-- The logarithmic derivative of the inverse gauge is the negative of the logarithmic
derivative. -/
theorem gaugeForm_inv {u : ℂ → Circle} {z : ℂ}
    (hu : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z) :
    gaugeForm u⁻¹ z = -gaugeForm u z := by
  have h := gaugeForm_mul hu (Circle.differentiableAt_coe_inv hu)
  rw [mul_inv_cancel, gaugeForm_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

@[simp]
theorem gaugeTransform_one (x : ℂ → EuclideanSpace ℝ (Fin 4)) : gaugeTransform 1 x = x := by
  ext z i
  fin_cases i <;> simp [gaugeTransform]

/-- Gauge composition is multiplication of the actual circle-valued maps. -/
theorem gaugeTransform_mul {u v : ℂ → Circle}
    (hu : Differentiable ℝ (fun w ↦ (u w : ℂ)))
    (hv : Differentiable ℝ (fun w ↦ (v w : ℂ)))
    (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    gaugeTransform (u * v) x = gaugeTransform u (gaugeTransform v x) := by
  ext z i
  fin_cases i <;> simp [gaugeTransform, gaugeForm_mul (hu z) (hv z), mul_re, mul_im] <;> ring

/-- Gauge action on differences of fields is its linear action on the difference. -/
theorem gaugeTransform_sub_gaugeTransform (u : ℂ → Circle) (x y : ℂ → EuclideanSpace ℝ (Fin 4)) :
    gaugeTransform u x - gaugeTransform u y = gaugeLinearAction u (x - y) := by
  ext z i
  fin_cases i <;> simp [gaugeTransform_apply, gaugeLinearAction_apply] <;> ring

/-- The affine gauge action transports every increment by its linear part. -/
theorem gaugeTransform_add (u : ℂ → Circle) (x y : ℂ → EuclideanSpace ℝ (Fin 4)) :
    gaugeTransform u (x + y) = gaugeTransform u x + gaugeLinearAction u y := by
  ext z i
  fin_cases i <;> simp [gaugeTransform_apply, gaugeLinearAction_apply] <;> ring

/-- The linear action is the derivative of the actual gauge action in every field direction. -/
theorem hasDerivAt_gaugeTransform_add_smul (u : ℂ → Circle)
    (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ gaugeTransform u (x + t • y) z)
      (gaugeLinearAction u y z) 0 := by
  simp_rw [gaugeTransform_add, map_smul, Pi.add_apply, Pi.smul_apply]
  simpa only [id_eq, one_smul] using
    (((hasDerivAt_id (0 : ℝ)).smul_const (gaugeLinearAction u y z)).const_add
      (gaugeTransform u x z))

/-- The smooth framed group acts on fields; the field need not itself be smooth. -/
instance : MulAction framedGaugeGroup (ℂ → EuclideanSpace ℝ (Fin 4)) where
  smul u x := gaugeTransform u.val x
  one_smul := gaugeTransform_one
  mul_smul u v x := gaugeTransform_mul (differentiable_of_mem_framedGaugeGroup u.property)
    (differentiable_of_mem_framedGaugeGroup v.property) x

/-- The bundled action is the charge-one coordinate transformation. -/
@[simp]
theorem framedGaugeGroup_smul (u : framedGaugeGroup) (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    u • x = gaugeTransform u.val x := (rfl)

/-- The differential of a circle-valued map is its imaginary logarithmic derivative times
`i u`. This identity includes all tangent-vector factors. -/
theorem fderiv_coe_eq_mul_gaugeForm {u : ℂ → Circle} {z : ℂ} (v : ℂ) :
    fderiv ℝ (fun w ↦ (u w : ℂ)) z v = (u z : ℂ) * I * gaugeForm u z v := by
  by_cases hu : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z
  swap
  · simp [fderiv_zero_of_not_differentiableAt hu]
  have h := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hu.hasFDerivAt.norm_sq.fderiv
  simp [Circle.norm_coe, Complex.inner, mul_re] at h
  have hn := Circle.re_sq_add_im_sq (u z)
  apply Complex.ext <;> simp [gaugeForm_apply, mul_re, mul_im]
  · linear_combination
      -((fderiv ℝ (fun w ↦ (u w : ℂ)) z) v).re * hn - (u z : ℂ).re / 2 * h
  · linear_combination
      -((fderiv ℝ (fun w ↦ (u w : ℂ)) z) v).im * hn - (u z : ℂ).im / 2 * h

/-- The differential of a circle-valued map, as a continuous linear map: `du = i u Im (u⁻¹ du)`. -/
theorem fderiv_coe_eq_smulRight_gaugeForm (u : ℂ → Circle) (z : ℂ) :
    fderiv ℝ (fun w ↦ (u w : ℂ)) z = (gaugeForm u z).smulRight ((u z : ℂ) * I) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [fderiv_coe_eq_mul_gaugeForm v, ContinuousLinearMap.smulRight_apply, Complex.real_smul]
  ring

/-- A circle-valued map has the same pointwise derivative norm as its logarithmic derivative. -/
theorem norm_fderiv_coe_eq_norm_gaugeForm (u : ℂ → Circle) (z : ℂ) :
    ‖fderiv ℝ (fun w ↦ (u w : ℂ)) z‖ = ‖gaugeForm u z‖ := by
  rw [fderiv_coe_eq_smulRight_gaugeForm, ContinuousLinearMap.norm_smulRight_apply]
  simp

/-- The derivative of the real part of a circle-valued gauge is its imaginary coordinate
multiplied by the negative logarithmic derivative, without choosing a phase. -/
theorem fderiv_re_coe_eq_neg_im_mul_gaugeForm {u : ℂ → Circle} {z : ℂ}
    (hu : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z) (v : ℂ) :
    fderiv ℝ (fun w ↦ (u w : ℂ).re) z v = -(u z : ℂ).im * gaugeForm u z v := by
  calc
    _ = (fderiv ℝ (fun w ↦ (u w : ℂ)) z v).re :=
      congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v)
        (reCLM.hasFDerivAt.comp z hu.hasFDerivAt).fderiv
    _ = _ := by
      rw [fderiv_coe_eq_mul_gaugeForm v]
      simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
        mul_zero, mul_one, sub_zero, zero_sub, neg_mul]

/-- The derivative of the imaginary part of a circle-valued gauge is its real coordinate
multiplied by the logarithmic derivative, without choosing a phase. -/
theorem fderiv_im_coe_eq_re_mul_gaugeForm {u : ℂ → Circle} {z : ℂ}
    (hu : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z) (v : ℂ) :
    fderiv ℝ (fun w ↦ (u w : ℂ).im) z v = (u z : ℂ).re * gaugeForm u z v := by
  calc
    _ = (fderiv ℝ (fun w ↦ (u w : ℂ)) z v).im :=
      congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v)
        (imCLM.hasFDerivAt.comp z hu.hasFDerivAt).fderiv
    _ = _ := by
      rw [fderiv_coe_eq_mul_gaugeForm v]
      simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
        mul_zero, mul_one, zero_add, add_zero]

/-- Leibniz rule for the real section coordinate of the linear gauge action. Only the gauge
and the two section coordinates need be differentiable at the point. -/
theorem fderiv_gaugeLinearAction_apply_two {u : ℂ → Circle} {z : ℂ}
    (hu : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hp : DifferentiableAt ℝ (fun w ↦ y w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ y w 3) z) (v : ℂ) :
    fderiv ℝ (fun w ↦ gaugeLinearAction u y w 2) z v =
      (u z : ℂ).re * fderiv ℝ (fun w ↦ y w 2) z v -
        (u z : ℂ).im * fderiv ℝ (fun w ↦ y w 3) z v -
        gaugeForm u z v * gaugeLinearAction u y z 3 := by
  have hr : DifferentiableAt ℝ (fun w ↦ (u w : ℂ).re) z :=
    reCLM.differentiableAt.comp z hu
  have hi : DifferentiableAt ℝ (fun w ↦ (u w : ℂ).im) z :=
    imCLM.differentiableAt.comp z hu
  simp only [gaugeLinearAction_apply, PiLp.toLp_apply, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [fderiv_fun_sub (hr.fun_mul hp) (hi.fun_mul hq), fderiv_fun_mul hr hp,
    fderiv_fun_mul hi hq]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
    fderiv_re_coe_eq_neg_im_mul_gaugeForm hu, fderiv_im_coe_eq_re_mul_gaugeForm hu]
  ring

/-- Leibniz rule for the imaginary section coordinate of the linear gauge action. Only the
gauge and the two section coordinates need be differentiable at the point. -/
theorem fderiv_gaugeLinearAction_apply_three {u : ℂ → Circle} {z : ℂ}
    (hu : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hp : DifferentiableAt ℝ (fun w ↦ y w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ y w 3) z) (v : ℂ) :
    fderiv ℝ (fun w ↦ gaugeLinearAction u y w 3) z v =
      (u z : ℂ).im * fderiv ℝ (fun w ↦ y w 2) z v +
        (u z : ℂ).re * fderiv ℝ (fun w ↦ y w 3) z v +
        gaugeForm u z v * gaugeLinearAction u y z 2 := by
  have hr : DifferentiableAt ℝ (fun w ↦ (u w : ℂ).re) z :=
    reCLM.differentiableAt.comp z hu
  have hi : DifferentiableAt ℝ (fun w ↦ (u w : ℂ).im) z :=
    imCLM.differentiableAt.comp z hu
  simp only [gaugeLinearAction_apply, PiLp.toLp_apply, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [fderiv_fun_add (hi.fun_mul hp) (hr.fun_mul hq), fderiv_fun_mul hi hp,
    fderiv_fun_mul hr hq]
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderiv_re_coe_eq_neg_im_mul_gaugeForm hu, fderiv_im_coe_eq_re_mul_gaugeForm hu]
  ring

/-- **A gauge fixing a field is trivial.** A differentiable gauge `u` tending to one at infinity
with `gaugeTransform u x = x` is the constant gauge `1`. The connection coordinates suffice: they
force `Im (u⁻¹ du) = 0`, so `u` is constant, and the end condition makes it one. No nonvanishing,
regularity or equation hypothesis on the field is required. -/
theorem eq_one_of_gaugeTransform_eq_self {u : ℂ → Circle} {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hud : Differentiable ℝ (fun z ↦ (u z : ℂ))) (hend : Tendsto u (cocompact ℂ) (𝓝 1))
    (hu : gaugeTransform u x = x) : u = 1 := by
  have hzero (z : ℂ) : fderiv ℝ (fun w ↦ (u w : ℂ)) z = 0 := by
    have hg (i : Fin 4) := congrArg (fun v ↦ v z i) hu
    have hg₁ : gaugeForm u z 1 = 0 := by
      simpa only [gaugeTransform_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
        sub_eq_self] using hg 0
    have hgI : gaugeForm u z I = 0 := by
      simpa only [gaugeTransform_apply, PiLp.toLp_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, sub_eq_self] using hg 1
    have hlin : (gaugeForm u z).toLinearMap = 0 := by
      apply Complex.basisOneI.ext
      intro i
      fin_cases i
      · simpa using hg₁
      · simpa using hgI
    have hform : gaugeForm u z = 0 := by
      ext v
      exact LinearMap.congr_fun hlin v
    ext v
    simp [fderiv_coe_eq_mul_gaugeForm v, hform]
  have hconst (z : ℂ) : u z = u 0 := by
    apply Subtype.ext
    exact is_const_of_fderiv_eq_zero hud hzero z 0
  have hend' : Tendsto (fun _ : ℂ ↦ u 0) (cocompact ℂ) (𝓝 1) :=
    hend.congr fun z ↦ hconst z
  have hone : u 0 = 1 := tendsto_nhds_unique tendsto_const_nhds hend'
  funext z
  exact (hconst z).trans hone

/-- The smooth framed gauge action is free. The connection coordinates suffice; no
nonvanishing, regularity or equation hypothesis on the field is required. -/
instance : IsCancelSMul framedGaugeGroup (ℂ → EuclideanSpace ℝ (Fin 4)) := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro u x hu
  exact Subtype.ext (eq_one_of_gaugeTransform_eq_self
    (differentiable_of_mem_framedGaugeGroup u.property)
    ((mem_framedGaugeGroup _).mp u.property).2 hu)

/-- The logarithmic derivatives of gauges depending on a parameter, `C^(n+1)` jointly in the
parameter and the point at `p₀`, are `C^n` jointly in the parameter and the point at `p₀`. -/
theorem contDiffAt_parametric_gaugeForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : WithTop ℕ∞} {u : P → ℂ → Circle} {p₀ : P × ℂ}
    (hu : ContDiffAt ℝ (n + 1) (fun p : P × ℂ ↦ (u p.1 p.2 : ℂ)) p₀) :
    ContDiffAt ℝ n (fun p : P × ℂ ↦ gaugeForm (u p.1) p.2) p₀ :=
  contDiffAt_const.clm_comp
    ((ContinuousLinearMap.mul ℝ ℂ).contDiff.contDiffAt.comp p₀
      (conjCLE.contDiff.contDiffAt.comp p₀ (hu.of_le le_self_add)) |>.clm_comp
      (ContDiffAt.fderiv (f := fun p z ↦ (u p.1 z : ℂ))
        (hu.comp (f := fun q : (P × ℂ) × ℂ ↦ (q.1.1, q.2)) (p₀, p₀.2)
          (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd le_rfl))

/-- The logarithmic derivatives of gauges depending on a parameter, `C^(n+1)` jointly in the
parameter and the point, are `C^n` jointly in the parameter and the point. -/
theorem contDiff_parametric_gaugeForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : WithTop ℕ∞} {u : P → ℂ → Circle}
    (hu : ContDiff ℝ (n + 1) fun p : P × ℂ ↦ (u p.1 p.2 : ℂ)) :
    ContDiff ℝ n fun p : P × ℂ ↦ gaugeForm (u p.1) p.2 :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_parametric_gaugeForm hu.contDiffAt

/-- The logarithmic derivative of a `C^(n+1)` gauge is a `C^n` one-form. -/
theorem contDiff_gaugeForm {n : WithTop ℕ∞} {u : ℂ → Circle}
    (hu : ContDiff ℝ (n + 1) (fun w ↦ (u w : ℂ))) : ContDiff ℝ n (gaugeForm u) :=
  (contDiff_parametric_gaugeForm (P := Unit) (u := fun _ ↦ u) (hu.comp contDiff_snd)).comp
    ((contDiff_const (c := ())).prodMk contDiff_id)

/-- **A gauge is one order smoother than its logarithmic derivative.** If `u` is differentiable
and `Im (u⁻¹ du)` is `C^n`, `n ≤ ∞`, then `u` is `C^(n+1)`, because `du = i u Im (u⁻¹ du)`. -/
theorem contDiff_coe_of_contDiff_gaugeForm {u : ℂ → Circle}
    (hu : Differentiable ℝ (fun z ↦ (u z : ℂ))) {n : ℕ∞} (hω : ContDiff ℝ n (gaugeForm u)) :
    ContDiff ℝ (n + 1) (fun z ↦ (u z : ℂ)) := by
  have hfd : fderiv ℝ (fun w ↦ (u w : ℂ)) = fun z ↦ (gaugeForm u z).smulRight ((u z : ℂ) * I) :=
    funext (fderiv_coe_eq_smulRight_gaugeForm u)
  have hfin (n : ℕ) (hω : ContDiff ℝ n (gaugeForm u)) :
      ContDiff ℝ (n + 1) (fun z ↦ (u z : ℂ)) := by
    induction n with
    | zero =>
      refine contDiff_succ_iff_fderiv.2 ⟨hu, fun h ↦ by simp at h, ?_⟩
      rw [hfd]
      exact hω.smulRight (contDiff_zero.2 (hu.continuous.mul continuous_const))
    | succ n ih =>
      have hu' : ContDiff ℝ (n + 1 : ℕ) (fun z ↦ (u z : ℂ)) := by
        exact_mod_cast ih (hω.of_le (by norm_cast; omega))
      refine contDiff_succ_iff_fderiv.2 ⟨hu, fun h ↦ by simp at h, ?_⟩
      rw [hfd]
      exact hω.smulRight (hu'.mul contDiff_const)
  induction n using ENat.recTopCoe with
  | top =>
    refine contDiff_infty.2 fun m ↦ (hfin m (hω.of_le (by exact_mod_cast le_top))).of_le ?_
    exact_mod_cast le_self_add
  | coe n => exact_mod_cast hfin n hω

/-- The local form of `TauCeti.Vortex.contDiff_gaugeForm`: the logarithmic derivative of a gauge
that is `C^(n+1)` at `z` is `C^n` at `z`. -/
theorem contDiffAt_gaugeForm {n : WithTop ℕ∞} {u : ℂ → Circle} {z : ℂ}
    (hu : ContDiffAt ℝ (n + 1) (fun w ↦ (u w : ℂ)) z) : ContDiffAt ℝ n (gaugeForm u) z :=
  (contDiffAt_parametric_gaugeForm (P := Unit) (u := fun _ ↦ u) (p₀ := ((), z))
    (hu.comp (f := Prod.snd) ((), z) contDiffAt_snd)).comp z
    ((contDiffAt_const (c := ())).prodMk contDiffAt_id)

/-- A `C²` gauge has a differentiable logarithmic derivative. -/
theorem differentiableAt_gaugeForm {u : ℂ → Circle} {z : ℂ}
    (hu : ContDiffAt ℝ 2 (fun w ↦ (u w : ℂ)) z) :
    DifferentiableAt ℝ (gaugeForm u) z :=
  (contDiffAt_gaugeForm (n := 1) hu).differentiableAt one_ne_zero

/-- Gauges and fields depending on a parameter, `C^(n+1)` and `C^n` jointly in the parameter and
the point at `p₀`, give gauge-transformed fields that are `C^n` jointly in the parameter and the
point at `p₀`. -/
theorem contDiffAt_parametric_gaugeTransform {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {n : WithTop ℕ∞} {u : P → ℂ → Circle} {p₀ : P × ℂ}
    (hu : ContDiffAt ℝ (n + 1) (fun p : P × ℂ ↦ (u p.1 p.2 : ℂ)) p₀)
    {x : P → ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : ContDiffAt ℝ n (fun p : P × ℂ ↦ x p.1 p.2) p₀) :
    ContDiffAt ℝ n (fun p : P × ℂ ↦ gaugeTransform (u p.1) (x p.1) p.2) p₀ := by
  have hg := contDiffAt_parametric_gaugeForm hu
  have hr := reCLM.contDiff.contDiffAt.comp p₀ (hu.of_le le_self_add)
  have hi := imCLM.contDiff.contDiffAt.comp p₀ (hu.of_le le_self_add)
  have hc (i : Fin 4) : ContDiffAt ℝ n (fun p : P × ℂ ↦ x p.1 p.2 i) p₀ :=
    (contDiffAt_piLp _).mp hx i
  refine (contDiffAt_piLp _).mpr fun i ↦ ?_
  fin_cases i <;> simp only [gaugeTransform, PiLp.toLp_apply]
  · exact (hc 0).sub (hg.clm_apply contDiffAt_const)
  · exact (hc 1).sub (hg.clm_apply contDiffAt_const)
  · exact (hr.mul (hc 2)).sub (hi.mul (hc 3))
  · exact (hi.mul (hc 2)).add (hr.mul (hc 3))

/-- Gauges and fields depending on a parameter, `C^(n+1)` and `C^n` jointly in the parameter and
the point, give gauge-transformed fields that are `C^n` jointly in the parameter and the point. -/
theorem contDiff_parametric_gaugeTransform {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : WithTop ℕ∞} {u : P → ℂ → Circle}
    (hu : ContDiff ℝ (n + 1) fun p : P × ℂ ↦ (u p.1 p.2 : ℂ))
    {x : P → ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ n fun p : P × ℂ ↦ x p.1 p.2) :
    ContDiff ℝ n fun p : P × ℂ ↦ gaugeTransform (u p.1) (x p.1) p.2 :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_parametric_gaugeTransform hu.contDiffAt hx.contDiffAt

/-- A `C^(n+1)` gauge preserves `C^n` fields: the connection loses one derivative of the gauge
through `u⁻¹ du`, the section none. -/
theorem contDiff_gaugeTransform {n : WithTop ℕ∞} {u : ℂ → Circle}
    (hu : ContDiff ℝ (n + 1) (fun w ↦ (u w : ℂ)))
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ n x) :
    ContDiff ℝ n (gaugeTransform u x) :=
  (contDiff_parametric_gaugeTransform (P := Unit) (u := fun _ ↦ u) (x := fun _ ↦ x)
    (hu.comp contDiff_snd) (hx.comp contDiff_snd)).comp
    ((contDiff_const (c := ())).prodMk contDiff_id)

/-- The local form of `TauCeti.Vortex.contDiff_gaugeTransform`: a gauge that is `C^(n+1)` at `z`
takes a field that is `C^n` at `z` to a field that is `C^n` at `z`. -/
theorem contDiffAt_gaugeTransform {n : WithTop ℕ∞} {u : ℂ → Circle} {z : ℂ}
    (hu : ContDiffAt ℝ (n + 1) (fun w ↦ (u w : ℂ)) z)
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiffAt ℝ n x z) :
    ContDiffAt ℝ n (gaugeTransform u x) z :=
  (contDiffAt_parametric_gaugeTransform (P := Unit) (u := fun _ ↦ u) (x := fun _ ↦ x)
    (p₀ := ((), z)) (hu.comp (f := Prod.snd) ((), z) contDiffAt_snd)
    (hx.comp (f := Prod.snd) ((), z) contDiffAt_snd)).comp z
    ((contDiffAt_const (c := ())).prodMk contDiffAt_id)

/-- A `C¹` gauge transformation of a continuous field is continuous. -/
theorem continuous_gaugeTransform {u : ℂ → Circle} (hu : ContDiff ℝ 1 (fun w ↦ (u w : ℂ)))
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : Continuous x) : Continuous (gaugeTransform u x) :=
  (contDiff_gaugeTransform (n := 0) (by rwa [zero_add]) (contDiff_zero.2 hx)).continuous

/-- The logarithmic derivative of a `C²` circle-valued gauge is closed. -/
theorem fderiv_gaugeForm_symm {u : ℂ → Circle} {z : ℂ}
    (hu : ContDiffAt ℝ 2 (fun w ↦ (u w : ℂ)) z) (a b : ℂ) :
    fderiv ℝ (fun w ↦ gaugeForm u w a) z b =
      fderiv ℝ (fun w ↦ gaugeForm u w b) z a := by
  have hu' := hu.differentiableAt (by norm_num)
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hp (v : ℂ) : DifferentiableAt ℝ
      (fun w ↦ fderiv ℝ (fun t ↦ (u t : ℂ)) w v) z :=
    hd.clm_apply (differentiableAt_const _)
  have hpartial (v w : ℂ) :
      fderiv ℝ (fun t ↦ gaugeForm u t v) z w =
        (conj (fderiv ℝ (fun t ↦ (u t : ℂ)) z w) *
            fderiv ℝ (fun t ↦ (u t : ℂ)) z v +
          conj (u z : ℂ) * fderiv ℝ
            (fun t ↦ fderiv ℝ (fun s ↦ (u s : ℂ)) t v) z w).im := by
    have h := imCLM.hasFDerivAt.comp z
      (((conjCLE.hasFDerivAt.comp z hu'.hasFDerivAt).mul (hp v).hasFDerivAt))
    simpa [gaugeForm_apply, Function.comp_def, Pi.mul_apply, mul_comm, add_comm] using
      congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L w) h.fderiv
  have hcomm := (hu.isSymmSndFDerivAt (by norm_num)).eq a b
  have hsecond (v w : ℂ) :
      fderiv ℝ (fun t ↦ fderiv ℝ (fun s ↦ (u s : ℂ)) t v) z w =
        fderiv ℝ (fderiv ℝ (fun s ↦ (u s : ℂ))) z w v := by
    simp [fderiv_clm_apply hd (differentiableAt_const _)]
  rw [hpartial, hpartial, hsecond, hsecond, hcomm]
  have hprod : conj (fderiv ℝ (fun w ↦ (u w : ℂ)) z b) *
      fderiv ℝ (fun w ↦ (u w : ℂ)) z a =
      conj (fderiv ℝ (fun w ↦ (u w : ℂ)) z a) *
        fderiv ℝ (fun w ↦ (u w : ℂ)) z b := by
    rw [fderiv_coe_eq_mul_gaugeForm a, fderiv_coe_eq_mul_gaugeForm b]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hprod]

/-- Off-shell gauge covariance: the curvature defect is unchanged and the complex defect
is multiplied by the same circle element as the section. -/
theorem equation_gaugeTransform {u : ℂ → Circle}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hu : ContDiffAt ℝ 2 (fun w ↦ (u w : ℂ)) z)
    (hx : ∀ i, DifferentiableAt ℝ (fun w ↦ x w i) z) :
    equation (gaugeTransform u x) z =
      !₂[equation x z 0,
        (u z : ℂ).re * equation x z 1 - (u z : ℂ).im * equation x z 2,
        (u z : ℂ).im * equation x z 1 + (u z : ℂ).re * equation x z 2] := by
  have hu' := hu.differentiableAt (by norm_num)
  have hr : DifferentiableAt ℝ (fun w ↦ (u w : ℂ).re) z :=
    reCLM.differentiableAt.comp z hu'
  have hi : DifferentiableAt ℝ (fun w ↦ (u w : ℂ).im) z :=
    imCLM.differentiableAt.comp z hu'
  have hg (v : ℂ) : DifferentiableAt ℝ (fun w ↦ gaugeForm u w v) z :=
    (differentiableAt_gaugeForm hu).clm_apply (differentiableAt_const v)
  have hn := Circle.re_sq_add_im_sq (u z)
  ext i
  fin_cases i <;> simp [gaugeTransform, fderiv_fun_sub, fderiv_fun_add,
    fderiv_fun_mul, hx, hr, hi, hg, fderiv_re_coe_eq_neg_im_mul_gaugeForm hu',
    fderiv_im_coe_eq_re_mul_gaugeForm hu', -gaugeForm_apply]
  · linear_combination (x z 2 ^ 2 + x z 3 ^ 2) / 2 * hn -
      fderiv_gaugeForm_symm hu 1 I
  · ring
  · ring

/-- Rotating the last two entries of a vector of `ℝ³` by a circle element preserves and reflects
its vanishing. This is how gauge covariance of the complex defect is used. -/
theorem circle_rotate_tail_eq_zero_iff (u : Circle) (v : EuclideanSpace ℝ (Fin 3)) :
    !₂[v 0, (u : ℂ).re * v 1 - (u : ℂ).im * v 2, (u : ℂ).im * v 1 + (u : ℂ).re * v 2] = 0 ↔
      v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext i; fin_cases i <;> simp [h]⟩
  have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  have h₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, PiLp.zero_apply] at h₀ h₁ h₂
  have hn := Circle.re_sq_add_im_sq u
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  all_goals simp only [PiLp.zero_apply]
  · exact h₀
  · linear_combination (u : ℂ).re * h₁ + (u : ℂ).im * h₂ - v 1 * hn
  · linear_combination -(u : ℂ).im * h₁ + (u : ℂ).re * h₂ - v 2 * hn

/-- A gauge transformation preserves the vortex equation in both directions. -/
@[simp]
theorem equation_gaugeTransform_eq_zero_iff {u : ℂ → Circle}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hu : ContDiffAt ℝ 2 (fun w ↦ (u w : ℂ)) z)
    (hx : ∀ i, DifferentiableAt ℝ (fun w ↦ x w i) z) :
    equation (gaugeTransform u x) z = 0 ↔ equation x z = 0 := by
  rw [equation_gaugeTransform hu hx, circle_rotate_tail_eq_zero_iff]

/-- The section transforms by the charge-one representation, not its square. -/
@[simp]
theorem sectionValue_gaugeTransform (u : ℂ → Circle)
    (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    sectionValue (gaugeTransform u x) z = (u z : ℂ) * sectionValue x z := by
  apply Complex.ext <;> simp [sectionValue_apply, gaugeTransform] <;> ring

/-- The linear gauge action multiplies the section of a variation by the gauge. -/
@[simp]
theorem sectionValue_gaugeLinearAction (u : ℂ → Circle) (y : ℂ → EuclideanSpace ℝ (Fin 4))
    (z : ℂ) : sectionValue (gaugeLinearAction u y) z = (u z : ℂ) * sectionValue y z := by
  apply Complex.ext <;> simp [sectionValue_apply, gaugeLinearAction_apply] <;> ring

/-- A gauge transformation preserves `|α|² / 4 = x₂² + x₃²` pointwise. -/
@[simp]
theorem gaugeTransform_apply_two_sq_add_apply_three_sq (u : ℂ → Circle)
    (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeTransform u x z 2 ^ 2 + gaugeTransform u x z 3 ^ 2 = x z 2 ^ 2 + x z 3 ^ 2 := by
  simp only [gaugeTransform, Fin.isValue, Matrix.cons_val]
  linear_combination (x z 2 ^ 2 + x z 3 ^ 2) * Circle.re_sq_add_im_sq (u z)

/-- A smooth framed gauge preserves `C^n` fields, for every `n ≤ ∞`. -/
theorem contDiff_framedGaugeGroup_smul {n : ℕ∞} (u : framedGaugeGroup)
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ n x) : ContDiff ℝ n (u • x) := by
  rw [framedGaugeGroup_smul]
  exact contDiff_gaugeTransform
    (((mem_framedGaugeGroup _).1 u.property).1.of_le (by exact_mod_cast le_top)) hx

/-- A smooth framed gauge preserves the vortex equation, in both directions, at a point where the
field is differentiable. -/
theorem equation_framedGaugeGroup_smul_eq_zero_iff (u : framedGaugeGroup)
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ} (hx : ∀ i, DifferentiableAt ℝ (fun w ↦ x w i) z) :
    equation (u • x) z = 0 ↔ equation x z = 0 := by
  rw [framedGaugeGroup_smul]
  exact equation_gaugeTransform_eq_zero_iff
    ((((mem_framedGaugeGroup _).1 u.property).1.of_le (by norm_cast)).contDiffAt) hx

/-- If the section of `x` at `z` is `c` times the gauge `u`, then the gauge transformation by
`u⁻¹` has the section `c` there. -/
theorem sectionValue_gaugeTransform_inv_eq {u : ℂ → Circle} {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    {z c : ℂ} (h : sectionValue x z = c * u z) :
    sectionValue (gaugeTransform u⁻¹ x) z = c := by
  rw [sectionValue_gaugeTransform, Pi.inv_apply, h, mul_left_comm, ← Circle.coe_mul,
    inv_mul_cancel, Circle.coe_one, mul_one]

/-- A gauge `u` with `α = |α| u` near `z`, where the section `α` of `x` is differentiable and
nonzero, is differentiable at `z`: near `z` it is `α / |α|`. -/
theorem differentiableAt_coe_of_sectionValue_eq_norm_mul {u : ℂ → Circle}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ} (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) (hα : sectionValue x z ≠ 0)
    (hphase : ∀ᶠ w in 𝓝 z, sectionValue x w = ‖sectionValue x w‖ * u w) :
    DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z := by
  have hs := differentiableAt_sectionValue hp hq
  have hn : DifferentiableAt ℝ (fun w ↦ ((‖sectionValue x w‖ : ℝ) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (hs.norm ℝ hα)
  refine (hs.fun_mul (hn.inv (by simpa using hα))).congr_of_eventuallyEq ?_
  filter_upwards [hphase, hs.continuousAt.eventually_ne hα] with w hw hw0
  rw [Pi.inv_apply, ← div_eq_mul_inv, eq_div_iff (by simpa using hw0), mul_comm, ← hw]

/-- **A gauge relates two fields exactly when it matches their connections and sections.** The
logarithmic derivative `Im (u⁻¹ du)` is the connection difference
`(b₁ - b₁') ds + (b₂ - b₂') dt`, and `u` carries the section `α` of `x` to that of `y`. -/
theorem gaugeTransform_eq_iff {u : ℂ → Circle} {x y : ℂ → EuclideanSpace ℝ (Fin 4)} :
    gaugeTransform u x = y ↔ ∀ z,
      gaugeForm u z = (x z 0 - y z 0) • reCLM + (x z 1 - y z 1) • imCLM ∧
        (u z : ℂ) * sectionValue x z = sectionValue y z := by
  constructor
  · rintro rfl z
    refine ⟨ContinuousLinearMap.coe_injective (Complex.basisOneI.ext fun i ↦ ?_),
      (sectionValue_gaugeTransform u x z).symm⟩
    fin_cases i <;> simp [gaugeTransform_apply]
  · intro h
    funext z
    obtain ⟨hω, hα⟩ := h z
    refine apply_eq_of_sectionValue_eq ?_ ?_ (by rw [sectionValue_gaugeTransform, hα])
    · simp [gaugeTransform_apply, hω]
    · simp [gaugeTransform_apply, hω]

/-- The connection difference `(b₁ - b₁') ds + (b₂ - b₂') dt` of a pair of field values, as a
continuous linear map. -/
def connectionDifferenceCLM :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  ((EuclideanSpace.proj (0 : Fin 4)).comp (ContinuousLinearMap.fst ℝ _ _) -
      (EuclideanSpace.proj (0 : Fin 4)).comp (ContinuousLinearMap.snd ℝ _ _)).smulRight reCLM +
    ((EuclideanSpace.proj (1 : Fin 4)).comp (ContinuousLinearMap.fst ℝ _ _) -
      (EuclideanSpace.proj (1 : Fin 4)).comp (ContinuousLinearMap.snd ℝ _ _)).smulRight imCLM

/-- Pointwise formula for `connectionDifferenceCLM`. -/
@[simp]
theorem connectionDifferenceCLM_apply
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    connectionDifferenceCLM p = (p.1 0 - p.2 0) • reCLM + (p.1 1 - p.2 1) • imCLM := (rfl)

/-- If a gauge `u` carries `x` to `y`, its logarithmic derivative `gaugeForm u` is the connection
difference of `(x, y)`. -/
theorem gaugeForm_eq_connectionDifferenceCLM {u : ℂ → Circle}
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} (h : gaugeTransform u x = y) (z : ℂ) :
    gaugeForm u z = connectionDifferenceCLM (x z, y z) := by
  rw [connectionDifferenceCLM_apply]
  exact (gaugeTransform_eq_iff.1 h z).1

/-- Component form of `smul_connectionDifferenceCLM_eq_of_sectionValue_eq_ofReal_mul`. -/
private theorem mul_sub_eq_fderiv_of_sectionValue_eq_ofReal_mul
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {g : ℂ → ℝ} {z : ℂ}
    (hxp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hxq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hyp : DifferentiableAt ℝ (fun w ↦ y w 2) z) (hyq : DifferentiableAt ℝ (fun w ↦ y w 3) z)
    (hg : DifferentiableAt ℝ g z)
    (hx : equation x z 1 = 0 ∧ equation x z 2 = 0) (hy : equation y z 1 = 0 ∧ equation y z 2 = 0)
    (hα : sectionValue x =ᶠ[𝓝 z] fun w ↦ (g w : ℂ) * sectionValue y w)
    (hy₀ : sectionValue y z ≠ 0) :
    g z * (x z 0 - y z 0) = -fderiv ℝ g z I ∧ g z * (x z 1 - y z 1) = fderiv ℝ g z 1 := by
  have hg' : DifferentiableAt ℝ (fun w ↦ (g w : ℂ)) z := ofRealCLM.differentiableAt.comp z hg
  -- The Leibniz rule for `\bar∂` on `α_x = g α_y`, evaluated on `1`.
  have hD : conjWirtingerDeriv (sectionValue x) z 1 =
      (g z : ℂ) * conjWirtingerDeriv (sectionValue y) z 1 +
        sectionValue y z * conjWirtingerDeriv (fun w ↦ (g w : ℂ)) z 1 := by
    simp only [hα.conjWirtingerDeriv_eq,
      conjWirtingerDeriv_fun_mul hg' (differentiableAt_sectionValue hyp hyq), add_apply,
      smul_apply, smul_eq_mul]
  -- The holomorphicity rows give `\bar∂α = c α` for `x` and `y`; `\bar∂ g` is a line derivative.
  simp only [conjWirtingerDeriv_apply_one_section_eq_mul hxp hxq hx.1 hx.2,
    conjWirtingerDeriv_apply_one_section_eq_mul hyp hyq hy.1 hy.2,
    conjWirtingerDeriv_ofReal_comp_apply_eq_lineDeriv hg, hg.lineDeriv_eq_fderiv,
    hα.eq_of_nhds, smul_eq_mul, mul_one] at hD
  -- Dividing by `α_y(z) ≠ 0` leaves `g (c_x - c_y) = \bar∂ g`, with `c = (b₂ - i b₁) / 2`.
  have hc : ((x z 1 : ℂ) - I * x z 0) / 2 * g z =
      g z * (((y z 1 : ℂ) - I * y z 0) / 2) +
        (2 : ℂ)⁻¹ * ((fderiv ℝ g z 1 : ℂ) + I * (fderiv ℝ g z I : ℂ)) :=
    mul_right_cancel₀ hy₀ (by linear_combination hD)
  -- The real and imaginary parts of `2 hc` are the two component equations.
  have hz : (⟨g z * (x z 1 - y z 1) - fderiv ℝ g z 1, -(g z * (x z 0 - y z 0)) - fderiv ℝ g z I⟩ :
      ℂ) = 0 := by
    rw [mk_eq_add_mul_I]
    push_cast
    linear_combination 2 * hc
  obtain ⟨hre, him⟩ := Complex.ext_iff.1 hz
  simp only [zero_re, zero_im] at hre him
  constructor <;> linarith

/-- **The connections of two holomorphic fields whose sections differ by a real factor.** Let `x`
and `y` satisfy the holomorphicity rows `∂bar_a α = 0` of the vortex equation at `z`, with
`α_x = g α_y` near `z` for a real function `g` differentiable at `z`, and `α_y(z) ≠ 0`. Then their
connection difference `(b₁ - b₁') ds + (b₂ - b₂') dt` satisfies

`g (z) ((b₁ - b₁') ds + (b₂ - b₂') dt) = ∂₁g (z) dt - ∂₂g (z) ds`.

Where `g > 0` this is `a_x - a_y = i ⋆d log g`: two holomorphic structures with the same phase
differ in their connections only through the modulus ratio. -/
theorem smul_connectionDifferenceCLM_eq_of_sectionValue_eq_ofReal_mul
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {g : ℂ → ℝ} {z : ℂ}
    (hxp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hxq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hyp : DifferentiableAt ℝ (fun w ↦ y w 2) z) (hyq : DifferentiableAt ℝ (fun w ↦ y w 3) z)
    (hg : DifferentiableAt ℝ g z)
    (hx : equation x z 1 = 0 ∧ equation x z 2 = 0) (hy : equation y z 1 = 0 ∧ equation y z 2 = 0)
    (hα : sectionValue x =ᶠ[𝓝 z] fun w ↦ (g w : ℂ) * sectionValue y w)
    (hy₀ : sectionValue y z ≠ 0) :
    g z • connectionDifferenceCLM (x z, y z) =
      fderiv ℝ g z 1 • imCLM - fderiv ℝ g z I • reCLM := by
  obtain ⟨h₀, h₁⟩ := mul_sub_eq_fderiv_of_sectionValue_eq_ofReal_mul hxp hxq hyp hyq hg hx hy hα hy₀
  ext v
  simp only [connectionDifferenceCLM_apply, smul_add, add_apply, smul_apply, reCLM_apply,
    smul_eq_mul, imCLM_apply, sub_apply]
  linear_combination v.re * h₀ + v.im * h₁

/-- Covariant derivatives transform by multiplication by the circle-valued gauge. -/
theorem covariantDerivative_gaugeTransform {u : ℂ → Circle} {z : ℂ}
    (hu : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z)
    {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) (v : ℂ) :
    covariantDerivative (gaugeTransform u x) z v =
      (u z : ℂ) * covariantDerivative x z v := by
  have hs := differentiableAt_sectionValue hp hq
  have heq : sectionValue (gaugeTransform u x) =
      fun w ↦ (u w : ℂ) * sectionValue x w := funext (sectionValue_gaugeTransform u x)
  have hg : gaugeForm u z v = v.re * gaugeForm u z 1 + v.im * gaugeForm u z I := by
    calc
      gaugeForm u z v = gaugeForm u z (v.re • (1 : ℂ) + v.im • I) := by
        rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  simp only [covariantDerivative_apply, heq, fderiv_fun_mul hu hs, add_apply, smul_apply,
    smul_eq_mul, sectionValue_gaugeTransform, gaugeTransform, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_add, ofReal_sub, ofReal_mul,
    fderiv_coe_eq_mul_gaugeForm, hg]
  ring

/-- **Gauge covariance of the holomorphicity rows.** The complex defect `E₁ + i E₂` of the rows
`∂bar_a α = 0` is multiplied by the gauge, like the section. Unlike
`TauCeti.Vortex.equation_gaugeTransform`, this needs only a gauge differentiable at `z`. -/
theorem equation_gaugeTransform_one_add_two_mul_I {u : ℂ → Circle} {z : ℂ}
    (hu : DifferentiableAt ℝ (fun w ↦ (u w : ℂ)) z) {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) :
    (equation (gaugeTransform u x) z 1 : ℂ) + (equation (gaugeTransform u x) z 2 : ℂ) * I =
      (u z : ℂ) * ((equation x z 1 : ℂ) + (equation x z 2 : ℂ) * I) := by
  have hr : DifferentiableAt ℝ (fun w ↦ (u w : ℂ).re) z := reCLM.differentiableAt.comp z hu
  have hi : DifferentiableAt ℝ (fun w ↦ (u w : ℂ).im) z := imCLM.differentiableAt.comp z hu
  have hp' : DifferentiableAt ℝ (fun w ↦ gaugeTransform u x w 2) z := by
    simpa [gaugeTransform_apply] using (hr.fun_mul hp).fun_sub (hi.fun_mul hq)
  have hq' : DifferentiableAt ℝ (fun w ↦ gaugeTransform u x w 3) z := by
    simpa [gaugeTransform_apply] using (hi.fun_mul hp).fun_add (hr.fun_mul hq)
  have h := covariantDerivative_one_add_I_mul_covariantDerivative_I hp' hq'
  rw [covariantDerivative_gaugeTransform hu hp hq, covariantDerivative_gaugeTransform hu hp hq]
    at h
  linear_combination (-h + (u z : ℂ) * covariantDerivative_one_add_I_mul_covariantDerivative_I
    hp hq) / 2

/-- Curvature is unchanged by `C²` gauge transformations. -/
@[simp]
theorem curvature_gaugeTransform {u : ℂ → Circle}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hu : ContDiffAt ℝ 2 (fun w ↦ (u w : ℂ)) z)
    (hb₀ : DifferentiableAt ℝ (fun w ↦ x w 0) z)
    (hb₁ : DifferentiableAt ℝ (fun w ↦ x w 1) z) :
    curvature (gaugeTransform u x) z = curvature x z := by
  have hg (v : ℂ) : DifferentiableAt ℝ (fun w ↦ gaugeForm u w v) z :=
    (differentiableAt_gaugeForm hu).clm_apply (differentiableAt_const v)
  simp [curvature_apply, gaugeTransform, fderiv_fun_sub, hb₀, hb₁, hg, -gaugeForm_apply]
  linear_combination fderiv_gaugeForm_symm hu 1 I

/-- Gauge invariance of the energy density; hence any integral finite-energy
condition is preserved, without decay assumptions on derivatives of the gauge. -/
@[simp]
theorem energyDensity_gaugeTransform {u : ℂ → Circle}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hu : ContDiffAt ℝ 2 (fun w ↦ (u w : ℂ)) z)
    (hx : ∀ i, DifferentiableAt ℝ (fun w ↦ x w i) z) :
    energyDensity (gaugeTransform u x) z = energyDensity x z := by
  simp [energyDensity_apply, curvature_gaugeTransform hu (hx 0) (hx 1),
    covariantDerivative_gaugeTransform (hu.differentiableAt (by norm_num)) (hx 2) (hx 3)]

/-- The end framing `α times an inverse winding phase tends to one` is preserved by framed
gauges. The function `phase` can in particular be `(z / ‖z‖)^(-m)`. -/
theorem tendsto_sectionValue_gaugeTransform {u : ℂ → Circle}
    (hu : Tendsto u (cocompact ℂ) (𝓝 1))
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} {phase : ℂ → ℂ}
    (hx : Tendsto (fun z ↦ sectionValue x z * phase z) (cocompact ℂ) (𝓝 1)) :
    Tendsto (fun z ↦ sectionValue (gaugeTransform u x) z * phase z)
      (cocompact ℂ) (𝓝 1) := by
  have huc : Tendsto (fun z ↦ (u z : ℂ)) (cocompact ℂ) (𝓝 1) := by
    have hc : Continuous (fun w : Circle ↦ (w : ℂ)) := continuous_subtypeVal
    simpa only [Function.comp_def, Circle.coe_one] using (hc.tendsto 1).comp hu
  simpa only [sectionValue_gaugeTransform, mul_assoc, one_mul] using huc.mul hx

/-- The phase gauges already used in the deformation complex have logarithmic derivative
`df`, independently of the choice of real lift. -/
theorem gaugeForm_exp {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    gaugeForm (fun w ↦ Circle.exp (f w)) z = fderiv ℝ f z := by
  ext v
  have hd := ((ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).mul_const I).cexp
  have heq : fderiv ℝ (fun w ↦ ((f w : ℂ) * I).exp) z v =
      ((f z : ℂ) * I).exp * ((fderiv ℝ f z v : ℂ) * I) := by
    simpa [mul_comm I] using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hd.fderiv
  have hunit : conj ((f z : ℂ) * I).exp * ((f z : ℂ) * I).exp = 1 := by
    rw [← Circle.coe_exp, ← Circle.coe_inv_eq_conj]
    simp
  simp only [gaugeForm_apply, Circle.coe_exp, heq, ← mul_assoc, hunit, one_mul,
    mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, zero_mul, add_zero]

/-- The phase-coordinate action agrees with the action of its actual circle-valued gauge. -/
theorem gaugeTransform_exp {f : ℂ → ℝ} (hf : Differentiable ℝ f)
    (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    gaugeTransform (fun w ↦ Circle.exp (f w)) x = phaseGauge x f := by
  ext z i
  fin_cases i <;> simp [gaugeTransform, gaugeForm_exp (hf z), Circle.coe_exp,
    Complex.exp_ofReal_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- A smooth phase tending to zero gives a framed gauge. This is a sufficient end condition,
not a definition of the framed group in terms of a chosen logarithm. -/
theorem exp_mem_framedGaugeGroup {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (ht : Tendsto f (cocompact ℂ) (𝓝 0)) :
    (fun w ↦ Circle.exp (f w)) ∈ framedGaugeGroup := by
  refine (mem_framedGaugeGroup _).mpr ⟨?_, ?_⟩
  · simpa only [Circle.coe_exp, Function.comp_def, Complex.ofRealCLM_apply] using
      ((ofRealCLM.contDiff.comp hf).mul (contDiff_const (c := I))).cexp
  · simpa only [Circle.exp_zero, Function.comp_def] using (Circle.exp.continuous.tendsto 0).comp ht

open Metric in
/-- **A framed gauge making a function positive near infinity.** If `g : ℂ → ℂ` is smooth outside
a compact set and tends to one at infinity, then some smooth framed gauge `u` satisfies
`u g = |g|` outside a compact set. -/
theorem exists_framedGaugeGroup_mul_eq_norm {g : ℂ → ℂ}
    (hg : ∀ᶠ z in cocompact ℂ, ContDiffAt ℝ ∞ g z) (hgt : Tendsto g (cocompact ℂ) (𝓝 1)) :
    ∃ u : framedGaugeGroup, ∀ᶠ z in cocompact ℂ, ((u : ℂ → Circle) z : ℂ) * g z = ‖g z‖ := by
  obtain ⟨R₀, -, hR₀⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (cobounded_eq_cocompact (α := ℂ) ▸
      hg.and (hgt.eventually (Metric.ball_mem_nhds 1 one_half_pos)))
  set R := max R₀ 0
  have hgR {z : ℂ} (hz : R < ‖z‖) : ContDiffAt ℝ ∞ g z ∧ 1 / 2 < (g z).re := by
    obtain ⟨hc, h⟩ := hR₀ (show R₀ ≤ ‖z‖ from (le_max_left _ _).trans hz.le)
    rw [dist_eq_norm] at h
    have := abs_re_le_norm (g z - 1)
    rw [sub_re, one_re] at this
    exact ⟨hc, by linarith [abs_lt.1 (this.trans_lt h)]⟩
  -- A cutoff `χ` vanishing on the disc of radius `R + 1` and equal to one outside radius `R + 2`.
  let b : ContDiffBump (0 : ℂ) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  set χ : ℂ → ℝ := fun z ↦ 1 - b z
  have hχ0 {z : ℂ} (hz : ‖z‖ ≤ R + 1) : χ z = 0 := by
    simp only [χ, b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz), sub_self]
  have hχ1 {z : ℂ} (hz : R + 2 ≤ ‖z‖) : χ z = 1 := by
    simp only [χ, b.zero_of_le_dist (by rwa [dist_zero_right]), sub_zero]
  -- The unnormalized gauge `v = 1 + χ (conj g - 1)` is smooth with positive real part.
  set v : ℂ → ℂ := fun z ↦ 1 + (χ z : ℂ) * (conj (g z) - 1)
  have hv_re (z : ℂ) : 0 < (v z).re := by
    simp only [v, add_re, one_re, re_ofReal_mul, sub_re, conj_re]
    rcases le_or_gt ‖z‖ R with hz | hz
    · rw [hχ0 (by linarith)]
      norm_num
    · nlinarith [(hgR hz).2, sub_nonneg.2 (b.le_one (x := z)), b.nonneg (x := z)]
  have hv0 (z : ℂ) : v z ≠ 0 := fun h ↦ by simpa [h] using hv_re z
  have hv : ContDiff ℝ ∞ v := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    rcases lt_or_ge R ‖z‖ with hz | hz
    · exact contDiffAt_const.add ((ofRealCLM.contDiff.comp
        (contDiff_const.sub b.contDiff)).contDiffAt.mul
        ((conjCLE.contDiff.contDiffAt.comp z (hgR hz).1).sub contDiffAt_const))
    · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖z‖ < R + 1 by linarith)] with w hw
      simp [v, hχ0 (le_of_lt hw)]
  -- The gauge `u = v / |v|`, written as `exp (i arg v)` to avoid a membership proof.
  set u : ℂ → Circle := fun z ↦ Circle.exp (arg (v z))
  have hu (z : ℂ) : (u z : ℂ) = v z / (‖v z‖ : ℂ) := by
    simp only [u, Circle.coe_exp, exp_arg_mul_I (hv0 z)]
  have hvt : Tendsto v (cocompact ℂ) (𝓝 1) := by
    have h := ((continuous_conj.tendsto 1).comp hgt)
    rw [map_one] at h
    refine h.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (R + 2)] with z hz
    simp [v, hχ1 hz]
  have hmem : u ∈ framedGaugeGroup :=
    exp_mem_framedGaugeGroup (contDiff_iff_contDiffAt.2 fun z ↦
        (contDiffAt_arg (mem_slitPlane_iff.2 (Or.inl (hv_re z)))).comp z hv.contDiffAt)
      (by simpa [arg_one, Function.comp_def] using ((continuousAt_arg (by simp)).tendsto).comp hvt)
  refine ⟨⟨u, hmem⟩, ?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (R + 2)] with z hz
  have hvz : v z = conj (g z) := by simp [v, hχ1 hz]
  have hgz : g z ≠ 0 := fun h ↦ by
    have := (hgR (show R < ‖z‖ by linarith)).2
    simp [h] at this
    linarith
  rw [hu z, hvz, Complex.norm_conj, div_mul_eq_mul_div, conj_mul',
    div_eq_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hgz))]
  ring

/-- **A framed gauge making a nowhere-vanishing function positive.** If `g : ℂ → ℂ` is smooth,
nowhere zero and tends to one at infinity, then the gauge `exp (-i arg g) = |g| / g`, which
satisfies `exp (-i arg g) g = |g|` everywhere (`Circle.exp_neg_arg_mul_self`), is a smooth framed
gauge, although `arg g` itself need not be continuous. -/
theorem exp_neg_arg_mem_framedGaugeGroup {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hg₀ : ∀ z, g z ≠ 0)
    (hgt : Tendsto g (cocompact ℂ) (𝓝 1)) :
    (fun z ↦ Circle.exp (-arg (g z))) ∈ framedGaugeGroup := by
  refine (mem_framedGaugeGroup _).2
    ⟨Circle.contDiff_coe_of_mul_eq_norm hg hg₀ fun z ↦ Circle.exp_neg_arg_mul_self (g z), ?_⟩
  have harg : Tendsto (fun z ↦ -arg (g z)) (cocompact ℂ) (𝓝 0) := by
    simpa only [arg_one, neg_zero, Function.comp_def] using
      ((continuousAt_arg one_mem_slitPlane).tendsto.comp hgt).neg
  simpa only [Circle.exp_zero, Function.comp_def] using (Circle.exp.continuous.tendsto 0).comp harg

/-- **The framed gauge action is free at a field with nowhere dense zeros.** If the section of
`y` is nonzero on a dense set, then a smooth framed gauge is determined by its action on `y`. -/
theorem framedGaugeGroup_smul_left_injective {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hdense : Dense {z | sectionValue y z ≠ 0}) :
    Function.Injective fun u : framedGaugeGroup ↦ u • y := by
  intro u v huv
  have hc (u : framedGaugeGroup) : Continuous fun z ↦ ((u.val z : Circle) : ℂ) :=
    ((mem_framedGaugeGroup _).mp u.property).1.continuous
  refine Subtype.ext (funext fun z ↦ Circle.ext ?_)
  refine congrFun ((hc u).ext_on hdense (hc v) fun w hw ↦ ?_) z
  have hw' := congrArg (fun x ↦ sectionValue x w) huv
  simp only [framedGaugeGroup_smul, sectionValue_gaugeTransform] at hw'
  exact mul_right_cancel₀ hw hw'

end TauCeti.Vortex
