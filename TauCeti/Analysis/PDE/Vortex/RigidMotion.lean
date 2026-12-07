/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Sobolev.Realization
public import TauCeti.Analysis.PDE.Vortex.Symmetry
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.Isometry
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.RigidMotion
import TauCeti.Analysis.Fredholm.OrthogonalSplitting
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Analysis.PDE.Vortex.FramedGauge.Linearization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.AffineIsometry
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Rigid motions, changes of line frame and the `H¹` realization of the vortex operator

The orientation-preserving isometries `z ↦ u z + a` of the plane, `u` on the unit circle, act on
plane vortex fields by `rotateField u ∘ translateField a`
(`TauCeti.Analysis.PDE.Vortex.Symmetry`), and the gauge-fixed operator `L_x = d₀* ⊕ d₁`
intertwines this action with `rotateTarget u ∘ translateField a` on its target `ℝ ⊕ ℝ ⊕ ℂ`. This
file proves the same law for the bounded realization

`TauCeti.Vortex.sobolevGaugeFixedOperator c : H¹(ℂ)⁴ → L²(ℂ; ℝ⁴)`

of `L_x` with `L∞` coefficient `c`, on which the Fredholm theory of plane vortices is built. The
motion `Circle.rigidMotion u a` acts

* by the linear isometry equivalence `TauCeti.Vortex.coefficientMotion u a` on the `L∞` classes
  of fields,
* by the continuous linear equivalence `TauCeti.Vortex.variationMotion u a` on `H¹(ℂ)⁴`, and
* by the linear isometry equivalence `TauCeti.Vortex.targetMotion u a` on `L²(ℂ; ℝ⁴)`, the
  target, and by `TauCeti.Vortex.fieldMotion u a` on `L²(ℂ; ℝ⁴)`, the `L²` values of variations,

each composing with the motion and rotating the values by `fieldRotation u` or `targetRotation u`
(`TauCeti.Vortex.coeFn_coefficientMotion`, `TauCeti.Vortex.value_variationMotion_ae`,
`TauCeti.Vortex.coeFn_targetMotion`, `TauCeti.Vortex.coeFn_fieldMotion`); the weak gradients of a
moved variation are rotated by `u⁻¹` as well (`TauCeti.Vortex.gradient_variationMotion_ae`).
Taking `L²` values intertwines the motions of variations and of fields
(`TauCeti.Vortex.sobolevFieldValues_variationMotion`), so the motion of variations preserves the
`L²` pairing. The isometries of `L∞` and `L²` are instances of the rigid motion
`MeasureTheory.Lp.rigidMotionₗᵢ` of `Lᵖ`. Each action is trivial at the identity, composes as
the motions do, and has as inverse the motion by the inverse isometry `z ↦ u⁻¹ z - u⁻¹ a`.

The realization at the moved coefficient is the conjugate of the realization at `c`:
`L_{g·c} (g·y) = g·(L_c y)`
(`TauCeti.Vortex.sobolevGaugeFixedOperator_coefficientMotion_apply`). Consequently the kernel at
the moved coefficient is the moved kernel, and surjectivity, the Fredholm property and the index
are unchanged. The moved class of a field `x` is the class of `rotateField u (translateField a x)`
(`TauCeti.Vortex.coeFn_coefficientMotion_of_ae_eq`), so these laws transport the Fredholm theory
of the realization at a vortex to all of its translates and rotations.

The same holds for the operators that split the realization along the `L²` pairing. A projection
`π` of `H¹(ℂ)⁴` onto the kernel of `L_c` along the `L²`-orthogonal complement of the kernel, and a
right inverse `Q` of `L_c` with values `L²`-orthogonal to the kernel, move with the coefficient:
those at the moved coefficient are the conjugates `π' (g·y) = g·(π y)` and `Q' (g·f) = g·(Q f)`
(`TauCeti.Vortex.apply_variationMotion_eq_variationMotion_apply_of_ker_projection`,
`TauCeti.Vortex.apply_targetMotion_eq_variationMotion_apply_of_rightInverse`). For `u = 1` and
`a = 0` this is their uniqueness. No linearity of `π` or `Q` is assumed. Both laws are instances
of the equivariance of orthogonal kernel projections and right inverses
(`ContinuousLinearMap.apply_eq_of_ker_projection_conj`,
`ContinuousLinearMap.apply_eq_of_rightInverse_conj`). For the canonical choices
`ContinuousLinearMap.orthogonalKerProjection` and `ContinuousLinearMap.orthogonalRightInverse`
the laws are identities of operators, with no Fredholm hypothesis
(`TauCeti.Vortex.orthogonalKerProjection_sobolevGaugeFixedOperator_coefficientMotion`,
`TauCeti.Vortex.orthogonalRightInverse_sobolevGaugeFixedOperator_coefficientMotion`).

Before the realization, the gauge-fixed kernel itself moves with the plane: translating or
rotating a smooth `L²` kernel element of `L_x` gives a kernel element at the moved field
(`TauCeti.Vortex.translateField_mem_gaugeFixedKernel`,
`TauCeti.Vortex.rotateField_mem_gaugeFixedKernel`).

**Changes of the line frame.** A constant gauge `c` on the unit circle acts on fields by the gauge
frame `gaugeFrame c` at every point, fixing the connection coordinates and rotating the section
coordinates by `c`. It acts on the `L∞` coefficients and on the `L²` targets by the pointwise
isometry `(gaugeFrame c).compLpₗᵢ`, and on `H¹(ℂ)⁴` by `TauCeti.Vortex.variationFrame c`. The
realization is covariant, `L_{c·a} (c·y) = c·(L_a y)`
(`TauCeti.Vortex.sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame_apply`), so the orthogonal kernel
projections and right inverses at the coefficient in the changed frame are the conjugates of those
at `a` (`TauCeti.Vortex.orthogonalKerProjection_sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame`,
`TauCeti.Vortex.orthogonalRightInverse_sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame`). The
constant gauge `u⁻ᵐ` restoring the end framing after a rotation is such a change of frame.

## Main definitions

* `TauCeti.Vortex.coefficientMotion`, `TauCeti.Vortex.variationMotion`,
  `TauCeti.Vortex.targetMotion`, `TauCeti.Vortex.fieldMotion`: the motion `z ↦ u z + a` on
  coefficients, variations, targets and the `L²` values of variations.
* `TauCeti.Vortex.variationFrame`: the change of line frame on variations.

## Main results

* `TauCeti.Vortex.coefficientMotion_coefficientMotion`,
  `TauCeti.Vortex.variationMotion_variationMotion`, `TauCeti.Vortex.targetMotion_targetMotion`,
  `TauCeti.Vortex.fieldMotion_fieldMotion` and the `_one_zero` and `_symm` lemmas: the group laws
  of the four actions.
* `TauCeti.Vortex.sobolevGaugeFixedOperator_coefficientMotion_apply`,
  `TauCeti.Vortex.sobolevGaugeFixedOperator_coefficientMotion`: the intertwining law.
* `TauCeti.Vortex.ker_sobolevGaugeFixedOperator_coefficientMotion`,
  `TauCeti.Vortex.sobolevGaugeFixedOperator_coefficientMotion_surjective_iff`,
  `TauCeti.Vortex.isFredholm_sobolevGaugeFixedOperator_coefficientMotion_iff`,
  `TauCeti.Vortex.index_sobolevGaugeFixedOperator_coefficientMotion`,
  `TauCeti.Vortex.finrank_ker_sobolevGaugeFixedOperator_coefficientMotion`: its consequences.
* `TauCeti.Vortex.sobolevFieldValues_variationMotion`,
  `TauCeti.Vortex.inner_sobolevFieldValues_variationMotion`: the motions preserve the `L²` pairing
  of variations.
* `TauCeti.Vortex.apply_variationMotion_eq_variationMotion_apply_of_ker_projection`,
  `TauCeti.Vortex.apply_targetMotion_eq_variationMotion_apply_of_rightInverse`: the rigid-motion
  laws of the `L²`-orthogonal kernel projections and right inverses.
* `TauCeti.Vortex.orthogonalKerProjection_sobolevGaugeFixedOperator_coefficientMotion`,
  `TauCeti.Vortex.orthogonalRightInverse_sobolevGaugeFixedOperator_coefficientMotion`: the same
  laws as identities of the canonical operators.
* `TauCeti.Vortex.sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame_apply`,
  `TauCeti.Vortex.orthogonalKerProjection_sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame`,
  `TauCeti.Vortex.orthogonalRightInverse_sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame`: the
  line-frame laws of the realization, its kernel projections and its right inverses.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory TopologicalSpace
open scoped ENNReal ComplexConjugate InnerProductSpace

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

private theorem measurePreserving_top (g : ℂ ≃ᵃⁱ[ℝ] ℂ) : MeasurePreserving g μ⊤ μ⊤ := by
  simpa using g.measurePreserving

/-- Precomposition of the four coordinates with an affine isometry `g` followed by the pointwise
isometry `R`, on `H¹(ℂ)⁴`. -/
private def w1pMotion (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (g : ℂ ≃ᵃⁱ[ℝ] ℂ) :
    (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :=
  ContinuousLinearMap.pi fun i ↦ ∑ k, R (EuclideanSpace.single k 1) i •
    (W1p.compAffineIsometryEquivL g rfl).comp (ContinuousLinearMap.proj k)

private theorem w1pMotion_apply (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (g : ℂ ≃ᵃⁱ[ℝ] ℂ) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) (i : Fin 4) :
    w1pMotion R g y i =
      ∑ k, R (EuclideanSpace.single k 1) i • W1p.compAffineIsometryEquivL g rfl (y k) := by
  simp [w1pMotion]

private theorem value_w1pMotion_ae (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (g : ℂ ≃ᵃⁱ[ℝ] ℂ) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ∀ᵐ z ∂μ⊤, (WithLp.toLp 2 fun i ↦ W1p.value (w1pMotion R g y i) z :
      EuclideanSpace ℝ (Fin 4)) = R (WithLp.toLp 2 fun k ↦ W1p.value (y k) (g z)) := by
  -- The coordinates of `R v` in terms of the images of the standard basis.
  have hR (v : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
      R v i = ∑ k, R (EuclideanSpace.single k 1) i * v k := by
    have hv : v = ∑ k, v k • EuclideanSpace.single k (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hv]
    simp [mul_comm]
  have hs (i : Fin 4) := W1p.value_finsetSum_ae (mu := volume) (Omega := ⊤) (p := 2) Finset.univ
    fun k ↦ R (EuclideanSpace.single k 1) i • W1p.compAffineIsometryEquivL g rfl (y k)
  have hc (i k : Fin 4) := W1p.value_smul_ae (R (EuclideanSpace.single k 1) i)
    (W1p.compAffineIsometryEquivL g (U := ⊤) (V := ⊤) (p := 2) rfl (y k))
  filter_upwards [ae_all_iff.2 hs, ae_all_iff.2 fun i ↦ ae_all_iff.2 (hc i),
    ae_all_iff.2 fun k ↦ W1p.value_compAffineIsometryEquivL_ae g rfl (y k)] with z h₁ h₂ h₃
  ext i
  rw [hR, PiLp.toLp_apply, w1pMotion_apply, h₁ i]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h₂ i k, Pi.smul_apply, h₃ k, smul_eq_mul]

private theorem gradient_w1pMotion_ae
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (g : ℂ ≃ᵃⁱ[ℝ] ℂ) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ∀ᵐ z ∂μ⊤, ∀ i, W1p.gradient (w1pMotion R g y i) z =
      ∑ k, R (EuclideanSpace.single k 1) i •
        g.linearIsometryEquiv.symm (W1p.gradient (y k) (g z)) := by
  have hs (i : Fin 4) := Lp.coeFn_fun_finsetSum (μ := μ⊤) Finset.univ fun k ↦
    R (EuclideanSpace.single k 1) i •
      W1p.gradient (W1p.compAffineIsometryEquivL g (U := ⊤) (V := ⊤) (p := 2) rfl (y k))
  have hc (i k : Fin 4) := Lp.coeFn_smul (R (EuclideanSpace.single k 1) i)
    (W1p.gradient (W1p.compAffineIsometryEquivL g (U := ⊤) (V := ⊤) (p := 2) rfl (y k)))
  filter_upwards [ae_all_iff.2 hs, ae_all_iff.2 fun i ↦ ae_all_iff.2 (hc i),
    ae_all_iff.2 fun k ↦ W1p.gradient_compAffineIsometryEquivL_ae g rfl (y k)] with z h₁ h₂ h₃ i
  rw [w1pMotion_apply, map_sum]
  simp only [map_smul]
  rw [h₁ i]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h₂ i k, Pi.smul_apply, h₃ k]

private theorem w1pMotion_refl (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    w1pMotion (.refl ℝ _) (.refl ℝ ℂ) y = y := by
  funext i
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_w1pMotion_ae (.refl ℝ _) (.refl ℝ ℂ) y] with z hz
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v i) hz

/-- Successive motions compose. -/
private theorem w1pMotion_w1pMotion
    (R R' : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (g g' : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    w1pMotion R g (w1pMotion R' g' y) = w1pMotion (R'.trans R) (g.trans g') y := by
  funext i
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_w1pMotion_ae R g (w1pMotion R' g' y),
    (measurePreserving_top g).quasiMeasurePreserving.ae (value_w1pMotion_ae R' g' y),
    value_w1pMotion_ae (R'.trans R) (g.trans g') y] with z h₁ h₂ h₃
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v i)
    (h₁.trans ((congrArg R h₂).trans h₃.symm))

private theorem w1pMotion_symm_w1pMotion
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (g : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    w1pMotion R.symm g.symm (w1pMotion R g y) = y := by
  rw [w1pMotion_w1pMotion, LinearIsometryEquiv.self_trans_symm,
    AffineIsometryEquiv.symm_trans_self, w1pMotion_refl]

private theorem w1pMotion_w1pMotion_symm
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (g : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    w1pMotion R g (w1pMotion R.symm g.symm y) = y := by
  rw [w1pMotion_w1pMotion, LinearIsometryEquiv.symm_trans_self,
    AffineIsometryEquiv.self_trans_symm, w1pMotion_refl]

/-- `w1pMotion R g` as a continuous linear equivalence. -/
private def w1pMotionEquiv (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (g : ℂ ≃ᵃⁱ[ℝ] ℂ) :
    (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) ≃L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :=
  .ofContinuousLinearMap (w1pMotion R g) (w1pMotion R.symm g.symm)
    (ContinuousLinearMap.ext (w1pMotion_w1pMotion_symm R g))
    (ContinuousLinearMap.ext (w1pMotion_symm_w1pMotion R g))

private theorem w1pMotionEquiv_apply
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (g : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) : w1pMotionEquiv R g y = w1pMotion R g y := (rfl)

/-! ### The gauge-fixed kernel under rigid motions -/

section Kernel

variable {x y : ℂ → EuclideanSpace ℝ (Fin 4)}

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

/-! ### The rigid motions of the plane on the Sobolev realization -/

/-- **The rigid motion `z ↦ u z + a` on the `L∞` classes of fields.** It sends the class of a
field `x` to the class of `rotateField u (translateField a x)`, the pullback of `x` by the motion
(`coeFn_coefficientMotion`). These are the coefficients of `sobolevGaugeFixedOperator`. -/
def coefficientMotion (u : Circle) (a : ℂ) :
    Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤ ≃ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤ :=
  Lp.rigidMotionₗᵢ μ⊤ ∞ (fieldRotation u) (u.rigidMotion a)

/-- **The rigid motion `z ↦ u z + a` on the `L²` targets of `sobolevGaugeFixedOperator`.** It
sends the class of `η` to the class of `rotateTarget u (translateField a η)`
(`coeFn_targetMotion`). -/
def targetMotion (u : Circle) (a : ℂ) :
    Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ ≃ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ :=
  Lp.rigidMotionₗᵢ μ⊤ 2 (targetRotation u) (u.rigidMotion a)

/-- **The rigid motion `z ↦ u z + a` on the `L²` classes of fields.** It sends the class of `v`
to the class of `rotateField u (translateField a v)` (`coeFn_fieldMotion`). It is the motion of
the `L²` values of `H¹` variations (`sobolevFieldValues_variationMotion`), whose `L²` pairing
defines the orthogonal complement of the kernel of `sobolevGaugeFixedOperator`. -/
def fieldMotion (u : Circle) (a : ℂ) :
    Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ ≃ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ :=
  Lp.rigidMotionₗᵢ μ⊤ 2 (fieldRotation u) (u.rigidMotion a)

/-- **The rigid motion `z ↦ u z + a` on `H¹` variations.** It acts on the four coordinates in
`H¹(ℂ) = W^{1,2}(ℂ)` as `rotateField u ∘ translateField a` acts on their values
(`value_variationMotion_ae`): each coordinate is composed with the motion, and the connection
coordinates are mixed by `fieldRotation u`. -/
def variationMotion (u : Circle) (a : ℂ) :
    (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) ≃L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :=
  w1pMotionEquiv (fieldRotation u) (u.rigidMotion a)

/-- The coefficient moved by `z ↦ u z + a` is the rotated translate of the coefficient. -/
theorem coeFn_coefficientMotion (u : Circle) (a : ℂ) (c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    ⇑(coefficientMotion u a c) =ᵐ[μ⊤] rotateField u (translateField a c) := by
  filter_upwards [Lp.coeFn_rigidMotionₗᵢ (fieldRotation u) (u.rigidMotion a) c] with z hz
  rw [coefficientMotion, hz, rotateField_apply_eq_fieldRotation, translateField_apply,
    Circle.rigidMotion_apply]

/-- If the coefficient `c` is the class of a field `x`, the moved coefficient is the class of
`rotateField u (translateField a x)`. -/
theorem coeFn_coefficientMotion_of_ae_eq {c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hcx : c =ᵐ[μ⊤] x) (u : Circle) (a : ℂ) :
    ⇑(coefficientMotion u a c) =ᵐ[μ⊤] rotateField u (translateField a x) := by
  filter_upwards [coeFn_coefficientMotion u a c,
    (measurePreserving_top (u.rigidMotion a)).quasiMeasurePreserving.ae hcx] with z h₁ h₂
  rw [h₁, rotateField_apply_eq_fieldRotation, rotateField_apply_eq_fieldRotation,
    translateField_apply, translateField_apply, ← Circle.rigidMotion_apply, h₂]

/-- The target moved by `z ↦ u z + a` is the rotated translate of the target. -/
theorem coeFn_targetMotion (u : Circle) (a : ℂ) (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    ⇑(targetMotion u a f) =ᵐ[μ⊤] rotateTarget u (translateField a f) := by
  filter_upwards [Lp.coeFn_rigidMotionₗᵢ (targetRotation u) (u.rigidMotion a) f] with z hz
  rw [targetMotion, hz, rotateTarget_apply_eq_targetRotation, translateField_apply,
    Circle.rigidMotion_apply]

/-- The field moved by `z ↦ u z + a` is the rotated translate of the field. -/
theorem coeFn_fieldMotion (u : Circle) (a : ℂ) (v : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    ⇑(fieldMotion u a v) =ᵐ[μ⊤] rotateField u (translateField a v) := by
  filter_upwards [Lp.coeFn_rigidMotionₗᵢ (fieldRotation u) (u.rigidMotion a) v] with z hz
  rw [fieldMotion, hz, rotateField_apply_eq_fieldRotation, translateField_apply,
    Circle.rigidMotion_apply]

/-- The values of a variation moved by `z ↦ u z + a` are the rotated translates of its values. -/
theorem value_variationMotion_ae (u : Circle) (a : ℂ) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ∀ᵐ z ∂μ⊤, (WithLp.toLp 2 fun j ↦ W1p.value (variationMotion u a y j) z :
      EuclideanSpace ℝ (Fin 4)) =
        rotateField u (translateField a fun w ↦ WithLp.toLp 2 fun j ↦ W1p.value (y j) w) z := by
  filter_upwards [value_w1pMotion_ae (fieldRotation u) (u.rigidMotion a) y] with z hz
  rw [variationMotion, w1pMotionEquiv_apply, hz, rotateField_apply_eq_fieldRotation,
    translateField_apply, Circle.rigidMotion_apply]

/-- The weak gradients of a variation moved by `z ↦ u z + a`: the gradients of the coordinates
are taken at `u z + a` and multiplied by `u⁻¹ = conj u`, and the coordinates are mixed by
`fieldRotation u`. -/
theorem gradient_variationMotion_ae (u : Circle) (a : ℂ)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ∀ᵐ z ∂μ⊤, ∀ i, W1p.gradient (variationMotion u a y i) z =
      ∑ k, fieldRotation u (EuclideanSpace.single k 1) i •
        (conj (u : ℂ) * W1p.gradient (y k) ((u : ℂ) * z + a)) := by
  filter_upwards [gradient_w1pMotion_ae (fieldRotation u) (u.rigidMotion a) y] with z hz i
  rw [variationMotion, w1pMotionEquiv_apply, hz i]
  simp only [Circle.linearIsometryEquiv_rigidMotion_symm_apply, Circle.rigidMotion_apply]

@[simp]
theorem coefficientMotion_one_zero : coefficientMotion 1 0 = LinearIsometryEquiv.refl ℝ _ :=
  by rw [coefficientMotion, fieldRotation_one, Circle.rigidMotion_one_zero,
    Lp.rigidMotionₗᵢ_refl]

@[simp]
theorem targetMotion_one_zero : targetMotion 1 0 = LinearIsometryEquiv.refl ℝ _ :=
  by rw [targetMotion, targetRotation_one, Circle.rigidMotion_one_zero, Lp.rigidMotionₗᵢ_refl]

@[simp]
theorem fieldMotion_one_zero : fieldMotion 1 0 = LinearIsometryEquiv.refl ℝ _ :=
  by rw [fieldMotion, fieldRotation_one, Circle.rigidMotion_one_zero, Lp.rigidMotionₗᵢ_refl]

@[simp]
theorem variationMotion_one_zero : variationMotion 1 0 = ContinuousLinearEquiv.refl ℝ _ :=
  ContinuousLinearEquiv.ext <| funext fun y ↦ by
    rw [variationMotion, w1pMotionEquiv_apply, fieldRotation_one, Circle.rigidMotion_one_zero,
      w1pMotion_refl, ContinuousLinearEquiv.refl_apply]

/-- Moving by `z ↦ v z + b` and then by `z ↦ u z + a` is moving by the composite
`z ↦ v (u z + a) + b`. Not a simp lemma: the type of the classes mentions the measure
`volume.restrict ↑⊤`, which simp rewrites to `volume.restrict Set.univ`. -/
theorem coefficientMotion_coefficientMotion (u v : Circle) (a b : ℂ)
    (c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    coefficientMotion u a (coefficientMotion v b c) = coefficientMotion (u * v) (v * a + b) c := by
  rw [coefficientMotion, coefficientMotion, coefficientMotion, ← LinearIsometryEquiv.trans_apply,
    Lp.rigidMotionₗᵢ_trans_rigidMotionₗᵢ, Circle.rigidMotion_trans_rigidMotion,
    fieldRotation_trans_fieldRotation]

/-- Moving by `z ↦ v z + b` and then by `z ↦ u z + a` is moving by the composite
`z ↦ v (u z + a) + b`. Not a simp lemma: the type of the classes mentions the measure
`volume.restrict ↑⊤`, which simp rewrites to `volume.restrict Set.univ`. -/
theorem targetMotion_targetMotion (u v : Circle) (a b : ℂ)
    (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    targetMotion u a (targetMotion v b f) = targetMotion (u * v) (v * a + b) f := by
  rw [targetMotion, targetMotion, targetMotion, ← LinearIsometryEquiv.trans_apply,
    Lp.rigidMotionₗᵢ_trans_rigidMotionₗᵢ, Circle.rigidMotion_trans_rigidMotion,
    targetRotation_trans_targetRotation]

/-- Moving by `z ↦ v z + b` and then by `z ↦ u z + a` is moving by the composite
`z ↦ v (u z + a) + b`. Not a simp lemma: the type of the classes mentions the measure
`volume.restrict ↑⊤`, which simp rewrites to `volume.restrict Set.univ`. -/
theorem fieldMotion_fieldMotion (u v : Circle) (a b : ℂ)
    (w : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    fieldMotion u a (fieldMotion v b w) = fieldMotion (u * v) (v * a + b) w := by
  rw [fieldMotion, fieldMotion, fieldMotion, ← LinearIsometryEquiv.trans_apply,
    Lp.rigidMotionₗᵢ_trans_rigidMotionₗᵢ, Circle.rigidMotion_trans_rigidMotion,
    fieldRotation_trans_fieldRotation]

/-- Moving by `z ↦ v z + b` and then by `z ↦ u z + a` is moving by the composite
`z ↦ v (u z + a) + b`. -/
@[simp]
theorem variationMotion_variationMotion (u v : Circle) (a b : ℂ)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    variationMotion u a (variationMotion v b y) = variationMotion (u * v) (v * a + b) y := by
  rw [variationMotion, variationMotion, variationMotion, w1pMotionEquiv_apply,
    w1pMotionEquiv_apply, w1pMotionEquiv_apply, w1pMotion_w1pMotion,
    Circle.rigidMotion_trans_rigidMotion, fieldRotation_trans_fieldRotation]

private theorem w1pMotionEquiv_symm
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (g : ℂ ≃ᵃⁱ[ℝ] ℂ) :
    (w1pMotionEquiv R g).symm = w1pMotionEquiv R.symm g.symm := by
  refine ContinuousLinearEquiv.ext (funext fun y ↦ ?_)
  rw [w1pMotionEquiv_apply, w1pMotionEquiv, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap]

/-- The inverse of the motion `z ↦ u z + a` on coefficients is the motion by the inverse
isometry `z ↦ u⁻¹ z - u⁻¹ a`. -/
@[simp]
theorem coefficientMotion_symm (u : Circle) (a : ℂ) :
    (coefficientMotion u a).symm = coefficientMotion u⁻¹ (-((u : ℂ)⁻¹ * a)) := by
  rw [coefficientMotion, coefficientMotion, Lp.rigidMotionₗᵢ_symm, fieldRotation_symm,
    Circle.rigidMotion_symm]

/-- The inverse of the motion `z ↦ u z + a` on targets is the motion by the inverse isometry
`z ↦ u⁻¹ z - u⁻¹ a`. -/
@[simp]
theorem targetMotion_symm (u : Circle) (a : ℂ) :
    (targetMotion u a).symm = targetMotion u⁻¹ (-((u : ℂ)⁻¹ * a)) := by
  rw [targetMotion, targetMotion, Lp.rigidMotionₗᵢ_symm, targetRotation_symm,
    Circle.rigidMotion_symm]

/-- The inverse of the motion `z ↦ u z + a` on fields is the motion by the inverse isometry
`z ↦ u⁻¹ z - u⁻¹ a`. -/
@[simp]
theorem fieldMotion_symm (u : Circle) (a : ℂ) :
    (fieldMotion u a).symm = fieldMotion u⁻¹ (-((u : ℂ)⁻¹ * a)) := by
  rw [fieldMotion, fieldMotion, Lp.rigidMotionₗᵢ_symm, fieldRotation_symm,
    Circle.rigidMotion_symm]

/-- The inverse of the motion `z ↦ u z + a` on variations is the motion by the inverse isometry
`z ↦ u⁻¹ z - u⁻¹ a`. -/
@[simp]
theorem variationMotion_symm (u : Circle) (a : ℂ) :
    (variationMotion u a).symm = variationMotion u⁻¹ (-((u : ℂ)⁻¹ * a)) := by
  rw [variationMotion, variationMotion, w1pMotionEquiv_symm, fieldRotation_symm,
    Circle.rigidMotion_symm]

/-- **Rigid motions intertwine the `H¹` realization of `L_x`.** Moving the coefficient and the
variation by `z ↦ u z + a` moves the image: `L_{g·c} (g·y) = g·(L_c y)`, where the motion acts on
coefficients by `coefficientMotion`, on variations by `variationMotion` and on targets by
`targetMotion`. -/
theorem sobolevGaugeFixedOperator_coefficientMotion_apply (u : Circle) (a : ℂ)
    (c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    sobolevGaugeFixedOperator (coefficientMotion u a c) (variationMotion u a y) =
      targetMotion u a (sobolevGaugeFixedOperator c y) := by
  refine Lp.ext ?_
  rw [coefficientMotion, variationMotion, targetMotion, w1pMotionEquiv_apply]
  filter_upwards [sobolevGaugeFixedOperator_apply_ae
      (Lp.rigidMotionₗᵢ μ⊤ ∞ (fieldRotation u) (u.rigidMotion a) c)
      (w1pMotion (fieldRotation u) (u.rigidMotion a) y),
    Lp.coeFn_rigidMotionₗᵢ (fieldRotation u) (u.rigidMotion a) c,
    Lp.coeFn_rigidMotionₗᵢ (targetRotation u) (u.rigidMotion a) (sobolevGaugeFixedOperator c y),
    (measurePreserving_top (u.rigidMotion a)).quasiMeasurePreserving.ae
      (sobolevGaugeFixedOperator_apply_ae c y),
    value_w1pMotion_ae (fieldRotation u) (u.rigidMotion a) y,
    gradient_w1pMotion_ae (fieldRotation u) (u.rigidMotion a) y] with z h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, map_add, ← gaugeFixedZerothOrder_fieldRotation]
  refine congrArg (· + _) ((congrArg gaugeFixedFirstOrder (funext fun i ↦ ?_)).trans
    (gaugeFixedFirstOrder_fieldRotation u fun k ↦ W1p.gradient (y k) (u.rigidMotion a z)))
  rw [h₆ i]
  simp only [Circle.linearIsometryEquiv_rigidMotion_symm_apply]

/-- **Rigid motions conjugate the `H¹` realization of `L_x`.** The realization at the coefficient
moved by `z ↦ u z + a` is the realization at `c` conjugated by the motions of variations and
targets. -/
theorem sobolevGaugeFixedOperator_coefficientMotion (u : Circle) (a : ℂ)
    (c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    sobolevGaugeFixedOperator (coefficientMotion u a c) =
      (((targetMotion u a).toContinuousLinearEquiv :
          Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ →L[ℝ] _).comp
        (sobolevGaugeFixedOperator c)).comp
          ((variationMotion u a).symm : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] _) := by
  ext1 y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← sobolevGaugeFixedOperator_coefficientMotion_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The kernel of the realization at a moved coefficient is the moved kernel. -/
theorem ker_sobolevGaugeFixedOperator_coefficientMotion (u : Circle) (a : ℂ)
    (c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    (sobolevGaugeFixedOperator (coefficientMotion u a c)).ker =
      (sobolevGaugeFixedOperator c).ker.map ((variationMotion u a :
        (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) :
          (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →ₗ[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2)) := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_ker, sobolevGaugeFixedOperator_coefficientMotion,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.map_eq_zero_iff]
  refine ⟨fun h ↦ ⟨(variationMotion u a).symm y, h, (variationMotion u a).apply_symm_apply y⟩, ?_⟩
  rintro ⟨y₀, hy₀, rfl⟩
  rwa [ContinuousLinearEquiv.symm_apply_apply]

/-- The realization at a moved coefficient is onto exactly when the realization at `c` is. -/
theorem sobolevGaugeFixedOperator_coefficientMotion_surjective_iff (u : Circle) (a : ℂ)
    (c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    Function.Surjective (sobolevGaugeFixedOperator (coefficientMotion u a c)) ↔
      Function.Surjective (sobolevGaugeFixedOperator c) := by
  rw [sobolevGaugeFixedOperator_coefficientMotion]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    EquivLike.comp_surjective, EquivLike.surjective_comp]

/-- The realization at a moved coefficient is Fredholm exactly when the realization at `c` is. -/
theorem isFredholm_sobolevGaugeFixedOperator_coefficientMotion_iff (u : Circle) (a : ℂ)
    (c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    (sobolevGaugeFixedOperator (coefficientMotion u a c)).IsFredholm ↔
      (sobolevGaugeFixedOperator c).IsFredholm := by
  rw [sobolevGaugeFixedOperator_coefficientMotion]
  simp

/-- Rigid motions preserve the index of the realization. -/
theorem index_sobolevGaugeFixedOperator_coefficientMotion (u : Circle) (a : ℂ)
    (c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    (sobolevGaugeFixedOperator (coefficientMotion u a c)).index =
      (sobolevGaugeFixedOperator c).index := by
  rw [sobolevGaugeFixedOperator_coefficientMotion]
  simp

/-! ### Kernel projections and right inverses -/

/-- **Rigid motions intertwine the `L²` values of variations.** The `L²` class of the values of
a variation moved by `z ↦ u z + a` is the moved `L²` class of its values. -/
theorem sobolevFieldValues_variationMotion (u : Circle) (a : ℂ)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    sobolevFieldValues (variationMotion u a y) = fieldMotion u a (sobolevFieldValues y) := by
  refine Lp.ext ?_
  filter_upwards [sobolevFieldValues_ae_eq (variationMotion u a y), value_variationMotion_ae u a y,
    coeFn_fieldMotion u a (sobolevFieldValues y),
    (measurePreserving_top (u.rigidMotion a)).quasiMeasurePreserving.ae
      (sobolevFieldValues_ae_eq y)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, rotateField_apply_eq_fieldRotation, rotateField_apply_eq_fieldRotation,
    translateField_apply, translateField_apply, ← Circle.rigidMotion_apply, h₄]

/-- **Rigid motions preserve the `L²` pairing of variations**, through which the orthogonal
complement of the kernel of `sobolevGaugeFixedOperator` is taken. -/
theorem inner_sobolevFieldValues_variationMotion (u : Circle) (a : ℂ)
    (y y' : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ⟪sobolevFieldValues (variationMotion u a y), sobolevFieldValues (variationMotion u a y')⟫_ℝ =
      ⟪sobolevFieldValues y, sobolevFieldValues y'⟫_ℝ := by
  rw [sobolevFieldValues_variationMotion, sobolevFieldValues_variationMotion,
    LinearIsometryEquiv.inner_map_map]

/-- A moved variation lies in the kernel of the realization at the moved coefficient exactly when
the variation lies in the kernel of the realization at `c`. -/
theorem variationMotion_mem_ker_sobolevGaugeFixedOperator_coefficientMotion_iff (u : Circle)
    (a : ℂ) (c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    variationMotion u a y ∈ (sobolevGaugeFixedOperator (coefficientMotion u a c)).ker ↔
      y ∈ (sobolevGaugeFixedOperator c).ker := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sobolevGaugeFixedOperator_coefficientMotion_apply, LinearIsometryEquiv.map_eq_zero_iff]

/-- Rigid motions preserve the dimension of the kernel of the realization. -/
theorem finrank_ker_sobolevGaugeFixedOperator_coefficientMotion (u : Circle) (a : ℂ)
    (c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    Module.finrank ℝ (sobolevGaugeFixedOperator (coefficientMotion u a c)).ker =
      Module.finrank ℝ (sobolevGaugeFixedOperator c).ker := by
  rw [ker_sobolevGaugeFixedOperator_coefficientMotion]
  exact LinearEquiv.finrank_map_eq (variationMotion u a).toLinearEquiv _

/-- **The rigid-motion law of the `L²`-orthogonal kernel projections.** Let `π` be the projection
of `H¹(ℂ)⁴` onto the kernel of the realization `L_c` along the `L²`-orthogonal complement of that
kernel, and `π'` the same projection for the realization at the coefficient moved by
`z ↦ u z + a`. Then `π'` is `π` conjugated by the motion of variations: `π' (g·y) = g·(π y)`. -/
theorem apply_variationMotion_eq_variationMotion_apply_of_ker_projection (u : Circle) (a : ℂ)
    {c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}
    {π π' : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) → Fin 4 → W1p (volume : Measure ℂ) ⊤ 2}
    (hπ : ∀ y, π y ∈ (sobolevGaugeFixedOperator c).ker)
    (hπo : ∀ y, ∀ k ∈ (sobolevGaugeFixedOperator c).ker,
      ⟪sobolevFieldValues (y - π y), sobolevFieldValues k⟫_ℝ = 0)
    (hπ' : ∀ y, π' y ∈ (sobolevGaugeFixedOperator (coefficientMotion u a c)).ker)
    (hπ'o : ∀ y, ∀ k ∈ (sobolevGaugeFixedOperator (coefficientMotion u a c)).ker,
      ⟪sobolevFieldValues (y - π' y), sobolevFieldValues k⟫_ℝ = 0)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    π' (variationMotion u a y) = variationMotion u a (π y) :=
  ContinuousLinearMap.apply_eq_of_ker_projection_conj sobolevFieldValues_injective
    (variationMotion u a).toLinearEquiv
    (variationMotion_mem_ker_sobolevGaugeFixedOperator_coefficientMotion_iff u a c)
    (inner_sobolevFieldValues_variationMotion u a) hπ hπo hπ' hπ'o y

/-- **The rigid-motion law of the `L²`-orthogonal right inverses.** Let `Q` be a right inverse of
the realization `L_c` whose values are `L²`-orthogonal to its kernel, and `Q'` such a right
inverse of the realization at the coefficient moved by `z ↦ u z + a`. Then `Q'` is `Q`
conjugated by the motions of targets and variations: `Q' (g·f) = g·(Q f)`. -/
theorem apply_targetMotion_eq_variationMotion_apply_of_rightInverse (u : Circle) (a : ℂ)
    {c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}
    {Q Q' : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ → Fin 4 → W1p (volume : Measure ℂ) ⊤ 2}
    (hQ : ∀ f, sobolevGaugeFixedOperator c (Q f) = f)
    (hQo : ∀ f, ∀ k ∈ (sobolevGaugeFixedOperator c).ker,
      ⟪sobolevFieldValues (Q f), sobolevFieldValues k⟫_ℝ = 0)
    (hQ' : ∀ f, sobolevGaugeFixedOperator (coefficientMotion u a c) (Q' f) = f)
    (hQ'o : ∀ f, ∀ k ∈ (sobolevGaugeFixedOperator (coefficientMotion u a c)).ker,
      ⟪sobolevFieldValues (Q' f), sobolevFieldValues k⟫_ℝ = 0)
    (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) :
    Q' (targetMotion u a f) = variationMotion u a (Q f) :=
  ContinuousLinearMap.apply_eq_of_rightInverse_conj sobolevFieldValues_injective
    (variationMotion u a).toLinearEquiv (targetMotion u a)
    (sobolevGaugeFixedOperator_coefficientMotion_apply u a c)
    (variationMotion_mem_ker_sobolevGaugeFixedOperator_coefficientMotion_iff u a c)
    (inner_sobolevFieldValues_variationMotion u a) hQ hQo hQ' hQ'o f

/-- **Rigid motions conjugate the orthogonal kernel projections.** The projection of `H¹(ℂ)⁴`
onto the kernel of the realization at the coefficient moved by `z ↦ u z + a`, along the
`L²`-orthogonal complement of the kernel, is the projection at `c` conjugated by the motion of
variations. No Fredholm property of the realization is assumed. -/
theorem orthogonalKerProjection_sobolevGaugeFixedOperator_coefficientMotion (u : Circle) (a : ℂ)
    (c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    ContinuousLinearMap.orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator (coefficientMotion u a c)) =
      (variationMotion u a : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] _) ∘L
        ContinuousLinearMap.orthogonalKerProjection sobolevFieldValues
          (sobolevGaugeFixedOperator c) ∘L
        ((variationMotion u a).symm : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] _) :=
  ContinuousLinearMap.orthogonalKerProjection_conj (variationMotion u a)
    (variationMotion_mem_ker_sobolevGaugeFixedOperator_coefficientMotion_iff u a c)
    (inner_sobolevFieldValues_variationMotion u a) sobolevFieldValues_injective

/-- **Rigid motions conjugate the orthogonal right inverses.** The right inverse of the
realization at the coefficient moved by `z ↦ u z + a` with values `L²`-orthogonal to its kernel
is the right inverse at `c` conjugated by the motions of targets and variations. No Fredholm
property of the realization is assumed. -/
theorem orthogonalRightInverse_sobolevGaugeFixedOperator_coefficientMotion (u : Circle) (a : ℂ)
    (c : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    ContinuousLinearMap.orthogonalRightInverse sobolevFieldValues
        (sobolevGaugeFixedOperator (coefficientMotion u a c)) =
      (variationMotion u a : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] _) ∘L
        ContinuousLinearMap.orthogonalRightInverse sobolevFieldValues
          (sobolevGaugeFixedOperator c) ∘L
        ((targetMotion u a).symm.toContinuousLinearEquiv :
          Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ →L[ℝ] _) :=
  ContinuousLinearMap.orthogonalRightInverse_conj (variationMotion u a)
    (targetMotion u a).toContinuousLinearEquiv
    (sobolevGaugeFixedOperator_coefficientMotion_apply u a c)
    (inner_sobolevFieldValues_variationMotion u a) sobolevFieldValues_injective

/-! ### Changes of the line frame -/

/-- **The change of line frame `c` on `H¹` variations.** A constant gauge `c` on the unit circle
acts on the four coordinates in `H¹(ℂ) = W^{1,2}(ℂ)` as the gauge frame `gaugeFrame c` acts on
their values (`value_variationFrame_ae`): the connection coordinates are fixed and the section
coordinates are rotated by `c`. -/
def variationFrame (c : Circle) :
    (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) ≃L[ℝ] (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :=
  w1pMotionEquiv (gaugeFrame c) (.refl ℝ ℂ)

/-- The values of a variation in the line frame changed by `c` are the values in the gauge frame
of `c`. -/
theorem value_variationFrame_ae (c : Circle) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ∀ᵐ z ∂μ⊤, (WithLp.toLp 2 fun j ↦ W1p.value (variationFrame c y j) z :
      EuclideanSpace ℝ (Fin 4)) = gaugeFrame c (WithLp.toLp 2 fun j ↦ W1p.value (y j) z) := by
  filter_upwards [value_w1pMotion_ae (gaugeFrame c) (.refl ℝ ℂ) y] with z hz
  rw [variationFrame, w1pMotionEquiv_apply, hz, AffineIsometryEquiv.coe_refl, id]

/-- The weak gradients of a variation in the line frame changed by `c`: the gradients of the
coordinates are mixed by the gauge frame of `c`. -/
theorem gradient_variationFrame_ae (c : Circle) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ∀ᵐ z ∂μ⊤, ∀ i, W1p.gradient (variationFrame c y i) z =
      ∑ k, gaugeFrame c (EuclideanSpace.single k 1) i • W1p.gradient (y k) z := by
  filter_upwards [gradient_w1pMotion_ae (gaugeFrame c) (.refl ℝ ℂ) y] with z hz i
  rw [variationFrame, w1pMotionEquiv_apply, hz i, ← AffineIsometryEquiv.linearIsometryEquiv_symm,
    AffineIsometryEquiv.symm_refl, AffineIsometryEquiv.linearIsometryEquiv_refl,
    LinearIsometryEquiv.coe_refl, AffineIsometryEquiv.coe_refl]
  simp only [id]

@[simp]
theorem variationFrame_one : variationFrame 1 = ContinuousLinearEquiv.refl ℝ _ :=
  ContinuousLinearEquiv.ext <| funext fun y ↦ by
    rw [variationFrame, w1pMotionEquiv_apply, gaugeFrame_one, w1pMotion_refl,
      ContinuousLinearEquiv.refl_apply]

/-- Changing the line frame by `d` and then by `c` is changing it by `c * d`. -/
@[simp]
theorem variationFrame_variationFrame (c d : Circle) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    variationFrame c (variationFrame d y) = variationFrame (c * d) y := by
  rw [variationFrame, variationFrame, variationFrame, w1pMotionEquiv_apply, w1pMotionEquiv_apply,
    w1pMotionEquiv_apply, w1pMotion_w1pMotion, gaugeFrame_mul, AffineIsometryEquiv.trans_refl]

/-- The inverse of the change of line frame by `c` is the change by `c⁻¹`. -/
@[simp]
theorem variationFrame_symm (c : Circle) : (variationFrame c).symm = variationFrame c⁻¹ := by
  rw [variationFrame, variationFrame, w1pMotionEquiv_symm, gaugeFrame_symm,
    AffineIsometryEquiv.symm_refl]

/-- **Changes of the line frame intertwine the `L²` values of variations.** -/
theorem sobolevFieldValues_variationFrame (c : Circle)
    (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    sobolevFieldValues (variationFrame c y) =
      (gaugeFrame c).compLpₗᵢ 2 μ⊤ (sobolevFieldValues y) := by
  refine Lp.ext ?_
  filter_upwards [sobolevFieldValues_ae_eq (variationFrame c y), value_variationFrame_ae c y,
    (gaugeFrame c).coeFn_compLpₗᵢ (sobolevFieldValues y), sobolevFieldValues_ae_eq y]
    with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

/-- **Changes of the line frame preserve the `L²` pairing of variations.** -/
theorem inner_sobolevFieldValues_variationFrame (c : Circle)
    (y y' : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    ⟪sobolevFieldValues (variationFrame c y), sobolevFieldValues (variationFrame c y')⟫_ℝ =
      ⟪sobolevFieldValues y, sobolevFieldValues y'⟫_ℝ := by
  rw [sobolevFieldValues_variationFrame, sobolevFieldValues_variationFrame,
    LinearIsometryEquiv.inner_map_map]

/-- **Changes of the line frame intertwine the `H¹` realization of `L_x`.** Changing the line
frame of the coefficient and of the variation by `c` changes the line frame of the image:
`L_{c·a} (c·y) = c·(L_a y)`, where `c` acts pointwise by the gauge frame on coefficients and
targets, and by `variationFrame` on variations. -/
theorem sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame_apply (c : Circle)
    (a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    sobolevGaugeFixedOperator ((gaugeFrame c).compLpₗᵢ ∞ μ⊤ a) (variationFrame c y) =
      (gaugeFrame c).compLpₗᵢ 2 μ⊤ (sobolevGaugeFixedOperator a y) := by
  refine Lp.ext ?_
  filter_upwards [sobolevGaugeFixedOperator_apply_ae ((gaugeFrame c).compLpₗᵢ ∞ μ⊤ a)
      (variationFrame c y), (gaugeFrame c).coeFn_compLpₗᵢ a,
    (gaugeFrame c).coeFn_compLpₗᵢ (sobolevGaugeFixedOperator a y),
    sobolevGaugeFixedOperator_apply_ae a y, value_variationFrame_ae c y,
    gradient_variationFrame_ae c y] with z h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, map_add, ← gaugeFixedZerothOrder_gaugeFrame,
    ← gaugeFixedFirstOrder_gaugeFrame, funext h₆]

/-- A variation in the line frame changed by `c` lies in the kernel of the realization at the
coefficient in the changed frame exactly when the variation lies in the kernel at `a`. -/
theorem variationFrame_mem_ker_sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame_iff (c : Circle)
    (a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    variationFrame c y ∈ (sobolevGaugeFixedOperator ((gaugeFrame c).compLpₗᵢ ∞ μ⊤ a)).ker ↔
      y ∈ (sobolevGaugeFixedOperator a).ker := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame_apply, LinearIsometryEquiv.map_eq_zero_iff]

/-- **Changes of the line frame conjugate the orthogonal kernel projections.** The projection
onto the kernel of the realization at the coefficient in the line frame changed by `c`, along the
`L²`-orthogonal complement of the kernel, is the projection at `a` conjugated by the change of
frame of variations. -/
theorem orthogonalKerProjection_sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame (c : Circle)
    (a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    ContinuousLinearMap.orthogonalKerProjection sobolevFieldValues
        (sobolevGaugeFixedOperator ((gaugeFrame c).compLpₗᵢ ∞ μ⊤ a)) =
      (variationFrame c : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] _) ∘L
        ContinuousLinearMap.orthogonalKerProjection sobolevFieldValues
          (sobolevGaugeFixedOperator a) ∘L
        ((variationFrame c).symm : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] _) :=
  ContinuousLinearMap.orthogonalKerProjection_conj (variationFrame c)
    (variationFrame_mem_ker_sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame_iff c a)
    (inner_sobolevFieldValues_variationFrame c) sobolevFieldValues_injective

/-- **Changes of the line frame conjugate the orthogonal right inverses.** The right inverse of the
realization at the coefficient in the line frame changed by `c`, with values `L²`-orthogonal to
its kernel, is the right inverse at `a` conjugated by the changes of frame of targets and
variations. -/
theorem orthogonalRightInverse_sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame (c : Circle)
    (a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤) :
    ContinuousLinearMap.orthogonalRightInverse sobolevFieldValues
        (sobolevGaugeFixedOperator ((gaugeFrame c).compLpₗᵢ ∞ μ⊤ a)) =
      (variationFrame c : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →L[ℝ] _) ∘L
        ContinuousLinearMap.orthogonalRightInverse sobolevFieldValues
          (sobolevGaugeFixedOperator a) ∘L
        (((gaugeFrame c⁻¹).compLpₗᵢ 2 μ⊤).toContinuousLinearEquiv :
          Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ →L[ℝ] _) := by
  rw [← gaugeFrame_symm, ← LinearIsometryEquiv.compLpₗᵢ_symm]
  exact ContinuousLinearMap.orthogonalRightInverse_conj (variationFrame c)
    ((gaugeFrame c).compLpₗᵢ 2 μ⊤).toContinuousLinearEquiv
    (sobolevGaugeFixedOperator_compLpₗᵢ_gaugeFrame_apply c a)
    (inner_sobolevFieldValues_variationFrame c) sobolevFieldValues_injective

end TauCeti.Vortex
