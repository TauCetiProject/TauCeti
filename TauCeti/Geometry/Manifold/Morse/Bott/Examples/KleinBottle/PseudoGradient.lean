/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.ModelProd
public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.KleinBottle.Gradient
public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.ShearedTorus.PseudoGradient
public import TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient.Descent
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# The Morse–Bott regularity of the Klein bottle

On the Klein bottle `K = (ℝ × S¹) / ((t + 1, z) ∼ (t, conj z))` (`TauCeti.KleinBottle`), with
points `[t, θ] = [t, e^{iθ}]` (`TauCeti.KleinBottle.mkAngle`), the height `[t, θ] ↦ cos θ`
(`TauCeti.KleinBottle.height`) has two critical circles: the maximum circle `C₁ = {θ = 0}`, whose
negative normal line is the Möbius line, and the minimum circle `C₀ = {θ = π}`. This file proves
that the product metric `h(θ) dθ² + dt²` (`TauCeti.KleinBottle.productRiemannianMetric`) with the
coefficient `h = TauCeti.shearedTorusCoeff` makes the height a regular Morse–Bott example: half its
negative gradient is a pseudo-gradient adapted to the height in the Morse–Bott sense, and the
unstable manifold of `C₁` meets the stable manifold of `C₀` transversally. This is the Klein bottle
counterpart of `TauCeti.Geometry.Manifold.Morse.Bott.Examples.ShearedTorus.PseudoGradient`, and the
proof descends that result along a double cover.

* **The double cover.** The torus `𝕋 = ℝ² / (2πℤ)²` of angular coordinates `(θ, φ)` covers the Klein
  bottle by `[θ, φ] ↦ [φ / π, θ]` (`TauCeti.KleinBottle.torusCover`): the period `2π` of `φ`
  becomes the period `2` of `t`, which is twice the period of the seam `[t + 1, θ] = [t, -θ]`. It is
  a smooth surjective local diffeomorphism (`TauCeti.KleinBottle.isLocalDiffeomorph_torusCover`),
  since it is the angular cover `(θ, t) ↦ [t, θ]` after the linear map `(θ, φ) ↦ (θ, φ / π)`, and
  it carries the height `cos θ` of the torus to the height of the Klein bottle
  (`TauCeti.KleinBottle.height_comp_torusCover`).
* **The gradients are related.** On the torus with the metric `h(θ) dθ² + dφ²` (the sheared metric
  `TauCeti.shearedTorusRiemannianMetric` without shear), and on the Klein bottle with
  `h(θ) dθ² + dt²`, the negative gradients of the two heights are the images of the same field
  `(sin θ / h θ) ∂_θ` of the plane. It has no component along `φ` or `t`, so the rescaling
  `φ ↦ φ / π` does not see it, and the cover carries the one negative gradient to the other
  (`TauCeti.KleinBottle.mfderiv_torusCover_inv_two_smul_neg_mgradient`).
* **The pseudo-gradient.** On the torus, half the negative gradient is adapted to `cos θ` in the
  Morse–Bott sense
  (`TauCeti.isBottAdaptedPseudoGradient_inv_two_smul_neg_mgradient_angleTorusHeight`). Adapted
  pseudo-gradients descend along smooth surjective local diffeomorphisms
  (`TauCeti.IsBottAdaptedPseudoGradient.descend`), so half the negative gradient of the height is
  adapted on the Klein bottle
  (`TauCeti.KleinBottle.isBottAdaptedPseudoGradient_inv_two_smul_neg_mgradient_height`). Its
  Morse–Bott charts are those of the torus, in the signed Morse coordinates
  `u = 2 sin ((θ - θ₁) / 2)` across the critical circle, read through a local inverse of the cover.
* **Transversality.** For every pseudo-gradient `X` adapted to the height in the Morse–Bott sense,
  the unstable manifold of `C₁` is the open set `{height > -1}`
  (`TauCeti.KleinBottle.biUnion_unstableSet_preimage_one_height`) and the stable manifold of `C₀`
  is the open set `{height < 1}`
  (`TauCeti.KleinBottle.biUnion_stableSet_preimage_neg_one_height`), so the two manifolds meet
  transversally (`TauCeti.KleinBottle.span_mtangentConeAt_sup_eq_top_height`).

The Morse–Bott API is stated for manifolds modelled on a normed space `F` with the model `𝓘(ℝ, F)`.
The Klein bottle is a mapping torus, charted on Mathlib's product model `𝓘(ℝ).prod (𝓡 1)` with
values in `ModelProd ℝ (EuclideanSpace ℝ (Fin 1))`; the same charts, with values in
`ℝ × EuclideanSpace ℝ (Fin 1)`, make it a manifold for the model
`𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 1))` (`TauCeti.chartedSpaceOfModelProd`, a local instance here).

## Main definitions

* `TauCeti.KleinBottle.torusCover`: the double cover `[θ, φ] ↦ [φ / π, θ]` of the Klein bottle by
  the torus.

## Main results

* `TauCeti.KleinBottle.isLocalDiffeomorph_torusCover`: the cover is a local diffeomorphism.
* `TauCeti.KleinBottle.isBottAdaptedPseudoGradient_inv_two_smul_neg_mgradient_height`: half the
  negative gradient of the height for the product metric is adapted in the Morse–Bott sense.
* `TauCeti.KleinBottle.biUnion_unstableSet_preimage_one_height`,
  `TauCeti.KleinBottle.biUnion_stableSet_preimage_neg_one_height` and
  `TauCeti.KleinBottle.span_mtangentConeAt_sup_eq_top_height`: the unstable manifold of `C₁`, the
  stable manifold of `C₀`, and their transversality.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (Morse–Bott homology and its orientation local systems).
-/

public section

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace TauCeti

open TauCeti.Manifold

namespace KleinBottle

local notation "𝕋" => AddAction.orbitRel.Quotient angleTorusLattice (ℝ × ℝ)
local notation "q" => _root_.Quotient.mk (AddAction.orbitRel angleTorusLattice (ℝ × ℝ))

/-! ### The double cover by the torus -/

/-- The linear map `(θ, φ) ↦ (θ, φ / π)`, which turns the period `2π` of `φ` into the period `2` of
`t`. -/
private def coverScale : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((LinearEquiv.smulOfNeZero ℝ ℝ π⁻¹ (inv_ne_zero pi_ne_zero)).toContinuousLinearEquiv)

private theorem coverScale_apply (x : ℝ × ℝ) : coverScale x = (x.1, x.2 / π) := by
  simp [coverScale, div_eq_inv_mul]

/-- **The double cover of the Klein bottle by the torus**: `[θ, φ] ↦ [φ / π, θ]`, from the torus
`ℝ² / (2πℤ)²` of angular coordinates `(θ, φ)`. It is well defined because `[t, θ]` has period `2π`
in `θ` and period `2` in `t`. -/
def torusCover : 𝕋 → KleinBottle :=
  _root_.Quotient.lift (fun x : ℝ × ℝ ↦ mkAngle (x.2 / π) x.1) fun x x' hxx' ↦ by
    obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := mem_angleTorusLattice_iff.1
      ((Submodule.orbitRelQuotient_mk_eq_mk_iff angleTorusLattice).1
        (_root_.Quotient.sound hxx'))
    rw [Prod.fst_sub] at hm
    rw [Prod.snd_sub] at hk
    have h1 : x.1 = x'.1 + m * (2 * π) := by linarith
    have h2 : x.2 / π = x'.2 / π + k * 2 := by
      field_simp
      linarith
    rw [h1, h2, mkAngle_add_intCast_mul_two_pi]
    exact (periodic_mkAngle x'.1).int_mul k _

/-- The cover sends the image of `(θ, φ)` to `[φ / π, θ]`. -/
@[simp]
theorem torusCover_mk (x : ℝ × ℝ) : torusCover (q x) = mkAngle (x.2 / π) x.1 :=
  (rfl)

/-- Read on the plane, the cover is the angular cover after `(θ, φ) ↦ (θ, φ / π)`. -/
private theorem torusCover_comp_mk : torusCover ∘ q = angleCover ∘ coverScale :=
  funext fun x ↦ by simp [coverScale_apply]

/-- The cover carries the height `cos θ` of the torus to the height of the Klein bottle. -/
theorem height_comp_torusCover : height ∘ torusCover = angleTorusHeight :=
  funext fun y ↦ by
    induction y using _root_.Quotient.inductionOn
    simp

/-- The cover is onto. -/
theorem surjective_torusCover : Surjective torusCover := fun y ↦ by
  obtain ⟨t, θ, -, rfl⟩ := exists_mkAngle_eq y
  exact ⟨q (θ, π * t), by simp [pi_ne_zero]⟩

/-- **The cover is a local diffeomorphism**: read on the plane it is the angular cover, a local
diffeomorphism, after a linear isomorphism. -/
theorem isLocalDiffeomorph_torusCover :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) ∞ torusCover := fun y ↦ by
  obtain ⟨x, rfl⟩ := _root_.Quotient.mk_surjective y
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) ∞ (torusCover ∘ q) x := by
    rw [torusCover_comp_mk]
    exact (coverScale.toDiffeomorph.isLocalDiffeomorph x).comp
      (hg := isLocalDiffeomorph_angleCover (coverScale x))
  exact h.of_comp_right (TauCeti.isLocalDiffeomorph_addQuotientMk x)

/-- The derivative of the cover at the image of `(θ, φ)`: the derivative of the angular cover at
`(θ, φ / π)`, after `(v_θ, v_φ) ↦ (v_θ, v_φ / π)`. -/
theorem mfderiv_torusCover_mk (x v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) torusCover (q x) v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover (x.1, x.2 / π) (v.1, v.2 / π) := by
  have hT : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) (torusCover ∘ q) x
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) torusCover (q x)).comp
        (ContinuousLinearMap.id ℝ (ℝ × ℝ))) :=
    ((isLocalDiffeomorph_torusCover (q x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      (angleTorusLattice.hasMFDerivAt_orbitRelQuotient_mk x)
  have hA : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) (angleCover ∘ coverScale) x
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover (coverScale x)).comp
        (coverScale : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) :=
    ((isLocalDiffeomorph_angleCover (coverScale x)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp x coverScale.hasFDerivAt.hasMFDerivAt
  rw [torusCover_comp_mk] at hT
  -- Move the base point of the derivative of the angular cover along an equality.
  have hpt (p p' : ℝ × ℝ) (hp : p = p') (w : ℝ × ℝ) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover p w =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover p' w := by
    subst hp
    rfl
  -- The two derivatives of the composite agree; read on `v`, they are the two sides.
  have h := DFunLike.congr_fun (hT.mfderiv.symm.trans hA.mfderiv) v
  have h₁ := ContinuousLinearMap.comp_apply
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) torusCover (q x)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) v
  have h₂ := ContinuousLinearMap.comp_apply
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover (coverScale x))
    (coverScale : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) v
  exact (h₁.symm.trans h).trans ((h₂.trans (hpt _ _ (coverScale_apply x) _)).trans
    (congrArg _ (coverScale_apply v)))

/-! ### Half the negative gradient is adapted -/

attribute [local instance low] chartedSpaceOfModelProd
attribute [local instance] isManifold_chartedSpaceOfModelProd

/-- **The cover relates the gradients.** For the metric `h(θ) dθ² + dφ²` on the torus and
`h(θ) dθ² + dt²` on the Klein bottle, the cover carries half the negative gradient of `cos θ` to
half the negative gradient of the height: both are images of `(sin θ / h θ) ∂_θ`, which has no
component along `φ` or `t`. -/
theorem mfderiv_torusCover_inv_two_smul_neg_mgradient {n : ℕ∞} {h : ℝ → ℝ} (hh : ContDiff ℝ n h)
    (hpos : ∀ θ, 0 < h θ) (heven : h.Even) (hhp : Periodic h (2 * π)) (y : 𝕋) :
    letI := shearedTorusRiemannianBundle hh contDiff_zero_fun hpos hhp
      fun _ ↦ rfl
    letI := productRiemannianBundle hh hpos heven hhp
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) torusCover y
        ((2⁻¹ : ℝ) • -mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight y) =
      (2⁻¹ : ℝ) • -mgradient (𝓘(ℝ).prod (𝓡 1)) height (torusCover y) := by
  let := shearedTorusRiemannianBundle hh contDiff_zero_fun hpos hhp
    fun _ ↦ rfl
  let := productRiemannianBundle hh hpos heven hhp
  obtain ⟨x, rfl⟩ := _root_.Quotient.mk_surjective y
  have hx : torusCover (q x) = angleCover (x.1, x.2 / π) := by simp
  -- Both fields are images of `(sin θ / h θ) ∂_θ`, which the rescaling of `φ` does not see.
  have hY := mgradient_angleTorusHeight_mk hh contDiff_zero_fun hpos hhp (fun _ ↦ rfl) x
  have hX := mgradient_height_angleCover hh hpos heven hhp (x.1, x.2 / π)
  rw [← hx] at hX
  have e1 : ((2⁻¹ : ℝ) • -mgradient 𝓘(ℝ, ℝ × ℝ) angleTorusHeight (q x) : ℝ × ℝ) =
      (2⁻¹ : ℝ) • shearedTorusField h (fun _ ↦ 0) x :=
    (congrArg (fun v ↦ (2⁻¹ : ℝ) • -v) hY).trans (congrArg _ (neg_neg _))
  have e2 : ((2⁻¹ : ℝ) • -mgradient (𝓘(ℝ).prod (𝓡 1)) height (torusCover (q x)) :
      ℝ × EuclideanSpace ℝ (Fin 1)) =
      (2⁻¹ : ℝ) • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover (x.1, x.2 / π)
        (shearedTorusField h 0 (x.1, x.2 / π)) :=
    (congrArg (fun v ↦ (2⁻¹ : ℝ) • -v) hX).trans (congrArg _ (neg_neg _))
  have e3 : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) torusCover (q x)
      ((2⁻¹ : ℝ) • shearedTorusField h (fun _ ↦ 0) x) : ℝ × EuclideanSpace ℝ (Fin 1)) =
      (2⁻¹ : ℝ) • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) angleCover (x.1, x.2 / π)
        (shearedTorusField h 0 (x.1, x.2 / π)) :=
    ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 1)) torusCover (q x)).map_smul (2⁻¹ : ℝ)
      (shearedTorusField h (fun _ ↦ 0) x)).trans (congrArg _ ((mfderiv_torusCover_mk x _).trans
        (congrArg _ (by simp [shearedTorusField_apply]))))
  exact ((congrArg _ e1).trans e3).trans e2.symm

/-- **Half the negative gradient of the height for the product metric is a pseudo-gradient adapted
in the Morse–Bott sense.** Let the coefficient of `dθ²` be `TauCeti.shearedTorusCoeff`. Then near
each critical circle the metric `h(θ) dθ² + dt²` is `du² / 2 + dt²` for the signed Morse coordinate
`u = 2 sin ((θ - θ₁) / 2)` across the circle, and `(1 / 2) (-grad cos θ)` is the linear field
`cos θ₁ u ∂_u` of the Morse–Bott normal form there. The proof descends the same statement for the
torus (`TauCeti.isBottAdaptedPseudoGradient_inv_two_smul_neg_mgradient_angleTorusHeight`) along the
double cover `TauCeti.KleinBottle.torusCover`. The statement uses the charts of the Klein bottle
with values in `ℝ × EuclideanSpace ℝ (Fin 1)` (`TauCeti.chartedSpaceOfModelProd`). -/
theorem isBottAdaptedPseudoGradient_inv_two_smul_neg_mgradient_height :
    letI := productRiemannianBundle contDiff_shearedTorusCoeff shearedTorusCoeff_pos
      even_shearedTorusCoeff periodic_shearedTorusCoeff
    IsBottAdaptedPseudoGradient height
      fun y ↦ (2⁻¹ : ℝ) • -mgradient (𝓘(ℝ).prod (𝓡 1)) height y := by
  let := shearedTorusRiemannianBundle contDiff_shearedTorusCoeff contDiff_zero_fun
    shearedTorusCoeff_pos periodic_shearedTorusCoeff
    fun _ ↦ rfl
  let := productRiemannianBundle contDiff_shearedTorusCoeff shearedTorusCoeff_pos
    even_shearedTorusCoeff periodic_shearedTorusCoeff
  have hY := isBottAdaptedPseudoGradient_inv_two_smul_neg_mgradient_angleTorusHeight
    contDiff_zero_fun (fun _ ↦ rfl) fun _ _ ↦ rfl
  refine ((congrArg (IsBottAdaptedPseudoGradient · _) height_comp_torusCover).mpr hY).descend
    (isLocalDiffeomorph_chartedSpaceOfModelProd_right_iff.2 isLocalDiffeomorph_torusCover)
    surjective_torusCover fun y ↦ ?_
  rw [mfderiv_chartedSpaceOfModelProd_right]
  exact mfderiv_torusCover_inv_two_smul_neg_mgradient contDiff_shearedTorusCoeff
    shearedTorusCoeff_pos even_shearedTorusCoeff periodic_shearedTorusCoeff y

/-! ### The unstable and stable manifolds of the critical circles -/

/-- The critical points of the height lie on the two critical circles, at the heights `1` and
`-1`. -/
private theorem height_eq_one_or_eq_neg_one_of_mfderiv_eq_zero {y : KleinBottle}
    (hy : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ) height y = 0) :
    height y = 1 ∨ height y = -1 := by
  have hy' : mfderiv (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ) height y = 0 := by
    rw [← mfderiv_chartedSpaceOfModelProd_left]
    exact hy
  have hc := mem_criticalPoints_iff_mfderiv_eq_zero.2 hy'
  rw [criticalPoints_height] at hc
  rcases hc with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> simp

variable {X : (y : KleinBottle) → TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 1)) y}
  (hX : IsBottAdaptedPseudoGradient height X)
include hX

/-- **The unstable manifold of the maximum circle** of the height, for any pseudo-gradient adapted
in the Morse–Bott sense, is the complement `{height > -1}` of the minimum circle. -/
theorem biUnion_unstableSet_preimage_one_height :
    ⋃ p ∈ height ⁻¹' {1}, hX.flow.unstableSet p = {y | -1 < height y} :=
  hX.biUnion_unstableSet_preimage_singleton_eq_setOf_lt (by norm_num) fun _ ↦
    height_eq_one_or_eq_neg_one_of_mfderiv_eq_zero

/-- **The stable manifold of the minimum circle** of the height, for any pseudo-gradient adapted in
the Morse–Bott sense, is the complement `{height < 1}` of the maximum circle. -/
theorem biUnion_stableSet_preimage_neg_one_height :
    ⋃ r ∈ height ⁻¹' {-1}, hX.flow.stableSet r = {y | height y < 1} :=
  hX.biUnion_stableSet_preimage_singleton_eq_setOf_lt (by norm_num) fun _ ↦
    height_eq_one_or_eq_neg_one_of_mfderiv_eq_zero

/-- **Transversality.** For any pseudo-gradient adapted to the height in the Morse–Bott sense, the
unstable manifold of the maximum circle and the stable manifold of the minimum circle meet
transversally: at each of their common points their tangent spaces span the tangent space of the
Klein bottle, since the unstable manifold is open. -/
theorem span_mtangentConeAt_sup_eq_top_height {y : KleinBottle}
    (hy : y ∈ (⋃ p ∈ height ⁻¹' {1}, hX.flow.unstableSet p) ∩
      ⋃ r ∈ height ⁻¹' {-1}, hX.flow.stableSet r) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 1))
        (⋃ p ∈ height ⁻¹' {1}, hX.flow.unstableSet p) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 1))
        (⋃ r ∈ height ⁻¹' {-1}, hX.flow.stableSet r) y) = ⊤ := by
  rw [biUnion_unstableSet_preimage_one_height hX] at hy ⊢
  have hopen : IsOpen {y : KleinBottle | -1 < height y} :=
    isOpen_lt continuous_const contMDiff_height.continuous
  -- The unstable manifold is a neighbourhood of `y`, so every vector is tangent to it.
  rw [span_mtangentConeAt_eq_top_of_mem_nhds (hopen.mem_nhds hy.1), top_sup_eq]

end KleinBottle

end TauCeti
