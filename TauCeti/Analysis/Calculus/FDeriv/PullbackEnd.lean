/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# Pulling back endomorphism fields along open partial homeomorphisms

For an open partial homeomorphism `e : E → F` and a field `J : F → (F →L[𝕜] F)` of
endomorphisms, the pullback `(e^* J) p = (De_p)⁻¹ ∘ J (e p) ∘ De_p` is a field of endomorphisms
on the source of `e`. The inverse of `De_p` is written as the derivative of `e.symm` at `e p`,
so no inversion of operators is involved. When `J` is an almost complex structure, `e^* J` is
the structure that makes `e` complex linear, also written `(e⁻¹)_* J`.

Differentiating `e` and `e.symm` costs one derivative: if both are `C^(n+1)` and `J` is `C^n`,
the pullback is `C^n`.

## Main declarations

* `OpenPartialHomeomorph.pullbackEnd`: the pulled-back endomorphism field.
* `OpenPartialHomeomorph.contDiffOn_pullbackEnd`: the pullback costs one derivative;
  `OpenPartialHomeomorph.contDiffOn_pullbackEnd_of_mapsTo` is the version on a subset of the
  source.
* `OpenPartialHomeomorph.fderiv_comp_pullbackEnd`: the derivative of `e` intertwines the
  pullback with `J`, and `OpenPartialHomeomorph.pullbackEnd_eq_of_fderiv_comp_eq`: the pullback
  is the only endomorphism it intertwines with `J`.
* `OpenPartialHomeomorph.symm_pullbackEnd_comp_fderiv`: the derivative of `e` intertwines `J`
  with its pullback along `e.symm`.
* `OpenPartialHomeomorph.fderiv_add_pullbackEnd_fderiv_eq_zero`: a solution of a Cauchy–Riemann
  equation `Du v + J(u) Du w = 0` read in a chart solves it for the pulled-back field.
* `OpenPartialHomeomorph.pullbackEnd_apply_pullbackEnd_apply`: the pullback of a field squaring
  to `-1` squares to `-1`.
* `OpenPartialHomeomorph.fderiv_symm_comp_add_pullbackEnd_eq_zero`: a map `u` with
  `Du x + J(u) (Du y) = 0`, such as a solution of the Cauchy–Riemann equation
  `∂ₛu + J(u) ∂ₜu = 0`, read in the chart `e`, satisfies the same equation for `e.pullbackEnd J`.
* `OpenPartialHomeomorph.fderivWithin_symm_comp_apply_eq_pullbackEnd`,
  `OpenPartialHomeomorph.fderivWithin_comp_apply_eq_of_pullbackEnd`: an equation
  `Du a = J(u) (Du b)` for derivatives within a set, such as the Cauchy–Riemann equation on a
  closed half-plane, read into and out of a chart.
* `OpenPartialHomeomorph.pullbackEnd_transOpenPartialHomeomorph`: precomposing `e` with a
  continuous linear equivalence `T` conjugates the pullback by `T`.
-/

public noncomputable section

open scoped ContDiff

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {e : OpenPartialHomeomorph E F}

/-- The pullback `(e^* J) p = (De_p)⁻¹ ∘ J (e p) ∘ De_p` of an endomorphism field along an open
partial homeomorphism, as a field on its source. The inverse of `De_p` is written as the
derivative of `e.symm`, so no inversion of operators is involved. -/
def pullbackEnd (e : OpenPartialHomeomorph E F) (J : F → F →L[𝕜] F) (p : E) : E →L[𝕜] E :=
  (fderiv 𝕜 e.symm (e p)).comp ((J (e p)).comp (fderiv 𝕜 e p))

/-- The pulled-back endomorphism field as a composite of continuous linear maps. -/
theorem pullbackEnd_def (J : F → F →L[𝕜] F) (p : E) :
    e.pullbackEnd J p = (fderiv 𝕜 e.symm (e p)).comp ((J (e p)).comp (fderiv 𝕜 e p)) :=
  (rfl)

/-- Evaluate a pulled-back endomorphism field. -/
@[simp]
theorem pullbackEnd_apply (J : F → F →L[𝕜] F) (p v : E) :
    e.pullbackEnd J p v = fderiv 𝕜 e.symm (e p) (J (e p) (fderiv 𝕜 e p v)) := by
  simp only [pullbackEnd, ContinuousLinearMap.comp_apply]

/-- **Pulling back on a subset of the source.** If an open partial homeomorphism and its inverse
are `C^ℓ`, `s` is a subset of its source sent into `t`, and the field `J` is `C^n` on `t` with
`n + 1 ≤ ℓ`, the pulled-back field is `C^n` on `s`. -/
theorem contDiffOn_pullbackEnd_of_mapsTo {J : F → F →L[𝕜] F} {ℓ n : ℕ∞ω} {s : Set E} {t : Set F}
    (hs : s ⊆ e.source) (he : ContDiffOn 𝕜 ℓ e e.source) (hes : ContDiffOn 𝕜 ℓ e.symm e.target)
    (hJ : ContDiffOn 𝕜 n J t) (hst : Set.MapsTo e s t) (hn : n + 1 ≤ ℓ) :
    ContDiffOn 𝕜 n (e.pullbackEnd J) s := by
  have he' := (he.of_le (le_self_add.trans hn)).mono hs
  exact ((hes.fderiv_of_isOpen e.open_target hn).comp he' (e.mapsTo.mono_left hs)).clm_comp
    ((hJ.comp he' hst).clm_comp ((he.fderiv_of_isOpen e.open_source hn).mono hs))

/-- **Pulling back costs one derivative.** If an open partial homeomorphism and its inverse are
`C^ℓ` and the field `J` is `C^n` on the target with `n + 1 ≤ ℓ`, the pulled-back field is
`C^n` on the source. -/
theorem contDiffOn_pullbackEnd {J : F → F →L[𝕜] F} {ℓ n : ℕ∞ω}
    (he : ContDiffOn 𝕜 ℓ e e.source) (hes : ContDiffOn 𝕜 ℓ e.symm e.target)
    (hJ : ContDiffOn 𝕜 n J e.target) (hn : n + 1 ≤ ℓ) :
    ContDiffOn 𝕜 n (e.pullbackEnd J) e.source :=
  e.contDiffOn_pullbackEnd_of_mapsTo subset_rfl he hes hJ e.mapsTo hn

/-- The derivative of `e` intertwines the pulled-back field with `J`. -/
theorem fderiv_comp_pullbackEnd (J : F → F →L[𝕜] F) {p : E} (hp : p ∈ e.source)
    (he : DifferentiableAt 𝕜 e p) (hs : DifferentiableAt 𝕜 e.symm (e p)) :
    (fderiv 𝕜 e p).comp (e.pullbackEnd J p) = (J (e p)).comp (fderiv 𝕜 e p) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pullbackEnd_apply,
    e.fderiv_apply_fderiv_symm_apply_of_mem_source hp he hs]

/-- **The pullback is the only endomorphism intertwined with `J`.** If the derivative of `e` at
a point `p` of the source carries an endomorphism `A` to `J (e p)`, that is
`De_p ∘ A = J (e p) ∘ De_p`, then the pullback of `J` at `p` is `A`. -/
theorem pullbackEnd_eq_of_fderiv_comp_eq {J : F → F →L[𝕜] F} {p : E} {A : E →L[𝕜] E}
    (hp : p ∈ e.source) (he : DifferentiableAt 𝕜 e p) (hs : DifferentiableAt 𝕜 e.symm (e p))
    (hA : (fderiv 𝕜 e p).comp A = (J (e p)).comp (fderiv 𝕜 e p)) : e.pullbackEnd J p = A := by
  ext v
  rw [pullbackEnd_apply, ← ContinuousLinearMap.comp_apply (J (e p)), ← hA,
    ContinuousLinearMap.comp_apply, e.fderiv_symm_apply_fderiv_apply_of_mem_source hp he hs]

/-- The derivative of `e` intertwines `J` with its pullback `e.symm.pullbackEnd J` along the
inverse, that is with the pushforward `De ∘ J ∘ De⁻¹` of `J` by `e`. -/
theorem symm_pullbackEnd_comp_fderiv (J : E → E →L[𝕜] E) {p : E} (hp : p ∈ e.source)
    (he : DifferentiableAt 𝕜 e p) (hs : DifferentiableAt 𝕜 e.symm (e p)) :
    (e.symm.pullbackEnd J (e p)).comp (fderiv 𝕜 e p) = (fderiv 𝕜 e p).comp (J p) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pullbackEnd_apply,
    e.symm_symm, e.left_inv hp, e.fderiv_symm_apply_fderiv_apply_of_mem_source hp he hs]

/-- **A Cauchy–Riemann equation read in a chart.** If `u` satisfies `Du v + J(u) Du w = 0` at `x`
and `u x` lies in the target of `e`, with `e` and its inverse differentiable there, then
`e⁻¹ ∘ u` satisfies the same equation for the pulled-back field `e.pullbackEnd J`. -/
theorem fderiv_add_pullbackEnd_fderiv_eq_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {J : F → F →L[𝕜] F} {u : G → F} {x v w : G} (hx : u x ∈ e.target)
    (hu : DifferentiableAt 𝕜 u x) (he : DifferentiableAt 𝕜 e (e.symm (u x)))
    (hes : DifferentiableAt 𝕜 e.symm (u x))
    (hCR : fderiv 𝕜 u x v + J (u x) (fderiv 𝕜 u x w) = 0) :
    fderiv 𝕜 (e.symm ∘ u) x v + e.pullbackEnd J ((e.symm ∘ u) x) (fderiv 𝕜 (e.symm ∘ u) x w) =
      0 := by
  -- The derivative of `e⁻¹` intertwines `J` with the structure read in the chart.
  have h (y : F) : e.pullbackEnd J (e.symm (u x)) (fderiv 𝕜 e.symm (u x) y) =
      fderiv 𝕜 e.symm (u x) (J (u x) y) := by
    simpa only [e.symm_symm, ContinuousLinearMap.comp_apply] using
      congr($(e.symm.symm_pullbackEnd_comp_fderiv J (e.symm_source ▸ hx) hes he) y)
  simp only [(hes.hasFDerivAt.comp x hu.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    Function.comp_apply, h, ← map_add, hCR, map_zero]

/-- **The pullback of an almost complex structure is an almost complex structure.** If
`J (e p)` squares to `-1`, so does the pulled-back endomorphism at `p`. -/
theorem pullbackEnd_apply_pullbackEnd_apply {J : F → F →L[𝕜] F} {p : E} (hp : p ∈ e.source)
    (he : DifferentiableAt 𝕜 e p) (hs : DifferentiableAt 𝕜 e.symm (e p))
    (hsq : ∀ w, J (e p) (J (e p) w) = -w) (v : E) :
    e.pullbackEnd J p (e.pullbackEnd J p v) = -v := by
  rw [pullbackEnd_apply, pullbackEnd_apply, e.fderiv_apply_fderiv_symm_apply_of_mem_source hp he hs,
    hsq, map_neg, e.fderiv_symm_apply_fderiv_apply_of_mem_source hp he hs]

/-- **Transporting `Du x + J(u) (Du y) = 0` into a chart.** Let `u : X → F` be differentiable at
`ζ` with `u ζ` in the target of `e`, and let `e` and `e.symm` be differentiable at `e.symm (u ζ)`
and at `u ζ`. If `Du_ζ x + J(u ζ) (Du_ζ y) = 0`, then `e.symm ∘ u` satisfies the same equation
for the pulled-back field `e.pullbackEnd J`. For `X = ℂ`, `x = 1` and `y = i` this transports the
Cauchy–Riemann equation `∂ₛu + J(u) ∂ₜu = 0` into the chart. -/
theorem fderiv_symm_comp_add_pullbackEnd_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {J : F → F →L[𝕜] F} {u : X → F} {ζ : X} (ht : u ζ ∈ e.target)
    (hu : DifferentiableAt 𝕜 u ζ) (he : DifferentiableAt 𝕜 e (e.symm (u ζ)))
    (hes : DifferentiableAt 𝕜 e.symm (u ζ)) {x y : X}
    (h : fderiv 𝕜 u ζ x + J (u ζ) (fderiv 𝕜 u ζ y) = 0) :
    fderiv 𝕜 (fun w ↦ e.symm (u w)) ζ x +
      e.pullbackEnd J (e.symm (u ζ)) (fderiv 𝕜 (fun w ↦ e.symm (u w)) ζ y) = 0 := by
  have hp := e.map_target ht
  have hep : e (e.symm (u ζ)) = u ζ := e.right_inv ht
  have hD : fderiv 𝕜 (fun w ↦ e.symm (u w)) ζ = (fderiv 𝕜 e.symm (u ζ)).comp (fderiv 𝕜 u ζ) :=
    (hes.hasFDerivAt.comp ζ hu.hasFDerivAt).fderiv
  have hes' : DifferentiableAt 𝕜 e.symm (e (e.symm (u ζ))) := by rwa [hep]
  have hinv (v : F) : fderiv 𝕜 e (e.symm (u ζ)) (fderiv 𝕜 e.symm (u ζ) v) = v := by
    simpa only [hep] using e.fderiv_apply_fderiv_symm_apply_of_mem_source hp he hes' v
  rw [pullbackEnd_apply, hD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hep,
    hinv, ← map_add, h, map_zero]

/-- **An equation `Du a = J(u) (Du b)` read in a chart, within a set.** Let `u : X → F` be
differentiable within `s` at `x`, a point of unique differentiability of `s`, with `u x` in the
target of `e`, and let `e` and `e.symm` be differentiable at `e.symm (u x)` and at `u x`. If
`Du a = J(u x) (Du b)` for the derivatives within `s`, then `e.symm ∘ u` satisfies the same
equation for the pulled-back field `e.pullbackEnd J`. For `X = ℂ`, `a = i` and `b = 1` this
transports the Cauchy–Riemann equation `∂ₜu = J(u) ∂ₛu` on a closed half-plane into the chart. -/
theorem fderivWithin_symm_comp_apply_eq_pullbackEnd {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {J : F → F →L[𝕜] F} {u : X → F} {s : Set X} {x a b : X}
    (ht : u x ∈ e.target) (hu : DifferentiableWithinAt 𝕜 u s x) (hs : UniqueDiffWithinAt 𝕜 s x)
    (he : DifferentiableAt 𝕜 e (e.symm (u x))) (hes : DifferentiableAt 𝕜 e.symm (u x))
    (h : fderivWithin 𝕜 u s x a = J (u x) (fderivWithin 𝕜 u s x b)) :
    fderivWithin 𝕜 (fun y ↦ e.symm (u y)) s x a =
      e.pullbackEnd J (e.symm (u x)) (fderivWithin 𝕜 (fun y ↦ e.symm (u y)) s x b) := by
  have hD : fderivWithin 𝕜 (fun y ↦ e.symm (u y)) s x =
      (fderiv 𝕜 e.symm (u x)).comp (fderivWithin 𝕜 u s x) :=
    fderiv_comp_fderivWithin x hes hu hs
  rw [pullbackEnd_apply, hD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    e.right_inv ht, e.fderiv_apply_fderiv_symm_apply ht he hes, h]

/-- **An equation `Dw a = (e^* J)(w) (Dw b)` read out of a chart, within a set.** Let
`w : X → E` be differentiable within `s` at `x`, a point of unique differentiability of `s`, with
`w x` in the source of `e`, and let `e` and `e.symm` be differentiable at `w x` and at `e (w x)`.
If `Dw a = (e^* J)(w x) (Dw b)` for the derivatives within `s`, then `e ∘ w` satisfies
`D(e ∘ w) a = J(e (w x)) (D(e ∘ w) b)`. This is the converse of
`OpenPartialHomeomorph.fderivWithin_symm_comp_apply_eq_pullbackEnd`. -/
theorem fderivWithin_comp_apply_eq_of_pullbackEnd {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {J : F → F →L[𝕜] F} {w : X → E} {s : Set X} {x a b : X}
    (hx : w x ∈ e.source) (hw : DifferentiableWithinAt 𝕜 w s x) (hs : UniqueDiffWithinAt 𝕜 s x)
    (he : DifferentiableAt 𝕜 e (w x)) (hes : DifferentiableAt 𝕜 e.symm (e (w x)))
    (h : fderivWithin 𝕜 w s x a = e.pullbackEnd J (w x) (fderivWithin 𝕜 w s x b)) :
    fderivWithin 𝕜 (fun y ↦ e (w y)) s x a =
      J (e (w x)) (fderivWithin 𝕜 (fun y ↦ e (w y)) s x b) := by
  have hD : fderivWithin 𝕜 (fun y ↦ e (w y)) s x =
      (fderiv 𝕜 e (w x)).comp (fderivWithin 𝕜 w s x) :=
    fderiv_comp_fderivWithin x he hw hs
  rw [hD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]
  simpa only [ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun (e.fderiv_comp_pullbackEnd J hx he hes) (fderivWithin 𝕜 w s x b)

/-- **Pulling back along a linear change of coordinates.** Precomposing `e` with a continuous
linear equivalence `T` conjugates the pulled-back field by `T`:
`(e ∘ T)^* J = T⁻¹ ∘ (e^* J ∘ T) ∘ T`. -/
theorem pullbackEnd_transOpenPartialHomeomorph {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (T : G ≃L[𝕜] E) (J : F → F →L[𝕜] F) (p : G) :
    (T.toHomeomorph.transOpenPartialHomeomorph e).pullbackEnd J p =
      (T.symm : E →L[𝕜] G).comp ((e.pullbackEnd J (T p)).comp (T : G →L[𝕜] E)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [pullbackEnd_apply, ContinuousLinearMap.comp_apply,
    Homeomorph.transOpenPartialHomeomorph_apply, Homeomorph.transOpenPartialHomeomorph_symm_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, ContinuousLinearEquiv.coe_symm_toHomeomorph,
    Function.comp_apply]
  rw [T.symm.comp_fderiv, T.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]

end OpenPartialHomeomorph
