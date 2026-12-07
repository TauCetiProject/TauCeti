/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Pi
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift

import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# Changing the period of action–angle coordinates

Let `p, q > 0`. The cotangent bundle of the torus `ι → AddCircle p` carries action–angle
coordinates: a covector `ξ = ∑ j, I_j dθ_j` over `[θ]` has angles `θ` defined modulo `p ℤ^ι` and
actions `I_j = ξ(e_j)` (`TauCeti.CotangentBundle.actionAngleCover`,
`TauCeti.CotangentBundle.torusActions`), and the canonical symplectic form is
`ω = ∑ j, dθ_j ∧ dI_j`. The angles of Arnold's theorem have period `2π`; other conventions use
period `1` or a general period `p`. This file converts between them.

The rescaling `[t]_p ↦ [(q / p) t]_q` of each circle (`AddCircle.diffeomorphAddCircle`) is a
diffeomorphism of tori `ι → AddCircle p ≃ ι → AddCircle q`, and its cotangent lift
`TauCeti.CotangentBundle.actionAngleRescale p q` identifies the two cotangent bundles. Since the
rescaling multiplies tangent vectors by `q / p`, its cotangent lift multiplies covectors by
`p / q`:

* it sends a covector `ξ` over `θ` to the covector `v ↦ ξ((p / q) v)` over the rescaled point
  (`TauCeti.CotangentBundle.actionAngleRescale_snd_apply`), so it multiplies the actions by
  `p / q` (`TauCeti.CotangentBundle.torusActions_actionAngleRescale`);
* in action–angle coordinates it is `(θ, I) ↦ ((q / p) θ, (p / q) I)`
  (`TauCeti.CotangentBundle.actionAngleRescale_actionAngleCover`), with the corresponding
  rescaling of tangent vectors
  (`TauCeti.CotangentBundle.mfderiv_actionAngleRescale_mfderiv_actionAngleCover`);
* like every cotangent lift it preserves the Liouville form `∑ j, I_j dθ_j` and the canonical
  symplectic form `∑ j, dθ_j ∧ dI_j`
  (`TauCeti.CotangentBundle.mpullback_actionAngleRescale_liouvilleForm`,
  `TauCeti.CotangentBundle.mpullback_actionAngleRescale_symplecticForm`): the factors `q / p` and
  `p / q` cancel;
* it carries the covectors whose actions lie in a set `D` onto those whose actions lie in
  `(p / q) • D` (`TauCeti.CotangentBundle.image_actionAngleRescale_setOf_torusActions_mem`).

For `p = 2π` it converts angles of period `2π` into angles of period `q`, multiplying the actions
by `2π / q`. The conversions compose: rescaling from `p` to `p` is the identity, the inverse of the
rescaling from `p` to `q` is the rescaling from `q` to `p`, and rescaling from `p` to `q` and then
to `r` is rescaling from `p` to `r`.

## Main definitions

* `TauCeti.CotangentBundle.actionAngleRescale p q`: the symplectomorphism
  `T*(ι → AddCircle p) ≃ T*(ι → AddCircle q)`, the cotangent lift of the rescaling of the torus.

## Main results

* `TauCeti.CotangentBundle.torusActions_actionAngleRescale`: the actions are multiplied by
  `p / q`.
* `TauCeti.CotangentBundle.actionAngleRescale_actionAngleCover`: in action–angle coordinates the
  conversion is `(θ, I) ↦ ((q / p) θ, (p / q) I)`.
* `TauCeti.CotangentBundle.mpullback_actionAngleRescale_symplecticForm`: the conversion is a
  symplectomorphism.
* `TauCeti.CotangentBundle.actionAngleRescale_self`,
  `TauCeti.CotangentBundle.actionAngleRescale_symm`,
  `TauCeti.CotangentBundle.actionAngleRescale_trans`: the identity, inverse and composition laws.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (action–angle variables, with angles of period `2π`).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.4.
-/

public section

noncomputable section

open Bundle Function
open scoped Manifold ContDiff Pointwise

namespace TauCeti

namespace CotangentBundle

variable (p q r : ℝ) [Fact (0 < p)] [Fact (0 < q)] [Fact (0 < r)] {ι : Type*} [Fintype ι]

/-- The **change of period of action–angle coordinates**: the cotangent lift
`T*(ι → AddCircle p) ≃ T*(ι → AddCircle q)` of the rescaling `[t]_p ↦ [(q / p) t]_q` of every
circle factor of the torus. In action–angle coordinates it is `(θ, I) ↦ ((q / p) θ, (p / q) I)`
(`TauCeti.CotangentBundle.actionAngleRescale_actionAngleCover`). -/
def actionAngleRescale :
    CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p) ≃ₘ⟮
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ),
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)⟯
    CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle q) :=
  (Diffeomorph.piCongrRight fun _ : ι ↦ AddCircle.diffeomorphAddCircle p q ∞).cotangent

/-- The change of period is the cotangent lift of the rescaling of the torus. -/
theorem actionAngleRescale_def :
    actionAngleRescale (ι := ι) p q =
      (Diffeomorph.piCongrRight fun _ : ι ↦ AddCircle.diffeomorphAddCircle p q ∞).cotangent :=
  (rfl)

/-- The change of period covers the rescaling of the torus. -/
@[simp]
theorem proj_actionAngleRescale
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    (actionAngleRescale p q z).proj = fun i ↦ AddCircle.diffeomorphAddCircle p q ∞ (z.proj i) :=
  (Diffeomorph.proj_cotangent _ z).trans (funext fun i ↦ Diffeomorph.piCongrRight_apply _ _ i)

/-- The change of period sends a covector `ξ` to the covector `v ↦ ξ((p / q) v)`: the rescaling
of the torus multiplies tangent vectors by `q / p`. -/
@[simp]
theorem actionAngleRescale_snd_apply
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
    (v : ι → ℝ) :
    (actionAngleRescale p q z).snd v = z.snd ((p / q) • v) := by
  refine (Diffeomorph.cotangent_snd_apply _ z v).trans (congrArg z.snd ?_)
  -- The inverse rescaling is `Pi.map D_(q, p)`, with derivative `q⁻¹ * p` in each coordinate.
  have hsymm : ⇑(Diffeomorph.piCongrRight fun _ : ι ↦ AddCircle.diffeomorphAddCircle p q ∞).symm =
      Pi.map fun _ : ι ↦ ⇑(AddCircle.diffeomorphAddCircle q p ∞) := by
    rw [Diffeomorph.piCongrRight_symm, Diffeomorph.coe_piCongrRight]
    simp only [AddCircle.diffeomorphAddCircle_symm]
  rw [hsymm, mfderiv_piMap fun _ ↦ (AddCircle.diffeomorphAddCircle q p ∞).mdifferentiable
    (by simp) _]
  -- The tangent space of the torus is `ι → ℝ`, compared coordinatewise.
  refine funext fun i ↦ ?_
  -- `ContinuousLinearMap.piMap` acts coordinatewise, and the tangent spaces of the circles are
  -- `ℝ`; `change` states this, as the dependent tangent space types block `rw`.
  change mfderiv 𝓘(ℝ) 𝓘(ℝ) (AddCircle.diffeomorphAddCircle q p ∞) _ (v i) = (p / q) * v i
  rw [AddCircle.mfderiv_diffeomorphAddCircle, div_eq_inv_mul]
  -- Read the derivative as a map `ℝ →L[ℝ] ℝ`, so that the `ContinuousLinearMap` lemmas apply.
  change ((q⁻¹ * p) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) (v i) = _
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]

/-- **The change of period multiplies the actions by `p / q`.** -/
@[simp]
theorem torusActions_actionAngleRescale [DecidableEq ι]
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    torusActions q (actionAngleRescale p q z) = (p / q) • torusActions p z := by
  ext j
  rw [torusActions_apply, actionAngleRescale_snd_apply, Pi.smul_apply, torusActions_apply]
  exact z.snd.map_smul _ _

/-- **The change of period in action–angle coordinates**: it sends `κ_p(θ, I)` to
`κ_q((q / p) θ, (p / q) I)`. -/
@[simp]
theorem actionAngleRescale_actionAngleCover (x : (ι → ℝ) × (ι → ℝ)) :
    actionAngleRescale p q (actionAngleCover p x) =
      actionAngleCover q ((q / p) • x.1, (p / q) • x.2) := by
  classical
  refine ext_torusActions q ?_ ?_
  · ext i
    simp [mul_comm, div_eq_inv_mul]
  · simp

/-- The change of period composed with the action–angle covering map of period `p` is the
action–angle covering map of period `q` composed with the linear rescaling
`(θ, I) ↦ ((q / p) θ, (p / q) I)`. -/
theorem actionAngleRescale_comp_actionAngleCover :
    actionAngleRescale p q ∘ actionAngleCover (ι := ι) p =
      actionAngleCover q ∘ fun x ↦ ((q / p) • x.1, (p / q) • x.2) :=
  funext (actionAngleRescale_actionAngleCover p q)

/-- **The change of period on tangent vectors in action–angle coordinates.** The differential of
the change of period carries the image of `(u, w)` under the differential of `κ_p` at `(θ, I)` to
the image of `((q / p) u, (p / q) w)` under the differential of `κ_q` at
`((q / p) θ, (p / q) I)`. In particular it multiplies the frequencies `u` of a vector field
`∑ j, u_j ∂θ_j` by `q / p`. -/
theorem mfderiv_actionAngleRescale_mfderiv_actionAngleCover (x : (ι → ℝ) × (ι → ℝ))
    (u : (ι → ℝ) × (ι → ℝ)) :
    mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
        (actionAngleRescale p q) (actionAngleCover p x)
        (mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
          (actionAngleCover p) x u) =
      mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
        (actionAngleCover q) ((q / p) • x.1, (p / q) • x.2) ((q / p) • u.1, (p / q) • u.2) := by
  -- The linear rescaling `S(θ, I) = ((q / p) θ, (p / q) I)` is its own derivative.
  set S : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
    ((q / p) • ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).prod
      ((p / q) • ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))
  have hκp := ((contMDiff_actionAngleCover (ι := ι) p x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hκq := ((contMDiff_actionAngleCover (ι := ι) q (S x)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have hR := ((actionAngleRescale (ι := ι) p q).mdifferentiable (by simp)
    (actionAngleCover p x)).hasMFDerivAt
  -- Both sides are the derivative at `x` of the two sides of
  -- `actionAngleRescale_comp_actionAngleCover`.
  have h₁ := (hR.comp x hκp).mfderiv
  have h₂ := (hκq.comp x S.hasFDerivAt.hasMFDerivAt).mfderiv
  rw [actionAngleRescale_comp_actionAngleCover] at h₁
  exact (DFunLike.congr_fun h₁ u).symm.trans (DFunLike.congr_fun h₂ u)

/-- **The change of period preserves the Liouville form** `∑ j, I_j dθ_j`. -/
@[simp]
theorem mpullback_actionAngleRescale_liouvilleForm :
    SmoothForm.mpullback _ (actionAngleRescale (ι := ι) p q).contMDiff
        (liouvilleForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle q)) =
      liouvilleForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p) :=
  Diffeomorph.mpullback_cotangent_liouvilleForm _

/-- **The change of period is a symplectomorphism**: it pulls the canonical symplectic form
`∑ j, dθ_j ∧ dI_j` of `T*(ι → AddCircle q)` back to that of `T*(ι → AddCircle p)`. -/
@[simp]
theorem mpullback_actionAngleRescale_symplecticForm :
    SmoothForm.mpullback _ (actionAngleRescale (ι := ι) p q).contMDiff
        (symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle q)) =
      symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p) :=
  Diffeomorph.mpullback_cotangent_symplecticForm _

/-- The change of period carries the covectors whose actions lie in `D` onto the covectors whose
actions lie in `(p / q) • D`. -/
theorem image_actionAngleRescale_setOf_torusActions_mem [DecidableEq ι] (D : Set (ι → ℝ)) :
    actionAngleRescale p q '' {z | torusActions p z ∈ D} =
      {z | torusActions q z ∈ (p / q) • D} := by
  have hpq : p / q ≠ 0 := div_ne_zero (Fact.out : 0 < p).ne' (Fact.out : 0 < q).ne'
  ext z
  refine ⟨?_, fun hz ↦ ⟨(actionAngleRescale p q).symm z, ?_, by simp⟩⟩
  · rintro ⟨w, hw, rfl⟩
    rw [Set.mem_ofPred_eq, torusActions_actionAngleRescale]
    exact Set.smul_mem_smul_set hw
  · -- The actions of `z` are `p / q` times those of its preimage.
    have h := torusActions_actionAngleRescale p q ((actionAngleRescale p q).symm z)
    rw [Diffeomorph.apply_symm_apply] at h
    rw [Set.mem_ofPred_eq, h, Set.smul_mem_smul_set_iff₀ hpq] at hz
    exact hz

/-! ### Identity, inverse and composition -/

/-- Changing the period from `p` to `p` is the identity. -/
@[simp]
theorem actionAngleRescale_self :
    actionAngleRescale (ι := ι) p p = Diffeomorph.refl _ _ _ := by
  have h : (Diffeomorph.piCongrRight fun _ : ι ↦ AddCircle.diffeomorphAddCircle p p ∞) =
      Diffeomorph.refl _ _ _ :=
    Diffeomorph.ext fun x ↦ funext fun i ↦ by simp
  rw [actionAngleRescale_def, h, Diffeomorph.cotangent_refl]

/-- The inverse of the change of period from `p` to `q` is the change of period from `q` to
`p`. -/
@[simp]
theorem actionAngleRescale_symm :
    (actionAngleRescale (ι := ι) p q).symm = actionAngleRescale q p := by
  rw [actionAngleRescale_def, actionAngleRescale_def, Diffeomorph.cotangent_symm,
    Diffeomorph.piCongrRight_symm]
  -- The inverse of the rescaling from `p` to `q` is the rescaling from `q` to `p`.
  simp only [AddCircle.diffeomorphAddCircle_symm]

/-- Changing the period from `p` to `q` and then from `q` to `r` is changing it from `p` to
`r`. -/
@[simp]
theorem actionAngleRescale_trans :
    (actionAngleRescale (ι := ι) p q).trans (actionAngleRescale q r) =
      actionAngleRescale p r := by
  have h : (Diffeomorph.piCongrRight fun _ : ι ↦ AddCircle.diffeomorphAddCircle p q ∞).trans
      (Diffeomorph.piCongrRight fun _ : ι ↦ AddCircle.diffeomorphAddCircle q r ∞) =
      Diffeomorph.piCongrRight fun _ : ι ↦ AddCircle.diffeomorphAddCircle p r ∞ :=
    Diffeomorph.ext fun x ↦ funext fun i ↦ by simp
  rw [actionAngleRescale_def, actionAngleRescale_def, actionAngleRescale_def,
    ← Diffeomorph.cotangent_trans, h]

end CotangentBundle

end TauCeti
