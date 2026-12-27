/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Descent

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
import TauCeti.Topology.Instances.AddCircle.Torus

/-!
# Translating the angles of covectors of a torus

Let `p > 0` and let `Tⁿ = ι → AddCircle p` be the torus. A covector of `T*Tⁿ` is determined by
its base point and its actions `I_j = ξ(e_j)` (`TauCeti.CotangentBundle.torusActions`). For
`s ∈ Tⁿ` the **angle translation** (`TauCeti.CotangentBundle.translateAngles p s`) moves the base
point by `s` and keeps the actions; for `s = [t]` with `t ∈ ℝ^ι` it is

`κ(θ, I) ↦ κ(θ + t, I)`

(`TauCeti.CotangentBundle.translateAngles_actionAngleCover`), where `κ` is the action–angle
covering map `TauCeti.CotangentBundle.actionAngleCover`. It is jointly smooth in `s` and the
covector (`TauCeti.CotangentBundle.contMDiff_translateAngles`).

For a fixed `s` it is the cotangent lift of the translation of the torus by `s`, so it preserves
the canonical symplectic form `ω = ∑ j, dθ_j ∧ dI_j`. When `s` varies, it does not: for tangent
vectors `(u, ζ)` and `(u', ζ')` of `Tⁿ × T*Tⁿ`,

`ω(dT (u, ζ), dT (u', ζ')) = ω(ζ, ζ') + u ⬝ᵥ dI(ζ') - u' ⬝ᵥ dI(ζ)`

(`TauCeti.CotangentBundle.eval₂_symplecticForm_mfderiv_translateAngles`). Hence, for smooth maps
`Φ : N → T*Tⁿ` and `t : N → Tⁿ`, the map `y ↦ T(t(y), Φ(y))` pulls `ω` back to
`Φ^* ω + ∑ j, dt_j ∧ d(I_j ∘ Φ)`
(`TauCeti.CotangentBundle.eval₂_mpullback_translateAngles_symplecticForm`), so it pulls `ω` back
to the same form as `Φ` exactly when the angle gauge `t` is closed relative to the actions of `Φ`,
`dt(v) ⬝ᵥ d(I ∘ Φ)(w) = dt(w) ⬝ᵥ d(I ∘ Φ)(v)`
(`TauCeti.CotangentBundle.mpullback_translateAngles_symplecticForm_eq_iff`). The class
`t = [∇S ∘ (I ∘ Φ)]` of the gradient of a smooth function `S` of the actions is such a gauge, by
the symmetry of the Hessian. Under this condition, a local diffeomorphism `Φ` stays a local
diffeomorphism after translating its angles
(`TauCeti.CotangentBundle.isLocalDiffeomorph_translateAngles`).

These translations are the angle gauges of action–angle coordinates of a Lagrangian torus
fibration, which change one chart into another together with an integral affine change of the
actions.

## Main definitions

* `TauCeti.CotangentBundle.translateAngles p s`: the translation of the angles of covectors of the
  torus by `s`.

## Main results

* `TauCeti.CotangentBundle.contMDiff_translateAngles`: the angle translation is jointly smooth.
* `TauCeti.CotangentBundle.eval₂_symplecticForm_mfderiv_translateAngles`: the canonical
  symplectic form on its differential.
* `TauCeti.CotangentBundle.mpullback_translateAngles_symplecticForm_eq_iff`: translating the
  angles of a map into `T*Tⁿ` by a gauge `t` keeps the pulled-back form exactly when `t` is closed
  relative to the actions.
* `TauCeti.CotangentBundle.isLocalDiffeomorph_translateAngles`: translating the angles of a local
  diffeomorphism by a closed gauge gives a local diffeomorphism.
* `Manifold.IsSubmersion.isLocalDiffeomorph_translateAngles_of_actionAngle` and
  `Manifold.IsSubmersion.mpullback_translateAngles_symplecticForm_of_actionAngle`: translating
  the angles by a closed gauge preserves local invertibility and the pullback of the canonical
  form. If `I ∘ Φ = a ∘ π` for a submersion `π` with boundaryless source model, the gauge
  need only be smooth and closed in the actions `a` on the image of `π`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the ambiguity of action-angle coordinates).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (action-angle variables).
-/

public section

noncomputable section

open Bundle (TotalSpace)
open Function
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable (p : ℝ) [Fact (0 < p)] {ι : Type*} [Fintype ι]

/-- The **translation of the angles** of covectors of the torus `Tⁿ = ι → AddCircle p` by
`s ∈ Tⁿ`: the covector `ξ` over `x` goes to the covector over `x + s` taking the same values on the
coordinate vectors, so `κ(θ, I) ↦ κ(θ + t, I)` for `s = [t]`. For a fixed `s` it is the cotangent
lift of the translation of the torus by `s`. -/
def translateAngles (s : ι → AddCircle p)
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p) :=
  TotalSpace.mk' ((ι → ℝ) →L[ℝ] ℝ) (z.proj + s) z.snd

/-- The angle translation by `s` moves the base point by `s`. -/
@[simp]
theorem proj_translateAngles (s : ι → AddCircle p)
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    (translateAngles p s z).proj = z.proj + s :=
  (rfl)

/-- The angle translation keeps the values of a covector on tangent vectors, all tangent spaces of
the torus being `ι → ℝ`. -/
@[simp]
theorem translateAngles_snd_apply (s : ι → AddCircle p)
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
    (v : ι → ℝ) :
    (translateAngles p s z).snd v = z.snd v :=
  (rfl)

/-- **The angle translation keeps the actions.** -/
@[simp]
theorem torusActions_translateAngles [DecidableEq ι] (s : ι → AddCircle p)
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    torusActions p (translateAngles p s z) = torusActions p z :=
  funext fun j ↦ (torusActions_apply p _ j).trans (torusActions_apply p z j).symm

/-- **The angle translation in action–angle coordinates**: translating by `[t]` sends `κ(θ, I)` to
`κ(θ + t, I)`. -/
@[simp]
theorem translateAngles_actionAngleCover (t : ι → ℝ) (x : (ι → ℝ) × (ι → ℝ)) :
    translateAngles p (fun i ↦ (t i : AddCircle p)) (actionAngleCover p x) =
      actionAngleCover p (x.1 + t, x.2) :=
  CotangentBundle.ext (funext fun i ↦ by simp) fun v ↦
    (actionAngleCover_snd_apply p x v).trans (actionAngleCover_snd_apply p (x.1 + t, x.2) v).symm

/-- The translation by zero is the identity. -/
@[simp]
theorem translateAngles_zero
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    translateAngles p 0 z = z :=
  CotangentBundle.ext (add_zero _) fun _ ↦ rfl

/-- Translating by `s` and then by `s'` is translating by `s + s'`. -/
@[simp]
theorem translateAngles_translateAngles (s s' : ι → AddCircle p)
    (z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) :
    translateAngles p s' (translateAngles p s z) = translateAngles p (s + s') z :=
  CotangentBundle.ext (add_assoc _ _ _) fun _ ↦ rfl

/-- The angle translation by `s` is injective, with inverse the translation by `-s`. -/
theorem translateAngles_injective (s : ι → AddCircle p) :
    Injective (translateAngles (ι := ι) p s) :=
  LeftInverse.injective (g := translateAngles p (-s)) fun z ↦ by simp

/-- Translating the angles of a map `Φ` by `G ∘ f` keeps it injective on each fibre of `f`: on the
fibre over `b` the translation is by the single element `G b`. -/
theorem injOn_translateAngles_of_injOn {X B : Type*} {f : X → B}
    {Φ : X → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
    (G : B → ι → AddCircle p) {b : B} (hΦ : Set.InjOn Φ (f ⁻¹' {b})) :
    Set.InjOn (fun x ↦ translateAngles p (G (f x)) (Φ x)) (f ⁻¹' {b}) := by
  intro x hx x' hx' hxx'
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hx'
  simp only [hx, hx'] at hxx'
  exact hΦ (by simpa using hx) (by simpa using hx') (translateAngles_injective p _ hxx')

/-! ### Smoothness -/

/-- The shift `(t, (θ, I)) ↦ (θ + t, I)` of real angles, as a continuous linear map. -/
private def angleShift : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
  ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))) +
    ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))).prod
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))))

omit [Fintype ι] in
private theorem angleShift_apply (x : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) :
    angleShift x = (x.2.1 + x.1, x.2.2) :=
  (rfl)

/-- The angle shift is its own derivative, for the product model of its source. -/
private theorem hasMFDerivAt_angleShift (x : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ))) :
    HasMFDerivAt (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))) 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))
      (angleShift (ι := ι)) x angleShift := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (angleShift (ι := ι)).hasMFDerivAt

private theorem contMDiff_angleShift :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))) 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) ∞
      (angleShift (ι := ι)) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (angleShift (ι := ι)).contMDiff

/-- The differential of the angle shift adds the translation to the angle component. -/
private theorem mfderiv_angleShift (x : (ι → ℝ) × ((ι → ℝ) × (ι → ℝ)))
    (V : TangentSpace (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))) x) :
    mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))) 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) angleShift x V =
      (V.2.1 + V.1, V.2.2) := by
  rw [(hasMFDerivAt_angleShift x).mfderiv]
  exact angleShift_apply V

/-- Read through `[·] × κ`, translating the angles is the action–angle covering map after the
shift `(t, (θ, I)) ↦ (θ + t, I)`. -/
private theorem translateAngles_comp_prodMap :
    (fun x ↦ translateAngles p x.1 x.2) ∘
        Prod.map (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle p)) (actionAngleCover (ι := ι) p) =
      actionAngleCover p ∘ angleShift :=
  funext fun x ↦ translateAngles_actionAngleCover p x.1 x.2

/-- `[·] × κ` is a surjective local diffeomorphism onto `Tⁿ × T*Tⁿ`. -/
private theorem isLocalDiffeomorph_prodMap_coe_actionAngleCover :
    IsLocalDiffeomorph (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)))
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))) ∞
      (Prod.map (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle p)) (actionAngleCover (ι := ι) p)) :=
  (AddCircle.isLocalDiffeomorph_coe_pi (fun _ ↦ p) ∞).prodMap
    (isLocalDiffeomorph_actionAngleCover p)

private theorem surjective_prodMap_coe_actionAngleCover :
    Surjective
      (Prod.map (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle p)) (actionAngleCover (ι := ι) p)) :=
  Prod.map_surjective.2
    ⟨AddCircle.surjective_coe_pi fun _ ↦ p, surjective_actionAngleCover p⟩

/-- The differential of `[·] × κ` at `(t, y)` sends `(u, w)` to `(u, dκ w)`. -/
private theorem mfderiv_prodMap_coe_actionAngleCover {t : ι → ℝ} {y : (ι → ℝ) × (ι → ℝ)}
    (V : TangentSpace ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)))
      (fun i ↦ (t i : AddCircle p), actionAngleCover p y))
    (v : TangentSpace 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) y)
    (hv : mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
      (actionAngleCover p) y v = V.2) :
    mfderiv (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)))
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)))
        (Prod.map (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle p)) (actionAngleCover (ι := ι) p))
        (t, y) (Prod.mk (β := (ι → ℝ) × (ι → ℝ)) V.1 v) = V := by
  rw [mfderiv_prodMap (AddCircle.hasMFDerivAt_coe_pi (fun _ ↦ p) t).mdifferentiableAt
    ((contMDiff_actionAngleCover (ι := ι) p y).mdifferentiableAt (by simp)),
    (AddCircle.hasMFDerivAt_coe_pi (fun _ ↦ p) t).mfderiv]
  exact Prod.ext rfl hv

/-- **The angle translation is jointly smooth** in the translation and the covector. -/
theorem contMDiff_translateAngles :
    ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)))
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞
      (fun x : (ι → AddCircle p) × CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (ι → AddCircle p) ↦ translateAngles p x.1 x.2) := by
  rw [← (isLocalDiffeomorph_prodMap_coe_actionAngleCover (ι := ι) p).contMDiff_comp_iff
    (surjective_prodMap_coe_actionAngleCover p) le_rfl, translateAngles_comp_prodMap]
  exact (contMDiff_actionAngleCover p).comp contMDiff_angleShift

/-! ### The symplectic form -/

/-- **The canonical form on the differential of the angle translation.** For tangent vectors
`(u, ζ)` and `(u', ζ')` of `Tⁿ × T*Tⁿ` at `(s, z)`, the differential `dT` of
`(s, z) ↦ translateAngles p s z` satisfies

`ω(dT (u, ζ), dT (u', ζ')) = ω(ζ, ζ') + u ⬝ᵥ dI(ζ') - u' ⬝ᵥ dI(ζ)`,

where `dI` is the differential of the actions at `z`. -/
theorem eval₂_symplecticForm_mfderiv_translateAngles [DecidableEq ι]
    (x : (ι → AddCircle p) ×
      CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
    (U U' : TangentSpace ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))) x) :
    SmoothBundleForm.eval₂
        (symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
        (translateAngles p x.1 x.2)
        (mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
            ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)))
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
          (fun x ↦ translateAngles p x.1 x.2) x U)
        (mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
            ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)))
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
          (fun x ↦ translateAngles p x.1 x.2) x U') =
      SmoothBundleForm.eval₂
          (symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) x.2 U.2 U'.2 +
        U.1 ⬝ᵥ mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
          𝓘(ℝ, ι → ℝ) (torusActions p) x.2 U'.2 -
        U'.1 ⬝ᵥ mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
          𝓘(ℝ, ι → ℝ) (torusActions p) x.2 U.2 := by
  -- Write the point as `([t], κ y)` and the tangent vectors as images under `id × dκ`.
  obtain ⟨s, z⟩ := x
  obtain ⟨t, rfl⟩ := Surjective.piMap (fun _ ↦ QuotientAddGroup.mk_surjective) s
  obtain ⟨y, rfl⟩ := surjective_actionAngleCover p z
  have hinv := (isLocalDiffeomorph_actionAngleCover (ι := ι) p).isInvertible_mfderiv (by simp) y
  obtain ⟨w, hw⟩ := hinv.surjective U.2
  obtain ⟨w', hw'⟩ := hinv.surjective U'.2
  have hq := (isLocalDiffeomorph_prodMap_coe_actionAngleCover (ι := ι) p).contMDiff
  -- Evaluate the two pullbacks along the commuting square `T ∘ ([·] × κ) = κ ∘ shift`.
  have key (W W' : TangentSpace (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))) (t, y)) :=
    congrArg (fun β ↦ SmoothBundleForm.eval₂ β (t, y) W W')
      (SmoothForm.mpullback_mpullback_of_comp_eq hq (contMDiff_translateAngles p)
        contMDiff_angleShift (contMDiff_actionAngleCover p) (translateAngles_comp_prodMap p)
        (symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)))
  -- Along `[·] × κ`, the pullback of `ω` by the translation is its pullback by `κ ∘ shift`.
  have e1 := (SmoothForm.eval₂_mpullback _ hq
    (SmoothForm.mpullback (fun x ↦ translateAngles p x.1 x.2) (contMDiff_translateAngles p)
      (symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))) (t, y)
      (Prod.mk (β := (ι → ℝ) × (ι → ℝ)) U.1 w)
      (Prod.mk (β := (ι → ℝ) × (ι → ℝ)) U'.1 w')).symm.trans (key _ _)
  rw [mfderiv_prodMap_coe_actionAngleCover p U w hw,
    mfderiv_prodMap_coe_actionAngleCover p U' w' hw'] at e1
  refine ((SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm.trans (e1.trans
    ((SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans
      ((SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans ?_))))
  -- The differentials of the shift produced by the pullback carry instance arguments of the product
  -- source that agree with those of `mfderiv_angleShift` only up to unfolding, so `rw` cannot match
  -- them syntactically.
  erw [mfderiv_angleShift, mfderiv_angleShift]
  refine (eval₂_symplecticForm_mfderiv_actionAngleCover p _ _ _).trans ?_
  rw [← hw, ← hw', eval₂_symplecticForm_mfderiv_actionAngleCover,
    mfderiv_torusActions_mfderiv_actionAngleCover, mfderiv_torusActions_mfderiv_actionAngleCover,
    dotProduct, dotProduct, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-! ### Translating the angles of a map -/

section Map

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [DecidableEq ι] {t : N → ι → AddCircle p}
  {Φ : N → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}

/-- **The pullback of the canonical form along a map with translated angles.** For smooth maps
`Φ : N → T*Tⁿ` and `t : N → Tⁿ`, the map `y ↦ T(t(y), Φ(y))` pulls `ω` back to
`Φ^* ω + ∑ j, dt_j ∧ d(I_j ∘ Φ)`. -/
theorem eval₂_mpullback_translateAngles_symplecticForm
    (ht : ContMDiff J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ t)
    (hΦ : ContMDiff J ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ)
    (y : N) (v w : TangentSpace J y) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback (fun y ↦ translateAngles p (t y) (Φ y))
        ((contMDiff_translateAngles p).comp (ht.prodMk hΦ))
        (symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))) y v w =
      SmoothBundleForm.eval₂ (SmoothForm.mpullback Φ hΦ
          (symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))) y v w +
        mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) t y v ⬝ᵥ
            mfderiv J 𝓘(ℝ, ι → ℝ) (torusActions p ∘ Φ) y w -
        mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) t y w ⬝ᵥ
            mfderiv J 𝓘(ℝ, ι → ℝ) (torusActions p ∘ Φ) y v := by
  have hty := (ht y).mdifferentiableAt (by simp)
  have hΦy := (hΦ y).mdifferentiableAt (by simp)
  have hI (u : TangentSpace J y) :
      mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) 𝓘(ℝ, ι → ℝ)
          (torusActions p) (Φ y)
          (mfderiv J ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) Φ y u) =
        mfderiv J 𝓘(ℝ, ι → ℝ) (torusActions p ∘ Φ) y u :=
    (mfderiv_comp_apply y ((contMDiff_torusActions p (Φ y)).mdifferentiableAt (by simp)) hΦy
      u).symm
  -- The differential of `y ↦ T(t(y), Φ(y))` is `dT ∘ (dt, dΦ)`.
  have hcomp (u : TangentSpace J y) :
      mfderiv J ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
          (fun y ↦ translateAngles p (t y) (Φ y)) y u =
        mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
            ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)))
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
          (fun x ↦ translateAngles p x.1 x.2) (t y, Φ y)
          (mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) t y u, mfderiv J
            ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) Φ y u) := by
    have h := mfderiv_comp_apply (f := fun y ↦ (t y, Φ y)) y
      ((contMDiff_translateAngles p (t y, Φ y)).mdifferentiableAt (by simp)) (hty.prodMk hΦy) u
    rw [mfderiv_prodMk hty hΦy] at h
    exact h
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, hcomp, hcomp]
  refine (eval₂_symplecticForm_mfderiv_translateAngles p (t y, Φ y) _ _).trans ?_
  rw [hI, hI]

/-- **Translating the angles by a closed gauge keeps the pulled-back form.** For smooth maps
`Φ : N → T*Tⁿ` and `t : N → Tⁿ`, the map `y ↦ T(t(y), Φ(y))` pulls the canonical form back to
the same form as `Φ` exactly when `t` is closed relative to the actions `I ∘ Φ`:
`dt(v) ⬝ᵥ d(I ∘ Φ)(w) = dt(w) ⬝ᵥ d(I ∘ Φ)(v)`, that is `∑ j, dt_j ∧ d(I_j ∘ Φ) = 0`. -/
theorem mpullback_translateAngles_symplecticForm_eq_iff
    (ht : ContMDiff J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ t)
    (hΦ : ContMDiff J ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ) :
    SmoothForm.mpullback (fun y ↦ translateAngles p (t y) (Φ y))
        ((contMDiff_translateAngles p).comp (ht.prodMk hΦ))
        (symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) =
      SmoothForm.mpullback Φ hΦ
        (symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) ↔
      ∀ y v w, mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) t y v ⬝ᵥ
          mfderiv J 𝓘(ℝ, ι → ℝ) (torusActions p ∘ Φ) y w =
        mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) t y w ⬝ᵥ
            mfderiv J 𝓘(ℝ, ι → ℝ) (torusActions p ∘ Φ) y v := by
  rw [SmoothBundleForm.ext_eval₂_iff]
  refine forall₃_congr fun y v w ↦ ?_
  rw [eval₂_mpullback_translateAngles_symplecticForm p ht hΦ, add_sub_assoc, add_eq_left,
    sub_eq_zero]

/-- **Translating the angles of a local diffeomorphism by a closed gauge.** If `Φ : N → T*Tⁿ` is a
local diffeomorphism and `t : N → Tⁿ` is smooth and closed relative to the actions
`I ∘ Φ`, then `y ↦ T(t(y), Φ(y))` is a local diffeomorphism: it pulls the canonical
form back to the nondegenerate form `Φ^* ω`, so its differentials are injective. -/
theorem isLocalDiffeomorph_translateAngles
    (ht : ContMDiff J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ t)
    (hΦ : IsLocalDiffeomorph J
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ)
    (hsymm : ∀ y v w,
      mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) t y v ⬝ᵥ
          mfderiv J 𝓘(ℝ, ι → ℝ) (torusActions p ∘ Φ) y w =
        mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) t y w ⬝ᵥ
            mfderiv J 𝓘(ℝ, ι → ℝ) (torusActions p ∘ Φ) y v) :
    IsLocalDiffeomorph J ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞
      (fun y ↦ translateAngles p (t y) (Φ y)) := by
  have hT : ContMDiff J ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞
      (fun y ↦ translateAngles p (t y) (Φ y)) :=
    (contMDiff_translateAngles p).comp (ht.prodMk hΦ.contMDiff)
  -- The translated map pulls `ω` back to the nondegenerate form `Φ^* ω`.
  have hnd : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback _ hT
      (symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))) := by
    rw [(mpullback_translateAngles_symplecticForm_eq_iff p ht hΦ.contMDiff).2 hsymm]
    exact (isSymplectic_symplecticForm (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (M := ι → AddCircle p)).isNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph hΦ
  intro y
  -- Use the dimension lemma for the identity projection, since the gauge lives on `N`.
  have hid := Manifold.IsSubmersion.id (I := J) (n := ∞) (M := N)
  have := ((hid.isSubmersionAt y).finiteDimensional_of_actionAngle p (hΦ y)).1
  have hy := ((hΦ y).isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint
  exact isLocalDiffeomorphAt_of_injective_mfderiv hT.contMDiffOn isOpen_univ (Set.mem_univ y)
    hy (by simp)
    (SmoothTwoForm.injective_mfderiv_of_isNondegenerate_mpullback hT hnd y)
    ((hΦ y).finrank_eq (by simp))

end Map

end CotangentBundle

/-! ### Translating the angles by a closed gauge on the base of a submersion -/

section Translation

open CotangentBundle Set

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]
  {π : M → B}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] {a : B → ι → ℝ}
  {Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
  {G : B → ι → AddCircle p}

variable (hΦ : IsLocalDiffeomorph I
    ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ)
  (hΦa : ∀ y, torusActions p (Φ y) = a (π y))

variable (hπ : Manifold.IsSubmersion I J ∞ π)
  (hΦm : ContMDiff I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
    𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ)
  (hG : ContMDiffOn J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ G (range π))
  (hGs : ∀ b ∈ range π, ∀ v w,
    mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) G b v ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b w =
      mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) G b w ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b v)

include hπ hΦa hG hGs

omit [IsManifold I ∞ M] in
include hΦm in
/-- A gauge `G` closed in the actions `a` on the image of `π` gives a gauge `G ∘ π` closed in
the actions `I ∘ Φ = a ∘ π` on `M`. -/
private theorem mfderiv_comp_dotProduct_comm_of_actionAngle
    (y : M) (v w : TangentSpace I y) :
    mfderiv I (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (G ∘ π) y v ⬝ᵥ
        mfderiv I 𝓘(ℝ, ι → ℝ) (torusActions p ∘ Φ) y w =
      mfderiv I (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (G ∘ π) y w ⬝ᵥ
          mfderiv I 𝓘(ℝ, ι → ℝ) (torusActions p ∘ Φ) y v := by
  have ha := (hπ.contMDiffAt_of_actionAngle p hΦa hΦm (π y)
    (mem_range_self y)).mdifferentiableAt (by simp)
  have hy := hπ.isOpenMap.isOpen_range.mem_nhds (mem_range_self y)
  have hGy := (hG.contMDiffAt hy).mdifferentiableAt (by simp)
  have hdπ := (hπ.contMDiff y).mdifferentiableAt (n := ∞) (by simp)
  rw [torusActions_comp_eq_of_actionAngle p hΦa, mfderiv_comp_apply y hGy hdπ,
    mfderiv_comp_apply y hGy hdπ, mfderiv_comp_apply y ha hdπ, mfderiv_comp_apply y ha hdπ]
  exact hGs (π y) (mem_range_self y) _ _

include hΦ in
/-- **Translating the angles by a closed gauge gives a local diffeomorphism.** Suppose the
actions of a local diffeomorphism `Φ` factor as `a ∘ π` through a submersion `π` with boundaryless
source model. If `G : B → Tⁿ` is smooth and closed in the actions `a` on the image of `π`, then
`x ↦ T(G(π x), Φ x)` is a local diffeomorphism. -/
theorem _root_.Manifold.IsSubmersion.isLocalDiffeomorph_translateAngles_of_actionAngle :
    IsLocalDiffeomorph I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞
      (fun x ↦ translateAngles p (G (π x)) (Φ x)) :=
  isLocalDiffeomorph_translateAngles p (hG.comp_contMDiff hπ.contMDiff mem_range_self) hΦ
    (mfderiv_comp_dotProduct_comm_of_actionAngle p hΦa hπ hΦ.contMDiff hG hGs)

include hΦm in
/-- **Translating the angles by a closed gauge preserves the pullback of the canonical form.**
If the actions of a smooth map `Φ` descend along `π`, then translating by a gauge smooth and
closed in those actions on the image of `π` leaves `Φ^* ω` unchanged. -/
theorem _root_.Manifold.IsSubmersion.mpullback_translateAngles_symplecticForm_of_actionAngle :
    SmoothForm.mpullback (fun x ↦ translateAngles p (G (π x)) (Φ x))
        ((contMDiff_translateAngles p).comp
          ((hG.comp_contMDiff hπ.contMDiff mem_range_self).prodMk hΦm))
        (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (ι → AddCircle p)) =
      SmoothForm.mpullback Φ hΦm
        (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (ι → AddCircle p)) :=
  (mpullback_translateAngles_symplecticForm_eq_iff p
    (hG.comp_contMDiff hπ.contMDiff mem_range_self) hΦm).2
    (mfderiv_comp_dotProduct_comm_of_actionAngle p hΦa hπ hΦm hG hGs)

end Translation

end TauCeti
