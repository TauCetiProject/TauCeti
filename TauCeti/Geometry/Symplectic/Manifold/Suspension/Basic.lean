/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.MappingTorus.ClosedOrbit
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.DeRham.Wedge

/-!
# The symplectic form of a symplectic suspension

Let `φ : M ≃ₘ⟮I, I⟯ M` be a diffeomorphism of a locally compact Hausdorff smooth manifold preserving
a two-form `σ`, and let `Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its smooth mapping torus
(`TauCeti.SmoothMappingTorus φ`), with time form `dt` and fiber form `σ_v`. On the product
`X_φ = (ℝ / ℤ)_s × Y_φ` of a second circle with the mapping torus, this file defines the two-form

`Ω = ds ∧ dt + σ_v`

(`TauCeti.SmoothMappingTorus.suspensionForm φ σ hσ`), where `ds` and `dt`, `σ_v` are pulled back
along the two projections of `X_φ`.

In the coordinates `(s, t, x)` of `ℝ × ℝ × M`, through the local diffeomorphism
`(t, x) ↦ [t, x]` onto `Y_φ`, the form `Ω` is `ds ∧ dt + σ`: it pairs `a ∂_s + b ∂_t + v` with
`a' ∂_s + b' ∂_t + v'` to `a b' - a' b + σ(v, v')`
(`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_mk`). Hence `Ω` is fiberwise nondegenerate
exactly when `σ` is. More generally, for any two-form `τ` on `Y_φ`, the form `ds ∧ dt + τ` is
nondegenerate exactly when `τ` restricts to a nondegenerate form on every fibre `x ↦ [t, x]`
(`TauCeti.SmoothMappingTorus.isNondegenerate_wedge_timeForm_add_mpullback_snd_iff`), whatever
its values on `∂_t`, and it is closed exactly when `τ` is
(`TauCeti.SmoothMappingTorus.isClosed_wedge_timeForm_add_mpullback_snd_iff`); the fiber form `σ_v`
is the case `τ = σ_v`, which restricts to `σ` on every fibre. Since `σ_v` is closed exactly when
`σ` is, `Ω` is closed exactly when `σ` is. So a symplectomorphism `φ` of a symplectic manifold
`(M, σ)` makes `(X_φ, Ω)` a symplectic manifold. No compactness of `M` is needed.

On the mapping torus itself the fiber form `σ_v` of a nondegenerate `σ` is degenerate in exactly
one direction: its kernel at every point is the line spanned by the vector field `T = ∂_t`
(`TauCeti.SmoothMappingTorus.ker_bilinFormAt_fiberForm`).

A point `x` of period `d` of `φ` gives a closed orbit `γ : ℝ / dℤ → Y_φ`, `[t] ↦ [t, x]`, of the
suspension flow, and with it the orbit torus

`u : (ℝ / ℤ) × (ℝ / dℤ) → X_φ`, `(s, θ) ↦ (s, γ θ)`

(`TauCeti.SmoothMappingTorus.orbitTorus φ h`). Its image is the product of the `s`-circle with the
image of `γ`, and it is a smooth embedding exactly when `d` is the least period of `x`. The fiber
form `σ_v` vanishes on it, so `u` pulls `Ω` back to the product `ds ∧ dt_d` of the time forms of
the two circles. The period `d` need not be the least period: for a multiple of it the orbit torus
has the same image, which it traverses several times, and the formula for the pullback of `Ω`
holds with that `d`.

## Main definitions

* `TauCeti.SmoothMappingTorus.suspensionForm φ σ hσ`: the two-form `Ω = ds ∧ dt + σ_v` on
  `(ℝ / ℤ) × Y_φ`.

## Main results

* `TauCeti.SmoothMappingTorus.eval₂_wedge_timeForm_add_mpullback_snd`,
  `TauCeti.SmoothMappingTorus.eval₂_wedge_timeForm_add_mpullback_snd_mk`: the evaluation of
  `ds ∧ dt + τ`, for any two-form `τ` on `Y_φ`, through the components of the tangent vectors and
  in the coordinates `(s, t, x)`.
* `TauCeti.SmoothMappingTorus.mpullback_fst_timeForm_apply_symm_tangentSpaceProdEquiv`,
  `TauCeti.SmoothMappingTorus.mpullback_snd_timeForm_apply_symm_tangentSpaceProdEquiv`: in the
  coordinates `(s, t, x)`, the circle form `ds` and the time form `dt` send `a ∂_s + b ∂_t + v` to
  `a` and to `b`.
* `TauCeti.SmoothMappingTorus.linearIndependent_mpullback_fst_timeForm_mpullback_snd_timeForm`:
  for `M` nonempty, `ds` and `dt` are linearly independent.
* `TauCeti.SmoothMappingTorus.eval₂_suspensionForm`: the evaluation of `Ω` on two tangent vectors
  of `(ℝ / ℤ) × Y_φ`, through their components.
* `TauCeti.SmoothMappingTorus.eval₂_suspensionForm_mk`: in the coordinates `(s, t, x)`, `Ω` pairs
  `a ∂_s + b ∂_t + v` with `a' ∂_s + b' ∂_t + v'` to `a b' - a' b + σ(v, v')`.
* `TauCeti.SmoothMappingTorus.exists_eq_symm_tangentSpaceProdEquiv`,
  `TauCeti.SmoothMappingTorus.symm_tangentSpaceProdEquiv_eq_zero_iff`: every tangent vector of
  `(ℝ / ℤ) × Y_φ` at `(θ, [t, x])` is `a ∂_s + b ∂_t + v` in the coordinates `(s, t, x)`, and it
  vanishes exactly when `a`, `b` and `v` do.
* `TauCeti.SmoothMappingTorus.ker_bilinFormAt_fiberForm`: the kernel of the fiber form `σ_v` of a
  nondegenerate `σ` is the line spanned by `T = ∂_t`.
* `TauCeti.SmoothMappingTorus.mpullback_prodMap_map_suspensionForm`: for a smooth map `g`
  intertwining `φ` and `ψ`, the map `(θ, [t, x]) ↦ (θ, [t, g x])` pulls the form `Ω` built from
  `τ` back to the form `Ω` built from `g^* τ`. So a conjugacy of symplectomorphisms that is itself
  a symplectomorphism induces a symplectomorphism of the suspensions.
* `TauCeti.SmoothMappingTorus.isNondegenerate_wedge_timeForm_add_mpullback_snd_iff`,
  `TauCeti.SmoothMappingTorus.isClosed_wedge_timeForm_add_mpullback_snd_iff`: `ds ∧ dt + τ` is
  nondegenerate exactly when `τ` is nondegenerate on every fibre, and closed exactly when `τ` is.
* `TauCeti.SmoothMappingTorus.isClosed_suspensionForm_iff`,
  `TauCeti.SmoothMappingTorus.isNondegenerate_suspensionForm_iff`,
  `TauCeti.SmoothMappingTorus.isSymplectic_suspensionForm_iff`: `Ω` is closed, nondegenerate or
  symplectic exactly when `σ` is.
* `TauCeti.SmoothMappingTorus.mpullback_orbitTorus_mpullback_snd_fiberForm`,
  `TauCeti.SmoothMappingTorus.mpullback_orbitTorus_wedge_timeForm`,
  `TauCeti.SmoothMappingTorus.mpullback_orbitTorus_suspensionForm`: the orbit torus pulls `σ_v`
  back to zero, and both `ds ∧ dt` and `Ω` back to `ds ∧ dt_d`.
* `TauCeti.SmoothMappingTorus.finrank_eq_two_of_finrank_prod_prod`: if the model space
  `ℝ × (ℝ × E)` of `X_φ` has dimension four, then the fibre model space `E` has dimension two.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354 (the form `ds ∧ dt + ω_φ` on `ℝ × Y_φ`).
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  (φ : M ≃ₘ⟮I, I⟯ M)

/-- If the model space `ℝ × (ℝ × E)` of `X_φ = (ℝ / ℤ) × Y_φ` has dimension four, then the model
space `E` of the fibre has dimension two. -/
theorem finrank_eq_two_of_finrank_prod_prod (hW : Module.finrank ℝ (ℝ × (ℝ × E)) = 4) :
    Module.finrank ℝ E = 2 := by
  by_cases hE : FiniteDimensional ℝ E
  · simp only [Module.finrank_prod, Module.finrank_self] at hW
    omega
  · have : ¬Module.Finite ℝ (ℝ × (ℝ × E)) := fun _ ↦ hE <|
      Module.Finite.of_surjective (LinearMap.snd ℝ ℝ E ∘ₗ LinearMap.snd ℝ ℝ (ℝ × E))
        fun x ↦ ⟨(0, 0, x), rfl⟩
    rw [Module.finrank_of_not_finite this] at hW
    omega

/-- The two-form `Ω = ds ∧ dt + σ_v` on the product `(ℝ / ℤ)_s × Y_φ` of a circle with the mapping
torus `Y_φ` of a diffeomorphism `φ` preserving the two-form `σ`. Here `ds` is the time form of the
circle factor, and `dt` and `σ_v` are the time form and the fiber form of `σ` on `Y_φ`. When `σ` is
symplectic, so is `Ω` (`TauCeti.SmoothMappingTorus.isSymplectic_suspensionForm_iff`). -/
def suspensionForm (σ : SmoothTwoForm I M) (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) :
    SmoothTwoForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) :=
  SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
      (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
    SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)

variable {φ} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}

/-- The form `Ω` is the sum of the wedge `ds ∧ dt` of the pulled back time forms and of the pulled
back fiber form `σ_v`. -/
theorem suspensionForm_def :
    suspensionForm φ σ hσ =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ) :=
  (rfl)

/-- The form `ds ∧ dt + τ` on `(ℝ / ℤ) × Y_φ`, built from any two-form `τ` on `Y_φ`, evaluated on
two tangent vectors through their circle and mapping torus components. -/
theorem eval₂_wedge_timeForm_add_mpullback_snd
    (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ))
    (p : UnitAddCircle × SmoothMappingTorus φ) (v w : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) p) :
    SmoothBundleForm.eval₂
        (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
            (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
          SmoothForm.mpullback Prod.snd contMDiff_snd τ) p v w =
      (AddCircle.timeForm 1).val p.1 ![(Manifold.tangentSpaceProdEquiv p v).1] *
          (timeForm φ).val p.2 ![(Manifold.tangentSpaceProdEquiv p w).2] -
        (AddCircle.timeForm 1).val p.1 ![(Manifold.tangentSpaceProdEquiv p w).1] *
          (timeForm φ).val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] +
        SmoothBundleForm.eval₂ τ p.2 (Manifold.tangentSpaceProdEquiv p v).2
          (Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_wedge_one_one, SmoothForm.eval₂_mpullback_snd]
  simp only [SmoothForm.mpullback_fst_apply, SmoothForm.mpullback_snd_apply,
    Matrix.vec_single_eq_const]

/-- The form `Ω = ds ∧ dt + σ_v` evaluated on two tangent vectors of `(ℝ / ℤ) × Y_φ`, through their
circle and mapping torus components. -/
theorem eval₂_suspensionForm (p : UnitAddCircle × SmoothMappingTorus φ)
    (v w : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) p) :
    SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) p v w =
      (AddCircle.timeForm 1).val p.1 ![(Manifold.tangentSpaceProdEquiv p v).1] *
          (timeForm φ).val p.2 ![(Manifold.tangentSpaceProdEquiv p w).2] -
        (AddCircle.timeForm 1).val p.1 ![(Manifold.tangentSpaceProdEquiv p w).1] *
          (timeForm φ).val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] +
        SmoothBundleForm.eval₂ (fiberForm φ σ hσ) p.2 (Manifold.tangentSpaceProdEquiv p v).2
          (Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [suspensionForm_def, eval₂_wedge_timeForm_add_mpullback_snd]

/-- In the coordinates `(s, t, x)` of `ℝ × ℝ × M`, the form `ds ∧ dt + τ` built from any two-form
`τ` on `Y_φ` pairs, at `(θ, [t, x])`, the vector `a ∂_s + b ∂_t + v` with `a' ∂_s + b' ∂_t + v'`
to `a b' - a' b + τ(b ∂_t + v, b' ∂_t + v')`. Here `b ∂_t + v` is the image of the tangent vector
`(b, v)` of `ℝ × M` under the differential of `(t, x) ↦ [t, x]`. -/
theorem eval₂_wedge_timeForm_add_mpullback_snd_mk
    (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) (θ : UnitAddCircle) (t : ℝ) (x : M)
    (a a' b b' : ℝ) (v v' : TangentSpace I x) :
    SmoothBundleForm.eval₂
        (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
            (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
          SmoothForm.mpullback Prod.snd contMDiff_snd τ) (θ, mk φ t x)
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))))
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a', mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b', v')))) =
      a * b' - a' * b + SmoothBundleForm.eval₂ τ (uncurry (mk φ) (t, x))
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b', v'))) := by
  rw [eval₂_wedge_timeForm_add_mpullback_snd]
  simp only [ContinuousLinearEquiv.apply_symm_apply, AddCircle.timeForm_apply]
  rw [timeForm_apply_mfderiv_uncurry_mk, timeForm_apply_mfderiv_uncurry_mk]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  -- The one-entry vectors `![a]` and `![a']` evaluate at `0` to `a` and `a'`.
  rfl

/-- The circle form `ds` of `(ℝ / ℤ) × Y_φ` sends `a ∂_s + b ∂_t + v` at `(θ, [t, x])`, in the
coordinates `(s, t, x)`, to `a`. -/
theorem mpullback_fst_timeForm_apply_symm_tangentSpaceProdEquiv (θ : UnitAddCircle) (t : ℝ)
    (x : M) (a b : ℝ) (v : TangentSpace I x) :
    (SmoothForm.mpullback (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) Prod.fst contMDiff_fst
        (AddCircle.timeForm 1)).val (θ, mk φ t x)
        ![(Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))] = a := by
  simp only [SmoothForm.mpullback_fst_apply, AddCircle.timeForm_apply, Matrix.cons_val_zero,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The time form `dt` of `(ℝ / ℤ) × Y_φ` sends `a ∂_s + b ∂_t + v` at `(θ, [t, x])`, in the
coordinates `(s, t, x)`, to `b`. -/
theorem mpullback_snd_timeForm_apply_symm_tangentSpaceProdEquiv (θ : UnitAddCircle) (t : ℝ)
    (x : M) (a b : ℝ) (v : TangentSpace I x) :
    (SmoothForm.mpullback (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) Prod.snd contMDiff_snd (timeForm φ)).val
        (θ, mk φ t x)
        ![(Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))] = b := by
  have h := timeForm_apply_mfderiv_uncurry_mk φ t x
    ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))
  simp only [ContinuousLinearEquiv.apply_symm_apply, timeForm_apply] at h
  simp only [SmoothForm.mpullback_snd_apply, timeForm_apply, Matrix.cons_val_zero,
    ContinuousLinearEquiv.apply_symm_apply]
  -- `h` is the goal, with the one-element family `![w]` evaluated at `0`.
  exact h

variable (φ) in
/-- **The circle and time forms are linearly independent.** When `M` is nonempty, the circle
form `ds` and the time form `dt` of `(ℝ / ℤ) × Y_φ` are linearly independent one-forms. -/
theorem linearIndependent_mpullback_fst_timeForm_mpullback_snd_timeForm [Nonempty M] :
    LinearIndependent ℝ ![SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1),
      SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)] := by
  obtain ⟨x⟩ := ‹Nonempty M›
  -- Evaluate at the vectors `∂_s` and `∂_t` of the point `([0], [0, x])`.
  let e : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ((0 : UnitAddCircle), mk φ 0 x) →
      (SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) ℝ 1 →ₗ[ℝ]
        ℝ) := fun V ↦
    { toFun := fun a ↦ a.val _ ![V]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  set D := mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (0, x)
  set V₁ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ((0 : UnitAddCircle), mk φ 0 x) :=
    (Manifold.tangentSpaceProdEquiv _).symm
      ((1 : ℝ), D ((Manifold.tangentSpaceProdEquiv (0, x)).symm ((0 : ℝ), 0)))
  set V₂ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ((0 : UnitAddCircle), mk φ 0 x) :=
    (Manifold.tangentSpaceProdEquiv _).symm
      ((0 : ℝ), D ((Manifold.tangentSpaceProdEquiv (0, x)).symm ((1 : ℝ), 0)))
  have h₁s : e V₁ (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1)) = 1 :=
    mpullback_fst_timeForm_apply_symm_tangentSpaceProdEquiv 0 0 x 1 0 0
  have h₁t : e V₁ (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) = 0 :=
    mpullback_snd_timeForm_apply_symm_tangentSpaceProdEquiv 0 0 x 1 0 0
  have h₂s : e V₂ (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1)) = 0 :=
    mpullback_fst_timeForm_apply_symm_tangentSpaceProdEquiv 0 0 x 0 1 0
  have h₂t : e V₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) = 1 :=
    mpullback_snd_timeForm_apply_symm_tangentSpaceProdEquiv 0 0 x 0 1 0
  refine LinearIndependent.pair_iff.2 fun c d hcd ↦ ⟨?_, ?_⟩
  · have h := congrArg (e V₁) hcd
    rw [map_add, map_smul, map_smul, h₁s, h₁t, map_zero, smul_eq_mul, smul_eq_mul] at h
    linarith
  · have h := congrArg (e V₂) hcd
    rw [map_add, map_smul, map_smul, h₂s, h₂t, map_zero, smul_eq_mul, smul_eq_mul] at h
    linarith

/-- In the coordinates `(s, t, x)` of `ℝ × ℝ × M`, the form `Ω` is `ds ∧ dt + σ`: at `(θ, [t, x])`
it pairs the vector `a ∂_s + b ∂_t + v` with `a' ∂_s + b' ∂_t + v'` to `a b' - a' b + σ(v, v')`.
Here `b ∂_t + v` is the image of the tangent vector `(b, v)` of `ℝ × M` under the differential of
`(t, x) ↦ [t, x]`. -/
theorem eval₂_suspensionForm_mk (θ : UnitAddCircle) (t : ℝ) (x : M) (a a' b b' : ℝ)
    (v v' : TangentSpace I x) :
    SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) (θ, mk φ t x)
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))))
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a', mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b', v')))) =
      a * b' - a' * b + SmoothBundleForm.eval₂ σ x v v' := by
  rw [suspensionForm_def, eval₂_wedge_timeForm_add_mpullback_snd_mk]
  refine congrArg (a * b' - a' * b + ·) ((eval₂_fiberForm_mfderiv_uncurry_mk t x _ _).trans ?_)
  simp only [ContinuousLinearEquiv.apply_symm_apply]

omit [T2Space M] [LocallyCompactSpace M] in
/-- Every tangent vector of `(ℝ / ℤ) × Y_φ` at `(θ, [t, x])` is `a ∂_s + b ∂_t + v` in the
coordinates `(s, t, x)`. -/
theorem exists_eq_symm_tangentSpaceProdEquiv [T2Space M] [LocallyCompactSpace M]
    (θ : UnitAddCircle) (t : ℝ) (x : M)
    (V : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (θ, mk φ t x)) :
    ∃ (a b : ℝ) (v : TangentSpace I x), V = (Manifold.tangentSpaceProdEquiv _).symm
      (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))) := by
  set e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) (θ, mk φ t x)
  set e' := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)
  obtain ⟨w, hw⟩ :=
    ((isLocalDiffeomorph_uncurry_mk φ).isInvertible_mfderiv (by simp) (t, x)).surjective (e V).2
  refine ⟨(e V).1, (e' w).1, (e' w).2, ?_⟩
  rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply, hw, Prod.mk.eta,
    ContinuousLinearEquiv.symm_apply_apply]

omit [T2Space M] [LocallyCompactSpace M] in
/-- In the coordinates `(s, t, x)`, the vector `a ∂_s + b ∂_t + v` vanishes exactly when `a`, `b`
and `v` do. -/
theorem symm_tangentSpaceProdEquiv_eq_zero_iff [T2Space M] [LocallyCompactSpace M]
    (θ : UnitAddCircle) (t : ℝ) (x : M) (a b : ℝ) (v : TangentSpace I x) :
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) (θ, mk φ t x)).symm
        (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))) = 0 ↔
      a = 0 ∧ b = 0 ∧ v = 0 := by
  set D := mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
  set e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) (θ, mk φ t x)
  set e' := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)
  have hD : Injective D :=
    ((isLocalDiffeomorph_uncurry_mk φ).isInvertible_mfderiv (by simp) (t, x)).injective
  constructor
  · intro h
    have h₁ := Prod.ext_iff.1 (e.symm.map_eq_zero_iff.1 h)
    have h₂ := Prod.ext_iff.1 (e'.symm.map_eq_zero_iff.1 (hD (h₁.2.trans D.map_zero.symm)))
    exact ⟨h₁.1, h₂.1, h₂.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact e.symm.map_eq_zero_iff.2
      (Prod.ext rfl ((congrArg D (e'.symm.map_eq_zero_iff.2 rfl)).trans D.map_zero))

/-- The fiber form `σ_v` of a nondegenerate two-form `σ` preserved by `φ` has kernel the line
spanned by the vector field `T = ∂_t` at every point of the mapping torus. -/
theorem ker_bilinFormAt_fiberForm (h : σ.IsNondegenerate) (y : SmoothMappingTorus φ) :
    LinearMap.ker ((fiberForm φ σ hσ).bilinFormAt y) = ℝ ∙ timeVectorField φ y := by
  obtain ⟨⟨t, x⟩, rfl⟩ : ∃ p : ℝ × M, mk φ p.1 p.2 = y := uncurry_mk_surjective φ y
  set D := mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
  set B := (fiberForm φ σ hσ).bilinFormAt (mk φ t x)
  -- The vector `T` pairs to zero with every vector.
  have hT : B (timeVectorField φ (mk φ t x)) = 0 := LinearMap.ext fun w' ↦ by
    rw [SmoothForm.bilinFormAt_apply, eval₂_fiberForm_timeVectorField_left, LinearMap.zero_apply]
  refine le_antisymm (fun w hw ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_ker.2 hT))
  obtain ⟨b, v, rfl⟩ := exists_mfderiv_uncurry_mk_eq φ t x w
  -- Pairing with the vectors `v'` tangent to the fiber gives `σ(v, v') = 0`, so `v = 0`.
  obtain rfl : v = 0 := (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 h) x v fun v' ↦ by
    have h₁ := eval₂_fiberForm_mfderiv_uncurry_mk (hτ := hσ) t x
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm (0, v'))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h₁
    have h₂ := LinearMap.congr_fun (LinearMap.mem_ker.1 hw)
      (D ((Manifold.tangentSpaceProdEquiv (t, x)).symm (0, v')))
    exact h₁.symm.trans ((SmoothForm.bilinFormAt_apply _ _ _ _).symm.trans
      (h₂.trans (LinearMap.zero_apply _)))
  -- The vector `b ∂_t` is the image of `(b, 0) = b • (1, 0)`.
  refine Submodule.mem_span_singleton.2
    ⟨b, (congrArg (b • ·) (timeVectorField_mk φ t x)).trans ?_⟩
  refine (D.map_smul b _).symm.trans (congrArg D
    (((Manifold.tangentSpaceProdEquiv (t, x)).symm.map_smul b _).symm.trans ?_))
  exact congrArg (Manifold.tangentSpaceProdEquiv (t, x)).symm (Prod.ext (mul_one b) (smul_zero b))

/-- On the fibre through `[t, x]`, the restriction of a two-form `τ` on `Y_φ` is `τ` on the
vectors `0 ∂_t + v`. -/
private theorem eval₂_mpullback_mk_eq (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ))
    (t : ℝ) (x : M) (v v' : TangentSpace I x) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback (mk φ t) (contMDiff_mk φ t) τ) x v v' =
      SmoothBundleForm.eval₂ τ (uncurry (mk φ) (t, x))
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v)))
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v'))) := by
  rw [SmoothForm.eval₂_mpullback, mfderiv_mk_apply φ (by simp), mfderiv_mk_apply φ (by simp)]
  -- The zero of the tangent line of `ℝ` is the real number `0`.
  rfl

omit [IsManifold I ∞ M] in
private theorem mfderiv_uncurry_mk_symm_zero (t : ℝ) (x : M) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), 0)) = 0 :=
  (congrArg _ ((Manifold.tangentSpaceProdEquiv (t, x)).symm.map_eq_zero_iff.2 rfl)).trans
    (map_zero _)

private theorem eval₂_mfderiv_uncurry_mk_symm_zero_left
    (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) (t : ℝ) (x : M)
    (w : TangentSpace (𝓘(ℝ).prod I) (uncurry (mk φ) (t, x))) :
    SmoothBundleForm.eval₂ τ (uncurry (mk φ) (t, x))
      (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), 0))) w = 0 := by
  rw [mfderiv_uncurry_mk_symm_zero]
  exact SmoothBundleForm.eval₂_zero_left τ _ w

private theorem eval₂_mfderiv_uncurry_mk_symm_zero_right
    (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) (t : ℝ) (x : M)
    (v : TangentSpace (𝓘(ℝ).prod I) (uncurry (mk φ) (t, x))) :
    SmoothBundleForm.eval₂ τ (uncurry (mk φ) (t, x)) v
      (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), 0))) = 0 := by
  rw [mfderiv_uncurry_mk_symm_zero]
  exact SmoothBundleForm.eval₂_zero_right τ _ v

/-- If `ds ∧ dt + τ` is nondegenerate, then so is the restriction of `τ` to every fibre: a vector
`v` in the kernel of the restriction at `[t, x]` gives the vector `-τ(v, ∂_t) ∂_s + v` in the
kernel of `ds ∧ dt + τ`. -/
private theorem isNondegenerate_mpullback_mk_of_isNondegenerate
    {τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)}
    (h : (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd τ :
          SmoothTwoForm (𝓘(ℝ).prod (𝓘(ℝ).prod I))
            (UnitAddCircle × SmoothMappingTorus φ)).IsNondegenerate) (t : ℝ) :
    SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (mk φ t) (contMDiff_mk φ t) τ) := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft] at h ⊢
  intro x v hv
  set β : ℝ := SmoothBundleForm.eval₂ τ (uncurry (mk φ) (t, x))
    (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v)))
    (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((1 : ℝ), 0))) with hβ
  have hW := h ((0 : UnitAddCircle), mk φ t x) ((Manifold.tangentSpaceProdEquiv _).symm
    (-β, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v)))) fun W ↦ by
    obtain ⟨a', b', v', rfl⟩ := exists_eq_symm_tangentSpaceProdEquiv _ _ _ W
    -- The vector `b' ∂_t + v'` is `b' • ∂_t + (0 ∂_t + v')`.
    have hsplit : (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)).symm (b', v') =
        b' • (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)).symm ((1 : ℝ), 0) +
          (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)).symm ((0 : ℝ), v') := by
      rw [← map_smul, ← map_add]
      refine congrArg _ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.smul_fst]
        -- `b' • 1 + 0` is `b' * 1 + 0` in the real tangent line.
        exact (by ring : b' = b' * 1 + 0)
      · simp
    have hv' := hv v'
    rw [eval₂_mpullback_mk_eq] at hv'
    rw [eval₂_wedge_timeForm_add_mpullback_snd_mk, hsplit, map_add, map_smul]
    rw [SmoothBundleForm.eval₂_add_right, SmoothBundleForm.eval₂_smul_right, ← hβ, hv',
      smul_eq_mul]
    ring
  exact ((symm_tangentSpaceProdEquiv_eq_zero_iff _ _ _ _ _ _).1 hW).2.2

/-- If the restriction of `τ` to every fibre is nondegenerate, then so is `ds ∧ dt + τ`: pairing a
vector `a ∂_s + b ∂_t + v` of its kernel with `∂_s`, with the vectors tangent to the fibre and with
`∂_t` gives `b = 0`, `v = 0` and `a = 0` in turn. -/
private theorem isNondegenerate_of_forall_isNondegenerate_mpullback_mk
    {τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)}
    (h : ∀ t : ℝ,
      SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (mk φ t) (contMDiff_mk φ t) τ)) :
    (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd τ :
          SmoothTwoForm (𝓘(ℝ).prod (𝓘(ℝ).prod I))
            (UnitAddCircle × SmoothMappingTorus φ)).IsNondegenerate := by
  simp only [SmoothTwoForm.isNondegenerate_iff_separatingLeft] at h ⊢
  rintro ⟨θ, y⟩ V hV
  obtain ⟨t, x, rfl⟩ : ∃ (t : ℝ) (x : M), mk φ t x = y :=
    let ⟨p, hp⟩ := uncurry_mk_surjective φ y; ⟨p.1, p.2, hp⟩
  obtain ⟨a, b, v, rfl⟩ := exists_eq_symm_tangentSpaceProdEquiv θ t x V
  have hb : b = 0 := by
    have h₁ := hV ((Manifold.tangentSpaceProdEquiv _).symm
      ((1 : ℝ), mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), 0))))
    rw [eval₂_wedge_timeForm_add_mpullback_snd_mk] at h₁
    rw [eval₂_mfderiv_uncurry_mk_symm_zero_right] at h₁
    linarith
  subst hb
  have hv : v = 0 := h t x v fun v' ↦ by
    have h₁ := hV ((Manifold.tangentSpaceProdEquiv _).symm
      ((0 : ℝ), mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v'))))
    rw [eval₂_wedge_timeForm_add_mpullback_snd_mk] at h₁
    rw [eval₂_mpullback_mk_eq]
    linarith
  subst hv
  have ha : a = 0 := by
    have h₁ := hV ((Manifold.tangentSpaceProdEquiv _).symm
      ((0 : ℝ), mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((1 : ℝ), 0))))
    rw [eval₂_wedge_timeForm_add_mpullback_snd_mk] at h₁
    rw [eval₂_mfderiv_uncurry_mk_symm_zero_left] at h₁
    linarith
  exact (symm_tangentSpaceProdEquiv_eq_zero_iff _ _ _ _ _ _).2 ⟨ha, rfl, rfl⟩

/-- The form `ds ∧ dt + τ` on `(ℝ / ℤ) × Y_φ`, built from a two-form `τ` on `Y_φ`, is fiberwise
nondegenerate exactly when `τ` restricts to a nondegenerate form on every fibre `x ↦ [t, x]` of the
mapping torus. Nothing is asked of the values of `τ` on the vector field `T = ∂_t`. -/
theorem isNondegenerate_wedge_timeForm_add_mpullback_snd_iff
    (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) :
    (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd τ :
          SmoothTwoForm (𝓘(ℝ).prod (𝓘(ℝ).prod I))
            (UnitAddCircle × SmoothMappingTorus φ)).IsNondegenerate ↔
      ∀ t : ℝ,
        SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (mk φ t) (contMDiff_mk φ t) τ) :=
  ⟨isNondegenerate_mpullback_mk_of_isNondegenerate,
    isNondegenerate_of_forall_isNondegenerate_mpullback_mk⟩

/-- The form `Ω = ds ∧ dt + σ_v` is fiberwise nondegenerate exactly when `σ` is. -/
@[simp]
theorem isNondegenerate_suspensionForm_iff :
    (suspensionForm φ σ hσ).IsNondegenerate ↔ σ.IsNondegenerate := by
  rw [suspensionForm_def, isNondegenerate_wedge_timeForm_add_mpullback_snd_iff]
  simp only [mpullback_mk_fiberForm, forall_const]

/-- The form `ds ∧ dt + τ` on `(ℝ / ℤ) × Y_φ`, built from a two-form `τ` on `Y_φ`, is closed
exactly when `τ` is. -/
theorem isClosed_wedge_timeForm_add_mpullback_snd_iff
    (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) :
    (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd τ :
          SmoothTwoForm (𝓘(ℝ).prod (𝓘(ℝ).prod I))
            (UnitAddCircle × SmoothMappingTorus φ)).IsClosed ↔ τ.IsClosed := by
  have hclosed {k : ℕ}
      {β : SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) ℝ k} :
      β ∈ closedForms _ _ k ↔ β.IsClosed :=
    (mem_closedForms (φ := β)).trans (SmoothForm.isClosed_def β).symm
  -- The wedge `ds ∧ dt` of closed forms is closed.
  have hdsdt : (SmoothForm.wedge
      (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
      (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ))).IsClosed :=
    hclosed.1 (SmoothForm.wedge_mpullback_fst_snd_mem_closedForms (AddCircle.isClosed_timeForm 1)
      (isClosed_timeForm φ))
  refine ⟨fun h ↦ ?_, fun h ↦ hdsdt.add (h.mpullback _ _)⟩
  -- Conversely, `τ` is the pullback of `(ds ∧ dt + τ) - ds ∧ dt` along the section `y ↦ (0, y)`.
  have h' := (h.sub hdsdt).mpullback (fun y ↦ ((0 : UnitAddCircle), y))
    (contMDiff_const.prodMk contMDiff_id)
  have hid : (Prod.snd ∘ fun y : SmoothMappingTorus φ ↦ ((0 : UnitAddCircle), y)) = id := rfl
  rw [add_sub_cancel_left, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp] at h'
  simpa only [hid, SmoothForm.mpullback_id, LinearMap.id_apply] using h'

/-- The form `Ω = ds ∧ dt + σ_v` is closed exactly when `σ` is. -/
@[simp]
theorem isClosed_suspensionForm_iff : (suspensionForm φ σ hσ).IsClosed ↔ σ.IsClosed := by
  rw [suspensionForm_def, isClosed_wedge_timeForm_add_mpullback_snd_iff, isClosed_fiberForm_iff]

/-- The form `Ω = ds ∧ dt + σ_v` is symplectic exactly when `σ` is. In particular a
symplectomorphism `φ` of a symplectic manifold `(M, σ)` makes `(ℝ / ℤ) × Y_φ` a symplectic
manifold. -/
@[simp]
theorem isSymplectic_suspensionForm_iff :
    (suspensionForm φ σ hσ).IsSymplectic ↔ σ.IsSymplectic :=
  ⟨fun h ↦ ⟨isClosed_suspensionForm_iff.1 h.isClosed,
      isNondegenerate_suspensionForm_iff.1 h.isNondegenerate⟩,
    fun h ↦ ⟨isClosed_suspensionForm_iff.2 h.isClosed,
      isNondegenerate_suspensionForm_iff.2 h.isNondegenerate⟩⟩

/-- For a smooth map `g` intertwining `φ` and `ψ`, the map `(θ, [t, x]) ↦ (θ, [t, g x])` of
`(ℝ / ℤ) × Y_φ` to `(ℝ / ℤ) × Y_ψ` pulls the form `Ω = ds ∧ dt + τ_v` back to the form
`Ω = ds ∧ dt + σ_v` of `σ = g^* τ`. -/
theorem mpullback_prodMap_map_suspensionForm {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    [LocallyCompactSpace N] {ψ : N ≃ₘ⟮J, J⟯ N} {g : M → N} (h : Semiconj g φ ψ)
    (hg : ContMDiff I J ∞ g) {τ : SmoothTwoForm J N}
    (hτ : SmoothForm.mpullback ψ ψ.contMDiff τ = τ) (hgτ : SmoothForm.mpullback g hg τ = σ) :
    SmoothForm.mpullback (Prod.map id (map φ ψ g h))
        (contMDiff_id.prodMap (contMDiff_map φ ψ g h hg)) (suspensionForm ψ τ hτ) =
      suspensionForm φ σ hσ := by
  have hm : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) ∞ (map φ ψ g h) := contMDiff_map φ ψ g h hg
  rw [suspensionForm_def, suspensionForm_def, map_add,
    SmoothForm.mpullback_prodMap_mpullback_snd contMDiff_id hm, mpullback_map_fiberForm h hg hτ hgτ]
  -- The wedge `ds ∧ dt` has degree `1 + 1`, which `rw` does not match with the degree `2` of `Ω`.
  refine congrArg (· + _) ((SmoothForm.mpullback_prodMap_wedge_mpullback_fst_snd (k := 1) (l := 1)
    contMDiff_id hm _ _).trans ?_)
  rw [SmoothForm.mpullback_id, LinearMap.id_apply, mpullback_map_timeForm φ ψ h hg]

/-! ### Orbit tori -/

section OrbitTorus

variable {d : ℕ} {x : M} (h : IsPeriodicPt φ d x) [Fact (0 < (d : ℝ))]

/-- The orbit torus pulls the wedge `ds ∧ dt` of the time forms of `(ℝ / ℤ) × Y_φ` back to
`ds ∧ dt_d`, the wedge of the time forms of the circles `ℝ / ℤ` and `ℝ / dℤ`. -/
@[simp]
theorem mpullback_orbitTorus_wedge_timeForm :
    SmoothForm.mpullback (orbitTorus φ h) (contMDiff_orbitTorus h)
        (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ))) =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm (d : ℝ))) := by
  simp only [orbitTorus_eq_prodMap]
  rw [SmoothForm.mpullback_prodMap_wedge_mpullback_fst_snd contMDiff_id (contMDiff_closedOrbit h),
    SmoothForm.mpullback_id, LinearMap.id_apply, mpullback_closedOrbit_timeForm]

/-- The orbit torus pulls the form `Ω = ds ∧ dt + σ_v` back to `ds ∧ dt_d`, the wedge of the time
forms of the circles `ℝ / ℤ` and `ℝ / dℤ`: the fiber form `σ_v` vanishes on it. -/
@[simp]
theorem mpullback_orbitTorus_suspensionForm :
    SmoothForm.mpullback (orbitTorus φ h) (contMDiff_orbitTorus h) (suspensionForm φ σ hσ) =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm (d : ℝ))) := by
  rw [suspensionForm_def, map_add, mpullback_orbitTorus_mpullback_snd_fiberForm h two_ne_zero,
    add_zero]
  exact mpullback_orbitTorus_wedge_timeForm h

end OrbitTorus

end SmoothMappingTorus

end TauCeti
