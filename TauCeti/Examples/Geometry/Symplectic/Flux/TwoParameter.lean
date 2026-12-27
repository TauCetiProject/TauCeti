/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.TwoParameter
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Geometry.Symplectic.Standard.Compatible
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Manifold.Plane

/-!
# Examples: the two-parameter flux identity for a family of shears of the plane

On the plane `ℝ²` with the area form `ω = dx ∧ dy` (`planeForm`, the constant form of
`stdSymplecticForm`), consider the two-parameter family

`φ_(t, u)(x, y) = (x + t, y + u x)`

(`shearFamily`): a translation in the `x`-direction after a vertical shear, jointly smooth in
`((t, u), (x, y))` (`contMDiff_uncurry_shearFamily`). Its differential is the shear
`(v₁, v₂) ↦ (v₁, v₂ + u v₁)` (`fromTangentSpace_mfderiv_shearFamily`), of determinant one, so every
`φ_(t, u)` is symplectic (`isSymplecticMap_shearFamily`). This file computes, for this family, every
term of the two-parameter identity for flux forms

`∂_u β_t - ∂_t β_u = d (ω(X, Y) ∘ φ)`

(`TauCeti.SmoothForm.IsClosed.deriv_sub_deriv_eq_mvfderiv_eulerianField`), and checks its sign.
The parameters are ordered `(t, u)`, as in that identity. Tangent vectors of the plane are read in
the model `ℝ × ℝ` through `NormedSpace.fromTangentSpace`.

* **The Eulerian velocity fields.** The field of `t ↦ φ_(t, u)` is the constant field `X = ∂_x`
  (`eulerianField_shearFamily_fst`), and the field of `u ↦ φ_(t, u)` is `Y = (x' - t) ∂_y` at the
  point `(x', y')` (`eulerianField_shearFamily_snd`): the point `φ_(t, u)(x, y)` moves with
  velocity `x ∂_y` as `u` varies, and `x = x' - t` there.
* **The pulled-back contractions.** `ω(X, Y) ∘ φ` is the coordinate `x`
  (`planeForm_eulerianField_shearFamily`). The one-form `β_t = φ^* ι_X ω` is `dy + u dx`
  (`planeForm_eulerianField_fst_mfderiv_shearFamily`) and `β_u = φ^* ι_Y ω` is `-x dx`
  (`planeForm_eulerianField_snd_mfderiv_shearFamily`).
* **The identity.** Hence `∂_u β_t - ∂_t β_u = dx - 0 = dx`
  (`deriv_sub_deriv_planeForm_shearFamily`), which is the differential of the coordinate
  `x = ω(X, Y) ∘ φ` (`mvfderiv_planeForm_eulerianField_shearFamily`). These two computations do not
  use the general identity, which they confirm on this family. Reversing the sign of the right-hand
  side would give `-dx`, which differs from `dx` on every vector with nonzero `x`-component
  (`deriv_sub_deriv_planeForm_shearFamily_ne_neg`).

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Chapter 3 (the flux homomorphism and its homotopy invariance).
-/

public section

noncomputable section

open scoped Manifold ContDiff

open NormedSpace (fromTangentSpace fromTangentSpace_symm_apply)

namespace TauCeti.Examples.FluxTwoParameter

/-- The area form `dx ∧ dy` of the plane, the constant smooth form of the standard symplectic form
of `ℝ × ℝ`. -/
abbrev planeForm : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  (stdSymplecticForm (V := ℝ)).constSmooth

/-- The two-parameter family of maps `φ_(t, u)(x, y) = (x + t, y + u x)` of the plane, a translation
by `t` in the `x`-direction after the vertical shear `(x, y) ↦ (x, y + u x)`. -/
def shearFamily (q : ℝ × ℝ) : ℝ × ℝ ≃ ℝ × ℝ where
  toFun p := (p.1 + q.1, p.2 + q.2 * p.1)
  invFun p := (p.1 - q.1, p.2 - q.2 * (p.1 - q.1))
  left_inv p := by
    ext
    · simp
    · simp
  right_inv p := by
    ext
    · simp
    · simp

@[simp]
theorem shearFamily_apply (q p : ℝ × ℝ) :
    shearFamily q p = (p.1 + q.1, p.2 + q.2 * p.1) :=
  (rfl)

@[simp]
theorem shearFamily_symm_apply (q p : ℝ × ℝ) :
    (shearFamily q).symm p = (p.1 - q.1, p.2 - q.2 * (p.1 - q.1)) :=
  (rfl)

/-- The family is jointly smooth in the parameters and the point. -/
theorem contMDiff_uncurry_shearFamily :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ shearFamily z.1 z.2) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
  simp only [shearFamily_apply]
  fun_prop

/-- The map `φ_(t, u)` has derivative the shear `(v₁, v₂) ↦ (v₁, v₂ + u v₁)` at every point. -/
theorem hasFDerivAt_shearFamily (q p : ℝ × ℝ) :
    HasFDerivAt (shearFamily q)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  -- The map is the shear plus the constant translation `(t, 0)`.
  have h : ⇑(shearFamily q) = fun p ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ + q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p + (q.1, 0) := by
    funext p
    ext <;> simp
  rw [h]
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ + q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.add_const _

/-- The differential of `φ_(t, u)` is the shear `(v₁, v₂) ↦ (v₁, v₂ + u v₁)`, read in the model
`ℝ × ℝ`. -/
theorem fromTangentSpace_mfderiv_shearFamily (q p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    fromTangentSpace (shearFamily q p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (shearFamily q) p v) =
      ((fromTangentSpace p v).1, (fromTangentSpace p v).2 + q.2 * (fromTangentSpace p v).1) := by
  rw [(hasFDerivAt_shearFamily q p).mfderiv_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp

/-- Every map of the family preserves the area form: its differential is a shear, of determinant
one. -/
theorem isSymplecticMap_shearFamily (q : ℝ × ℝ) :
    planeForm.IsSymplecticMap planeForm (shearFamily q) := by
  refine SmoothTwoForm.isSymplecticMap_iff.2 fun p v w ↦ ?_
  have hv := fromTangentSpace_mfderiv_shearFamily q p v
  have hw := fromTangentSpace_mfderiv_shearFamily q p w
  simp only [NormedSpace.fromTangentSpace_apply] at hv hw
  rw [eval₂_constSmooth_stdSymplecticForm, eval₂_constSmooth_stdSymplecticForm, hv, hw]
  ring

/-- The Eulerian velocity field of `t ↦ φ_(t, u)` is the constant field `X = ∂_x`. -/
theorem eulerianField_shearFamily_fst (t u : ℝ) (p : ℝ × ℝ) :
    eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (s, u)) t p =
      (fromTangentSpace p).symm (1, 0) := by
  rw [eulerianField_def, Manifold.curveVelocity_eq_deriv, fromTangentSpace_symm_apply]
  -- The point `φ_(t, u)⁻¹ p` moves along the horizontal line `s ↦ (a + s, b + u a)`.
  set a := ((shearFamily (t, u)).symm p).1
  set b := ((shearFamily (t, u)).symm p).2
  have h : HasDerivAt (fun s ↦ shearFamily (s, u) ((shearFamily (t, u)).symm p))
      ((1 : ℝ), (0 : ℝ)) t := by
    simp only [shearFamily_apply]
    exact ((hasDerivAt_id t).const_add a).prodMk (hasDerivAt_const t (b + u * a))
  exact h.deriv

/-- The Eulerian velocity field of `u ↦ φ_(t, u)` is `Y = (x' - t) ∂_y` at the point
`(x', y')`. -/
theorem eulerianField_shearFamily_snd (t u : ℝ) (p : ℝ × ℝ) :
    eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (t, s)) u p =
      (fromTangentSpace p).symm (0, p.1 - t) := by
  rw [eulerianField_def, Manifold.curveVelocity_eq_deriv, fromTangentSpace_symm_apply]
  -- The point `φ_(t, u)⁻¹ p = (a, b)` moves along the vertical line `s ↦ (a + t, b + s a)`, and
  -- `a = p.1 - t`.
  set a := ((shearFamily (t, u)).symm p).1 with ha
  set b := ((shearFamily (t, u)).symm p).2
  have h : HasDerivAt (fun s ↦ shearFamily (t, s) ((shearFamily (t, u)).symm p))
      ((0 : ℝ), a) u := by
    simp only [shearFamily_apply]
    exact (hasDerivAt_const u (a + t)).prodMk ((hasDerivAt_mul_const a).const_add b)
  rw [h.deriv, ha, shearFamily_symm_apply]

/-- The function `ω(X, Y) ∘ φ` of the two-parameter identity is the coordinate `x`. -/
theorem planeForm_eulerianField_shearFamily (t u : ℝ) (p : ℝ × ℝ) :
    planeForm.val (shearFamily (t, u) p)
        ![eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (s, u)) t (shearFamily (t, u) p),
          eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (t, s)) u (shearFamily (t, u) p)] =
      p.1 := by
  rw [← SmoothBundleForm.eval₂_apply, eval₂_constSmooth_stdSymplecticForm,
    eulerianField_shearFamily_fst, eulerianField_shearFamily_snd]
  simp [fromTangentSpace_symm_apply]

/-- The pulled-back contraction `β_t = φ^* ι_X ω` is the one-form `dy + u dx`. -/
theorem planeForm_eulerianField_fst_mfderiv_shearFamily (t u : ℝ) (p : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    planeForm.val (shearFamily (t, u) p)
        ![eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (s, u)) t (shearFamily (t, u) p),
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (shearFamily (t, u)) p v] =
      (fromTangentSpace p v).2 + u * (fromTangentSpace p v).1 := by
  have hv := fromTangentSpace_mfderiv_shearFamily (t, u) p v
  simp only [NormedSpace.fromTangentSpace_apply] at hv ⊢
  rw [← SmoothBundleForm.eval₂_apply, eval₂_constSmooth_stdSymplecticForm,
    eulerianField_shearFamily_fst, hv]
  simp [fromTangentSpace_symm_apply]

/-- The pulled-back contraction `β_u = φ^* ι_Y ω` is the one-form `-x dx`. -/
theorem planeForm_eulerianField_snd_mfderiv_shearFamily (t u : ℝ) (p : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    planeForm.val (shearFamily (t, u) p)
        ![eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (t, s)) u (shearFamily (t, u) p),
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (shearFamily (t, u)) p v] =
      -(p.1 * (fromTangentSpace p v).1) := by
  have hv := fromTangentSpace_mfderiv_shearFamily (t, u) p v
  simp only [NormedSpace.fromTangentSpace_apply] at hv ⊢
  rw [← SmoothBundleForm.eval₂_apply, eval₂_constSmooth_stdSymplecticForm,
    eulerianField_shearFamily_snd, hv]
  simp [fromTangentSpace_symm_apply]

/-- The left-hand side of the two-parameter identity for the shear family:
`∂_u β_t - ∂_t β_u = dx`, here evaluated on a tangent vector `v`. -/
theorem deriv_sub_deriv_planeForm_shearFamily (t u : ℝ) (p : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    deriv (fun u' ↦ planeForm.val (shearFamily (t, u') p)
        ![eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (s, u')) t (shearFamily (t, u') p),
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (shearFamily (t, u')) p v]) u -
      deriv (fun t' ↦ planeForm.val (shearFamily (t', u) p)
        ![eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (t', s)) u (shearFamily (t', u) p),
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (shearFamily (t', u)) p v]) t =
      (fromTangentSpace p v).1 := by
  simp_rw [planeForm_eulerianField_fst_mfderiv_shearFamily,
    planeForm_eulerianField_snd_mfderiv_shearFamily]
  rw [deriv_const, sub_zero]
  exact ((hasDerivAt_mul_const _).const_add _).deriv

/-- The right-hand side of the two-parameter identity for the shear family: the differential of
`ω(X, Y) ∘ φ = x` is `dx`. -/
theorem mvfderiv_planeForm_eulerianField_shearFamily (t u : ℝ) (p : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y ↦ planeForm.val (shearFamily (t, u) y)
        ![eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (s, u)) t (shearFamily (t, u) y),
          eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (t, s)) u (shearFamily (t, u) y)]) p v =
      (fromTangentSpace p v).1 := by
  simp_rw [planeForm_eulerianField_shearFamily]
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, fderiv_fst]
  simp

/-- **The sign of the two-parameter identity.** For the shear family, `∂_u β_t - ∂_t β_u` is
`+ d (ω(X, Y) ∘ φ)`, as in `TauCeti.SmoothForm.IsClosed.deriv_sub_deriv_eq_mvfderiv_eulerianField`,
and not its negative: on every tangent vector with nonzero `x`-component, the two differ. -/
theorem deriv_sub_deriv_planeForm_shearFamily_ne_neg (t u : ℝ) (p : ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (hv : (fromTangentSpace p v).1 ≠ 0) :
    deriv (fun u' ↦ planeForm.val (shearFamily (t, u') p)
        ![eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (s, u')) t (shearFamily (t, u') p),
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (shearFamily (t, u')) p v]) u -
      deriv (fun t' ↦ planeForm.val (shearFamily (t', u) p)
        ![eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (t', s)) u (shearFamily (t', u) p),
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (shearFamily (t', u)) p v]) t ≠
      -mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y ↦ planeForm.val (shearFamily (t, u) y)
        ![eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (s, u)) t (shearFamily (t, u) y),
          eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (t, s)) u (shearFamily (t, u) y)])
        p v := by
  rw [deriv_sub_deriv_planeForm_shearFamily, mvfderiv_planeForm_eulerianField_shearFamily]
  intro h
  exact hv (by linarith)

-- The family satisfies the hypotheses of the general two-parameter identity, so its two sides,
-- computed directly above, agree also by that identity.
example (t u : ℝ) (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    deriv (fun u' ↦ planeForm.val (shearFamily (t, u') p)
        ![eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (s, u')) t (shearFamily (t, u') p),
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (shearFamily (t, u')) p v]) u -
      deriv (fun t' ↦ planeForm.val (shearFamily (t', u) p)
        ![eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (t', s)) u (shearFamily (t', u) p),
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (shearFamily (t', u)) p v]) t =
      mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y ↦ planeForm.val (shearFamily (t, u) y)
        ![eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (s, u)) t (shearFamily (t, u) y),
          eulerianField 𝓘(ℝ, ℝ × ℝ) (fun s ↦ shearFamily (t, s)) u (shearFamily (t, u) y)]) p v :=
  (SymplecticForm.isClosed_constSmooth _).deriv_sub_deriv_eq_mvfderiv_eulerianField shearFamily
    contMDiff_uncurry_shearFamily t u p v

end TauCeti.Examples.FluxTwoParameter
