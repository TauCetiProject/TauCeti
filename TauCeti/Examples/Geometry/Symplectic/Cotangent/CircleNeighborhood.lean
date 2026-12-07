/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Cotangent
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ModelSpace
public import TauCeti.Geometry.Symplectic.Manifold.Plane

/-!
# Examples: the Lagrangian neighbourhood of the unit circle in the plane

The unit circle is a compact Lagrangian submanifold of the plane `(ℝ², dx ∧ dy)`, so by Weinstein's
Lagrangian neighbourhood theorem
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding`)
a neighbourhood of it is symplectomorphic to a neighbourhood of the zero section of the cotangent
bundle `T*(ℝ / 2πℤ)`, with its canonical form `ω = dθ ∧ dp`. This file writes such a
symplectomorphism down, and shows that the naive chart agreeing with it along the circle is not one.
Unqualified names below are in `TauCeti.Examples.CotangentCircleNeighborhood`.

A covector at `θ ∈ ℝ / 2πℤ` is a multiple `p dθ` of the angle form, recorded by its value `p` on the
unit tangent vector. For a profile `ρ : ℝ → ℝ`, the **radial map** `(θ, p) ↦ ρ(p) (cos θ, sin θ)`
(`radialMap`) pulls `dx ∧ dy` back to `-ρ(p) ρ'(p) dθ ∧ dp` (`eval₂_mfderiv_radialMap`). This is
computed on `T*ℝ`, through the covering `T*ℝ → T*(ℝ / 2πℤ)` by the cotangent map of `ℝ → ℝ / 2πℤ`,
which is a local symplectomorphism
(`IsLocalDiffeomorph.mpullback_cotangent_symplecticForm`), and the global coordinates
`T*ℝ ≃ ℝ × ℝ`, in which `ω` is the area form
(`TauCeti.CotangentBundle.mpullback_lineDiffeomorph_constSmooth`).

* **The chart `p = (1 - r²) / 2` is a symplectomorphism.** For `ρ(p) = √(1 - 2p)` the factor
  `-ρ ρ'` is `1` (`eval₂_mfderiv_sqrtRadialMap`). The radial map `sqrtRadialMap` is a local
  diffeomorphism on the half-cylinder `p < 1 / 2` (`isLocalDiffeomorphOn_sqrtRadialMap`), injective
  there (`injOn_sqrtRadialMap`) with image the punctured plane (`image_sqrtRadialMap_sqrtDomain`),
  and it sends the zero covector at `θ` to `(cos θ, sin θ)` (`sqrtRadialMap_zeroSection`). Its
  inverse is the chart `(r, θ) ↦ (θ, (1 - r²) / 2)` of the punctured plane, a symplectomorphism
  onto `p < 1 / 2` sending each point of the unit circle to its zero covector
  (`exists_diffeomorph_opens_cotangent_unitCircle`): in polar coordinates,
  `dθ ∧ dp = dθ ∧ (-r dr) = r dr ∧ dθ = dx ∧ dy`. Up to reversing the angle and translating the
  fibres by `dθ / 2`, it is the action–angle chart `p = r² / 2` of the harmonic oscillator
  (`TauCeti.oscillatorActionAngleChart`), whose action is positive on the whole punctured plane and
  so does not send the circle to the zero section.
* **The chart `p = 1 - r` is not.** For `ρ(p) = 1 - p` the factor is `1 - p`, the radius `r`
  (`eval₂_mfderiv_linearRadialMap`): the chart `(r, θ) ↦ (θ, 1 - r)` pulls `dθ ∧ dp` back to
  `(1 / r) dx ∧ dy`. It agrees with the chart above along the circle
  (`linearRadialMap_zeroSection`), where `r = 1`, but is symplectic at no point off it
  (`exists_eval₂_mfderiv_linearRadialMap_ne`). So a chart sending the Lagrangian circle to the
  zero section need not be symplectic: the forms must also be matched off the submanifold, which
  is the work done by the Moser argument in Weinstein's theorem.

## Main results

* `eval₂_mfderiv_radialMap`: the radial map of a profile `ρ` pulls `dx ∧ dy` back to
  `-ρ ρ' dθ ∧ dp`.
* `exists_diffeomorph_opens_cotangent_unitCircle`: the chart `p = (1 - r²) / 2` is a
  symplectomorphism from the punctured plane onto `p < 1 / 2`, sending the unit circle to the zero
  section.
* `eval₂_mfderiv_linearRadialMap`, `exists_eval₂_mfderiv_linearRadialMap_ne`: the chart
  `p = 1 - r` multiplies the form by `r`, so it is symplectic nowhere off the circle.

## References

* A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Advances in
  Mathematics 6 (1971), 329–346.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorems 9.1 and 9.3.
-/

public section

noncomputable section

open Bundle Set Real TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.Examples.CotangentCircleNeighborhood

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ### The model map on the coordinate plane -/

/-- The map `(t, a) ↦ ρ(a) (cos t, sin t)` of the coordinate plane, for a radial profile `ρ`. -/
private def planeRadialMap (ρ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (ρ p.2 * Real.cos p.1, ρ p.2 * Real.sin p.1)

/-- The value of the model radial map. -/
@[simp]
private theorem planeRadialMap_apply (ρ : ℝ → ℝ) (p : ℝ × ℝ) :
    planeRadialMap ρ p = (ρ p.2 * Real.cos p.1, ρ p.2 * Real.sin p.1) :=
  (rfl)

/-- The differential of `planeRadialMap ρ` at `(t, a)`, for `ρ` with derivative `ρ'` at `a`. -/
private theorem hasFDerivAt_planeRadialMap {ρ : ℝ → ℝ} {ρ' : ℝ} {p : ℝ × ℝ}
    (hρ : HasDerivAt ρ ρ' p.2) :
    HasFDerivAt (planeRadialMap ρ)
      ((((Real.cos p.1 * ρ') • ContinuousLinearMap.snd ℝ ℝ ℝ -
          (ρ p.2 * Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        ((Real.sin p.1 * ρ') • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (ρ p.2 * Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  have hρ2 : HasFDerivAt (fun q : ℝ × ℝ ↦ ρ q.2) (ρ' • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hρ.comp_hasFDerivAt p (hasFDerivAt_snd)
  have hc : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos q.1)
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hasFDerivAt_fst
  have hs : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin q.1)
      (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst
  refine ((hρ2.mul hc).prodMk (hρ2.mul hs)).congr_fderiv ?_
  ext <;> simp

/-- **The model radial map pulls `dx ∧ dy` back to `-ρ ρ' dt ∧ da`.** Its differential `D` at
`(t, a)` multiplies the area `u₁ w₂ - u₂ w₁` of every pair of vectors by `-ρ(a) ρ'`. -/
private theorem fderiv_planeRadialMap_area {ρ : ℝ → ℝ} {ρ' : ℝ} {p : ℝ × ℝ}
    (hρ : HasDerivAt ρ ρ' p.2) (u w : ℝ × ℝ) :
    (fderiv ℝ (planeRadialMap ρ) p u).1 * (fderiv ℝ (planeRadialMap ρ) p w).2 -
        (fderiv ℝ (planeRadialMap ρ) p u).2 * (fderiv ℝ (planeRadialMap ρ) p w).1 =
      -(ρ p.2 * ρ') * (u.1 * w.2 - u.2 * w.1) := by
  rw [(hasFDerivAt_planeRadialMap hρ).fderiv]
  simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  linear_combination (ρ p.2 * ρ' * (u.2 * w.1 - u.1 * w.2)) * Real.sin_sq_add_cos_sq p.1

/-! ### The radial maps of the cotangent bundle of the circle -/

/-- The covering `T*ℝ → T*(ℝ / 2πℤ)`, `(t, a) ↦ ([t], a)`: the cotangent map of the quotient map
`ℝ → ℝ / 2πℤ`. -/
private abbrev cover : CotangentBundle 𝓘(ℝ) ℝ → CotangentBundle 𝓘(ℝ) (AddCircle (2 * π)) :=
  (AddCircle.isLocalDiffeomorph_coe (2 * π) ∞).cotangent

/-- The **radial map** `(θ, p) ↦ ρ(p) (cos θ, sin θ)` from the cotangent bundle of the circle
`ℝ / 2πℤ` to the plane, for a radial profile `ρ : ℝ → ℝ`. A covector at `θ` is a multiple
`p dθ` of the angle form, recorded by its value `p` on the unit tangent vector. -/
def radialMap (ρ : ℝ → ℝ) (z : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))) : ℝ × ℝ :=
  (ρ (z.snd (1 : ℝ)) * Real.Angle.cos z.proj, ρ (z.snd (1 : ℝ)) * Real.Angle.sin z.proj)

/-- The value of the radial map at the covector `p dθ` at `θ`. -/
@[simp]
theorem radialMap_apply (ρ : ℝ → ℝ) (z : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))) :
    radialMap ρ z =
      (ρ (z.snd (1 : ℝ)) * Real.Angle.cos z.proj, ρ (z.snd (1 : ℝ)) * Real.Angle.sin z.proj) :=
  (rfl)

/-- Read on `T*ℝ` through the covering, the radial map is the model map of the coordinate plane. -/
private theorem radialMap_comp_cover (ρ : ℝ → ℝ) :
    radialMap ρ ∘ cover = planeRadialMap ρ ∘ CotangentBundle.lineDiffeomorph ℝ := by
  funext z
  -- The angle `[t]` of the circle is the angle `t` of `Real.Angle`, the same quotient of `ℝ`.
  have hc : Real.Angle.cos ((z.proj : ℝ) : AddCircle (2 * π)) = Real.cos z.proj :=
    Real.Angle.cos_coe z.proj
  have hs : Real.Angle.sin ((z.proj : ℝ) : AddCircle (2 * π)) = Real.sin z.proj :=
    Real.Angle.sin_coe z.proj
  rw [Function.comp_apply, cover, AddCircle.cotangent_coe_apply, radialMap_apply,
    Function.comp_apply, planeRadialMap_apply, CotangentBundle.lineDiffeomorph_apply]
  rw [hc, hs]
  -- Both sides evaluate the same covector at `1`, read in `ℝ` and in the tangent line at `t`.
  rfl

/-- The model radial map is smooth where its profile is. -/
private theorem contDiffAt_planeRadialMap {ρ : ℝ → ℝ} {p : ℝ × ℝ} {n : WithTop ℕ∞}
    (hρ : ContDiffAt ℝ n ρ p.2) : ContDiffAt ℝ n (planeRadialMap ρ) p := by
  have hρ2 : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ ρ q.2) p := hρ.comp p contDiffAt_snd
  exact (hρ2.mul (Real.contDiff_cos.contDiffAt.comp p contDiffAt_fst)).prodMk
    (hρ2.mul (Real.contDiff_sin.contDiffAt.comp p contDiffAt_fst))

/-- The covering of `T*(ℝ / 2πℤ)` by `T*ℝ` is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_cover :
    IsLocalDiffeomorph (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ cover :=
  (AddCircle.isLocalDiffeomorph_coe (2 * π) ∞).isLocalDiffeomorph_cotangent

/-- The covering preserves the fibre coordinate `p`. -/
@[simp]
private theorem cover_snd_one (z : CotangentBundle 𝓘(ℝ) ℝ) :
    (cover z).snd (1 : ℝ) = z.snd (1 : ℝ) := by
  rw [cover, AddCircle.cotangent_coe_apply]
  rfl

/-- The radial map is smooth where its profile is. -/
theorem contMDiffAt_radialMap {ρ : ℝ → ℝ} {z : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))}
    (hρ : ContDiffAt ℝ ∞ ρ (z.snd (1 : ℝ))) :
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (radialMap ρ) z := by
  obtain ⟨z, rfl⟩ := AddCircle.cotangent_coe_surjective (p := 2 * π) z
  refine ((isLocalDiffeomorph_cover z).contMDiffAt_comp_iff le_rfl).1 ?_
  rw [radialMap_comp_cover]
  rw [cover_snd_one] at hρ
  refine ContMDiffAt.comp z (contDiffAt_planeRadialMap ?_).contMDiffAt
    (CotangentBundle.lineDiffeomorph ℝ).contMDiff.contMDiffAt
  rwa [CotangentBundle.lineDiffeomorph_apply]

/-- **The radial map pulls `dx ∧ dy` back to `-ρ ρ' dθ ∧ dp`.** At a covector `z` at which the
profile `ρ` has derivative `ρ'` at `p = z.snd 1`, the radial map pulls the area form
`dx ∧ dy` of the plane back to `-ρ(p) ρ'` times the canonical symplectic form `ω = dθ ∧ dp` of
`T*(ℝ / 2πℤ)`. -/
theorem eval₂_mfderiv_radialMap {ρ : ℝ → ℝ} {ρ' : ℝ}
    {z : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))} (hρ : HasDerivAt ρ ρ' (z.snd (1 : ℝ)))
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z) :
    SmoothBundleForm.eval₂ (stdSymplecticForm (V := ℝ)).constSmooth (radialMap ρ z)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) (radialMap ρ) z v)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) (radialMap ρ) z w) =
      -(ρ (z.snd (1 : ℝ)) * ρ') *
        SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm 𝓘(ℝ) (AddCircle (2 * π))) z v w := by
  obtain ⟨z, rfl⟩ := AddCircle.cotangent_coe_surjective (p := 2 * π) z
  have hc := isLocalDiffeomorph_cover z
  -- Lift the tangent vectors through the differential of the covering, which is onto.
  obtain ⟨v, rfl⟩ : ∃ v', mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
      cover z v' = v := ⟨_, (hc.mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply v⟩
  obtain ⟨w, rfl⟩ : ∃ w', mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
      cover z w' = w := ⟨_, (hc.mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply w⟩
  -- The covering is symplectic, so `ω` on the lifted vectors is `ω` of `T*ℝ`.
  have hω := congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ z v w)
    (AddCircle.isLocalDiffeomorph_coe (2 * π) ∞).mpullback_cotangent_symplecticForm
  simp only [SmoothForm.eval₂_mpullback] at hω
  -- On `T*ℝ`, `ω` is `dt ∧ da` in the coordinates `(t, a)` of `lineDiffeomorph`.
  have hL := congrArg (fun φ ↦ SmoothBundleForm.eval₂ φ z v w)
    (CotangentBundle.mpullback_lineDiffeomorph_constSmooth)
  simp only [SmoothForm.eval₂_mpullback] at hL
  rw [hω, ← hL, eval₂_constSmooth_stdSymplecticForm, eval₂_constSmooth_stdSymplecticForm,
    cover_snd_one]
  rw [cover_snd_one] at hρ
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    ← hc.mfderiv_comp (by simp) (radialMap ρ), radialMap_comp_cover]
  have hρL : HasDerivAt ρ ρ' (CotangentBundle.lineDiffeomorph ℝ z).2 := by
    rwa [CotangentBundle.lineDiffeomorph_apply]
  rw [mfderiv_comp z (hasFDerivAt_planeRadialMap hρL).differentiableAt.mdifferentiableAt
    ((CotangentBundle.lineDiffeomorph ℝ).mdifferentiable (by simp) z), mfderiv_eq_fderiv]
  have h1 : z.snd (1 : ℝ) = (CotangentBundle.lineDiffeomorph ℝ z).2 := by
    rw [CotangentBundle.lineDiffeomorph_apply]
  rw [h1]
  -- The identifications `NormedSpace.fromTangentSpace` of tangent spaces of normed spaces with
  -- the spaces themselves are identities.
  exact fderiv_planeRadialMap_area hρL _ _

/-! ### The fibre coordinate -/

/-- The fibre coordinate `z ↦ p`, the value on the unit tangent vector of a covector of the circle,
is smooth. -/
private theorem contMDiff_snd_one :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun z : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π)) ↦ z.snd (1 : ℝ)) := by
  intro z
  obtain ⟨z, rfl⟩ := AddCircle.cotangent_coe_surjective (p := 2 * π) z
  refine ((isLocalDiffeomorph_cover z).contMDiffAt_comp_iff le_rfl).1 ?_
  have h : (fun z : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π)) ↦ z.snd (1 : ℝ)) ∘ cover =
      Prod.snd ∘ CotangentBundle.lineDiffeomorph ℝ := by
    funext z
    rw [Function.comp_apply, cover_snd_one, Function.comp_apply,
      CotangentBundle.lineDiffeomorph_apply]
  rw [h]
  exact contDiff_snd.contMDiff.contMDiffAt.comp z
    (CotangentBundle.lineDiffeomorph ℝ).contMDiff.contMDiffAt

/-! ### The chart `p = (1 - r²) / 2` -/

/-- The radial map `(θ, p) ↦ √(1 - 2p) (cos θ, sin θ)`. On `p < 1 / 2` it is inverse to the chart
`(r, θ) ↦ (θ, p = (1 - r²) / 2)` of the punctured plane. -/
def sqrtRadialMap : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π)) → ℝ × ℝ :=
  radialMap fun a ↦ √(1 - 2 * a)

/-- The chart `p = (1 - r²) / 2` is the radial map of the profile `√(1 - 2p)`. -/
theorem sqrtRadialMap_eq : sqrtRadialMap = radialMap fun a ↦ √(1 - 2 * a) :=
  (rfl)

/-- The half-cylinder `p < 1 / 2` of `T*(ℝ / 2πℤ)`, an open neighbourhood of the zero section on
which `√(1 - 2p)` is positive. -/
def sqrtDomain : Set (CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))) :=
  {z | z.snd (1 : ℝ) < 1 / 2}

/-- A covector `p dθ` lies in the half-cylinder exactly when `p < 1 / 2`. -/
@[simp]
theorem mem_sqrtDomain {z : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))} :
    z ∈ sqrtDomain ↔ z.snd (1 : ℝ) < 1 / 2 :=
  Iff.rfl

/-- The half-cylinder `p < 1 / 2` is open. -/
theorem isOpen_sqrtDomain : IsOpen sqrtDomain :=
  isOpen_lt contMDiff_snd_one.continuous continuous_const

/-- **The chart `p = (1 - r²) / 2` is symplectic.** On `p < 1 / 2`, the radial map
`(θ, p) ↦ √(1 - 2p) (cos θ, sin θ)` pulls `dx ∧ dy` back to the canonical form `dθ ∧ dp`. -/
theorem eval₂_mfderiv_sqrtRadialMap {z : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))}
    (hz : z ∈ sqrtDomain) (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z) :
    SmoothBundleForm.eval₂ (stdSymplecticForm (V := ℝ)).constSmooth (sqrtRadialMap z)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) sqrtRadialMap z v)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) sqrtRadialMap z w) =
      SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm 𝓘(ℝ) (AddCircle (2 * π))) z v w := by
  have hpos : 0 < 1 - 2 * z.snd (1 : ℝ) := by
    have : z.snd (1 : ℝ) < 1 / 2 := mem_sqrtDomain.1 hz
    linarith
  have hs : √(1 - 2 * z.snd (1 : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  -- The profile `√(1 - 2p)` has derivative `-1 / √(1 - 2p)`, so `-ρ ρ' = 1`.
  have hρ : HasDerivAt (fun a : ℝ ↦ √(1 - 2 * a)) (-(√(1 - 2 * z.snd (1 : ℝ)))⁻¹)
      (z.snd (1 : ℝ)) := by
    have h1 : HasDerivAt (fun a : ℝ ↦ 1 - 2 * a) (-2) (z.snd (1 : ℝ)) := by
      simpa using ((hasDerivAt_id (z.snd (1 : ℝ))).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    convert h1.sqrt hpos.ne' using 1
    field_simp
  rw [sqrtRadialMap, eval₂_mfderiv_radialMap hρ, mul_neg, mul_inv_cancel₀ hs, neg_neg, one_mul]

/-- The chart `(θ, p) ↦ √(1 - 2p) (cos θ, sin θ)` is smooth on `p < 1 / 2`. -/
theorem contMDiffOn_sqrtRadialMap :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ sqrtRadialMap sqrtDomain := by
  intro z hz
  have hpos : 1 - 2 * z.snd (1 : ℝ) ≠ 0 := by
    have : z.snd (1 : ℝ) < 1 / 2 := mem_sqrtDomain.1 hz
    linarith
  have h1 : ContDiffAt ℝ ∞ (fun a : ℝ ↦ 1 - 2 * a) (z.snd (1 : ℝ)) :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  exact (contMDiffAt_radialMap (h1.sqrt hpos)).contMDiffWithinAt

/-- A covector of the circle is determined by its base point and its value on the unit tangent
vector. -/
private theorem ext_of_proj_eq_of_snd_one_eq {z z' : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))}
    (hθ : z.proj = z'.proj) (hp : z.snd (1 : ℝ) = z'.snd (1 : ℝ)) : z = z' := by
  obtain ⟨θ, p⟩ := z
  obtain ⟨θ', p'⟩ := z'
  obtain rfl : θ = θ' := hθ
  congr 1
  exact ContinuousLinearMap.ext_ring hp

/-- The squared distance to the origin of `√(1 - 2p) (cos θ, sin θ)` is `1 - 2p`. -/
theorem sqrtRadialMap_fst_sq_add_snd_sq {z : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))}
    (hz : z ∈ sqrtDomain) :
    (sqrtRadialMap z).1 ^ 2 + (sqrtRadialMap z).2 ^ 2 = 1 - 2 * z.snd (1 : ℝ) := by
  have hpos : 0 ≤ 1 - 2 * z.snd (1 : ℝ) := by
    have : z.snd (1 : ℝ) < 1 / 2 := mem_sqrtDomain.1 hz
    linarith
  rw [sqrtRadialMap, radialMap_apply]
  linear_combination √(1 - 2 * z.snd (1 : ℝ)) ^ 2 * Real.Angle.cos_sq_add_sin_sq z.proj +
    Real.sq_sqrt hpos

/-- The chart `(θ, p) ↦ √(1 - 2p) (cos θ, sin θ)` is injective on `p < 1 / 2`. -/
theorem injOn_sqrtRadialMap : InjOn sqrtRadialMap sqrtDomain := by
  intro z hz z' hz' h
  have hp : z.snd (1 : ℝ) = z'.snd (1 : ℝ) := by
    have h₁ := sqrtRadialMap_fst_sq_add_snd_sq hz
    have h₂ := sqrtRadialMap_fst_sq_add_snd_sq hz'
    rw [h] at h₁
    linarith
  have hr : 0 < √(1 - 2 * z.snd (1 : ℝ)) := Real.sqrt_pos.2 (by
    have : z.snd (1 : ℝ) < 1 / 2 := mem_sqrtDomain.1 hz
    linarith)
  simp only [sqrtRadialMap, radialMap_apply, ← hp, Prod.mk.injEq] at h
  refine ext_of_proj_eq_of_snd_one_eq ?_ hp
  -- Angles with the same cosine and sine are equal: read them as `Real.Angle`, the same quotient
  -- of `ℝ`, through real lifts.
  have hc := mul_left_cancel₀ hr.ne' h.1
  have hs := mul_left_cancel₀ hr.ne' h.2
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective z.proj
  obtain ⟨t', ht'⟩ := QuotientAddGroup.mk_surjective z'.proj
  have hct (t : ℝ) : Real.Angle.cos (t : AddCircle (2 * π)) = Real.cos t := Real.Angle.cos_coe t
  have hst (t : ℝ) : Real.Angle.sin (t : AddCircle (2 * π)) = Real.sin t := Real.Angle.sin_coe t
  rw [← ht, ← ht', hct, hct] at hc
  rw [← ht, ← ht', hst, hst] at hs
  rw [← ht, ← ht']
  exact Real.Angle.cos_sin_inj hc hs

/-- The covector `a dθ` at `θ`. -/
private def covector (θ : AddCircle (2 * π)) (a : ℝ) :
    CotangentBundle 𝓘(ℝ) (AddCircle (2 * π)) :=
  TotalSpace.mk' (ℝ →L[ℝ] ℝ) (E := fun θ : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) θ →L[ℝ] ℝ) θ
    (ContinuousLinearMap.toSpanSingleton ℝ a)

@[simp]
private theorem covector_proj (θ : AddCircle (2 * π)) (a : ℝ) : (covector θ a).proj = θ :=
  (rfl)

@[simp]
private theorem covector_snd_one (θ : AddCircle (2 * π)) (a : ℝ) :
    (covector θ a).snd (1 : ℝ) = a :=
  (ContinuousLinearMap.toSpanSingleton_apply ℝ a 1).trans (one_smul ℝ a)

/-- **The chart covers the punctured plane.** The image of `p < 1 / 2` under
`(θ, p) ↦ √(1 - 2p) (cos θ, sin θ)` is the plane with the origin removed. -/
theorem image_sqrtRadialMap_sqrtDomain : sqrtRadialMap '' sqrtDomain = {x | x ≠ 0} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩ h0
    have h := sqrtRadialMap_fst_sq_add_snd_sq hz
    have : z.snd (1 : ℝ) < 1 / 2 := mem_sqrtDomain.1 hz
    rw [h0] at h
    simp only [Prod.fst_zero, Prod.snd_zero] at h
    linarith
  · intro hx
    -- Polar coordinates of `x`, read as the complex number `x₁ + x₂ i`.
    set w : ℂ := ⟨x.1, x.2⟩
    have hw : w ≠ 0 := fun h ↦ hx (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
    have hnorm : 0 < ‖w‖ := norm_pos_iff.2 hw
    refine ⟨covector ((Complex.arg w : ℝ) : AddCircle (2 * π)) ((1 - ‖w‖ ^ 2) / 2), ?_, ?_⟩
    · rw [mem_sqrtDomain, covector_snd_one]
      nlinarith
    · have hc : Real.Angle.cos ((Complex.arg w : ℝ) : AddCircle (2 * π)) =
          Real.cos (Complex.arg w) := Real.Angle.cos_coe _
      have hs : Real.Angle.sin ((Complex.arg w : ℝ) : AddCircle (2 * π)) =
          Real.sin (Complex.arg w) := Real.Angle.sin_coe _
      have hsq : √(1 - 2 * ((1 - ‖w‖ ^ 2) / 2)) = ‖w‖ := by
        rw [show 1 - 2 * ((1 - ‖w‖ ^ 2) / 2) = ‖w‖ ^ 2 by ring, Real.sqrt_sq hnorm.le]
      rw [sqrtRadialMap, radialMap_apply, covector_snd_one, covector_proj, hc, hs, hsq,
        Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

/-- The differential of the chart is injective on `p < 1 / 2`: it pulls the nondegenerate form
`dx ∧ dy` back to the nondegenerate form `ω`. -/
theorem injective_mfderiv_sqrtRadialMap {z : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))}
    (hz : z ∈ sqrtDomain) :
    Function.Injective (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) sqrtRadialMap z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦
    (strongDualCotangentSymplecticForm (V := ℝ)).nondegenerate.1 v fun w ↦ ?_
  have h := (CotangentBundle.eval₂_symplecticForm z v w).symm.trans
    (eval₂_mfderiv_sqrtRadialMap hz v w).symm
  -- The components of the zero tangent vector of the plane vanish.
  have h₁ : (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) sqrtRadialMap z v).1 = 0 := by
    rw [hv]; rfl
  have h₂ : (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) sqrtRadialMap z v).2 = 0 := by
    rw [hv]; rfl
  rw [eval₂_constSmooth_stdSymplecticForm, h₁, h₂] at h
  simpa using h

/-- The chart `(θ, p) ↦ √(1 - 2p) (cos θ, sin θ)` is a local diffeomorphism on `p < 1 / 2`. -/
theorem isLocalDiffeomorphOn_sqrtRadialMap :
    IsLocalDiffeomorphOn (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ sqrtRadialMap sqrtDomain :=
  fun z ↦ isLocalDiffeomorphAt_of_injective_mfderiv contMDiffOn_sqrtRadialMap isOpen_sqrtDomain
    z.property BoundarylessManifold.isInteriorPoint (by simp)
    (injective_mfderiv_sqrtRadialMap z.property) (by
      -- Both model spaces are planes: a covector of the line is its value at `1`.
      have h := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toLinearEquiv.finrank_eq
      simp only [Module.finrank_prod, ← h])

/-- The zero covector at `θ` has fibre coordinate `p = 0`. -/
private theorem zeroSection_snd_one (θ : AddCircle (2 * π)) :
    (zeroSection (ℝ →L[ℝ] ℝ) (fun θ : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) θ →L[ℝ] ℝ) θ).snd
      (1 : ℝ) = 0 := by
  rw [Bundle.zeroSection_snd]
  -- The zero covector, read on the tangent line at `θ`, vanishes at `1`.
  rfl

/-- The zero covector at `θ` goes to the point `(cos θ, sin θ)` of the unit circle. -/
theorem sqrtRadialMap_zeroSection (θ : AddCircle (2 * π)) :
    sqrtRadialMap
        (zeroSection (ℝ →L[ℝ] ℝ) (fun θ : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) θ →L[ℝ] ℝ) θ) =
      (Real.Angle.cos θ, Real.Angle.sin θ) := by
  rw [sqrtRadialMap, radialMap_apply, zeroSection_snd_one]
  simp

/-- The zero section lies in the half-cylinder `p < 1 / 2`. -/
theorem zeroSection_mem_sqrtDomain (θ : AddCircle (2 * π)) :
    zeroSection (ℝ →L[ℝ] ℝ) (fun θ : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) θ →L[ℝ] ℝ) θ ∈
      sqrtDomain := by
  rw [mem_sqrtDomain, zeroSection_snd_one]
  norm_num

/-- **The Lagrangian neighbourhood of the unit circle.** The punctured plane `ℝ² ∖ {0}`, with the
area form `dx ∧ dy`, is symplectomorphic to the neighbourhood `p < 1 / 2` of the zero section of
`T*(ℝ / 2πℤ)`, with the canonical form `ω = dθ ∧ dp`, by a diffeomorphism `φ` sending each point
`(cos θ, sin θ)` of the unit circle to the zero covector at `θ`. In polar coordinates `(r, θ)` it is
`(r, θ) ↦ (θ, p = (1 - r²) / 2)`: its inverse is `(θ, p) ↦ √(1 - 2p) (cos θ, sin θ)`. -/
theorem exists_diffeomorph_opens_cotangent_unitCircle :
    ∃ (U : Opens (ℝ × ℝ)) (V : Opens (CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))))
      (φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)⟯ V),
      (U : Set (ℝ × ℝ)) = {x | x ≠ 0} ∧ (V : Set _) = sqrtDomain ∧
      (∀ x : U, sqrtRadialMap (φ x) = x) ∧
      (∀ x : U, (φ x : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))).snd (1 : ℝ) =
        (1 - ((x : ℝ × ℝ).1 ^ 2 + (x : ℝ × ℝ).2 ^ 2)) / 2) ∧
      (∀ θ : AddCircle (2 * π), ∃ h : (Real.Angle.cos θ, Real.Angle.sin θ) ∈ U,
        (φ ⟨_, h⟩ : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))) =
          zeroSection (ℝ →L[ℝ] ℝ) (fun θ : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) θ →L[ℝ] ℝ) θ) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : V → CotangentBundle 𝓘(ℝ) (AddCircle (2 * π)))
            contMDiff_subtypeVal (CotangentBundle.symplecticForm 𝓘(ℝ) (AddCircle (2 * π)))) =
        SmoothForm.mpullback (Subtype.val : U → ℝ × ℝ) contMDiff_subtypeVal
          (stdSymplecticForm (V := ℝ)).constSmooth := by
  let Φ := isLocalDiffeomorphOn_sqrtRadialMap.partialDiffeomorphOfInjOn isOpen_sqrtDomain
    injOn_sqrtRadialMap
  have hsrc : Φ.source = sqrtDomain := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _ _
  have htgt : Φ.target = sqrtRadialMap '' sqrtDomain :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _ _
  -- `ψ` is the chart `(θ, p) ↦ √(1 - 2p) (cos θ, sin θ)`, from `p < 1 / 2` onto its image.
  let ψ := Φ.toDiffeomorphSourceTarget
  have hψ (y) : (ψ y : ℝ × ℝ) = sqrtRadialMap y := by
    rw [PartialDiffeomorph.toDiffeomorphSourceTarget_apply_coe,
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn]
  have hmem (y : (⟨Φ.source, Φ.open_source⟩ : Opens _)) :
      (y : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))) ∈ sqrtDomain := by
    rw [← hsrc]
    exact y.property
  have hinv (x) : sqrtRadialMap (ψ.symm x) = x := by
    rw [← hψ, ψ.apply_symm_apply]
  refine ⟨_, _, ψ.symm, htgt.trans image_sqrtRadialMap_sqrtDomain, hsrc, hinv, fun x ↦ ?_,
    fun θ ↦ ?_, ?_⟩
  · have h := sqrtRadialMap_fst_sq_add_snd_sq (hmem (ψ.symm x))
    rw [hinv] at h
    linarith
  · -- The zero covector at `θ` lies in the source and is sent to `(cos θ, sin θ)`.
    have h0 : zeroSection (ℝ →L[ℝ] ℝ)
        (fun θ : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) θ →L[ℝ] ℝ) θ ∈ Φ.source := by
      rw [hsrc]
      exact zeroSection_mem_sqrtDomain θ
    have h1 : (Real.Angle.cos θ, Real.Angle.sin θ) ∈ Φ.target := by
      rw [htgt, ← sqrtRadialMap_zeroSection]
      exact mem_image_of_mem _ (zeroSection_mem_sqrtDomain θ)
    refine ⟨h1, ?_⟩
    have h : ψ ⟨_, h0⟩ = ⟨_, h1⟩ := Subtype.ext ((hψ _).trans (sqrtRadialMap_zeroSection θ))
    rw [← h, ψ.symm_apply_apply]
  · refine SmoothForm.mpullback_symm_eq_of_mpullback_eq ?_
    have hcomp : Subtype.val ∘ ψ = sqrtRadialMap ∘ Subtype.val := funext hψ
    rw [SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ (hcomp ▸ contMDiff_subtypeVal.comp ψ.contMDiff) hcomp]
    refine SmoothBundleForm.ext_eval₂ fun y v w ↦ ?_
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
      Manifold.mfderiv_comp_subtype_val_apply, Manifold.mfderiv_comp_subtype_val_apply,
      Manifold.mfderiv_subtype_val_apply, Manifold.mfderiv_subtype_val_apply]
    exact eval₂_mfderiv_sqrtRadialMap (hmem y) v w

/-! ### The chart `p = 1 - r` is not symplectic -/

/-- The radial map `(θ, p) ↦ (1 - p) (cos θ, sin θ)`. On `p < 1` it is inverse to the chart
`(r, θ) ↦ (θ, p = 1 - r)` of the punctured plane. -/
def linearRadialMap : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π)) → ℝ × ℝ :=
  radialMap fun a ↦ 1 - a

/-- The chart `p = 1 - r` is the radial map of the profile `1 - p`. -/
theorem linearRadialMap_eq : linearRadialMap = radialMap fun a ↦ 1 - a :=
  (rfl)

/-- Along the zero section the charts `p = 1 - r` and `p = (1 - r²) / 2` agree: both send the zero
covector at `θ` to `(cos θ, sin θ)`. -/
theorem linearRadialMap_zeroSection (θ : AddCircle (2 * π)) :
    linearRadialMap
        (zeroSection (ℝ →L[ℝ] ℝ) (fun θ : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) θ →L[ℝ] ℝ) θ) =
      sqrtRadialMap
        (zeroSection (ℝ →L[ℝ] ℝ) (fun θ : AddCircle (2 * π) ↦ TangentSpace 𝓘(ℝ) θ →L[ℝ] ℝ) θ) := by
  rw [sqrtRadialMap_zeroSection, linearRadialMap, radialMap_apply, zeroSection_snd_one]
  simp

/-- **The chart `p = 1 - r` rescales the form by `r`.** The radial map
`(θ, p) ↦ (1 - p) (cos θ, sin θ)` pulls `dx ∧ dy` back to `(1 - p) dθ ∧ dp`. On `p < 1`, where
`1 - p` is the radius `r` of the image, this says that the chart `p = 1 - r` pulls `dθ ∧ dp` back to
`(1 / r) dx ∧ dy`. -/
theorem eval₂_mfderiv_linearRadialMap (z : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π)))
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z) :
    SmoothBundleForm.eval₂ (stdSymplecticForm (V := ℝ)).constSmooth (linearRadialMap z)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) linearRadialMap z v)
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) linearRadialMap z w) =
      (1 - z.snd (1 : ℝ)) *
        SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm 𝓘(ℝ) (AddCircle (2 * π))) z v w := by
  have hρ : HasDerivAt (fun a : ℝ ↦ 1 - a) (-1) (z.snd (1 : ℝ)) := by
    simpa using (hasDerivAt_id (z.snd (1 : ℝ))).const_sub (1 : ℝ)
  rw [linearRadialMap, eval₂_mfderiv_radialMap hρ, mul_neg_one, neg_neg]

/-- **The chart `p = 1 - r` is not symplectic off the unit circle.** At every covector `p dθ` with
`p ≠ 0`, the radial map `(θ, p) ↦ (1 - p) (cos θ, sin θ)` does not pull `dx ∧ dy` back to `ω`,
although it agrees with the symplectic chart `p = (1 - r²) / 2` along the zero section
(`linearRadialMap_zeroSection`). -/
theorem exists_eval₂_mfderiv_linearRadialMap_ne {z : CotangentBundle 𝓘(ℝ) (AddCircle (2 * π))}
    (hz : z.snd (1 : ℝ) ≠ 0) :
    ∃ v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z,
      SmoothBundleForm.eval₂ (stdSymplecticForm (V := ℝ)).constSmooth (linearRadialMap z)
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) linearRadialMap z v)
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ × ℝ) linearRadialMap z w) ≠
        SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm 𝓘(ℝ) (AddCircle (2 * π))) z v w := by
  -- The vectors `∂_θ` and `∂_p` have `ω (∂_θ, ∂_p) = 1`.
  let v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z := ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))
  let w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z := ((0 : ℝ), ContinuousLinearMap.id ℝ ℝ)
  have hω : SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm 𝓘(ℝ) (AddCircle (2 * π))) z
      v w = 1 :=
    (CotangentBundle.eval₂_symplecticForm z v w).trans (by simp [v, w])
  refine ⟨v, w, fun h ↦ hz ?_⟩
  have h₁ := (eval₂_mfderiv_linearRadialMap z v w).symm.trans h
  rw [hω] at h₁
  linarith

end TauCeti.Examples.CotangentCircleNeighborhood
