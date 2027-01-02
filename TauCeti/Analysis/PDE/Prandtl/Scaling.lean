/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Calculus.IteratedFDeriv.NormalDilationMap
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Prandtl scaling of stationary Navier–Stokes

Stretching the wall-normal coordinate by the reciprocal of the square root of viscosity
turns isotropic diffusion into order-one normal diffusion and small tangential diffusion.
We keep the normal pressure derivative unweighted, so the scaled system makes sense even
at zero viscosity, where the normal equation reduces to `P_y = 0`. For differentiable vertical
pressure profiles this implies that pressure is independent of height.
-/

public section

namespace TauCeti

/-- Tangential momentum, normal momentum and divergence residuals for steady planar flow.
The diffusivities in the two directions are `a` and `b`. The weight `d` multiplies all terms
except pressure in the normal momentum equation. Thus `(ε, ε, 1)` gives Navier–Stokes and
`(ε, 1, ε)` gives its Prandtl scaling with the normal equation multiplied by `ε`.
These are pointwise expressions using total derivatives. Regularity is separate. -/
noncomputable def stationaryNavierStokesResidual (a b d : ℝ) (w : ℝ × ℝ → ℝ × ℝ)
    (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let transport := fun f : ℝ × ℝ → ℝ ↦
    (w z).1 * deriv (fun x ↦ f (x, z.2)) z.1 + (w z).2 * deriv (fun y ↦ f (z.1, y)) z.2 -
      a * deriv (deriv fun x ↦ f (x, z.2)) z.1 - b * deriv (deriv fun y ↦ f (z.1, y)) z.2
  (transport (fun t ↦ (w t).1) + deriv (fun x ↦ p (x, z.2)) z.1,
   d * transport (fun t ↦ (w t).2) + deriv (fun y ↦ p (z.1, y)) z.2,
   deriv (fun x ↦ (w (x, z.2)).1) z.1 + deriv (fun y ↦ (w (z.1, y)).2) z.2)

/-- Evaluate the two momentum equations and the divergence constraint at a point. -/
theorem stationaryNavierStokesResidual_apply (a b d : ℝ) (w : ℝ × ℝ → ℝ × ℝ)
    (p : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    stationaryNavierStokesResidual a b d w p z =
      let transport := fun f : ℝ × ℝ → ℝ ↦
        (w z).1 * deriv (fun x ↦ f (x, z.2)) z.1 + (w z).2 * deriv (fun y ↦ f (z.1, y)) z.2 -
          a * deriv (deriv fun x ↦ f (x, z.2)) z.1 - b * deriv (deriv fun y ↦ f (z.1, y)) z.2
      (transport (fun t ↦ (w t).1) + deriv (fun x ↦ p (x, z.2)) z.1,
       d * transport (fun t ↦ (w t).2) + deriv (fun y ↦ p (z.1, y)) z.2,
       deriv (fun x ↦ (w (x, z.2)).1) z.1 + deriv (fun y ↦ (w (z.1, y)).2) z.2) := (rfl)

/-- Under normal dilation, tangential momentum and divergence pull back unchanged, while
the weighted normal momentum residual acquires one factor of the dilation. -/
theorem stationaryNavierStokesResidual_normalDilationMap (a b d : ℝ)
    (w : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (x y : ℝ) :
    stationaryNavierStokesResidual a b (d * c ^ 2) (normalDilationMap w c)
        (fun z ↦ p (z.1, c * z.2)) (x, y) =
      let r := stationaryNavierStokesResidual a (b * c ^ 2) d w p (x, c * y)
      (r.1, c * r.2.1, r.2.2) := by
  have hdiv (f : ℝ → ℝ) : (deriv fun t ↦ f t / c) = fun t ↦ deriv f t / c :=
    funext fun _ ↦ deriv_div_const c
  simp only [stationaryNavierStokesResidual_apply, normalDilationMap_apply, smul_eq_mul,
    inv_mul_eq_div, hdiv]
  rw [deriv_deriv_comp_mul_left c (fun t ↦ (w (x, t)).1),
    deriv_deriv_comp_mul_left c (fun t ↦ (w (x, t)).2),
    deriv_comp_mul_left c (fun t ↦ (w (x, t)).1),
    deriv_comp_mul_left c (fun t ↦ (w (x, t)).2),
    deriv_comp_mul_left c (fun t ↦ p (x, t))]
  simp only [smul_eq_mul, Prod.mk.injEq]
  exact ⟨by field_simp, by field_simp, by field_simp⟩

/-- For positive viscosity the stationary Navier–Stokes equations at physical height
`√ε * y` are equivalent to the Prandtl-scaled equations at height `y`. -/
theorem stationaryNavierStokesResidual_prandtl_iff {ε : ℝ} (hε : 0 < ε)
    (w : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ → ℝ) (x y : ℝ) :
    stationaryNavierStokesResidual ε 1 ε (normalDilationMap w √ε)
        (fun z ↦ p (z.1, √ε * z.2)) (x, y) = 0 ↔
      stationaryNavierStokesResidual ε ε 1 w p (x, √ε * y) = 0 := by
  have hs := (Real.sqrt_pos.2 hε).ne'
  have h := stationaryNavierStokesResidual_normalDilationMap ε 1 1 w p hs x y
  rw [Real.sq_sqrt hε.le, one_mul] at h
  rw [h]
  generalize stationaryNavierStokesResidual ε ε 1 w p (x, √ε * y) = r
  obtain ⟨u, v, s⟩ := r
  simp [Prod.mk_eq_zero, hs]

end TauCeti
