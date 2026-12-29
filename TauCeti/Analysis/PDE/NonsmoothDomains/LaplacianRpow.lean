/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.LinearCombination

/-!
# The Laplacian of a power of the distance and a rank-one perturbation

For a nonzero `x` in `EuclideanSpace ℝ (Fin d)`, `‖x‖ ^ α` has Laplacian
`α (d + α - 2) ‖x‖ ^ (α - 2)` (`TauCeti.laplacian_norm_rpow`) and Hessian
`α (α - 2) ‖x‖ ^ (α - 4) x ⊗ x + α ‖x‖ ^ (α - 2) I`
(`TauCeti.iteratedFDeriv_two_norm_rpow_apply`). Evaluating the Hessian at `(x, x)` gives
`α (α - 1) ‖x‖ ^ α`, so adding `b ‖x‖ ^ (-2)` times the Hessian to the Laplacian gives

`Δ (‖x‖ ^ α) x + b ‖x‖ ^ (-2) D²(‖x‖ ^ α)(x, x) = α ‖x‖ ^ (α - 2) ((d + α - 2) + b (α - 1))`

(`TauCeti.PDE.laplacian_add_proj_rpow`). This is the pointwise calculation behind the sharpness
field `I + b x̂ ⊗ x̂` and Cordes' condition in §2.2 of the `EllipticProblemsOnNonsmoothDomains`
roadmap.

## References

* A. Maugeri, D. K. Palagachev, L. G. Softova, *Elliptic and Parabolic Equations with
  Discontinuous Coefficients*, Mathematical Research 109, Wiley-VCH, 2000.
-/

public section

noncomputable section

open InnerProductSpace Laplacian
open scoped RealInnerProductSpace

namespace TauCeti.PDE

/-- **The Laplacian of a power of the distance with a rank-one Hessian perturbation.** For
`x ≠ 0` in `EuclideanSpace ℝ (Fin d)`,
`Δ ‖x‖ ^ α + b ‖x‖ ^ (-2) D²(‖x‖ ^ α)(x, x) = α ‖x‖ ^ (α - 2) ((d + α - 2) + b (α - 1))`. -/
theorem laplacian_add_proj_rpow {d : ℕ} {α b : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    Δ (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ α) x +
        b * ‖x‖ ^ (-2 : ℝ) *
          iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ α) x ![x, x] =
      α * ‖x‖ ^ (α - 2) * (((d : ℝ) + α - 2) + b * (α - 1)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hH : iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ α) x ![x, x] =
      α * (α - 1) * ‖x‖ ^ α := by
    rw [TauCeti.iteratedFDeriv_two_norm_rpow_apply, real_inner_self_eq_norm_sq]
    have h1 : ‖x‖ ^ (α - 4) * ‖x‖ ^ 2 * ‖x‖ ^ 2 = ‖x‖ ^ α := by
      rw [← Real.rpow_natCast (‖x‖) 2, ← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      ring
    have h2 : ‖x‖ ^ (α - 2) * ‖x‖ ^ 2 = ‖x‖ ^ α := by
      rw [← Real.rpow_natCast (‖x‖) 2, ← Real.rpow_add hr]
      congr 1
      ring
    linear_combination α * (α - 2) * h1 + α * h2
  have hlap := TauCeti.laplacian_norm_rpow (E := EuclideanSpace ℝ (Fin d)) α x
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [hlap, hfin, hH]
  have hpow : ‖x‖ ^ (-2 : ℝ) * ‖x‖ ^ α = ‖x‖ ^ (α - 2) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  linear_combination α * b * (α - 1) * hpow

end TauCeti.PDE
