/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Spacetime divergence of a transported density

On the Galilean spacetime `ℝ × ℝⁿ`, a scalar field `f` and a velocity field `v` define the
spacetime divergence `∂ₜ f + div (f v)` of the current `(f, f v)`. When `f` and `v` are
differentiable, it equals `B f + f div v`, where `B = ∂ₜ + v · ∇` is the material derivative along
`v`. This identity relates the conservative and material forms of a transport equation.

All derivatives are taken within a set `D` of spacetime at a point of unique differentiability, so
that the identity also holds up to the boundary of, for instance, a relatively open subset of a
half-space. The material derivative of `f` at `q` is its derivative within `D` applied to the
spacetime vector `(1, v(q))`. A continuous linear map applied to a spacetime vector `(a, v)` is
`a` times its value on the time direction plus the velocity components weighting its values on the
coordinate directions (`ContinuousLinearMap.prod_apply_eq_smul_add_sum_single`), so a
material derivative splits into a time derivative and velocity-weighted coordinate derivatives.

## Main results

* `ContinuousLinearMap.prod_apply_eq_smul_add_sum_single`: `L (a, v) = a • L (1, 0) +
  ∑ⱼ vⱼ • L (0, eⱼ)` for a continuous linear map `L` on spacetime.
* `TauCeti.fderivWithin_add_sum_fderivWithin_mul_eq`: `∂ₜ f + div (f v) = B f + f div v`.
-/

public section

variable {n : ℕ}

/-- **A continuous linear map on spacetime in the coordinate directions.** Applied to a spacetime
vector `(a, v)`, the map is `a` times its value on the time direction `(1, 0)` plus the velocity
components weighting its values on the coordinate directions `(0, eⱼ)`. -/
theorem ContinuousLinearMap.prod_apply_eq_smul_add_sum_single {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] F) (a : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    L (a, v) = a • L (1, 0) + ∑ j, v j • L (0, EuclideanSpace.single j 1) := by
  have h0 : ((0 : ℝ), v) = ∑ j, v j • ((0 : ℝ), EuclideanSpace.single j 1) := by
    rw [Prod.ext_iff]
    refine ⟨by simp [Prod.fst_sum], ?_⟩
    simpa [Prod.snd_sum, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  have h : (a, v) = a • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) + (0, v) := by ext <;> simp
  rw [h, map_add, map_smul, h0, map_sum]
  simp only [map_smul]

namespace TauCeti

/-- **Conservative and material forms of a transported density.** For a scalar field `f` and a
velocity field `v` on spacetime, both differentiable within `D` at `q`,
`∂ₜ f + div (f v) = B f + f div v`, where `B = ∂ₜ + v · ∇` is the material derivative along `v`
and all derivatives are taken within `D`. -/
theorem fderivWithin_add_sum_fderivWithin_mul_eq {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hD : UniqueDiffWithinAt ℝ D q)
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableWithinAt ℝ f D q) (hv : DifferentiableWithinAt ℝ v D q) :
    fderivWithin ℝ f D q (1, 0) +
        ∑ j, fderivWithin ℝ (fun r ↦ f r * v r j) D q (0, EuclideanSpace.single j 1) =
      fderivWithin ℝ f D q (1, v q) +
        f q * ∑ j, fderivWithin ℝ v D q (0, EuclideanSpace.single j 1) j := by
  have hmul (j : Fin n) :
      fderivWithin ℝ (fun r ↦ f r * v r j) D q (0, EuclideanSpace.single j 1) =
        f q * fderivWithin ℝ v D q (0, EuclideanSpace.single j 1) j +
          v q j * fderivWithin ℝ f D q (0, EuclideanSpace.single j 1) := by
    have hvj : HasFDerivWithinAt (fun r ↦ v r j)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderivWithin ℝ v D q)) D q :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasFDerivWithinAt q hv.hasFDerivWithinAt
    rw [fderivWithin_fun_mul hD hf hvj.differentiableWithinAt, hvj.fderivWithin hD]
    simp
  -- Expand `(0, v q)` in the coordinate directions `(0, eⱼ)`.
  have hsum : ∑ j, v q j * fderivWithin ℝ f D q (0, EuclideanSpace.single j 1) =
      fderivWithin ℝ f D q (0, v q) := by
    simpa [zero_smul, zero_add] using
      (ContinuousLinearMap.prod_apply_eq_smul_add_sum_single (fderivWithin ℝ f D q) 0 (v q)).symm
  have hsplit : fderivWithin ℝ f D q (1, v q) =
      fderivWithin ℝ f D q (1, 0) + fderivWithin ℝ f D q (0, v q) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simp_rw [hmul, Finset.sum_add_distrib, hsum, ← Finset.mul_sum, hsplit]
  ring

end TauCeti
