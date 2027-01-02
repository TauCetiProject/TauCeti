/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Algebra.Algebra.StrictPositivity
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.GeometricMean
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Star

/-!
# Real midpoints in the space of positive definite matrices

The matrices `star g * g`, for `g` in `GLₙ(𝕜)` with `𝕜 = ℝ` or `ℂ`, are the positive definite
matrices, and each of them is the square of a unique positive definite matrix. In the
symmetric space of positive definite Hermitian matrices, the point halfway from `star g * g` to
`star g * (c * c) * g` is `star g * c * g`, for `c` positive definite. It is their geometric mean
`TauCeti.geometricMean`.

For `g` in `GLₙ(ℂ)` let `g'` be the entrywise conjugate. The points `star g * g` and `star g' * g'`
are exchanged by complex conjugation, so the point halfway between them is fixed by it: it is a real
positive definite matrix, of the form `star s * s` for a real matrix `s`. This is
`Matrix.GeneralLinearGroup.exists_real_star_mul_self_eq`. It compares functions on
`GLₙ(ℂ)` which are convex along geodesics with their restrictions to `GLₙ(ℝ)`.

## Main results

* `Matrix.GeneralLinearGroup.exists_real_star_mul_self_eq`: the midpoint of `star g * g` and
  `star g' * g'` is real, for `g'` the entrywise conjugate of `g`.
-/

public section

open Matrix
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace GeneralLinearGroup

/-- A positive definite solution `x` of `x * a⁻¹ * x = b` in `GLₙ(ℂ)` is the geometric mean of `a`
and `b`. -/
private theorem val_eq_geometricMean {a b x : GL ι ℂ} (h : x * a⁻¹ * x = b)
    (ha : (a : Matrix ι ι ℂ).PosDef) (hx : (x : Matrix ι ι ℂ).PosDef) :
    (x : Matrix ι ι ℂ) = TauCeti.geometricMean (a : Matrix ι ι ℂ) b :=
  TauCeti.eq_geometricMean_of_mul_ringInverse_mul
    (by rw [Ring.inverse_unit, ← Units.val_mul, ← Units.val_mul, h])
    ha.isStrictlyPositive hx.isStrictlyPositive.nonneg

/-- **The midpoint of `star g * g` and its complex conjugate is real.** For `g` in `GLₙ(ℂ)` with
entrywise conjugate `g'` there is a positive definite `c` with `star g' * g' = star g * (c * c) * g`
such that `star g * c * g` is `star s * s` for a real matrix `s`. -/
theorem exists_real_star_mul_self_eq (g : GL ι ℂ) :
    ∃ (s : GL ι ℝ) (c : GL ι ℂ), (c : Matrix ι ι ℂ).PosDef ∧
      star (map (algebraMap ℝ ℂ) s) * map (algebraMap ℝ ℂ) s = star g * c * g ∧
      star (map (starRingEnd ℂ) g) * map (starRingEnd ℂ) g = star g * (c * c) * g := by
  let σ : GL ι ℂ →* GL ι ℂ := map (starRingEnd ℂ)
  have hσσ (x : GL ι ℂ) : σ (σ x) = x := by ext; simp [σ]
  have hσ (x : GL ι ℂ) : star (σ x) = σ (star x) := GeneralLinearGroup.star_map (fun _ ↦ by simp) x
  have hpos (x : GL ι ℂ) : ((star x * x : GL ι ℂ) : Matrix ι ι ℂ).PosDef := by
    rw [Units.val_mul, Units.coe_star]
    exact (Units.isStrictlyPositive_star_mul x).posDef
  obtain ⟨c, hc, hck⟩ := (hpos (σ g * g⁻¹)).exists_posDef_mul_self_eq
  replace hck : c * c = star (σ g * g⁻¹) * (σ g * g⁻¹) := Units.ext <| by rw [Units.val_mul, hck]
  have hcg : star (σ g) * σ g = star g * (c * c) * g := by
    rw [hck, star_mul, star_inv]
    group
  -- `star g * c * g` is the geometric mean of `star g * g` and its conjugate, which is symmetric.
  have hM : ((star g * c * g : GL ι ℂ) : Matrix ι ι ℂ).PosDef := by
    rw [Units.val_mul, Units.val_mul, Units.coe_star, star_eq_conjTranspose]
    exact hc.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit g.isUnit)
  have hσM : ((σ (star g * c * g) : GL ι ℂ) : Matrix ι ι ℂ).PosDef := by
    have h : ((σ (star g * c * g) : GL ι ℂ) : Matrix ι ι ℂ) =
        ((star g * c * g : GL ι ℂ) : Matrix ι ι ℂ)ᵀ := by
      ext i j
      rw [GeneralLinearGroup.map_apply, starRingEnd_apply, hM.isHermitian.apply, transpose_apply]
    exact h ▸ hM.transpose
  have hA : star (σ g) * σ g = σ (star g * g) := by rw [hσ, map_mul]
  have hσA : ((σ (star g * g) : GL ι ℂ) : Matrix ι ι ℂ).PosDef := hA ▸ hpos (σ g)
  have h1 : star g * c * g * (star g * g)⁻¹ * (star g * c * g) = σ (star g * g) := by
    rw [← hA, hcg]
    group
  have h2 : σ (star g * c * g) * (σ (star g * g))⁻¹ * σ (star g * c * g) = star g * g := by
    rw [← map_inv, ← map_mul, ← map_mul, h1, hσσ]
  obtain ⟨s, hs⟩ := hM.exists_star_map_mul_map_eq <| by
    rw [← GeneralLinearGroup.val_map_apply, val_eq_geometricMean h1 (hpos g) hM]
    exact (val_eq_geometricMean h2 hσA hσM).trans
      (TauCeti.geometricMean_comm hσA.isStrictlyPositive (hpos g).isStrictlyPositive)
  exact ⟨s, c, hc, Units.ext hs, hcg⟩

end GeneralLinearGroup

end Matrix
