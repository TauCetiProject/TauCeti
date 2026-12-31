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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Star

/-!
# Real midpoints in the space of positive definite matrices

The matrices `star g * g`, for `g` in `GLₙ(𝕜)` with `𝕜 = ℝ` or `ℂ`, are the positive definite
matrices, and each of them is the square of a unique positive definite matrix. In the
symmetric space of positive definite Hermitian matrices, the point halfway from `star g * g` to
`star g * (c * c) * g` is `star g * c * g`, for `c` positive definite.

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

/-- If the entrywise conjugate of `k` is `k⁻¹` and `c` is the positive definite square root of
`star k * k`, then `star k * c' * k = c`, where `c'` is the entrywise conjugate of `c`. -/
private theorem star_mul_map_mul_eq_self {k c : GL ι ℂ} (hk : map (starRingEnd ℂ) k = k⁻¹)
    (hc : (c : Matrix ι ι ℂ).PosDef) (hck : c * c = star k * k) :
    star k * map (starRingEnd ℂ) c * k = c := by
  set c' : GL ι ℂ := map (starRingEnd ℂ) c with hc'
  have hc'p : (c' : Matrix ι ι ℂ).PosDef := by
    have h : (c' : Matrix ι ι ℂ) = (c : Matrix ι ι ℂ)ᵀ := by
      ext i j
      rw [hc', GeneralLinearGroup.map_apply, starRingEnd_apply, hc.isHermitian.apply,
        transpose_apply]
    exact h ▸ hc.transpose
  have h1 : (k * star k)⁻¹ = c' * c' := by
    rw [hc', ← map_mul, hck, map_mul, ← GeneralLinearGroup.star_map (fun _ ↦ by simp), hk,
      star_inv, _root_.mul_inv_rev]
  -- Both sides are positive definite, and their squares agree.
  have hsq : star k * c' * k * (star k * c' * k) = c * c := by
    calc _ = star k * c' * (k * star k) * c' * k := by group
      _ = _ := by rw [← inv_inv (k * star k), h1, hck]; group
  have hp : ((star k * c' * k : GL ι ℂ) : Matrix ι ι ℂ).PosDef := by
    rw [Units.val_mul, Units.val_mul, Units.coe_star, star_eq_conjTranspose]
    exact hc'p.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit k.isUnit)
  exact Units.ext ((CFC.mul_self_eq_mul_self_iff _ _ hp.isStrictlyPositive.nonneg
    hc.isStrictlyPositive.nonneg).1 (by rw [← Units.val_mul, hsq, Units.val_mul]))

/-- **The midpoint of `star g * g` and its complex conjugate is real.** For `g` in `GLₙ(ℂ)` with
entrywise conjugate `g'` there is a positive definite `c` with `star g' * g' = star g * (c * c) * g`
such that `star g * c * g` is `star s * s` for a real matrix `s`. -/
theorem exists_real_star_mul_self_eq (g : GL ι ℂ) :
    ∃ (s : GL ι ℝ) (c : GL ι ℂ), (c : Matrix ι ι ℂ).PosDef ∧
      star (map (algebraMap ℝ ℂ) s) * map (algebraMap ℝ ℂ) s = star g * c * g ∧
      star (map (starRingEnd ℂ) g) * map (starRingEnd ℂ) g = star g * (c * c) * g := by
  obtain ⟨k, hk⟩ : ∃ k, map (starRingEnd ℂ) g = k * g := ⟨map (starRingEnd ℂ) g * g⁻¹, by group⟩
  -- The complex conjugate of `k` is `k⁻¹`.
  have hσk : map (starRingEnd ℂ) k = k⁻¹ := by
    have h := congrArg (GeneralLinearGroup.map (starRingEnd ℂ)) hk
    rw [show map (starRingEnd ℂ) (map (starRingEnd ℂ) g) = g by ext; simp, map_mul, hk,
      ← mul_assoc, right_eq_mul] at h
    exact eq_inv_of_mul_eq_one_left h
  obtain ⟨c, hc, hck⟩ := (Units.isStrictlyPositive_star_mul k).posDef.exists_posDef_mul_self_eq
  replace hck : c * c = star k * k :=
    Units.ext <| by rw [Units.val_mul, hck, Units.val_mul, Units.coe_star]
  have hrσ : map (starRingEnd ℂ) (star g * c * g) = star g * c * g := by
    rw [map_mul, map_mul, ← GeneralLinearGroup.star_map (fun _ ↦ by simp), hk, star_mul]
    conv_rhs => rw [← star_mul_map_mul_eq_self hσk hc hck]
    group
  have hpos : ((star g * c * g : GL ι ℂ) : Matrix ι ι ℂ).PosDef := by
    rw [Units.val_mul, Units.val_mul, Units.coe_star, star_eq_conjTranspose]
    exact hc.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit g.isUnit)
  obtain ⟨s, hs⟩ := hpos.exists_star_map_mul_map_eq
    (by rw [← GeneralLinearGroup.val_map_apply, hrσ])
  refine ⟨s, c, hc, Units.ext hs, ?_⟩
  rw [hk, star_mul, hck]
  group

end GeneralLinearGroup

end Matrix
