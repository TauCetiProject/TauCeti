/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.Polar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Star
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Positive square roots in `GLₙ` and real midpoints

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

* `Matrix.PosDef.exists_posDef_mul_self_eq`: a positive definite matrix has a positive definite
  square root in `GLₙ`.
* `Matrix.GeneralLinearGroup.exists_star_mul_self_mul_self_eq`: `star g * g` is the square of some
  `star h * h`.
* `Matrix.GeneralLinearGroup.exists_real_star_mul_self_eq`: the midpoint of `star g * g` and
  `star g' * g'` is real, for `g'` the entrywise conjugate of `g`.
-/

public section

open Matrix
open scoped ComplexConjugate MatrixOrder ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- A positive definite matrix is the square of a positive definite invertible matrix. -/
theorem PosDef.exists_posDef_mul_self_eq {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    ∃ c : GL ι 𝕜, (c : Matrix ι ι 𝕜).PosDef ∧ (c : Matrix ι ι 𝕜) * c = A := by
  have h := hA.isStrictlyPositive.sqrt
  exact ⟨h.isUnit.unit, h.posDef, CFC.sqrt_mul_sqrt_self A hA.isStrictlyPositive.nonneg⟩

namespace GeneralLinearGroup

/-- For `g` in `GLₙ` the matrix `star g * g` is the square of a matrix of the same form. -/
theorem exists_star_mul_self_mul_self_eq (g : GL ι 𝕜) :
    ∃ h : GL ι 𝕜, star h * h * (star h * h) = star g * g := by
  obtain ⟨c, hc, hcg⟩ := (Units.isStrictlyPositive_star_mul g).posDef.exists_posDef_mul_self_eq
  obtain ⟨h, hh, hhc⟩ := hc.exists_posDef_mul_self_eq
  have hs : star h * h = c := Units.ext <| by rw [Units.val_mul, Units.coe_star, ← hhc,
    star_eq_conjTranspose, hh.isHermitian.eq]
  exact ⟨h, by rw [hs]; exact Units.ext hcg⟩

/-- If the entrywise conjugate of `k` is `k⁻¹` and `c` is the positive definite square root of
`star k * k`, then `star k * c' * k = c`, where `c'` is the entrywise conjugate of `c`. -/
private theorem star_mul_map_mul_eq_self {k c : GL ι ℂ} (hk : map (starRingEnd ℂ) k = k⁻¹)
    (hc : (c : Matrix ι ι ℂ).PosDef) (hck : c * c = star k * k) :
    star k * map (starRingEnd ℂ) c * k = c := by
  set c' : GL ι ℂ := map (starRingEnd ℂ) c with hc'
  have hc'p : (c' : Matrix ι ι ℂ).PosDef := by
    have h : (c' : Matrix ι ι ℂ) = (c : Matrix ι ι ℂ)ᵀ := by
      conv_rhs => rw [← hc.isHermitian.eq]
      rfl
    exact h ▸ hc.transpose
  have h1 : (k * star k)⁻¹ = c' * c' := by
    rw [hc', ← map_mul, hck, map_mul, ← GeneralLinearGroup.star_map (fun _ ↦ rfl), hk, star_inv,
      _root_.mul_inv_rev]
  -- Both sides are positive definite, and their squares agree.
  have hsq : star k * c' * k * (star k * c' * k) = c * c := by
    calc _ = star k * c' * (k * star k) * c' * k := by group
      _ = _ := by rw [← inv_inv (k * star k), h1, hck]; group
  have hp : ((star k * c' * k : GL ι ℂ) : Matrix ι ι ℂ).PosDef :=
    hc'p.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit k.isUnit)
  exact Units.ext ((CFC.mul_self_eq_mul_self_iff _ _ hp.isStrictlyPositive.nonneg
    hc.isStrictlyPositive.nonneg).1 (congrArg Units.val hsq))

/-- **The midpoint of `star g * g` and its complex conjugate is real.** For `g` in `GLₙ(ℂ)` with
entrywise conjugate `g'` there is a self-adjoint `c` with `star g' * g' = star g * (c * c) * g`
such that `star g * c * g` is `star s * s` for a real matrix `s`. -/
theorem exists_real_star_mul_self_eq (g : GL ι ℂ) :
    ∃ (s : GL ι ℝ) (c : GL ι ℂ), star c = c ∧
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
  replace hck : c * c = star k * k := Units.ext hck
  have hrσ : map (starRingEnd ℂ) (star g * c * g) = star g * c * g := by
    rw [map_mul, map_mul, ← GeneralLinearGroup.star_map (fun _ ↦ rfl), hk, star_mul]
    conv_rhs => rw [← star_mul_map_mul_eq_self hσk hc hck]
    group
  obtain ⟨s, hs, hsr⟩ := (hc.conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit g.isUnit)).map_re.exists_posDef_mul_self_eq
  refine ⟨s, c, Units.ext hc.isHermitian.eq, Units.ext (Matrix.ext fun i j ↦ ?_), ?_⟩
  · have hss : star s = s := Units.ext hs.isHermitian.eq
    rw [GeneralLinearGroup.star_map (fun _ ↦ (Complex.conj_ofReal _).symm), ← map_mul, hss,
      GeneralLinearGroup.map_apply, Units.val_mul, hsr]
    exact Complex.conj_eq_iff_re.1 (congrArg (fun x : GL ι ℂ ↦ x i j) hrσ)
  · rw [hk, star_mul, hck]
    group

end GeneralLinearGroup

end Matrix
