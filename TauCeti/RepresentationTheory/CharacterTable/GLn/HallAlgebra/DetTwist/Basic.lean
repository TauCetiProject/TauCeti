/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Basic

import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Determinant character and twisting endomorphisms on the Hall algebra

For a multiplicative character `χ : MulChar k ℂ` of a field `k`, the determinant character
`χ.detChar` sends a similarity class `c` to `χ ((-1) ^ c.dim * c.charpoly.coeff 0)` (which equals
`χ g.det` at `ofEnd g`). Because the determinant is multiplicative along invariant subspaces and
quotients (`LinearMap.det_eq_det_mul_det`), pointwise multiplication by `χ.detChar` defines a
`ℂ`-algebra endomorphism `χ.detTwist` of `TauCeti.HallAlgebra k` when `k` is finite. Restricting
`χ.detTwist F` to `GL_n(k)` via `TauCeti.HallAlgebra.toClassFunction` gives the restriction of `F`
multiplied pointwise by `χ ∘ det`.

* `MulChar.detChar`: the class function `c ↦ χ ((-1) ^ c.dim * c.charpoly.coeff 0)`.
* `MulChar.detChar_apply`: explicit coefficient formula for `χ.detChar c`.
* `MulChar.detChar_ofEnd`: `χ.detChar (ofEnd g) = χ g.det`.
* `MulChar.detChar_eq_one_of_dim_eq_zero`: `χ.detChar o = 1` when `o.dim = 0`.
* `MulChar.detChar_ne_zero`: `χ.detChar ≠ 0`.
* `MulChar.detChar_ofEnd_eq_mul`: multiplicativity of `χ.detChar` along an invariant subspace and
  its quotient.
* `MulChar.detTwist`: the `ℂ`-algebra endomorphism `F ↦ fun c ↦ χ.detChar c * F c` of
  `HallAlgebra k` for finite `k`.
* `MulChar.detTwist_apply`: evaluation rule `(χ.detTwist F) c = χ.detChar c * F c`.
* `MulChar.detTwist_mul`: composition law `(χ₁ * χ₂).detTwist F = χ₁.detTwist (χ₂.detTwist F)`.
* `MulChar.detTwist_constOne`: `χ.detTwist constOne = χ.detChar`.
* `MulChar.detTwist_rankPart`: `χ.detTwist` commutes with `TauCeti.HallAlgebra.rankPart`.
* `MulChar.map_det_inv_mul_map_det`: `χ (det g⁻¹) * χ (det g) = 1`.
* `MulChar.toClassFunction_detChar` and `MulChar.toClassFunction_detTwist`: evaluation of
  `χ.detChar` and `χ.detTwist F` on `GL_n(k)` via `TauCeti.HallAlgebra.toClassFunction`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
  PBC), files `src/Lib/LocalGL/Green/TauFunctions.lean` (`New.detChar`) and
  `src/Lib/LocalGL/Green/LabelCharacters.lean` (`New.evalGL_labelChar_mul_det`).
-/

public section

open TauCeti TauCeti.HallAlgebra TauCeti.SimilarityClass

namespace MulChar

section Field

variable {k : Type*} [Field k]

/-- The determinant character `χ ∘ det` as an element of `HallAlgebra k`, defined on a
similarity class `c` via the constant term of its characteristic polynomial. -/
noncomputable def detChar (χ : MulChar k ℂ) : HallAlgebra k :=
  fun c ↦ χ ((-1) ^ c.dim * c.charpoly.coeff 0)

/-- Coefficient formula for the determinant character `χ.detChar` on an arbitrary similarity
class. -/
theorem detChar_apply (χ : MulChar k ℂ) (c : SimilarityClass k) :
    χ.detChar c = χ ((-1) ^ c.dim * c.charpoly.coeff 0) := by
  rfl

/-- At the similarity class of an endomorphism `g`, `χ.detChar` evaluates to `χ g.det`. -/
@[simp]
theorem detChar_ofEnd (χ : MulChar k ℂ) {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (g : Module.End k V) :
    χ.detChar (ofEnd g) = χ (LinearMap.det g) := by
  simp only [detChar_apply, dim_ofEnd, charpoly_ofEnd]
  rw [LinearMap.det_eq_sign_charpoly_coeff]

/-- On a dimension-zero similarity class, `χ.detChar` takes the value `1`. -/
@[simp]
theorem detChar_eq_one_of_dim_eq_zero (χ : MulChar k ℂ) {o : SimilarityClass k} (h : o.dim = 0) :
    χ.detChar o = 1 := by
  have : Subsingleton (Fin o.dim → k) := by rw [h]; infer_instance
  rw [← ofEnd_rep o]
  simp [-ofEnd_rep, LinearMap.det_eq_one_of_subsingleton]

/-- Every determinant character `χ.detChar` is nonzero (it equals `1` on the rank-`0` class). -/
@[simp]
theorem detChar_ne_zero (χ : MulChar k ℂ) : χ.detChar ≠ 0 := by
  intro h
  have h0 : χ.detChar (ofEnd (0 : Module.End k (Fin 0 → k))) = 1 :=
    detChar_eq_one_of_dim_eq_zero χ (by simp)
  rw [h] at h0
  exact zero_ne_one h0

/-- The determinant character is multiplicative along an invariant subspace and its quotient. -/
theorem detChar_ofEnd_eq_mul (χ : MulChar k ℂ) {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {g : Module.End k V} {U : Submodule k V} (hU : U ∈ g.invtSubmodule) :
    χ.detChar (ofEnd g) =
      χ.detChar (ofEnd (g.invtRestrict hU)) * χ.detChar (ofEnd (g.invtQuot hU)) := by
  simp only [detChar_ofEnd, Module.End.invtRestrict_def, Module.End.invtQuot_def, ← map_mul]
  rw [LinearMap.det_eq_det_mul_det U g ((Module.End.mem_invtSubmodule g).1 hU)]

/-- Restricting `χ.detChar` to `GL_n(k)` via `toClassFunction` gives `χ ∘ det`. -/
theorem toClassFunction_detChar (χ : MulChar k ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.GeneralLinearGroup n k) :
    (χ.detChar.toClassFunction n).val g = χ (g : Matrix n n k).det := by
  simp only [toClassFunction_apply, detChar_ofEnd, Matrix.toLin'_apply', Matrix.det_mulVecLin]

/-- A multiplicative character of the determinant takes inverse values at `g⁻¹` and `g`. -/
theorem map_det_inv_mul_map_det {k n : Type*} [Field k] [Fintype n] [DecidableEq n]
    (χ : MulChar k ℂ) (g : GL n k) :
    χ ((g⁻¹ : GL n k) : Matrix n n k).det * χ (g : Matrix n n k).det = 1 := by
  rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.det_one, map_one]

end Field

section Finite

variable {k : Type*} [Field k] [Finite k]

/-- Pointwise multiplication by `χ.detChar` defines a `ℂ`-algebra endomorphism of
`HallAlgebra k`. -/
noncomputable def detTwist (χ : MulChar k ℂ) : HallAlgebra k →ₐ[ℂ] HallAlgebra k :=
  let f : HallAlgebra k →ₗ[ℂ] HallAlgebra k :=
    { toFun F c := χ.detChar c * F c
      map_add' F H := by ext c; simp [mul_add]
      map_smul' a F := by ext c; simp [mul_left_comm] }
  have hf (F : HallAlgebra k) (c : SimilarityClass k) : f F c = χ.detChar c * F c := rfl
  AlgHom.ofLinearMap f
    (by
      ext c
      by_cases h : c.dim = 0
      · simp [hf, h, detChar_eq_one_of_dim_eq_zero]
      · simp [hf, h])
    (by
      intro F H
      refine ext_ofEnd fun n g ↦ ?_
      simp only [hf, HallAlgebra.mul_ofEnd, mul_finsum]
      refine finsum_congr fun U ↦ ?_
      rw [detChar_ofEnd_eq_mul χ U.property]
      ring)

/-- Evaluating `χ.detTwist F` at a similarity class `c` multiplies `F c` by `χ.detChar c`. -/
@[simp]
theorem detTwist_apply (χ : MulChar k ℂ) (F : HallAlgebra k) (c : SimilarityClass k) :
    χ.detTwist F c = χ.detChar c * F c := by
  simp only [detTwist, AlgHom.ofLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Twisting by a product of characters is the composition of the individual determinant twists. -/
theorem detTwist_mul (χ₁ χ₂ : MulChar k ℂ) (F : HallAlgebra k) :
    (χ₁ * χ₂).detTwist F = χ₁.detTwist (χ₂.detTwist F) := by
  ext c
  simp [detTwist_apply, detChar_apply, mul_assoc]

/-- Twisting the constant function `𝟙` by `χ` yields the determinant character `χ.detChar`. -/
@[simp]
theorem detTwist_constOne (χ : MulChar k ℂ) : χ.detTwist constOne = χ.detChar := by
  ext c
  simp [detTwist_apply, constOne_apply]

/-- Twisting by `χ.detChar` commutes with restriction to similarity classes of a given rank. -/
@[simp]
theorem detTwist_rankPart (χ : MulChar k ℂ) (n : ℕ) (F : HallAlgebra k) :
    χ.detTwist (rankPart n F) = rankPart n (χ.detTwist F) := by
  ext c
  by_cases h : c.dim = n <;> simp [rankPart_apply, h]

/-- Restricting `χ.detTwist F` to `GL_n(k)` via `toClassFunction` multiplies `F` pointwise by
`χ ∘ det`. -/
theorem toClassFunction_detTwist (χ : MulChar k ℂ) (F : HallAlgebra k) {n : Type*} [Fintype n]
    [DecidableEq n] (g : Matrix.GeneralLinearGroup n k) :
    ((χ.detTwist F).toClassFunction n).val g =
      χ (g : Matrix n n k).det * (F.toClassFunction n).val g := by
  simp only [toClassFunction_apply, detTwist_apply]
  rw [← toClassFunction_apply χ.detChar, toClassFunction_detChar]

end Finite

end MulChar
