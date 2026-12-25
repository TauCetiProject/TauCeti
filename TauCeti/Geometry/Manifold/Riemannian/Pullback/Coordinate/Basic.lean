/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Coordinate pullback of metric coefficients

For a map `ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ` and a coordinate field of bilinear forms
`g : EuclideanSpace ℝ κ → Matrix κ κ ℝ` (for instance the matrix of Riemannian metric coefficients),
`TauCeti.coordinatePullback ψ g` is the pulled-back coefficient field
`(ψ^* g)_ij(x) = Σ_{k, l} (Dψ(x) eᵢ)_k g_{kl}(ψ x) (Dψ(x) eⱼ)_l`.

## Main definitions

* `TauCeti.coordinatePullback`: the coordinate pullback of metric coefficients along a map
  between Euclidean spaces.

## Main results

* `TauCeti.coordinatePullback_def`: matrix definition `Jᵀ * g (ψ x) * J` at full generality.
* `TauCeti.coordinatePullback_apply`: entrywise unfolding formula.
* `TauCeti.coordinatePullback_congr_of_eventuallyEq`: locality in the germ of `ψ` and the value of
  `g` at `ψ x`.
* `TauCeti.coordinatePullback_eq_transpose_mul_mul`: matrix formula `Jᵀ * g (ψ x) * J`, where `J`
  is the matrix of `fderiv ℝ ψ x` via `Matrix.toEuclideanLin.symm`.
* `TauCeti.coordinatePullback_id`: pulling back along the identity leaves coefficients unchanged.
* `TauCeti.coordinatePullback_add_const`: pulling back along a translation evaluates coefficients
  at the translated point.
* `TauCeti.coordinatePullback_comp`: functoriality at points of differentiability.
* `TauCeti.coordinatePullback_zero`, `TauCeti.coordinatePullback_add`,
  `TauCeti.coordinatePullback_smul`, `TauCeti.coordinatePullback_transpose`: linearity and
  transposition in the coefficient field.

The `coordinatePullback` core is adapted from https://github.com/TauCetiProject/TauCeti/pull/59837.
-/

public noncomputable section

open scoped Matrix Topology

namespace TauCeti

variable {ι κ μ : Type*} [DecidableEq ι] [Fintype κ]

/-- **Coordinate pullback of metric coefficients.** Pulling back coordinate metric coefficients
`g` along a map `ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ` produces
`(ψ^* g)_ij(x) = Σ_{k, l} (Dψ(x) eᵢ)_k g_{kl}(ψ x) (Dψ(x) eⱼ)_l`. -/
def coordinatePullback (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (g : EuclideanSpace ℝ κ → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (Matrix.of (derivMatrix ψ x))ᵀ * g (ψ x) * Matrix.of (derivMatrix ψ x)

/-- Matrix definition of `TauCeti.coordinatePullback`: at `x`, pulling back `g` along `ψ` yields
`Jᵀ * g (ψ x) * J`, where `J = Matrix.of (TauCeti.derivMatrix ψ x)` is the coordinate Jacobian
matrix. -/
theorem coordinatePullback_def (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (g : EuclideanSpace ℝ κ → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) :
    coordinatePullback ψ g x =
      (Matrix.of (derivMatrix ψ x))ᵀ * g (ψ x) * Matrix.of (derivMatrix ψ x) :=
  (rfl)

/-- Unfolding lemma for `TauCeti.coordinatePullback`. -/
theorem coordinatePullback_apply (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (g : EuclideanSpace ℝ κ → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) :
    coordinatePullback ψ g x i j =
      ∑ k, ∑ l, fderiv ℝ ψ x (EuclideanSpace.single i 1) k * g (ψ x) k l *
        fderiv ℝ ψ x (EuclideanSpace.single j 1) l := by
  simp only [coordinatePullback_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    derivMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `TauCeti.coordinatePullback` at `x` depends only on the germ of `ψ` at `x` and the value of
`g` at `ψ x`. -/
theorem coordinatePullback_congr_of_eventuallyEq
    {ψ₁ ψ₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {g₁ g₂ : EuclideanSpace ℝ κ → Matrix κ κ ℝ} {x : EuclideanSpace ℝ ι}
    (hψ : ψ₁ =ᶠ[𝓝 x] ψ₂) (hg : g₁ (ψ₁ x) = g₂ (ψ₁ x)) :
    coordinatePullback ψ₁ g₁ x = coordinatePullback ψ₂ g₂ x := by
  have hJ : derivMatrix ψ₁ x = derivMatrix ψ₂ x := by
    funext k i
    simp only [derivMatrix_apply, hψ.fderiv_eq]
  simp only [coordinatePullback_def, hJ, ← hψ.eq_of_nhds, hg]

/-- Matrix formula for `TauCeti.coordinatePullback` in finite source dimension: at `x`, pulling
back `g` along `ψ` yields `Jᵀ * g (ψ x) * J`, where `J` is the matrix of `fderiv ℝ ψ x` via
`Matrix.toEuclideanLin.symm`. -/
theorem coordinatePullback_eq_transpose_mul_mul [Fintype ι]
    (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (g : EuclideanSpace ℝ κ → Matrix κ κ ℝ) (x : EuclideanSpace ℝ ι) :
    coordinatePullback ψ g x =
      (Matrix.toEuclideanLin.symm (fderiv ℝ ψ x).toLinearMap)ᵀ * g (ψ x) *
        Matrix.toEuclideanLin.symm (fderiv ℝ ψ x).toLinearMap := by
  rw [coordinatePullback_def, of_derivMatrix_eq_toEuclideanLin_symm]

omit [Fintype κ] in
/-- Pulling back metric coefficients along a translation `y ↦ y + c` evaluates the coefficient
field at `x + c`. -/
@[simp]
theorem coordinatePullback_add_const [Fintype ι] (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (c x : EuclideanSpace ℝ ι) :
    coordinatePullback (fun y ↦ y + c) g x = g (x + c) := by
  rw [coordinatePullback_eq_transpose_mul_mul]
  simp only [fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.coe_id,
    Matrix.toLpLin_symm_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

omit [Fintype κ] in
/-- Pulling back metric coefficients along the identity map leaves them unchanged. -/
@[simp]
theorem coordinatePullback_id [Fintype ι] (g : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    coordinatePullback id g = g := by
  funext x
  simpa [Function.id_def] using coordinatePullback_add_const g 0 x

/-- **Functoriality of coordinate pullback.** At any point `x` where `ψ₁` is differentiable and
`ψ₂` is differentiable at `ψ₁ x`, pulling back along `ψ₂ ∘ ψ₁` equals pulling back first along
`ψ₂` and then along `ψ₁`. -/
theorem coordinatePullback_comp [DecidableEq κ] [Fintype μ]
    {ψ₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {ψ₂ : EuclideanSpace ℝ κ → EuclideanSpace ℝ μ}
    (g : EuclideanSpace ℝ μ → Matrix μ μ ℝ) {x : EuclideanSpace ℝ ι}
    (hψ₁ : DifferentiableAt ℝ ψ₁ x) (hψ₂ : DifferentiableAt ℝ ψ₂ (ψ₁ x)) :
    coordinatePullback (ψ₂ ∘ ψ₁) g x = coordinatePullback ψ₁ (coordinatePullback ψ₂ g) x := by
  simp only [coordinatePullback_def, Function.comp_apply, of_derivMatrix_comp hψ₂ hψ₁,
    Matrix.transpose_mul, Matrix.mul_assoc]

section

variable (ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
  (g h : EuclideanSpace ℝ κ → Matrix κ κ ℝ)

/-- Pullback preserves the zero field. -/
@[simp]
theorem coordinatePullback_zero : coordinatePullback ψ 0 = 0 := by
  funext x
  simp [coordinatePullback]

/-- Pullback distributes over addition of coefficient fields. -/
@[simp]
theorem coordinatePullback_add :
    coordinatePullback ψ (g + h) = coordinatePullback ψ g + coordinatePullback ψ h := by
  funext x
  simp [coordinatePullback, Matrix.mul_add, Matrix.add_mul]

/-- Pullback commutes with constant scalar multiplication. -/
@[simp]
theorem coordinatePullback_smul (a : ℝ) :
    coordinatePullback ψ (a • g) = a • coordinatePullback ψ g := by
  funext x
  simp [coordinatePullback]

/-- Pulling back the transposed coefficient field transposes the pulled-back coefficients. -/
theorem coordinatePullback_transpose (x : EuclideanSpace ℝ ι) :
    coordinatePullback ψ (fun y ↦ (g y)ᵀ) x = (coordinatePullback ψ g x)ᵀ := by
  simp [coordinatePullback, Matrix.transpose_mul, Matrix.mul_assoc]

end

end TauCeti
