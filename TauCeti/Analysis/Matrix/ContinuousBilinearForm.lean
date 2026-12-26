/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.BilinearForm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.Bilinear

/-!
# Matrices as continuous bilinear forms

A square matrix `M` over a complete nontrivially normed field `𝕜` gives the continuous bilinear
form `(x, y) ↦ x ⬝ᵥ M *ᵥ y` on `n → 𝕜` (`Matrix.toContinuousLinearMap₂'`), the continuous version
of Mathlib's `Matrix.toLinearMap₂'`. This file records its kernel, symmetry and nondegeneracy in
terms of the matrix, and that a path of matrices with entrywise derivatives gives a path of
continuous bilinear forms with the corresponding derivative, so that the signature theory of paths
of continuous bilinear forms applies to paths of matrices.

## Main definitions

* `Matrix.toContinuousLinearMap₂'`: the continuous bilinear form of a square matrix.
* `ContinuousLinearMap.toMatrix₂'`: the matrix of a continuous bilinear form on `n → 𝕜`, as a
  continuous linear map; its entries are the values on standard basis vectors
  (`ContinuousLinearMap.toMatrix₂'_apply`), and it is inverse to `Matrix.toContinuousLinearMap₂'`
  (`ContinuousLinearMap.toMatrix₂'_toContinuousLinearMap₂'`,
  `Matrix.toContinuousLinearMap₂'_toMatrix₂'`).

## Main results

* `Matrix.ker_toContinuousLinearMap₂'`: the kernel of the bilinear form of `M` is the kernel of
  `Mᵀ`.
* `Matrix.nondegenerate_toBilinForm_toContinuousLinearMap₂'_iff_det_ne_zero`: the bilinear form
  of `M` is nondegenerate exactly when `M` is invertible.
* `Matrix.toContinuousLinearMap₂'_mulVec_add`: the bilinear form of `Aᵀ * P + P * A` in terms of
  that of `P`.
* `Matrix.hasDerivWithinAt_toContinuousLinearMap₂'`: entrywise derivatives of a path of matrices
  give the derivative of its bilinear forms.
* `HasFDerivAt.isLittleO_fderiv_toContinuousLinearMap₂'_sub`: near a zero `x₀` of a map `f` with
  derivative `A`, the derivative of `x ↦ (x - x₀) ⬝ᵥ P *ᵥ (x - x₀)` in the direction `f x` is
  `(x - x₀) ⬝ᵥ (Aᵀ * P + P * A) *ᵥ (x - x₀)` up to `o(‖x - x₀‖ ^ 2)`.
-/

public section

open Asymptotics Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section ContinuousBilinearForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- The continuous bilinear form `(x, y) ↦ x ⬝ᵥ M *ᵥ y` on `n → 𝕜` of a square matrix `M`. -/
noncomputable def toContinuousLinearMap₂' (M : Matrix n n 𝕜) :
    (n → 𝕜) →L[𝕜] (n → 𝕜) →L[𝕜] 𝕜 :=
  (toLinearMap₂' 𝕜 M).toContinuousBilinearMap

@[simp]
theorem toContinuousLinearMap₂'_apply (M : Matrix n n 𝕜) (x y : n → 𝕜) :
    M.toContinuousLinearMap₂' x y = x ⬝ᵥ M *ᵥ y := by
  simp [toContinuousLinearMap₂', toLinearMap₂'_apply']

/-- **The Lyapunov identity.** For the bilinear form `B` of `P`, the sum
`B x (A *ᵥ y) + B (A *ᵥ x) y` is the value at `(x, y)` of the bilinear form of `Aᵀ * P + P * A`. For
`x = y` the sum is the derivative of the quadratic form `x ↦ B x x` at `x` in the direction
`A *ᵥ x`. -/
theorem toContinuousLinearMap₂'_mulVec_add (A P : Matrix n n 𝕜) (x y : n → 𝕜) :
    P.toContinuousLinearMap₂' x (A *ᵥ y) + P.toContinuousLinearMap₂' (A *ᵥ x) y =
      x ⬝ᵥ (Aᵀ * P + P * A) *ᵥ y := by
  simp only [toContinuousLinearMap₂'_apply, add_mulVec, dotProduct_add, ← mulVec_mulVec]
  rw [dotProduct_mulVec x Aᵀ, vecMul_transpose, add_comm]

/-- Forgetting continuity of the bilinear form of `M` gives `Matrix.toLinearMap₂'`. -/
@[simp]
theorem toBilinForm_toContinuousLinearMap₂' (M : Matrix n n 𝕜) :
    M.toContinuousLinearMap₂'.toBilinForm = toLinearMap₂' 𝕜 M :=
  LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap _

/-- The quadratic form of the bilinear form of `M` is `Matrix.toQuadraticForm'`. -/
theorem toQuadraticMap_toBilinForm_toContinuousLinearMap₂' (M : Matrix n n 𝕜) :
    M.toContinuousLinearMap₂'.toBilinForm.toQuadraticMap = M.toQuadraticForm' := by
  rw [toBilinForm_toContinuousLinearMap₂']
  -- `Matrix.toQuadraticForm'` is by definition the quadratic map of `Matrix.toLinearMap₂'`.
  rfl

/-- The bilinear form of `M` is nondegenerate exactly when `M` is invertible. -/
theorem nondegenerate_toBilinForm_toContinuousLinearMap₂'_iff_det_ne_zero (M : Matrix n n 𝕜) :
    M.toContinuousLinearMap₂'.toBilinForm.Nondegenerate ↔ M.det ≠ 0 := by
  rw [toBilinForm_toContinuousLinearMap₂']
  exact LinearMap.nondegenerate_toLinearMap₂'_iff_det_ne_zero

/-- The bilinear form of a symmetric matrix is symmetric. -/
theorem isSymm_toBilinForm_toContinuousLinearMap₂' {M : Matrix n n 𝕜} (hM : M.IsSymm) :
    M.toContinuousLinearMap₂'.toBilinForm.IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, toContinuousLinearMap₂'_apply]
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

/-- The kernel of the bilinear form of `M`, the vectors `x` with `x ⬝ᵥ M *ᵥ y = 0` for all `y`, is
the kernel of `Mᵀ`. -/
theorem ker_toContinuousLinearMap₂' (M : Matrix n n 𝕜) :
    M.toContinuousLinearMap₂'.ker = LinearMap.ker Mᵀ.mulVecLin := by
  have hxy (x y : n → 𝕜) : M.toContinuousLinearMap₂' x y = (Mᵀ *ᵥ x) ⬝ᵥ y := by
    rw [toContinuousLinearMap₂'_apply, dotProduct_mulVec, ← mulVec_transpose]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, ContinuousLinearMap.coe_coe]
  constructor
  · intro h
    funext i
    have hi : M.toContinuousLinearMap₂' x (Pi.single i 1) = 0 := by simp [h]
    rwa [hxy, dotProduct_single, mul_one] at hi
  · intro h
    ext y
    simp [hxy, h]

/-- The bilinear forms of matrices, as a continuous linear map on the entries. -/
private noncomputable def toContinuousLinearMap₂'CLM :
    (n → n → 𝕜) →L[𝕜] (n → 𝕜) →L[𝕜] (n → 𝕜) →L[𝕜] 𝕜 :=
  -- The domain and codomain are given so that the continuity instances can be found.
  LinearMap.toContinuousLinearMap (E := n → n → 𝕜) (F' := (n → 𝕜) →L[𝕜] (n → 𝕜) →L[𝕜] 𝕜)
    { toFun M := (of M).toContinuousLinearMap₂'
      map_add' M N := by
        ext x y
        simp [← of_add_of, add_mulVec, dotProduct_add]
      map_smul' c M := by
        ext x y
        simp [← smul_of, smul_mulVec, dotProduct_smul] }

/-- Entrywise derivatives of a path of matrices give the derivative of its bilinear forms. -/
theorem hasDerivWithinAt_toContinuousLinearMap₂' {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜}
    {s : Set 𝕜} {t : 𝕜} (h : ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (A' i j) s t) :
    HasDerivWithinAt (fun r ↦ (A r).toContinuousLinearMap₂') A'.toContinuousLinearMap₂' s t := by
  have hA : HasDerivWithinAt (fun r ↦ of.symm (A r)) (of.symm A') s t :=
    hasDerivWithinAt_pi.2 fun i ↦ hasDerivWithinAt_pi.2 fun j ↦ h i j
  -- The target space is given so that its normed instances can be found.
  exact HasFDerivAt.comp_hasDerivWithinAt (E := (n → 𝕜) →L[𝕜] (n → 𝕜) →L[𝕜] 𝕜) t
    toContinuousLinearMap₂'CLM.hasFDerivAt hA

/-- A continuous path of matrices gives a continuous path of bilinear forms. -/
theorem continuousOn_toContinuousLinearMap₂' {X : Type*} [TopologicalSpace X]
    {A : X → Matrix n n 𝕜} {s : Set X} (hA : ContinuousOn A s) :
    ContinuousOn (fun r ↦ (A r).toContinuousLinearMap₂') s := by
  have h : ContinuousOn (fun r ↦ of.symm (A r)) s :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      (continuous_id.matrix_elem i j).comp_continuousOn hA
  exact toContinuousLinearMap₂'CLM.continuous.comp_continuousOn h

/-- **The derivative of a quadratic function along a map.** Let `f x₀ = 0` and let the matrix `A` be
the derivative of `f` at `x₀`. As `x → x₀`, the derivative at `x` of
`x ↦ (x - x₀) ⬝ᵥ P *ᵥ (x - x₀)` in the direction `f x` differs from its value
`(x - x₀) ⬝ᵥ (Aᵀ * P + P * A) *ᵥ (x - x₀)` for the linear map `x ↦ A *ᵥ (x - x₀)` by
`o(‖x - x₀‖ ^ 2)`. -/
theorem _root_.HasFDerivAt.isLittleO_fderiv_toContinuousLinearMap₂'_sub
    {f : (n → 𝕜) → n → 𝕜} {x₀ : n → 𝕜} {A : Matrix n n 𝕜}
    (hA : HasFDerivAt f A.mulVecLin.toContinuousLinearMap x₀) (hf₀ : f x₀ = 0)
    (P : Matrix n n 𝕜) :
    (fun x ↦ fderiv 𝕜 (fun x ↦ P.toContinuousLinearMap₂' (x - x₀) (x - x₀)) x (f x) -
      (x - x₀) ⬝ᵥ (Aᵀ * P + P * A) *ᵥ (x - x₀)) =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ 2 := by
  set B := P.toContinuousLinearMap₂'
  have hg : (fun x ↦ ‖f x - A *ᵥ (x - x₀)‖) =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ := by
    simpa only [hf₀, sub_zero, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply] using
      hA.isLittleO.norm_norm
  have h₁ := (B.isBoundedBilinearMap.isBigO_comp (l := 𝓝 x₀) (g := fun x ↦ x - x₀)
    (h := fun x ↦ f x - A *ᵥ (x - x₀))).trans_isLittleO ((isBigO_refl _ _).mul_isLittleO hg)
  have h₂ := (B.isBoundedBilinearMap.isBigO_comp (l := 𝓝 x₀) (g := fun x ↦ f x - A *ᵥ (x - x₀))
    (h := fun x ↦ x - x₀)).trans_isLittleO (hg.mul_isBigO (isBigO_refl _ _))
  refine (h₁.add h₂).congr (fun x ↦ ?_) fun x ↦ (sq _).symm
  have hVd : HasFDerivAt (fun x ↦ B (x - x₀) (x - x₀)) (B.flip (x - x₀) + B (x - x₀)) x :=
    (hasFDerivAt_comp_sub (f := fun z ↦ B z z) x₀).2 (B.hasFDerivAt_apply_self (x - x₀))
  rw [hVd.fderiv, _root_.add_apply, ContinuousLinearMap.flip_apply,
    ← toContinuousLinearMap₂'_mulVec_add]
  simp only [map_sub, _root_.sub_apply]
  ring

end ContinuousBilinearForm

end Matrix

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

private local instance : NormedAddCommGroup ((n → 𝕜) →L[𝕜] 𝕜) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace 𝕜 ((n → 𝕜) →L[𝕜] 𝕜) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((n → 𝕜) →L[𝕜] (n → 𝕜) →L[𝕜] 𝕜) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace 𝕜 ((n → 𝕜) →L[𝕜] (n → 𝕜) →L[𝕜] 𝕜) :=
  ContinuousLinearMap.toNormedSpace

namespace ContinuousLinearMap

variable (n 𝕜) in
/-- The matrix `(B (eᵢ, eⱼ))ᵢⱼ` of a continuous bilinear form `B` on `n → 𝕜`, as a continuous
linear map. It is `toMatrix'` of the underlying bilinear form, and it is inverse to
`Matrix.toContinuousLinearMap₂'`. -/
def toMatrix₂' :
    ((n → 𝕜) →L[𝕜] (n → 𝕜) →L[𝕜] 𝕜) →L[𝕜] Matrix n n 𝕜 :=
  (show ((n → 𝕜) →L[𝕜] (n → 𝕜) →L[𝕜] 𝕜) →ₗ[𝕜] Matrix n n 𝕜 from
    { toFun := fun B ↦ B.toBilinForm.toMatrix'
      map_add' := by intro B C; ext i j; simp [LinearMap.BilinForm.toMatrix'_apply]
      map_smul' := by intro c B; ext i j; simp [LinearMap.BilinForm.toMatrix'_apply] }
    ).toContinuousLinearMap

theorem toMatrix₂'_eq_toMatrix' (B : (n → 𝕜) →L[𝕜] (n → 𝕜) →L[𝕜] 𝕜) :
    toMatrix₂' n 𝕜 B = B.toBilinForm.toMatrix' := (rfl)

@[simp]
theorem toMatrix₂'_apply (B : (n → 𝕜) →L[𝕜] (n → 𝕜) →L[𝕜] 𝕜) (i j : n) :
    toMatrix₂' n 𝕜 B i j = B (Pi.single i 1) (Pi.single j 1) := by
  simp [toMatrix₂', LinearMap.BilinForm.toMatrix'_apply]

/-- The matrix of the bilinear form of `M` is `M`. -/
@[simp]
theorem toMatrix₂'_toContinuousLinearMap₂' (M : Matrix n n 𝕜) :
    toMatrix₂' n 𝕜 M.toContinuousLinearMap₂' = M := by
  ext i j
  simp [Matrix.mulVec_single, single_dotProduct]

end ContinuousLinearMap

/-- The bilinear form of the matrix of `B` is `B`. -/
@[simp]
theorem Matrix.toContinuousLinearMap₂'_toMatrix₂'
    (B : (n → 𝕜) →L[𝕜] (n → 𝕜) →L[𝕜] 𝕜) :
    (ContinuousLinearMap.toMatrix₂' n 𝕜 B).toContinuousLinearMap₂' = B := by
  have h : (ContinuousLinearMap.toMatrix₂' n 𝕜 B).toContinuousLinearMap₂'.toBilinForm =
      B.toBilinForm := by
    rw [Matrix.toBilinForm_toContinuousLinearMap₂', ContinuousLinearMap.toMatrix₂'_eq_toMatrix']
    exact Matrix.toBilin'_toMatrix' _
  ext x y
  exact LinearMap.congr_fun₂ h x y

end
