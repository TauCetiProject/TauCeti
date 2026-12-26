/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Smooth matrix products

The rules for products of smooth matrix and vector families use the usual finite-product norms
and support smooth paths assembled from elementary matrices. A matrix family is smooth for the
elementwise norm exactly when its family of entry functions is
(`Matrix.contDiffWithinAt_of_symm_iff`). The Frobenius-norm section proves
smoothness of rectangular matrix multiplication and of the Gram map of a fixed form, as used in
the smoothness of the frame projector. It also shows that the linear functional
`A ↦ tr (Cᵀ A)` on real matrices has derivative `innerSL ℝ C`, the Frobenius inner product with
`C` (`Matrix.hasFDerivAt_trace_transpose_mul`).
-/

public section

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

variable {𝕜 R E : Type*} [NontriviallyNormedField 𝕜]
  [NormedRing R] [NormedAlgebra 𝕜 R] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] {k : ℕ∞ω}

/-- A matrix family is smooth at a point within a set, for the elementwise norm, exactly when the
family of its entry functions is. -/
theorem Matrix.contDiffWithinAt_of_symm_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {A : E → Matrix m n F} {s : Set E} {x : E} :
    ContDiffWithinAt 𝕜 k (fun y => of.symm (A y)) s x ↔ ContDiffWithinAt 𝕜 k A s x := by
  let e : (m → n → F) ≃L[𝕜] Matrix m n F :=
    { ofLinearEquiv 𝕜 with
      continuous_toFun := ofHomeomorph.continuous
      continuous_invFun := ofHomeomorph.symm.continuous }
  exact e.symm.comp_contDiffWithinAt_iff

/-- The product of two smooth matrix families is smooth. -/
@[fun_prop]
theorem ContDiff.matrix_mul {f : E → Matrix m n R} {g : E → Matrix n p R}
    (hf : ContDiff 𝕜 k f) (hg : ContDiff 𝕜 k g) :
    ContDiff 𝕜 k (fun x => f x * g x) := by
  refine contDiff_pi' fun i => contDiff_pi' fun j => ?_
  simp only [Matrix.mul_apply]
  fun_prop

/-- The product of two matrix families smooth on the same set is smooth on that set. -/
@[fun_prop]
theorem ContDiffOn.matrix_mul {f : E → Matrix m n R} {g : E → Matrix n p R} {s : Set E}
    (hf : ContDiffOn 𝕜 k f s) (hg : ContDiffOn 𝕜 k g s) :
    ContDiffOn 𝕜 k (fun x => f x * g x) s :=
  (contDiff_fst.matrix_mul contDiff_snd).comp_contDiffOn (hf.prodMk hg)

/-- The dot product of two smooth vector families is smooth. -/
@[fun_prop]
theorem ContDiff.dotProduct {f g : E → n → R}
    (hf : ContDiff 𝕜 k f) (hg : ContDiff 𝕜 k g) :
    ContDiff 𝕜 k (fun x => f x ⬝ᵥ g x) := by
  simp only [_root_.dotProduct]
  fun_prop

/-- Multiplying a smooth matrix family by a smooth vector family preserves smoothness. -/
@[fun_prop]
theorem ContDiff.matrix_mulVec {f : E → Matrix m n R} {g : E → n → R}
    (hf : ContDiff 𝕜 k f) (hg : ContDiff 𝕜 k g) :
    ContDiff 𝕜 k (fun x => f x *ᵥ g x) := by
  refine contDiff_pi' fun i => ?_
  exact (contDiff_pi.mp hf i).dotProduct hg

/-- The dot product of two vector families smooth at a point within a set is smooth there. -/
@[fun_prop]
theorem ContDiffWithinAt.dotProduct {f g : E → n → R} {s : Set E} {x : E}
    (hf : ContDiffWithinAt 𝕜 k f s x) (hg : ContDiffWithinAt 𝕜 k g s x) :
    ContDiffWithinAt 𝕜 k (fun x => f x ⬝ᵥ g x) s x :=
  (contDiff_fst.dotProduct contDiff_snd).comp_contDiffWithinAt (hf.prodMk hg)

/-- Multiplying a matrix family by a vector family, both smooth at a point within a set, is smooth
there. -/
@[fun_prop]
theorem ContDiffWithinAt.matrix_mulVec {f : E → Matrix m n R} {g : E → n → R} {s : Set E} {x : E}
    (hf : ContDiffWithinAt 𝕜 k f s x) (hg : ContDiffWithinAt 𝕜 k g s x) :
    ContDiffWithinAt 𝕜 k (fun x => f x *ᵥ g x) s x :=
  (contDiff_fst.matrix_mulVec contDiff_snd).comp_contDiffWithinAt (hf.prodMk hg)

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- Rectangular matrix multiplication is smooth for the Frobenius norm on each matrix space. -/
theorem Matrix.contDiff_frobenius_mul {𝕜 R : Type*} [NontriviallyNormedField 𝕜]
    [RCLike R] [NormedAlgebra 𝕜 R] {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    {k : ℕ∞ω} : ContDiff 𝕜 k (fun p : Matrix a b R × Matrix b c R ↦ p.1 * p.2) := by
  rw [show (fun p : Matrix a b R × Matrix b c R ↦ p.1 * p.2) = fun p ↦ frobeniusMulCLM 𝕜 p.1 p.2
    from funext fun p ↦ (frobeniusMulCLM_apply 𝕜 p.1 p.2).symm]
  exact (frobeniusMulCLM 𝕜 (R := R) (l := a) (m := b) (n := c)).isBoundedBilinearMap.contDiff

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [Fintype m] {k : ℕ∞ω}

/-- Conjugate transposition followed by right multiplication by a fixed matrix is real-smooth
for the Frobenius norms. -/
theorem contDiff_frobenius_conjTranspose_mul {p : Type*} [Fintype p] (J : Matrix n p 𝕜) :
    ContDiff ℝ k (fun Y : Matrix n m 𝕜 ↦ Yᴴ * J) := by
  have hstar : ContDiff ℝ k (fun Y : Matrix n m 𝕜 ↦ Yᴴ) :=
    (LinearMap.toContinuousLinearMap (conjTransposeLinearEquiv n m ℝ 𝕜).toLinearMap).contDiff
  exact contDiff_frobenius_mul.comp (hstar.prodMk contDiff_const)

/-- The Gram map of a fixed form is real-smooth for the Frobenius norms. -/
theorem contDiff_frobenius_conjTranspose_mul_mul (J : Matrix n n 𝕜) :
    ContDiff ℝ k (fun Y : Matrix n m 𝕜 ↦ Yᴴ * J * Y) :=
  contDiff_frobenius_mul.comp ((contDiff_frobenius_conjTranspose_mul J).prodMk contDiff_id)

/-- The linear functional `A ↦ tr (Cᵀ A)` on real matrices has derivative the Frobenius inner
product with `C`. -/
theorem hasFDerivAt_trace_transpose_mul (C A : Matrix m n ℝ) :
    HasFDerivAt (fun A : Matrix m n ℝ ↦ trace (Cᵀ * A)) (innerSL ℝ C) A := by
  simp_rw [← frobenius_real_inner_eq_trace_transpose_mul]
  exact (innerSL ℝ C).hasFDerivAt

end Matrix

end Frobenius

/-- Multiplying a matrix family by a vector family, both smooth on the same set, is smooth on
that set. -/
@[fun_prop]
theorem ContDiffOn.matrix_mulVec {f : E → Matrix m n R} {g : E → n → R} {s : Set E}
    (hf : ContDiffOn 𝕜 k f s) (hg : ContDiffOn 𝕜 k g s) :
    ContDiffOn 𝕜 k (fun x => f x *ᵥ g x) s :=
  (contDiff_fst.matrix_mulVec contDiff_snd).comp_contDiffOn (hf.prodMk hg)
