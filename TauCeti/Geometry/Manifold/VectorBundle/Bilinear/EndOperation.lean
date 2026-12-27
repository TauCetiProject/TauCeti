/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.HomExtension

/-!
# Fibrewise operations of the endomorphisms of a vector bundle

Let `V` and `W` be vector bundles over a manifold. This file is about the `C^n` fibrewise bilinear
maps `Q : End V × W → W` (`TauCeti.EndOperation`), by which the endomorphism fields of `V` operate
on the sections of `W`. Examples are evaluation, for `W = V`, and composition on the left and on the
right, for `W = End V`.

For a further bundle `T` of finite rank, such an operation extends to the homomorphisms `T → W` by
`(φ, a) ↦ (X ↦ Q(φ, a X))` (`TauCeti.EndOperation.hom`). For `T = TM` these are the one-forms with
values in `W`. The extension is unital, a left action or a right action if `Q` is, and extensions of
commuting operations commute.

## Main definitions

* `TauCeti.EndOperation`: the `C^n` fibrewise bilinear maps `End V × W → W`.
* `TauCeti.EndOperation.hom`: the extension to homomorphisms into `W`.
* `TauCeti.EndOperation.eval`, `TauCeti.EndOperation.leftMul`, `TauCeti.EndOperation.rightMul`:
  evaluation, and composition on either side.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M] (n : ℕ∞ω)
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  (W : M → Type*) [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]

/-- The `C^n` fibrewise bilinear maps `End V × W → W`. The abbreviation fixes the bundle structures
on the iterated homomorphism bundle, which are expensive to recover when `W` is itself a
homomorphism bundle. -/
abbrev EndOperation : Type _ :=
  Cₛ^n⟮I; (F →L[𝕜] F) →L[𝕜] G →L[𝕜] G, fun x ↦ (V x →L[𝕜] V x) →L[𝕜] W x →L[𝕜] W x⟯

namespace EndOperation

/-- Evaluation `End V × V → V`, `(φ, v) ↦ φ v`. -/
def eval : EndOperation I n F V F V :=
  ContMDiffSection.clmId I (F →L[𝕜] F) n fun x ↦ V x →L[𝕜] V x

section Mul

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

/-- Composition on the left, `End V × End V → End V`, `(φ, ψ) ↦ φ ∘ ψ`. -/
def leftMul : EndOperation I n F V (F →L[𝕜] F) fun x ↦ V x →L[𝕜] V x :=
  ContMDiffSection.compSection I n F V F V F V

/-- Composition on the right, `End V × End V → End V`, `(φ, ψ) ↦ ψ ∘ φ`. -/
def rightMul : EndOperation I n F V (F →L[𝕜] F) fun x ↦ V x →L[𝕜] V x :=
  (ContMDiffSection.compSection I n F V F V F V).flip

end Mul

variable {I n F V G W}

@[simp]
theorem eval_apply (x : M) (φ : V x →L[𝕜] V x) (v : V x) : eval I n F V x φ v = φ v := by
  rw [eval, ContMDiffSection.clmId_apply, ContinuousLinearMap.id_apply]

@[simp]
theorem leftMul_apply [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] (x : M) (φ ψ : V x →L[𝕜] V x) :
    leftMul I n F V x φ ψ = φ ∘L ψ :=
  ContMDiffSection.compSection_apply x φ ψ

@[simp]
theorem rightMul_apply [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] (x : M) (φ ψ : V x →L[𝕜] V x) :
    rightMul I n F V x φ ψ = ψ ∘L φ := by
  rw [rightMul, ContMDiffSection.flip_apply, ContMDiffSection.compSection_apply]

/-- Evaluation is unital. -/
theorem eval_id (x : M) (v : V x) : eval I n F V x (ContinuousLinearMap.id 𝕜 (V x)) v = v := by
  simp

/-- Evaluation is a left action. -/
theorem eval_comp (x : M) (φ ψ : V x →L[𝕜] V x) (v : V x) :
    eval I n F V x (φ ∘L ψ) v = eval I n F V x φ (eval I n F V x ψ v) := by
  simp

section Mul

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

/-- Composition on the left is unital. -/
theorem leftMul_id (x : M) (χ : V x →L[𝕜] V x) :
    leftMul I n F V x (ContinuousLinearMap.id 𝕜 (V x)) χ = χ := by
  rw [leftMul_apply, ContinuousLinearMap.id_comp]

/-- Composition on the right is unital. -/
theorem rightMul_id (x : M) (χ : V x →L[𝕜] V x) :
    rightMul I n F V x (ContinuousLinearMap.id 𝕜 (V x)) χ = χ := by
  rw [rightMul_apply, ContinuousLinearMap.comp_id]

/-- Composition on the left is a left action. -/
theorem leftMul_comp (x : M) (φ ψ χ : V x →L[𝕜] V x) :
    leftMul I n F V x (φ ∘L ψ) χ = leftMul I n F V x φ (leftMul I n F V x ψ χ) := by
  simp only [leftMul_apply, ContinuousLinearMap.comp_assoc]

/-- Composition on the right is a right action. -/
theorem rightMul_comp_rev (x : M) (φ ψ χ : V x →L[𝕜] V x) :
    rightMul I n F V x (φ ∘L ψ) χ = rightMul I n F V x ψ (rightMul I n F V x φ χ) := by
  simp only [rightMul_apply, ContinuousLinearMap.comp_assoc]

/-- Compositions on the left and on the right commute. -/
theorem leftMul_rightMul_comm (x : M) (φ ψ χ : V x →L[𝕜] V x) :
    leftMul I n F V x φ (rightMul I n F V x ψ χ) =
      rightMul I n F V x ψ (leftMul I n F V x φ χ) := by
  simp only [leftMul_apply, rightMul_apply, ContinuousLinearMap.comp_assoc]

end Mul

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 G]
  (N : Type*) [NormedAddCommGroup N] [NormedSpace 𝕜 N] [FiniteDimensional 𝕜 N]
  (T : M → Type*) [TopologicalSpace (TotalSpace N T)] [∀ x, AddCommGroup (T x)]
  [∀ x, Module 𝕜 (T x)] [∀ x, TopologicalSpace (T x)] [∀ x, IsTopologicalAddGroup (T x)]
  [∀ x, ContinuousSMul 𝕜 (T x)] [FiberBundle N T] [VectorBundle 𝕜 N T]
  (Q Q' : EndOperation I n F V G W)

/-- The operation of `End V` on the homomorphisms `T → W`, `(φ, a) ↦ (X ↦ Q(φ, a X))`, extending
an operation `Q` on `W`. -/
def hom : EndOperation I n F V (N →L[𝕜] G) fun x ↦ T x →L[𝕜] W x :=
  ContMDiffSection.homExtensionRight N T Q

variable {N T}

omit [∀ x, IsTopologicalAddGroup (T x)] in
@[simp]
theorem hom_apply (x : M) (φ : V x →L[𝕜] V x) (a : T x →L[𝕜] W x) (X : T x) :
    Q.hom N T x φ a X = Q x φ (a X) :=
  ContMDiffSection.homExtensionRight_apply Q x φ a X

variable {Q Q'}

omit [∀ x, IsTopologicalAddGroup (T x)] in
/-- The extension of a unital operation is unital. -/
theorem hom_id (hQ : ∀ x w, Q x (ContinuousLinearMap.id 𝕜 (V x)) w = w) (x : M)
    (a : T x →L[𝕜] W x) : Q.hom N T x (ContinuousLinearMap.id 𝕜 (V x)) a = a := by
  ext X
  rw [hom_apply, hQ]

omit [∀ x, IsTopologicalAddGroup (T x)] in
/-- The extension of a left action is a left action. -/
theorem hom_comp (hQ : ∀ x φ ψ w, Q x (φ ∘L ψ) w = Q x φ (Q x ψ w)) (x : M)
    (φ ψ : V x →L[𝕜] V x) (a : T x →L[𝕜] W x) :
    Q.hom N T x (φ ∘L ψ) a = Q.hom N T x φ (Q.hom N T x ψ a) := by
  ext X
  simp only [hom_apply, hQ]

omit [∀ x, IsTopologicalAddGroup (T x)] in
/-- The extension of a right action is a right action. -/
theorem hom_comp_rev (hQ : ∀ x φ ψ w, Q x (φ ∘L ψ) w = Q x ψ (Q x φ w)) (x : M)
    (φ ψ : V x →L[𝕜] V x) (a : T x →L[𝕜] W x) :
    Q.hom N T x (φ ∘L ψ) a = Q.hom N T x ψ (Q.hom N T x φ a) := by
  ext X
  simp only [hom_apply, hQ]

omit [∀ x, IsTopologicalAddGroup (T x)] in
/-- The extensions of commuting operations commute. -/
theorem hom_comm (hQ : ∀ x φ ψ w, Q x φ (Q' x ψ w) = Q' x ψ (Q x φ w)) (x : M)
    (φ ψ : V x →L[𝕜] V x) (a : T x →L[𝕜] W x) :
    Q.hom N T x φ (Q'.hom N T x ψ a) = Q'.hom N T x ψ (Q.hom N T x φ a) := by
  ext X
  simp only [hom_apply, hQ]

end EndOperation

end TauCeti
