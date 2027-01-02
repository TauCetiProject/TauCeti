/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable
public import TauCeti.Analysis.CStarAlgebra.Module.Gram
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# The inner product on the algebraic interior tensor product

Let `E` be a right Hilbert `B`-module, written `CStarModule Bᵐᵒᵖ E`, let `F` be a Hilbert
C⋆-module over `A`, written `CStarModule A F` (for a right Hilbert `C`-module take `A = Cᵐᵒᵖ`), and
let `φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F` be a left action of `B` on `F` by adjointable operators,
so that `(F, φ)` is a `B`–`C` correspondence. The interior tensor product `E ⊗_B F` is built from
the complex algebraic tensor product `E ⊗[ℂ] F` with the `A`-valued form

`⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, φ (⟨x, x'⟩_B) y'⟩_A`

(Raeburn–Williams, Chapter 2). This file constructs the form and proves that it is a
conjugate-symmetric positive `A`-valued sesquilinear form: conjugate-linear in the first variable,
linear in the second, conjugate symmetric, and positive. Compatibility with a right `A`-action is
not established in this file. Positivity is deduced from Gram-matrix positivity
(Raeburn–Williams, Lemma 2.65): for `t = ∑ᵢ xᵢ ⊗ yᵢ` the Gram matrix `(⟨xᵢ, xⱼ⟩_B)` is positive
(`CStarMatrix.gram_nonneg`), so it is `R⋆R`, and then
`⟨t, t⟩ = ∑ₖ ⟨zₖ, zₖ⟩_A` with `zₖ = ∑ⱼ φ (R k j) yⱼ`. The form also satisfies the balancing
identity `⟨x b ⊗ y, t⟩ = ⟨x ⊗ φ b y, t⟩`, so `x b ⊗ y - x ⊗ φ b y` is a null vector.

## Main declarations

* `TauCeti.InteriorTensor.innerForm φ`: the `A`-valued form on `E ⊗[ℂ] F`, bundled as a
  sesquilinear map `E ⊗[ℂ] F →ₗ⋆[ℂ] E ⊗[ℂ] F →ₗ[ℂ] A`, with `innerForm_tmul_tmul` and
  `innerForm_sum_tmul_sum_tmul`.
* `TauCeti.InteriorTensor.star_innerForm`: conjugate symmetry.
* `TauCeti.InteriorTensor.innerForm_self_nonneg`: positivity.
* `TauCeti.InteriorTensor.innerForm_smul_tmul_left`, `innerForm_smul_tmul_right`,
  `innerForm_smul_tmul_sub_tmul_apply_left`, `innerForm_smul_tmul_sub_tmul_apply_right`:
  the balancing identity.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2 (Lemma 2.65 for positivity of Gram matrices).
-/

public section

open MulOpposite TensorProduct

namespace TauCeti.InteriorTensor

variable {A B E F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

section LinearMapClass

variable {Φ : Type*} [FunLike Φ B (AdjointableMap A F F)]
  [LinearMapClass Φ ℂ B (AdjointableMap A F F)] (φ : Φ)

/-- The form `x' ⊗ y' ↦ ⟨y, φ (⟨x, x'⟩_B) y'⟩_A` for fixed `x` and `y`. -/
private noncomputable def rightLift (x : E) (y : F) : E ⊗[ℂ] F →ₗ[ℂ] A :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun x' y' => inner A y (φ (unop (inner Bᵐᵒᵖ x x')) y'))
    (fun _ _ _ => by simp [CStarModule.inner_add_right])
    (fun _ _ _ => by simp [CStarModule.inner_smul_right_complex])
    (fun _ _ _ => by simp [CStarModule.inner_add_right])
    (fun _ _ _ => by simp [CStarModule.inner_smul_right_complex])

@[simp] private theorem rightLift_tmul (x x' : E) (y y' : F) :
    rightLift φ x y (x' ⊗ₜ y') = inner A y (φ (unop (inner Bᵐᵒᵖ x x')) y') := by
  simp [rightLift]

private theorem rightLift_add_left (x₁ x₂ : E) (y : F) :
    rightLift φ (x₁ + x₂) y = rightLift φ x₁ y + rightLift φ x₂ y :=
  TensorProduct.ext' fun _ _ => by simp [CStarModule.inner_add_left, CStarModule.inner_add_right]

private theorem rightLift_smul_left (c : ℂ) (x : E) (y : F) :
    rightLift φ (c • x) y = star c • rightLift φ x y :=
  TensorProduct.ext' fun _ _ => by
    simp [CStarModule.inner_smul_left_complex, CStarModule.inner_smul_right_complex]

private theorem rightLift_add_right (x : E) (y₁ y₂ : F) :
    rightLift φ x (y₁ + y₂) = rightLift φ x y₁ + rightLift φ x y₂ :=
  TensorProduct.ext' fun _ _ => by simp [CStarModule.inner_add_left]

private theorem rightLift_smul_right (c : ℂ) (x : E) (y : F) :
    rightLift φ x (c • y) = star c • rightLift φ x y :=
  TensorProduct.ext' fun _ _ => by simp [CStarModule.inner_smul_left_complex]

/-- The `A`-valued sesquilinear form `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, φ (⟨x, x'⟩_B) y'⟩_A` on the algebraic
tensor product `E ⊗[ℂ] F`, conjugate-linear in the first variable and linear in the second, for a
linear map `φ : B → L_A(F)`. It is conjugate symmetric when `φ` preserves `star`
(`star_innerForm`), and positive when `φ` is a `⋆`-homomorphism (`innerForm_self_nonneg`).
Compatibility with a right `A`-action is not established here. -/
noncomputable def innerForm : E ⊗[ℂ] F →ₗ⋆[ℂ] E ⊗[ℂ] F →ₗ[ℂ] A :=
  TensorProduct.lift <| LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (starRingEnd ℂ) (rightLift φ)
    (rightLift_add_left φ) (rightLift_smul_left φ) (rightLift_add_right φ)
    (rightLift_smul_right φ)

@[simp] theorem innerForm_tmul_tmul (x x' : E) (y y' : F) :
    innerForm φ (x ⊗ₜ y) (x' ⊗ₜ y') = inner A y (φ (unop (inner Bᵐᵒᵖ x x')) y') := by
  simp [innerForm]

/-- The form on finite sums of elementary tensors:
`⟨∑ᵢ xᵢ ⊗ yᵢ, ∑ⱼ x'ⱼ ⊗ y'ⱼ⟩ = ∑ᵢ ∑ⱼ ⟨yᵢ, φ (⟨xᵢ, x'ⱼ⟩_B) y'ⱼ⟩_A`. -/
theorem innerForm_sum_tmul_sum_tmul {m n : Type*} [Fintype m] [Fintype n] (x : m → E) (y : m → F)
    (x' : n → E) (y' : n → F) :
    innerForm φ (∑ i, x i ⊗ₜ y i) (∑ j, x' j ⊗ₜ y' j) =
      ∑ i, ∑ j, inner A (y i) (φ (unop (inner Bᵐᵒᵖ (x i) (x' j))) (y' j)) := by
  simp only [map_sum, LinearMap.sum_apply, innerForm_tmul_tmul]
  exact Finset.sum_comm

variable [StarHomClass Φ B (AdjointableMap A F F)] in
/-- Conjugate symmetry `star ⟨t, t'⟩ = ⟨t', t⟩`. -/
@[simp] theorem star_innerForm (t t' : E ⊗[ℂ] F) : star (innerForm φ t t') = innerForm φ t' t := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, star_add, h₁, h₂, map_add]
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [map_add, star_add, h₁, h₂, map_add, LinearMap.add_apply]
    | tmul x' y' =>
      -- `← unop_star` turns `star (unop ⟨x, x'⟩)` back into `unop ⟨x', x⟩` via `star_inner`.
      simp [CStarModule.star_inner, AdjointableMap.inner_map_apply_left, ← unop_star]

end LinearMapClass

variable (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

variable [StarOrderedRing A] [StarOrderedRing B] in
/-- Positivity of the interior tensor product form, deduced from Gram-matrix positivity
(Raeburn–Williams, Lemma 2.65). -/
theorem innerForm_self_nonneg (t : E ⊗[ℂ] F) : 0 ≤ innerForm φ t t := by
  obtain ⟨n, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CStarMatrix.gram_nonneg (A := B) x)
  have hG (i j : Fin n) : unop (inner Bᵐᵒᵖ (x i) (x j)) = ∑ k, star (R k i) * R k j := by
    rw [← CStarMatrix.gram_apply, hR, CStarMatrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [CStarMatrix.star_apply]
  have h : innerForm φ (∑ i, x i ⊗ₜ y i) (∑ j, x j ⊗ₜ y j) =
      ∑ k, inner A (∑ i, φ (R k i) (y i)) (∑ j, φ (R k j) (y j)) := by
    rw [innerForm_sum_tmul_sum_tmul]
    simp_rw [hG, map_sum, sum_apply, CStarModule.inner_sum_left, CStarModule.inner_sum_right,
      map_mul, mul_apply_eq_comp]
    simp_rw [← AdjointableMap.inner_map_apply_left]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h]
  exact Finset.sum_nonneg fun k _ => CStarModule.inner_self_nonneg

/-- The balancing identity in the first variable: `⟨x b ⊗ y, t⟩ = ⟨x ⊗ φ b y, t⟩`. -/
theorem innerForm_smul_tmul_left (b : B) (x : E) (y : F) (t : E ⊗[ℂ] F) :
    innerForm φ ((op b • x) ⊗ₜ y) t = innerForm φ (x ⊗ₜ φ b y) t := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | tmul x' y' =>
    simp [CStarModule.inner_smul_left, mul_apply_eq_comp, AdjointableMap.inner_map_apply_left]

/-- The balancing identity: `x b ⊗ y - x ⊗ φ b y` is orthogonal to every vector, in particular it
is a null vector of the form. -/
theorem innerForm_smul_tmul_sub_tmul_apply_left (b : B) (x : E) (y : F) (t : E ⊗[ℂ] F) :
    innerForm φ ((op b • x) ⊗ₜ y - x ⊗ₜ φ b y) t = 0 := by
  rw [map_sub, LinearMap.sub_apply, innerForm_smul_tmul_left, sub_self]

/-- The balancing identity in the second variable: `⟨t, x b ⊗ y⟩ = ⟨t, x ⊗ φ b y⟩`. -/
theorem innerForm_smul_tmul_right (b : B) (x : E) (y : F) (t : E ⊗[ℂ] F) :
    innerForm φ t ((op b • x) ⊗ₜ y) = innerForm φ t (x ⊗ₜ φ b y) := by
  rw [← star_innerForm, innerForm_smul_tmul_left, star_innerForm]

/-- The balancing identity in the second variable: `x b ⊗ y - x ⊗ φ b y` is orthogonal to every
vector. -/
theorem innerForm_smul_tmul_sub_tmul_apply_right (b : B) (x : E) (y : F) (t : E ⊗[ℂ] F) :
    innerForm φ t ((op b • x) ⊗ₜ y - x ⊗ₜ φ b y) = 0 := by
  rw [← star_innerForm, innerForm_smul_tmul_sub_tmul_apply_left, star_zero]

end TauCeti.InteriorTensor
