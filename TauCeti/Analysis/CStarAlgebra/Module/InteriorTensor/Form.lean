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

/-!
# The inner product on the algebraic interior tensor product

Let `E` be a right Hilbert `B`-module, written `CStarModule Bᵐᵒᵖ E`, let `F` be a Hilbert
C⋆-module over `A`, written `CStarModule A F` (for a right Hilbert `C`-module take `A = Cᵐᵒᵖ`), and
let `φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F` be a left action of `B` on `F` by adjointable operators,
so that `(F, φ)` is a `B`–`C` correspondence. The interior tensor product `E ⊗_B F` is built from
the complex algebraic tensor product `E ⊗[ℂ] F` with the `A`-valued form

`⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, φ (⟨x, x'⟩_B) y'⟩_A`

(HilbertModules §3.1; Raeburn–Williams, Chapter 2). This file constructs the form and proves that
it is a positive semidefinite inner product: conjugate-linear in the first variable, linear in the
second, conjugate symmetric, and positive. Positivity is the Gram-matrix argument of
Raeburn–Williams, Lemma 2.65: for `t = ∑ᵢ xᵢ ⊗ yᵢ` the Gram matrix `(⟨xᵢ, xⱼ⟩_B)` is positive
(`CStarMatrix.gram_nonneg`), so it is `R⋆R`, and then
`⟨t, t⟩ = ∑ₖ ⟨zₖ, zₖ⟩_A` with `zₖ = ∑ⱼ φ (R k j) yⱼ`. The form also satisfies the balancing
identity `⟨x b ⊗ y, t⟩ = ⟨x ⊗ φ b y, t⟩`, so `x b ⊗ y - x ⊗ φ b y` is a null vector.

## Main declarations

* `TauCeti.InteriorTensor.innerForm φ`: the `A`-valued form on `E ⊗[ℂ] F`, with
  `innerForm_tmul_tmul`, `innerForm_sum_tmul_sum_tmul`, additivity and complex (semi)linearity in
  each variable.
* `TauCeti.InteriorTensor.star_innerForm`: conjugate symmetry.
* `TauCeti.InteriorTensor.inner_self_nonneg`: positivity.
* `TauCeti.InteriorTensor.inner_smul_tmul_left`, `innerForm_smul_tmul_sub_tmul_apply_left`: the
  balancing identity.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2, Lemma 2.65.
-/

public section

open MulOpposite TensorProduct

namespace TauCeti.InteriorTensor

variable {A B E F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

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

/-- For fixed `t'`, the linear map `t ↦ star ⟨t, t'⟩` on `E ⊗[ℂ] F`. -/
private noncomputable def leftLift (t' : E ⊗[ℂ] F) : E ⊗[ℂ] F →ₗ[ℂ] A :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun x y => star (rightLift φ x y t'))
    (fun _ _ _ => by simp [rightLift_add_left])
    (fun _ _ _ => by simp [rightLift_smul_left])
    (fun _ _ _ => by simp [rightLift_add_right])
    (fun _ _ _ => by simp [rightLift_smul_right])

@[simp] private theorem leftLift_tmul (t' : E ⊗[ℂ] F) (x : E) (y : F) :
    leftLift φ t' (x ⊗ₜ y) = star (rightLift φ x y t') := by
  simp [leftLift]

private theorem leftLift_add (t₁ t₂ : E ⊗[ℂ] F) :
    leftLift φ (t₁ + t₂) = leftLift φ t₁ + leftLift φ t₂ :=
  TensorProduct.ext' fun _ _ => by simp [star_add]

private theorem leftLift_smul (c : ℂ) (t : E ⊗[ℂ] F) :
    leftLift φ (c • t) = star c • leftLift φ t :=
  TensorProduct.ext' fun _ _ => by simp

/-- The `A`-valued inner product `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, φ (⟨x, x'⟩_B) y'⟩_A` on the algebraic
tensor product `E ⊗[ℂ] F`, conjugate-linear in the first variable and linear in the second. -/
noncomputable def innerForm (t t' : E ⊗[ℂ] F) : A := star (leftLift φ t' t)

@[simp] theorem innerForm_tmul_tmul (x x' : E) (y y' : F) :
    innerForm φ (x ⊗ₜ y) (x' ⊗ₜ y') = inner A y (φ (unop (inner Bᵐᵒᵖ x x')) y') := by
  simp [innerForm]

theorem innerForm_add_left (t₁ t₂ t : E ⊗[ℂ] F) :
    innerForm φ (t₁ + t₂) t = innerForm φ t₁ t + innerForm φ t₂ t := by
  simp [innerForm, star_add]

theorem innerForm_add_right (t t₁ t₂ : E ⊗[ℂ] F) :
    innerForm φ t (t₁ + t₂) = innerForm φ t t₁ + innerForm φ t t₂ := by
  simp [innerForm, leftLift_add, star_add]

theorem innerForm_smul_left (c : ℂ) (t t' : E ⊗[ℂ] F) :
    innerForm φ (c • t) t' = star c • innerForm φ t t' := by
  simp [innerForm, star_smul]

theorem innerForm_smul_right (c : ℂ) (t t' : E ⊗[ℂ] F) :
    innerForm φ t (c • t') = c • innerForm φ t t' := by
  simp [innerForm, leftLift_smul, star_smul]

@[simp] theorem innerForm_zero_left (t : E ⊗[ℂ] F) : innerForm φ 0 t = 0 := by
  simp [innerForm]

@[simp] theorem innerForm_zero_right (t : E ⊗[ℂ] F) : innerForm φ t 0 = 0 := by
  simpa using innerForm_smul_right φ 0 t 0

theorem innerForm_sum_left {ι : Type*} (s : Finset ι) (t : ι → E ⊗[ℂ] F) (t' : E ⊗[ℂ] F) :
    innerForm φ (∑ i ∈ s, t i) t' = ∑ i ∈ s, innerForm φ (t i) t' := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, innerForm_add_left, ih]

theorem innerForm_sum_right {ι : Type*} (s : Finset ι) (t : E ⊗[ℂ] F) (t' : ι → E ⊗[ℂ] F) :
    innerForm φ t (∑ i ∈ s, t' i) = ∑ i ∈ s, innerForm φ t (t' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, innerForm_add_right, ih]

theorem innerForm_sum_tmul_sum_tmul {m n : Type*} [Fintype m] [Fintype n] (x : m → E) (y : m → F)
    (x' : n → E) (y' : n → F) :
    innerForm φ (∑ i, x i ⊗ₜ y i) (∑ j, x' j ⊗ₜ y' j) =
      ∑ i, ∑ j, inner A (y i) (φ (unop (inner Bᵐᵒᵖ (x i) (x' j))) (y' j)) := by
  simp only [innerForm_sum_left, innerForm_sum_right, innerForm_tmul_tmul]
  exact Finset.sum_comm

omit [PartialOrder B] in
/-- The left action of `B` is by adjoints: `⟨φ b y, y'⟩ = ⟨y, φ (star b) y'⟩`. -/
theorem inner_map_apply_left (b : B) (y y' : F) :
    inner A (φ b y) y' = inner A y (φ (star b) y') := by
  rw [map_star, AdjointableMap.star_eq_adjoint, AdjointableMap.adjoint_inner_right]

/-- Conjugate symmetry `star ⟨t, t'⟩ = ⟨t', t⟩`. -/
theorem star_innerForm (t t' : E ⊗[ℂ] F) : star (innerForm φ t t') = innerForm φ t' t := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [innerForm_add_left, star_add, h₁, h₂, innerForm_add_right]
  | tmul x y =>
    induction t' using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ => rw [innerForm_add_right, star_add, h₁, h₂, innerForm_add_left]
    | tmul x' y' =>
      rw [innerForm_tmul_tmul, innerForm_tmul_tmul, CStarModule.star_inner, inner_map_apply_left,
        ← unop_star, CStarModule.star_inner]

private theorem sum_apply {ι : Type*} (s : Finset ι) (T : ι → AdjointableMap A F F) (y : F) :
    (∑ i ∈ s, T i) y = ∑ i ∈ s, T i y :=
  map_sum (AddMonoidHom.mk' (fun T : AdjointableMap A F F => T y)
    fun S T => IsAddApply.add_apply S T y) T s

variable [StarOrderedRing A] [StarOrderedRing B] in
/-- Positivity of the interior tensor product form (Raeburn–Williams, Lemma 2.65). -/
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
    simp_rw [← inner_map_apply_left]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h]
  exact Finset.sum_nonneg fun k _ => CStarModule.inner_self_nonneg

/-- The balancing identity in the first variable: `⟨x b ⊗ y, t⟩ = ⟨x ⊗ φ b y, t⟩`. -/
theorem innerForm_smul_tmul_left (b : B) (x : E) (y : F) (t : E ⊗[ℂ] F) :
    innerForm φ ((op b • x) ⊗ₜ y) t = innerForm φ (x ⊗ₜ φ b y) t := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => rw [innerForm_add_right, innerForm_add_right, h₁, h₂]
  | tmul x' y' =>
    rw [innerForm_tmul_tmul, innerForm_tmul_tmul, CStarModule.inner_op_smul_left, unop_mul,
      unop_star, unop_op, map_mul, mul_apply_eq_comp, inner_map_apply_left]

/-- The balancing identity: `x b ⊗ y - x ⊗ φ b y` is orthogonal to every vector, in particular it
is a null vector of the form. -/
theorem innerForm_smul_tmul_sub_tmul_apply_left (b : B) (x : E) (y : F) (t : E ⊗[ℂ] F) :
    innerForm φ ((op b • x) ⊗ₜ y - x ⊗ₜ φ b y) t = 0 := by
  rw [sub_eq_add_neg, innerForm_add_left, ← neg_one_smul ℂ, innerForm_smul_left,
    innerForm_smul_tmul_left]
  simp

theorem innerForm_smul_tmul_sub_tmul_apply_right (b : B) (x : E) (y : F) (t : E ⊗[ℂ] F) :
    innerForm φ t ((op b • x) ⊗ₜ y - x ⊗ₜ φ b y) = 0 := by
  rw [← star_innerForm, innerForm_smul_tmul_sub_tmul_apply_left, star_zero]

end TauCeti.InteriorTensor
