/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Finsupp.SMul

/-!
# Convolution of finitely supported Laurent families

`Finsupp.laurentConv f F G` convolves two finitely supported Laurent families `F : ℤ →₀ M` and
`G : ℤ →₀ N` along a biadditive pairing `f : M →+ N →+ P`, producing the coefficient family of
the product of the corresponding Laurent polynomials.

## Main declarations

* `Finsupp.laurentConv`: convolution along a biadditive pairing.
* `Finsupp.laurentConv_apply`: degree-`k` coefficient formula
  `∑ i ∈ F.support, f (F i) (G (k - i))`.
* `Finsupp.laurentConv_assoc`: associativity of convolution from associativity of the pairings.
-/

public noncomputable section

namespace Finsupp

section Conv

variable {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]

/-- Convolution of finitely supported Laurent families along a biadditive pairing `f`: the
coefficient family of the product of the corresponding Laurent polynomials. -/
def laurentConv (f : M →+ N →+ P) (F : ℤ →₀ M) (G : ℤ →₀ N) : ℤ →₀ P :=
  F.sum fun i a ↦ G.sum fun j b ↦ single (i + j) (f a b)

theorem laurentConv_def (f : M →+ N →+ P) (F : ℤ →₀ M) (G : ℤ →₀ N) :
    laurentConv f F G = F.sum fun i a ↦ G.sum fun j b ↦ single (i + j) (f a b) := (rfl)

/-- Formula for the degree-`k` coefficient of the Laurent convolution `laurentConv f F G`. -/
theorem laurentConv_apply (f : M →+ N →+ P) (F : ℤ →₀ M) (G : ℤ →₀ N) (k : ℤ) :
    laurentConv f F G k = ∑ i ∈ F.support, f (F i) (G (k - i)) := by
  classical
  simp only [laurentConv, Finsupp.sum, _root_.sum_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [show ∀ j, (k = i + j) ↔ (k - i = j) from fun j ↦ by omega]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

/-- Applying an additive map coefficientwise postcomposes the convolution pairing. -/
theorem mapRange_laurentConv {Q : Type*} [AddCommMonoid Q]
    (φ : P →+ Q) (f : M →+ N →+ P) (F : ℤ →₀ M) (G : ℤ →₀ N) :
    (laurentConv f F G).mapRange φ (map_zero φ) =
      laurentConv ((AddMonoidHom.compHom φ).comp f) F G := by
  ext k
  rw [mapRange_apply, laurentConv_apply, laurentConv_apply, map_sum]
  simp only [AddMonoidHom.compHom_apply_apply, AddMonoidHom.comp_apply]

/-- Interchanging the two arguments of a Laurent convolution flips its pairing. -/
theorem laurentConv_flip (f : M →+ N →+ P) (F : ℤ →₀ M) (G : ℤ →₀ N) :
    laurentConv f.flip G F = laurentConv f F G := by
  rw [laurentConv_def, laurentConv_def, Finsupp.sum_comm]
  simp only [AddMonoidHom.flip_apply, add_comm]

/-- The Laurent convolution of two Laurent monomials is a Laurent monomial. -/
@[simp] theorem laurentConv_single_single (f : M →+ N →+ P) (i j : ℤ) (a : M) (b : N) :
    laurentConv f (single i a) (single j b) = single (i + j) (f a b) := by
  simp [laurentConv]

/-- Laurent convolution with `0` on the left vanishes. -/
@[simp] theorem zero_laurentConv (f : M →+ N →+ P) (G : ℤ →₀ N) : laurentConv f 0 G = 0 :=
  sum_zero_index

/-- Laurent convolution with `0` on the right vanishes. -/
@[simp] theorem laurentConv_zero (f : M →+ N →+ P) (F : ℤ →₀ M) : laurentConv f F 0 = 0 := by
  simp [laurentConv]

/-- Laurent convolution distributes over addition on the right. -/
theorem laurentConv_add (f : M →+ N →+ P) (F : ℤ →₀ M) (G H : ℤ →₀ N) :
    laurentConv f F (G + H) = laurentConv f F G + laurentConv f F H := by
  simp only [laurentConv, ← sum_add]
  exact sum_congr fun i _ ↦ sum_add_index' (by simp) (by simp [single_add])

/-- Laurent convolution distributes over addition on the left. -/
theorem add_laurentConv (f : M →+ N →+ P) (F G : ℤ →₀ M) (H : ℤ →₀ N) :
    laurentConv f (F + G) H = laurentConv f F H + laurentConv f G H :=
  sum_add_index' (by simp) (by simp [single_add, sum_add])

/-- A right unit of the pairing gives a right unit supported in degree zero. -/
theorem laurentConv_single_zero_right (f : M →+ N →+ M) (e : N) (h : ∀ a, f a e = a)
    (F : ℤ →₀ M) : laurentConv f F (single 0 e) = F := by
  induction F using induction_linear with
  | zero => simp
  | add F G hF hG => rw [add_laurentConv, hF, hG]
  | single i a => simp [h]

/-- A left unit of the pairing gives a left unit supported in degree zero. -/
theorem single_zero_laurentConv (f : N →+ M →+ M) (e : N) (h : ∀ a, f e a = a)
    (F : ℤ →₀ M) : laurentConv f (single 0 e) F = F := by
  induction F using induction_linear with
  | zero => simp
  | add F G hF hG => rw [laurentConv_add, hF, hG]
  | single i a => simp [h]

/-- Laurent convolution is associative whenever the pairings are. -/
theorem laurentConv_assoc {M' N' : Type*} [AddCommMonoid M'] [AddCommMonoid N']
    {Q : Type*} [AddCommMonoid Q] (f : P →+ Q →+ M') (g : M →+ N →+ P) (f' : M →+ N' →+ M')
    (g' : N →+ Q →+ N') (h : ∀ a b c, f (g a b) c = f' a (g' b c))
    (F : ℤ →₀ M) (G : ℤ →₀ N) (H : ℤ →₀ Q) :
    laurentConv f (laurentConv g F G) H = laurentConv f' F (laurentConv g' G H) := by
  induction F using induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [add_laurentConv, h₁, h₂]
  | single i a =>
    induction G using induction_linear with
    | zero => simp
    | add G₁ G₂ h₁ h₂ => simp only [laurentConv_add, add_laurentConv, h₁, h₂]
    | single j b =>
      induction H using induction_linear with
      | zero => simp
      | add H₁ H₂ h₁ h₂ => simp only [laurentConv_add, h₁, h₂]
      | single k c => simp [h, add_assoc]

/-- A scalar can be pulled out of the first input of a compatible convolution. -/
theorem smul_laurentConv {α : Type*} [SMulZeroClass α M] [DistribSMul α P]
    (f : M →+ N →+ P) (c : α) (h : ∀ a b, f (c • a) b = c • f a b)
    (F : ℤ →₀ M) (G : ℤ →₀ N) : laurentConv f (c • F) G = c • laurentConv f F G := by
  rw [laurentConv_def, laurentConv_def, sum_smul_index' (by simp)]
  simp only [h, ← smul_single, Finsupp.sum, Finset.smul_sum]

/-- A scalar can be pulled out of the second input of a compatible convolution. -/
theorem laurentConv_smul {α : Type*} [SMulZeroClass α N] [DistribSMul α P]
    (f : M →+ N →+ P) (c : α) (h : ∀ a b, f a (c • b) = c • f a b)
    (F : ℤ →₀ M) (G : ℤ →₀ N) : laurentConv f F (c • G) = c • laurentConv f F G := by
  ext k
  simp only [laurentConv_apply, smul_apply, Finset.smul_sum, h]

end Conv

end Finsupp
