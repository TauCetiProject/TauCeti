/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.NegOnePow
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.WeightCompletion
public import TauCeti.Algebra.Vertex.Module.Ordinary.WeightShift
public import TauCeti.RingTheory.Binomial

/-!
# P(1) compatible logarithmic reconstruction: BranchRecovery

This module is part of the natural reconstruction equivalence from full P(1)-compatible maps to
logarithmic intertwining fields. The construction follows Huang--Lepowsky--Zhang I--IV and retains
the Apache-2.0 Popov--Rastelli source-port attribution.
-/

/- Three-slot nilpotent transport and recovery on actual TauCeti weight blocks.
The slot-endomorphism lemmas are adapted from maintained Lean_VOA
LogTensorPzNilExponential, commit 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. -/

public section

noncomputable section

open Module (End)
open scoped BigOperators DirectSum

namespace TauCeti.VertexOperator.WeightCompletion

local instance (X : Type*) [AddCommGroup X] [Module ℂ X] : Module ℚ X :=
  Module.restrictScalars ℚ ℂ X
local instance (X : Type*) [AddCommGroup X] [Module ℂ X] : IsScalarTower ℚ ℂ X :=
  IsScalarTower.restrictScalars ℚ ℂ X

section Slots

variable {M₁ M₂ M₃ : Type*}
  [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
  [AddCommGroup M₃] [Module ℂ M₃]

/-- Actual postcomposition of a bilinear map by an endomorphism. -/
@[expose] def bilinearPost (E : End ℂ M₃) : End ℂ (M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) where
  toFun F := F.compr₂ E
  map_add' F G := by ext x y; simp
  map_smul' s F := by ext x y; simp

/-- Actual precomposition in the first slot. -/
@[expose] def bilinearFirst (E : End ℂ M₁) : End ℂ (M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) where
  toFun F := LinearMap.comp F E
  map_add' F G := by ext x y; rfl
  map_smul' s F := by ext x y; rfl

/-- Actual precomposition in the second slot. -/
@[expose] def bilinearSecond (E : End ℂ M₂) : End ℂ (M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) where
  toFun F := F.compl₂ E
  map_add' F G := by ext x y; rfl
  map_smul' s F := by ext x y; rfl

@[simp] theorem bilinearPost_apply (E : End ℂ M₃) (F : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (x : M₁) (y : M₂) :
    bilinearPost E F x y = E (F x y) := rfl
@[simp] theorem bilinearFirst_apply (E : End ℂ M₁) (F : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (x : M₁) (y : M₂) :
    bilinearFirst E F x y = F (E x) y := rfl
@[simp] theorem bilinearSecond_apply (E : End ℂ M₂) (F : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (x : M₁) (y : M₂) :
    bilinearSecond E F x y = F x (E y) := rfl

@[simp] theorem bilinearPost_pow_apply (E : End ℂ M₃) (j : ℕ)
    (F : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (x : M₁) (y : M₂) :
    (bilinearPost E ^ j) F x y = (E ^ j) (F x y) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [pow_succ',mul_apply_eq_comp,bilinearPost_apply,ih]

@[simp] theorem bilinearFirst_pow_apply (E : End ℂ M₁) (j : ℕ)
    (F : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (x : M₁) (y : M₂) :
    (bilinearFirst E ^ j) F x y = F ((E ^ j) x) y := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,bilinearFirst_apply,ih]
    rw [← mul_apply_eq_comp,← pow_succ,pow_succ',mul_apply_eq_comp]

@[simp] theorem bilinearSecond_pow_apply (E : End ℂ M₂) (j : ℕ)
    (F : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (x : M₁) (y : M₂) :
    (bilinearSecond E ^ j) F x y = F x ((E ^ j) y) := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,bilinearSecond_apply,ih]
    rw [← mul_apply_eq_comp,← pow_succ,pow_succ',mul_apply_eq_comp]

theorem bilinearPost_nilpotent {E : End ℂ M₃} (hE : IsNilpotent E) : IsNilpotent (bilinearPost (M₁ := M₁) (M₂ := M₂) E) := by
  obtain ⟨j,hj⟩ := hE
  refine ⟨j,?_⟩
  ext F x y
  rw [bilinearPost_pow_apply,hj,LinearMap.zero_apply]
  rfl

theorem bilinearFirst_nilpotent {E : End ℂ M₁} (hE : IsNilpotent E) : IsNilpotent (bilinearFirst (M₂ := M₂) (M₃ := M₃) E) := by
  obtain ⟨j,hj⟩ := hE
  refine ⟨j,?_⟩
  ext F x y
  rw [bilinearFirst_pow_apply,hj,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  rfl

theorem bilinearSecond_nilpotent {E : End ℂ M₂} (hE : IsNilpotent E) : IsNilpotent (bilinearSecond (M₁ := M₁) (M₃ := M₃) E) := by
  obtain ⟨j,hj⟩ := hE
  refine ⟨j,?_⟩
  ext F x y
  rw [bilinearSecond_pow_apply,hj,LinearMap.zero_apply,map_zero]
  rfl

theorem exp_bilinearPost_apply {E : End ℂ M₃} (hE : IsNilpotent E) (s : ℂ)
    (F : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (x : M₁) (y : M₂) :
    IsNilpotent.exp (s • bilinearPost E) F x y = IsNilpotent.exp (s • E) (F x y) := by
  obtain ⟨j,hj⟩ := hE
  have hp : bilinearPost (M₁ := M₁) (M₂ := M₂) E ^ j = 0 := by
    ext F x y
    rw [bilinearPost_pow_apply,hj,LinearMap.zero_apply]
    rfl
  have hs : (s•E)^j=0 := by rw [smul_pow,hj,smul_zero]
  have hsp : (s•bilinearPost (M₁ := M₁) (M₂ := M₂) E)^j=0 := by rw [smul_pow,hp,smul_zero]
  rw [IsNilpotent.exp_eq_sum hs,IsNilpotent.exp_eq_sum hsp]
  simp only [LinearMap.coe_sum,Finset.sum_apply,LinearMap.smul_apply,smul_pow,bilinearPost_pow_apply]

theorem exp_bilinearFirst_apply {E : End ℂ M₁} (hE : IsNilpotent E) (s : ℂ)
    (F : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (x : M₁) (y : M₂) :
    IsNilpotent.exp (s • bilinearFirst E) F x y = F (IsNilpotent.exp (s • E) x) y := by
  obtain ⟨j,hj⟩ := hE
  have hp : bilinearFirst (M₂ := M₂) (M₃ := M₃) E ^ j = 0 := by
    ext F x y
    rw [bilinearFirst_pow_apply,hj,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
    rfl
  have hs : (s•E)^j=0 := by rw [smul_pow,hj,smul_zero]
  have hsp : (s•bilinearFirst (M₂ := M₂) (M₃ := M₃) E)^j=0 := by rw [smul_pow,hp,smul_zero]
  rw [IsNilpotent.exp_eq_sum hs,IsNilpotent.exp_eq_sum hsp]
  simp only [LinearMap.coe_sum,Finset.sum_apply,LinearMap.smul_apply,smul_pow,bilinearFirst_pow_apply,
    map_sum,map_rat_smul,map_smul]

theorem exp_bilinearSecond_apply {E : End ℂ M₂} (hE : IsNilpotent E) (s : ℂ)
    (F : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (x : M₁) (y : M₂) :
    IsNilpotent.exp (s • bilinearSecond E) F x y = F x (IsNilpotent.exp (s • E) y) := by
  obtain ⟨j,hj⟩ := hE
  have hp : bilinearSecond (M₁ := M₁) (M₃ := M₃) E ^ j = 0 := by
    ext F x y
    rw [bilinearSecond_pow_apply,hj,LinearMap.zero_apply,map_zero]
    rfl
  have hs : (s•E)^j=0 := by rw [smul_pow,hj,smul_zero]
  have hsp : (s•bilinearSecond (M₁ := M₁) (M₃ := M₃) E)^j=0 := by rw [smul_pow,hp,smul_zero]
  rw [IsNilpotent.exp_eq_sum hs,IsNilpotent.exp_eq_sum hsp]
  simp only [LinearMap.coe_sum,Finset.sum_apply,LinearMap.smul_apply,smul_pow,bilinearSecond_pow_apply,
    map_sum,map_rat_smul,map_smul]

/-- The output nilpotent action minus the two input nilpotent actions. -/
@[expose] def bilinearDefect (E₁ : End ℂ M₁) (E₂ : End ℂ M₂) (E₃ : End ℂ M₃) :
    End ℂ (M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) :=
  bilinearPost E₃ - bilinearFirst E₁ - bilinearSecond E₂

@[simp] theorem bilinearDefect_apply (E₁ : End ℂ M₁) (E₂ : End ℂ M₂) (E₃ : End ℂ M₃)
    (F : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (x : M₁) (y : M₂) :
    bilinearDefect E₁ E₂ E₃ F x y = E₃ (F x y) - F (E₁ x) y - F x (E₂ y) := rfl

/-- The genuine three-slot defect is nilpotent on finite nilpotent input blocks. -/
theorem bilinearDefect_nilpotent {E₁ : End ℂ M₁} {E₂ : End ℂ M₂} {E₃ : End ℂ M₃}
    (h₁ : IsNilpotent E₁) (h₂ : IsNilpotent E₂) (h₃ : IsNilpotent E₃) :
    IsNilpotent (bilinearDefect E₁ E₂ E₃) := by
  let P := bilinearPost (M₁ := M₁) (M₂ := M₂) E₃
  let A := bilinearFirst (M₂ := M₂) (M₃ := M₃) E₁
  let B := bilinearSecond (M₁ := M₁) (M₃ := M₃) E₂
  have hP : IsNilpotent P := bilinearPost_nilpotent (M₁ := M₁) (M₂ := M₂) h₃
  have hA : IsNilpotent A := bilinearFirst_nilpotent (M₂ := M₂) (M₃ := M₃) h₁
  have hB : IsNilpotent B := bilinearSecond_nilpotent (M₁ := M₁) (M₃ := M₃) h₂
  have hPA : Commute P A := by ext F x y; simp [P,A]
  have hPB : Commute P B := by ext F x y; simp [P,B]
  have hAB : Commute A B := by ext F x y; simp [A,B]
  have hD : bilinearDefect E₁ E₂ E₃ = P + (-1 : ℂ) • A + (-1 : ℂ) • B := by
    ext F x y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, P, A, B,
      bilinearDefect_apply, bilinearPost_apply, bilinearFirst_apply, bilinearSecond_apply]
    module
  rw [hD]
  have hnegA := hA.smul (-1 : ℂ)
  have hnegB := hB.smul (-1 : ℂ)
  have hcA := hPA.smul_right (-1 : ℂ)
  have hcB := hPB.smul_right (-1 : ℂ)
  have hcAB := (hAB.smul_left (-1 : ℂ)).smul_right (-1 : ℂ)
  exact (hcB.add_left hcAB).isNilpotent_add (hcA.isNilpotent_add hP hnegA) hnegB

/-- The three actual commuting nilpotent actions exponentiate by genuine slot transport. -/
theorem exp_bilinearDefect_apply {E₁ : End ℂ M₁} {E₂ : End ℂ M₂} {E₃ : End ℂ M₃}
    (h₁ : IsNilpotent E₁) (h₂ : IsNilpotent E₂) (h₃ : IsNilpotent E₃)
    (s : ℂ) (F : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (x : M₁) (y : M₂) :
    IsNilpotent.exp (s • bilinearDefect E₁ E₂ E₃) F x y =
      IsNilpotent.exp (s•E₃) (F (IsNilpotent.exp ((-s)•E₁) x) (IsNilpotent.exp ((-s)•E₂) y)) := by
  let P := bilinearPost (M₁ := M₁) (M₂ := M₂) E₃
  let A := bilinearFirst (M₂ := M₂) (M₃ := M₃) E₁
  let B := bilinearSecond (M₁ := M₁) (M₃ := M₃) E₂
  have hP : IsNilpotent P := bilinearPost_nilpotent (M₁ := M₁) (M₂ := M₂) h₃
  have hA : IsNilpotent A := bilinearFirst_nilpotent (M₂ := M₂) (M₃ := M₃) h₁
  have hB : IsNilpotent B := bilinearSecond_nilpotent (M₁ := M₁) (M₃ := M₃) h₂
  have hPA : Commute (s•P) ((-s)•A) := by ext F x y; simp [P,A]
  have hPB : Commute (s•P) ((-s)•B) := by ext F x y; simp [P,B]
  have hAB : Commute ((-s)•A) ((-s)•B) := by ext F x y; simp [A,B]
  have hD : s•bilinearDefect E₁ E₂ E₃ = s•P+(-s)•A+(-s)•B := by
    ext F x y
    simp only [LinearMap.smul_apply,LinearMap.add_apply,P,A,B,
      bilinearDefect_apply,bilinearPost_apply,bilinearFirst_apply,bilinearSecond_apply]
    module
  rw [hD,IsNilpotent.exp_add_of_commute (hPB.add_left hAB) (hPA.isNilpotent_add (hP.smul s) (hA.smul (-s))) (hB.smul (-s)),
    IsNilpotent.exp_add_of_commute hPA (hP.smul s) (hA.smul (-s))]
  simp only [mul_apply_eq_comp]
  rw [exp_bilinearPost_apply h₃,exp_bilinearFirst_apply h₁,exp_bilinearSecond_apply h₂]


end Slots

section Recurrence

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- The factorial solution of the shifted zero-mode recurrence. -/
theorem coefficient_eq_defect_pow (E : End ℂ X) (F : ℕ → X)
    (h : ∀ k : ℕ, ((k : ℂ) + 1) • F (k + 1) = E (F k)) (k : ℕ) :
    F k = (k.factorial : ℂ)⁻¹ • (E ^ k) (F 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    calc
      F (k + 1) = (k + 1 : ℂ)⁻¹ • E (F k) := by
        rw [← h k, inv_smul_smul₀ hk]
      _ = (k.succ.factorial : ℂ)⁻¹ • (E ^ k.succ) (F 0) := by
        rw [ih, map_smul, smul_smul, pow_succ', mul_apply_eq_comp,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv]

/-- A nilpotent block solution evaluates to the actual finite exponential of its constant. -/
theorem polynomial_eq_defect_exp (E : End ℂ X) (hE : IsNilpotent E) (F : ℕ →₀ X)
    (h : ∀ k : ℕ, ((k : ℂ) + 1) • F (k + 1) = E (F k)) (s : ℂ) :
    F.sum (fun k u ↦ s ^ k • u) = IsNilpotent.exp (s • E) (F 0) := by
  obtain ⟨K, hK⟩ := hE
  have hn : (s • E) ^ K = 0 := by rw [smul_pow, hK, smul_zero]
  have hs : F.support ⊆ Finset.range K := by
    intro k hk
    apply Finset.mem_range.mpr
    by_contra! hge
    have hpow : E ^ k = 0 := pow_eq_zero_of_le hge hK
    have hzero := coefficient_eq_defect_pow E F h k
    rw [hpow, LinearMap.zero_apply, smul_zero] at hzero
    exact Finsupp.mem_support_iff.mp hk hzero
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp), IsNilpotent.exp_eq_sum hn]
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coefficient_eq_defect_pow E F h k, smul_pow, LinearMap.smul_apply, LinearMap.smul_apply,
    ← Rat.cast_smul_eq_qsmul ℂ]
  push_cast
  rw [smul_comm]

/-- The finite exponential form makes evaluation invertible at every logarithm. -/
theorem defect_exp_neg_apply (E : End ℂ X) (hE : IsNilpotent E) (s : ℂ) (x : X) :
    IsNilpotent.exp ((-s) • E) (IsNilpotent.exp (s • E) x) = x := by
  have he := IsNilpotent.exp_add_of_commute
    (((Commute.refl E).smul_left (-s)).smul_right s) (hE.smul (-s)) (hE.smul s)
  rw [← mul_apply_eq_comp, ← he, ← add_smul, neg_add_cancel, zero_smul]
  simp

/-- Finite algebraic exponential of a complex linear nilpotent operator. -/
@[expose] def defectExp (E : End ℂ X) (s : ℂ) : End ℂ X :=
  IsNilpotent.exp (s • E)

/-- Evaluation at an added parameter is successive evaluation along the same operator. -/
theorem defectExp_add_apply (E : End ℂ X) (hE : IsNilpotent E) (s t : ℂ) (x : X) :
    defectExp E (s + t) x = defectExp E s (defectExp E t x) := by
  have he := IsNilpotent.exp_add_of_commute
    (((Commute.refl E).smul_left s).smul_right t) (hE.smul s) (hE.smul t)
  rw [defectExp, add_smul, he]
  rfl

theorem defectExp_neg (E : End ℂ X) (hE : IsNilpotent E) (s : ℂ) (x : X) :
    defectExp E (-s) (defectExp E s x) = x :=
  defect_exp_neg_apply E hE s x

/-- The value of a finite polynomial with coefficients in a complex module. -/
@[expose] def logPolynomialValue (F : ℕ →₀ X) (t : ℂ) : X :=
  F.sum fun k u ↦ t ^ k • u

theorem logPolynomialValue_shift (E : End ℂ X) (hE : IsNilpotent E) (F : ℕ →₀ X)
    (h : ∀ k : ℕ, ((k : ℂ) + 1) • F (k + 1) = E (F k)) (t ℓ : ℂ) :
    logPolynomialValue F t = defectExp E (t - ℓ) (logPolynomialValue F ℓ) := by
  rw [logPolynomialValue, logPolynomialValue, polynomial_eq_defect_exp E hE F h t,
    polynomial_eq_defect_exp E hE F h ℓ]
  change defectExp E t (F 0) = defectExp E (t - ℓ) (defectExp E ℓ (F 0))
  have hs := defectExp_add_apply E hE (t - ℓ) ℓ (F 0)
  rwa [sub_add_cancel] at hs

end Recurrence

section Blocks

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

/-- The shifted zero-mode defect on the actual three generalized weight spaces. -/
@[expose] def weightDefect (a b c : ℂ) :
    End ℂ (Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c) :=
  bilinearDefect (nilpotentPart B a) (nilpotentPart C b) (nilpotentPart D c)

/-- The projected shifted zero-mode bracket at exponent a+b−c−1. -/
@[expose] def HasWeightRecurrence (F : Blocks B C D) : Prop :=
  ∀ a b c (k : ℕ), ((k : ℂ) + 1) • F a b c (k + 1) = weightDefect a b c (F a b c k)

variable [∀ a, FiniteDimensional ℂ (Weight B a)]
  [∀ b, FiniteDimensional ℂ (Weight C b)] [∀ c, FiniteDimensional ℂ (Weight D c)]

theorem isNilpotent_weightDefect (a b c : ℂ) :
    IsNilpotent (weightDefect (B := B) (C := C) (D := D) a b c) :=
  bilinearDefect_nilpotent (isNilpotent_nilpotentPart B a) (isNilpotent_nilpotentPart C b)
    (isNilpotent_nilpotentPart D c)

/-- Chosen-log evaluation on an actual weight block is its scalar power times the defect flow. -/
theorem evaluateWeightBlock_eq_exp (F : Blocks B C D) (h : HasWeightRecurrence F)
    (ℓ a b c : ℂ) :
    evaluateWeightBlock F ℓ a b c =
      Complex.exp (ℓ * (c - a - b)) • defectExp (weightDefect (B := B) (C := C) (D := D) a b c) ℓ (F a b c 0) := by
  let E := weightDefect (B := B) (C := C) (D := D) a b c
  have hE : IsNilpotent E := isNilpotent_weightDefect a b c
  obtain ⟨K, hK⟩ := hE
  have hc (k : ℕ) (hk : K ≤ k) : F a b c k = 0 := by
    have hf := coefficient_eq_defect_pow E (F a b c) (h a b c) k
    rw [pow_eq_zero_of_le hk hK, LinearMap.zero_apply, smul_zero] at hf
    exact hf
  have hs : (F a b c).support ⊆ Finset.range K := by
    intro k hk
    exact Finset.mem_range.2 (lt_of_not_ge fun hge ↦ (Finsupp.mem_support_iff.1 hk) (hc k hge))
  rw [evaluateWeightBlock_eq_sum F ℓ a b c K hc, ← Finsupp.sum_of_support_subset _ hs _ (by simp)]
  have hp := polynomial_eq_defect_exp
    (X := Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c) E ⟨K, hK⟩ (F a b c) (h a b c) ℓ
  change (F a b c).sum (fun k u ↦ ℓ ^ k • u) = defectExp E ℓ (F a b c 0) at hp
  rw [hp]

/-- Recover each coefficient from the chosen branch, including nonzero logarithmic degrees. -/
theorem weightCoefficient_eq_recover (F : Blocks B C D) (h : HasWeightRecurrence F)
    (ℓ a b c : ℂ) (k : ℕ) :
    F a b c k = (k.factorial : ℂ)⁻¹ • (weightDefect a b c ^ k)
      (defectExp (weightDefect (B := B) (C := C) (D := D) a b c) (-ℓ)
        ((Complex.exp (ℓ * (c - a - b)))⁻¹ • evaluateWeightBlock F ℓ a b c)) := by
  let E := weightDefect (B := B) (C := C) (D := D) a b c
  have hE : IsNilpotent E := isNilpotent_weightDefect a b c
  rw [evaluateWeightBlock_eq_exp F h, inv_smul_smul₀ (Complex.exp_ne_zero _)]
  change F a b c k = (k.factorial : ℂ)⁻¹ • (E ^ k) (defectExp E (-ℓ) (defectExp E ℓ (F a b c 0)))
  rw [defectExp_neg E hE ℓ (F a b c 0)]
  exact coefficient_eq_defect_pow E (F a b c) (h a b c) k

/-- A fixed chosen logarithm determines every block of recurrent coefficients. -/
theorem evaluateCompleted_injective [DecidableEq ℂ]
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C)) (ℓ : ℂ) :
    Function.Injective (fun F : {F : Blocks B C D // HasWeightRecurrence F} ↦
      evaluateCompleted hB hC F.val ℓ) := by
  intro F G h
  apply Subtype.ext
  funext a b c
  apply Finsupp.ext
  intro k
  have hb : evaluateWeightBlock F.val ℓ a b c = evaluateWeightBlock G.val ℓ a b c := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    have he := congrArg (fun f : M →ₗ[ℂ] N →ₗ[ℂ] Completion D ↦ f (u : M) (v : N) c) h
    simpa only [evaluateCompleted_weight] using he
  rw [weightCoefficient_eq_recover F.val F.property ℓ, weightCoefficient_eq_recover G.val G.property ℓ, hb]

/-- Branch addition on a genuine block is transport by the three actual conformal exponentials. -/
theorem evaluateWeightBlock_shift (F : Blocks B C D) (h : HasWeightRecurrence F)
    (ℓ s a b c : ℂ) (x : Weight B a) (y : Weight C b) :
    evaluateWeightBlock F (ℓ + s) a b c x y =
      exponentialWeight D s c (evaluateWeightBlock F ℓ a b c
        (exponentialWeight B (-s) a x) (exponentialWeight C (-s) b y)) := by
  let E := weightDefect (B := B) (C := C) (D := D) a b c
  have hE : IsNilpotent E := isNilpotent_weightDefect a b c
  rw [evaluateWeightBlock_eq_exp F h, evaluateWeightBlock_eq_exp F h]
  change (Complex.exp ((ℓ + s) * (c - a - b)) • defectExp E (ℓ + s) (F a b c 0)) x y = _
  rw [show ℓ + s = s + ℓ from add_comm ℓ s]
  rw [defectExp_add_apply E hE s ℓ (F a b c 0)]
  simp only [LinearMap.smul_apply]
  unfold defectExp E weightDefect
  rw [exp_bilinearDefect_apply (isNilpotent_nilpotentPart B a)
    (isNilpotent_nilpotentPart C b) (isNilpotent_nilpotentPart D c)]
  simp only [exponentialWeight_apply, LinearMap.smul_apply, map_smul, smul_smul]
  congr 1
  simp only [← Complex.exp_add]
  congr 1
  ring

/-- The conformal exponential on a homogeneous input uses exactly its original weight. -/
theorem exponentialModule_weight [DecidableEq ℂ] (B : A.WeakModule M)
    (hB : DirectSum.IsInternal (Weight B)) (s a : ℂ) (x : Weight B a) :
    exponentialModule B hB s (x : M) = (exponentialWeight B s a x : M) := by
  apply toCompletion_injective hB
  rw [toCompletion_exponentialModule, toCompletion_weight, toCompletion_weight]
  funext c
  by_cases hc : a = c
  · subst c
    simp [exponentialCompletion_apply]
  · simp [exponentialCompletion_apply, Ne.symm hc]

/-- A shift of the logarithm transports the entire completed bilinear map. -/
theorem evaluateCompleted_shift [DecidableEq ℂ] (hB : DirectSum.IsInternal (Weight B))
    (hC : DirectSum.IsInternal (Weight C)) (F : Blocks B C D) (h : HasWeightRecurrence F)
    (ℓ s : ℂ) (x : M) (y : N) :
    evaluateCompleted hB hC F (ℓ + s) x y =
      exponentialCompletion D s (evaluateCompleted hB hC F ℓ
        (exponentialModule B hB (-s) x) (exponentialModule C hC (-s) y)) := by
  have hx : x ∈ ⨆ a, Weight B a := by rw [hB.submodule_iSup_eq_top]; trivial
  have hy : y ∈ ⨆ b, Weight C b := by rw [hC.submodule_iSup_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem a x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem b y hy =>
      let x' : Weight B a := ⟨x, hx⟩
      let y' : Weight C b := ⟨y, hy⟩
      change evaluateCompleted hB hC F (ℓ + s) (x' : M) (y' : N) = _
      funext c
      rw [evaluateCompleted_weight, exponentialCompletion_apply,
        exponentialModule_weight B hB (-s) a x', exponentialModule_weight C hC (-s) b y',
        evaluateCompleted_weight]
      exact evaluateWeightBlock_shift F h ℓ s a b c x' y'
    | zero => simp
    | add y z _ _ ihy ihz => simp [map_add, ihy, ihz]
  | zero => simp
  | add x z _ _ ihx ihz => simp [map_add, ihx, ihz]

/-- The whole log polynomial is recovered at T from its value at the chosen ℓ. -/
theorem weightPolynomial_eq_transport (F : Blocks B C D) (h : HasWeightRecurrence F)
    (T ℓ a b c : ℂ) :
    logPolynomialValue (F a b c) T =
      defectExp (weightDefect (B := B) (C := C) (D := D) a b c) (T - ℓ)
        ((Complex.exp (ℓ * (c - a - b)))⁻¹ • evaluateWeightBlock F ℓ a b c) := by
  let E := weightDefect (B := B) (C := C) (D := D) a b c
  have hE : IsNilpotent E := isNilpotent_weightDefect a b c
  have hp := polynomial_eq_defect_exp
    (X := Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c) E hE (F a b c) (h a b c) ℓ
  change logPolynomialValue (F a b c) ℓ = defectExp E ℓ (F a b c 0) at hp
  have hn : (Complex.exp (ℓ * (c - a - b)))⁻¹ • evaluateWeightBlock F ℓ a b c =
      logPolynomialValue (F a b c) ℓ := by
    rw [evaluateWeightBlock_eq_exp F h, inv_smul_smul₀ (Complex.exp_ne_zero _)]
    exact hp.symm
  rw [hn]
  exact logPolynomialValue_shift (X := Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c)
    E hE (F a b c) (h a b c) T ℓ

/-- The finite Taylor cutoff comes from the actual nilpotence of the three-slot operator. -/
theorem exists_weightPolynomial_cutoff (a b c : ℂ) :
    ∃ K : ℕ, ∀ (F : Blocks B C D), HasWeightRecurrence F →
      ∀ k, K ≤ k → F a b c k = 0 := by
  obtain ⟨K, hK⟩ := isNilpotent_weightDefect (B := B) (C := C) (D := D) a b c
  refine ⟨K, ?_⟩
  intro F h k hk
  have hz := coefficient_eq_defect_pow (weightDefect (B := B) (C := C) (D := D) a b c)
    (F a b c) (h a b c) k
  rw [pow_eq_zero_of_le hk hK, LinearMap.zero_apply, smul_zero] at hz
  exact hz

end Blocks

end TauCeti.VertexOperator.WeightCompletion

/- Transfer a native homogeneous mode between genuine generalized weight
spaces and commute it with the respective shifted zero modes. This is the
weightwise form of the nilpotent-action argument in LogTensorPzJacobiModes
at Lean_VOA 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. -/

public section

noncomputable section

open LinearMap
open TauCeti.FormalVertexAxioms.WeakModule
open scoped VertexOperator

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V} (B : A.WeakModule M)

private theorem mode_shifted_zeroMode {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n : ℤ) (a : ℂ) (x : M) :
    (B.L 0 - (a + ((d - n - 1 : ℤ) : ℂ)) • 1) (((B.field u)[[n]]) x) =
      ((B.field u)[[n]]) ((B.L 0 - a • 1) x) := by
  change B.L 0 (((B.field u)[[n]]) x) -
      (a + ((d - n - 1 : ℤ) : ℂ)) • (((B.field u)[[n]]) x) =
    ((B.field u)[[n]]) (B.L 0 x - a • x)
  rw [B.L_zero_ncoeff_field_apply_of_mem_grading hu, map_sub, map_smul]
  module

/-- The actual native mode sends an entire generalized weight to the shifted
generalized weight, including vectors off the ordinary eigenspace. -/
theorem mode_mapsTo_weight {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ) (a : ℂ) :
    Set.MapsTo ((B.field u)[[n]]) (Weight B a)
      (Weight B (a + ((d - n - 1 : ℤ) : ℂ))) := by
  intro x hx
  obtain ⟨j, hj⟩ := Module.End.mem_genEigenspace_top.1 hx
  apply Module.End.mem_genEigenspace_top.2
  refine ⟨j, ?_⟩
  have hpow (k : ℕ) :
      ((B.L 0 - (a + ((d - n - 1 : ℤ) : ℂ)) • 1) ^ k) (((B.field u)[[n]]) x) =
        ((B.field u)[[n]]) (((B.L 0 - a • 1) ^ k) x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        ih, mode_shifted_zeroMode B hu]
  rw [LinearMap.mem_ker] at hj ⊢
  rw [hpow, hj, map_zero]

/-- A homogeneous native mode as a map between the actual generalized weights. -/
def weightMode {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ) (a : ℂ) :
    Weight B a →ₗ[ℂ] Weight B (a + ((d - n - 1 : ℤ) : ℂ)) :=
  ((B.field u)[[n]]).restrict (mode_mapsTo_weight B hu n a)

@[simp] theorem coe_weightMode_apply {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n : ℤ) (a : ℂ) (x : Weight B a) :
    (↑(weightMode B hu n a x) : M) = ((B.field u)[[n]]) x := by
  unfold weightMode
  rfl

/-- Each native mode intertwines the nilpotent part in its source and target. -/
theorem nilpotentPart_weightMode {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n : ℤ) (a : ℂ) (x : Weight B a) :
    nilpotentPart B (a + ((d - n - 1 : ℤ) : ℂ)) (weightMode B hu n a x) =
      weightMode B hu n a (nilpotentPart B a x) := by
  apply Subtype.ext
  simp only [coe_weightMode_apply, coe_nilpotentPart_apply]
  exact mode_shifted_zeroMode B hu n a (x : M)

/-- The same restricted native mode with a specified equal output weight. -/
def weightModeAt {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ) (a b : ℂ)
    (hb : b = a + ((d - n - 1 : ℤ) : ℂ)) : Weight B a →ₗ[ℂ] Weight B b := by
  subst b
  exact weightMode B hu n a

/-- Forgetting the output subtype gives the actual native mode. -/
theorem coe_weightModeAt_apply {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n : ℤ) (a b : ℂ) (hb : b = a + ((d - n - 1 : ℤ) : ℂ)) (x : Weight B a) :
    (↑(weightModeAt B hu n a b hb x) : M) = ((B.field u)[[n]]) x := by
  subst b
  exact coe_weightMode_apply B hu n a x

/-- Reindexing the output weight keeps the shifted nilpotent-action identity. -/
theorem nilpotentPart_weightModeAt {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n : ℤ) (a b : ℂ) (hb : b = a + ((d - n - 1 : ℤ) : ℂ)) (x : Weight B a) :
    nilpotentPart B b (weightModeAt B hu n a b hb x) =
      weightModeAt B hu n a b hb (nilpotentPart B a x) := by
  subst b
  simpa only [weightModeAt] using nilpotentPart_weightMode B hu n a x

end TauCeti.VertexOperator.WeightCompletion

/- The three expansions of HLZ III, Definition 4.2, equation (4.4).
The mode conventions are those of the maintained Lean_VOA LogTensorPzJacobiModes
and LogTensorPzBaseJacobi at 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. -/

public section

noncomputable section

namespace TauCeti.VertexOperator.Pz

/-- The complex mode that contributes to the fixed pair of Laurent exponents
and fixed output weight before inserting the expansion index. -/
@[expose] def jacobiIndex (d m n : ℤ) (a b c : ℂ) : ℂ := d + a + b - m - n - c - 2

/-- The x₀ and x₁ exponents uniquely determine the native modes after the
three binomial expansions. The iterate also determines the delta exponent. -/
theorem jacobi_laurent_exponents (m n h q : ℤ) (i : ℕ) :
    ((-q - 1 = -n - 1 ∧ q - i - h - 1 = -m - 1) ↔
      q = n ∧ h = m + n - i) ∧
    (((i : ℤ) - h - 1 = -n - 1 ∧ q - i = -m - 1) ↔
      q = (i : ℤ) - m - 1 ∧ h = n + i) ∧
    ((-q - 1 = -n - 1 ∧ (i : ℤ) - h - 1 = -m - 1) ↔
      q = n ∧ h = m + i) := by
  exact ⟨by omega, by omega, by omega⟩

/-- The output mode has index m+n−i and acts on the completed weight c−d+m+n−i+1.
The two input modes have indices n+i and m+i respectively. -/
theorem jacobi_shifted_indices (d m n : ℤ) (a b c : ℂ) (i : ℕ) :
    a + b - (c - d + ((m + n - (i : ℤ) : ℤ) : ℂ) + 1) - 1 =
      jacobiIndex d m n a b c + (i : ℂ) ∧
    (a + d - ((n + (i : ℤ) : ℤ) : ℂ) - 1) + b - c - 1 =
      jacobiIndex d m n a b c + ((m - (i : ℤ) : ℤ) : ℂ) ∧
    a + (b + d - ((m + (i : ℤ) : ℤ) : ℂ) - 1) - c - 1 =
      jacobiIndex d m n a b c + ((n - (i : ℤ) : ℤ) : ℂ) := by
  push_cast
  unfold jacobiIndex
  exact ⟨by ring, by ring, by ring⟩

/-- The iterate expansion first gives top index i−m−1. Reflecting the
signed integer binomial gives the coefficient with top index m. -/
theorem iterate_signed_choose (m : ℤ) (i : ℕ) :
    (-1 : ℂ) ^ i * Ring.choose ((i : ℤ) - m - 1 : ℤ) i = Ring.choose m i := by
  have h : (Int.negOnePow i).val * Ring.choose ((i : ℤ) - m - 1) i = Ring.choose m i := by
    conv_rhs =>
      rw [show m = -(((i : ℤ) - m - 1) - i + 1) by ring, Ring.choose_neg, Units.smul_def,
        show (i : ℤ) - m - 1 - i + 1 + i - 1 = (i : ℤ) - m - 1 by ring, zsmul_eq_mul]
    rfl
  have hc : (↑((Int.negOnePow i).val) : ℂ) * ↑(Ring.choose ((i : ℤ) - m - 1) i) =
      ↑(Ring.choose m i) := by exact_mod_cast h
  simpa only [Int.cast_negOnePow, zpow_natCast, TauCeti.Ring.choose_intCast] using hc

/-- The right delta has denominator −x₀ and its numerator expands −x₁.
Both signs are required at arbitrary integral exponent n. -/
theorem right_signed_choose (n : ℤ) (i : ℕ) :
    (-1 : ℂ) ^ n * (-1 : ℂ) ^ i * Ring.choose n i =
      (-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]

/-- Multiplying a branch-evaluated block by the corresponding delta power
gives the same phase on all three sides, including negative delta powers. -/
theorem delta_zpow_mul_branch (l r : ℂ) (s : ℤ) :
    Complex.exp l ^ s * Complex.exp (-(l * (r + (s : ℂ) + 1))) =
      Complex.exp (-(l * (r + 1))) := by
  rw [← Complex.exp_intCast_mul, ← Complex.exp_add]
  congr 1
  ring

/-- Outside, iterate, and right shifts all have a common nonzero factor. -/
theorem jacobi_branch_factors (z l r : ℂ) (hz : Complex.exp l = z) (m n : ℤ) (i : ℕ) :
    (∀ s ∈ [((i : ℤ)), m - i, n - i],
      z ^ s * Complex.exp (-(l * (r + (s : ℂ) + 1))) =
        Complex.exp (-(l * (r + 1)))) ∧
    Complex.exp (-(l * (r + 1))) ≠ 0 := by
  exact ⟨fun s _ ↦ hz ▸ delta_zpow_mul_branch l r s, Complex.exp_ne_zero _⟩

end TauCeti.VertexOperator.Pz
