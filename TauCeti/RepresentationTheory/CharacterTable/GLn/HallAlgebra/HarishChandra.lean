/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction
public import TauCeti.RepresentationTheory.Induction.ClassFunction
import TauCeti.RepresentationTheory.CharacterTable.External.Product
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction

/-!
# Harish-Chandra induction, restriction, and the ring of class functions on `GL_n(k)`

Let `k` be a finite field. For finite index types `n₁` and `n₂`, the two-block upper-triangular
parabolic subgroup `P = blockTriangularGroup k (Sum.isRight : n₁ ⊕ n₂ → Bool)` of `GL (n₁ ⊕ n₂) k`
defines Harish-Chandra induction `harishChandraInd` from pairs of class functions on `GL n₁ k` and
`GL n₂ k` to class functions on `GL (n₁ ⊕ n₂) k`, and Harish-Chandra restriction
`harishChandraRes` (bundled as a class function `harishChandraResClassFunction` on
`GL n₁ k × GL n₂ k`) in the reverse direction by averaging over the upper-right unipotent block
`Matrix n₁ n₂ k`.

This file compares the Hall algebra `TauCeti.HallAlgebra k` with the commutative ring
`GLClassFunctionSeq k` of sequences of complex class functions on `GL (Fin n) k` equipped with
Harish-Chandra convolution:

* `TauCeti.HallAlgebra.harishChandraInd`, `TauCeti.HallAlgebra.harishChandraInd_apply`,
  `TauCeti.HallAlgebra.harishChandraIndFin`, `TauCeti.HallAlgebra.harishChandraRes`,
  `TauCeti.HallAlgebra.harishChandraRes_def`, `TauCeti.HallAlgebra.harishChandraRes_conj`, and
  `TauCeti.HallAlgebra.harishChandraResClassFunction`: two-block Harish-Chandra induction and
  restriction.
* `TauCeti.HallAlgebra.toClassFunction_rankPart_mul_rankPart_eq_harishChandraInd` and
  `TauCeti.HallAlgebra.toClassFunction_mul_eq_sum_harishChandraIndFin`: restriction sends the
  Hall-algebra product `F * H` in rank `n` to the sum over `a + b = n` of
  `harishChandraIndFin a (F|_{GL_a}) (H|_{GL_b})`.
* `TauCeti.HallAlgebra.GLClassFunctionSeq`, `TauCeti.HallAlgebra.toClassFunctionRingHom`,
  `TauCeti.HallAlgebra.toClassFunctionRingHom_surjective`, and
  `TauCeti.HallAlgebra.mem_ker_toClassFunctionRingHom_iff`: the commutative ring of sequences of
  class functions on `GL (Fin n) k` with Harish-Chandra convolution, and the surjective ring
  homomorphism from `HallAlgebra k` whose kernel consists of functions vanishing on all invertible
  similarity classes.
* `TauCeti.HallAlgebra.blockAverage_toLin'_eq_harishChandraRes`,
  `TauCeti.HallAlgebra.IsCuspidal.harishChandraRes_eq_zero`,
  `TauCeti.HallAlgebra.isCuspidal_extendByZero_iff`, and
  `TauCeti.HallAlgebra.mulAdjoint_toLin'_eq_expect_harishChandraRes`: on invertible classes, the
  Hall block average `δA` is Harish-Chandra restriction `harishChandraRes`, Hall cuspidality agrees
  with cuspidality of class functions on `GL_n(k)`, and `∂_{d,f} A` pairs `f` with
  `harishChandraRes`.
* `TauCeti.HallAlgebra.expect_conj_harishChandraInd_mul`: Harish-Chandra adjunction between
  `harishChandraInd` and `harishChandraRes` on invertible class functions.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* A. V. Zelevinsky, *Representations of finite classical groups: a Hopf algebra approach*,
  Lecture Notes in Math. 869 (1981).
-/

public section

open Matrix Module TauCeti.SimilarityClass ComplexConjugate
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Fintype k]

/-! ### Harish-Chandra induction and restriction -/

/-- Harish-Chandra induction of a pair of class functions on `GL n₁ k` and `GL n₂ k` to
`GL (n₁ ⊕ n₂) k`, induced from the two-block upper-triangular parabolic subgroup via
`TauCeti.sumIsRightLeviEquiv`. -/
noncomputable def harishChandraInd {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f₁ : ClassFunction ℂ (GL n₁ k))
    (f₂ : ClassFunction ℂ (GL n₂ k)) : ClassFunction ℂ (GL (n₁ ⊕ n₂) k) :=
  let φ := (sumIsRightLeviEquiv n₁ n₂ k).toMonoidHom.comp
    (MonoidHom.pi (BlockTriangularGroup.diagBlock (R := k) (Sum.isRight : n₁ ⊕ n₂ → Bool)))
  (blockTriangularGroup k (Sum.isRight : n₁ ⊕ n₂ → Bool)).indClassFunction
    (ClassFunction.comap φ (ClassFunction.externalProduct f₁ f₂))

/-- Evaluation of `harishChandraInd f₁ f₂` as the induced class function from the two-block
parabolic subgroup `blockTriangularGroup k Sum.isRight`. -/
theorem harishChandraInd_apply {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f₁ : ClassFunction ℂ (GL n₁ k))
    (f₂ : ClassFunction ℂ (GL n₂ k)) (g : GL (n₁ ⊕ n₂) k) :
    (harishChandraInd f₁ f₂).val g =
      (blockTriangularGroup k (Sum.isRight : n₁ ⊕ n₂ → Bool)).indClassFun
        (fun p ↦
          f₁.val (sumIsRightLeviEquiv n₁ n₂ k
            (fun a ↦ BlockTriangularGroup.diagBlock Sum.isRight a p)).fst *
          f₂.val (sumIsRightLeviEquiv n₁ n₂ k
            (fun a ↦ BlockTriangularGroup.diagBlock Sum.isRight a p)).snd) g := by
  rw [harishChandraInd, Subgroup.indClassFunction_apply]
  refine congrFun (congrArg _ (funext fun p ↦ ?_)) g
  rw [ClassFunction.comap_apply, ClassFunction.externalProduct_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  -- `MonoidHom.pi f p = fun a ↦ f a p` holds by definition of `MonoidHom.pi`.
  rfl

/-- Harish-Chandra induction vanishes when the left input is `0`. -/
@[simp]
theorem harishChandraInd_zero_left {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f₂ : ClassFunction ℂ (GL n₂ k)) :
    harishChandraInd (0 : ClassFunction ℂ (GL n₁ k)) f₂ = 0 := by
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [harishChandraInd_apply]
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, zero_mul]
  exact congrFun (Subgroup.indClassFun_zero _) g

/-- Harish-Chandra induction vanishes when the right input is `0`. -/
@[simp]
theorem harishChandraInd_zero_right {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f₁ : ClassFunction ℂ (GL n₁ k)) :
    harishChandraInd f₁ (0 : ClassFunction ℂ (GL n₂ k)) = 0 := by
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [harishChandraInd_apply]
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, mul_zero]
  exact congrFun (Subgroup.indClassFun_zero _) g

/-- Harish-Chandra induction is additive in its left argument. -/
@[simp]
theorem harishChandraInd_add_left {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f₁ f₁' : ClassFunction ℂ (GL n₁ k))
    (f₂ : ClassFunction ℂ (GL n₂ k)) :
    harishChandraInd (f₁ + f₁') f₂ = harishChandraInd f₁ f₂ + harishChandraInd f₁' f₂ := by
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [AddSubmonoid.coe_add, Pi.add_apply, harishChandraInd_apply, harishChandraInd_apply,
    harishChandraInd_apply, ← Pi.add_apply, ← Subgroup.indClassFun_add]
  refine congrFun (congrArg _ (funext fun p ↦ ?_)) g
  simp [add_mul]

/-- Harish-Chandra induction is additive in its right argument. -/
@[simp]
theorem harishChandraInd_add_right {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f₁ : ClassFunction ℂ (GL n₁ k))
    (f₂ f₂' : ClassFunction ℂ (GL n₂ k)) :
    harishChandraInd f₁ (f₂ + f₂') = harishChandraInd f₁ f₂ + harishChandraInd f₁ f₂' := by
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [AddSubmonoid.coe_add, Pi.add_apply, harishChandraInd_apply, harishChandraInd_apply,
    harishChandraInd_apply, ← Pi.add_apply, ← Subgroup.indClassFun_add]
  refine congrFun (congrArg _ (funext fun p ↦ ?_)) g
  simp [mul_add]

/-- Harish-Chandra induction commutes with complex scalar multiplication in its left argument. -/
@[simp]
theorem harishChandraInd_smul_left {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (c : ℂ) (f₁ : ClassFunction ℂ (GL n₁ k))
    (f₂ : ClassFunction ℂ (GL n₂ k)) :
    harishChandraInd (c • f₁) f₂ = c • harishChandraInd f₁ f₂ := by
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [SetLike.val_smul, Pi.smul_apply, harishChandraInd_apply, harishChandraInd_apply,
    ← Pi.smul_apply, ← Subgroup.indClassFun_smul]
  refine congrFun (congrArg _ (funext fun p ↦ ?_)) g
  simp [smul_eq_mul, mul_assoc]

/-- Harish-Chandra induction commutes with complex scalar multiplication in its right argument. -/
@[simp]
theorem harishChandraInd_smul_right {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (c : ℂ) (f₁ : ClassFunction ℂ (GL n₁ k))
    (f₂ : ClassFunction ℂ (GL n₂ k)) :
    harishChandraInd f₁ (c • f₂) = c • harishChandraInd f₁ f₂ := by
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [SetLike.val_smul, Pi.smul_apply, harishChandraInd_apply, harishChandraInd_apply,
    ← Pi.smul_apply, ← Subgroup.indClassFun_smul]
  refine congrFun (congrArg _ (funext fun p ↦ ?_)) g
  simp [smul_eq_mul, mul_left_comm]

/-- The Harish-Chandra convolution summand in rank `n` for split `a : Fin (n + 1)`, transporting
`harishChandraInd f₁ f₂` along `Fin a ⊕ Fin (n - a) ≃ Fin n`. -/
noncomputable def harishChandraIndFin {n : ℕ} (a : Fin (n + 1))
    (f₁ : ClassFunction ℂ (GL (Fin a.val) k)) (f₂ : ClassFunction ℂ (GL (Fin (n - a.val)) k)) :
    ClassFunction ℂ (GL (Fin n) k) :=
  ClassFunction.comap
    ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel'
      (Nat.le_of_lt_succ a.isLt)))).symm.reindexGL k).toMonoidHom
    (harishChandraInd f₁ f₂)

/-- Evaluation of `harishChandraIndFin a f₁ f₂` at `g : GL (Fin n) k`. -/
theorem harishChandraIndFin_apply {n : ℕ} (a : Fin (n + 1))
    (f₁ : ClassFunction ℂ (GL (Fin a.val) k)) (f₂ : ClassFunction ℂ (GL (Fin (n - a.val)) k))
    (g : GL (Fin n) k) :
    (harishChandraIndFin a f₁ f₂).val g =
      (harishChandraInd f₁ f₂).val
        (((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel'
          (Nat.le_of_lt_succ a.isLt)))).symm.reindexGL k) g) := by
  rw [harishChandraIndFin, ClassFunction.comap_apply, MulEquiv.coe_toMonoidHom]

/-- `harishChandraIndFin` vanishes when the left input is `0`. -/
@[simp]
theorem harishChandraIndFin_zero_left {n : ℕ} (a : Fin (n + 1))
    (f₂ : ClassFunction ℂ (GL (Fin (n - a.val)) k)) :
    harishChandraIndFin a (0 : ClassFunction ℂ (GL (Fin a.val) k)) f₂ = 0 := by
  refine Subtype.ext (funext fun g ↦ ?_)
  simp [harishChandraIndFin_apply]

/-- `harishChandraIndFin` vanishes when the right input is `0`. -/
@[simp]
theorem harishChandraIndFin_zero_right {n : ℕ} (a : Fin (n + 1))
    (f₁ : ClassFunction ℂ (GL (Fin a.val) k)) :
    harishChandraIndFin a f₁ (0 : ClassFunction ℂ (GL (Fin (n - a.val)) k)) = 0 := by
  refine Subtype.ext (funext fun g ↦ ?_)
  simp [harishChandraIndFin_apply]

/-- `harishChandraIndFin` is additive in its left argument. -/
@[simp]
theorem harishChandraIndFin_add_left {n : ℕ} (a : Fin (n + 1))
    (f₁ f₁' : ClassFunction ℂ (GL (Fin a.val) k))
    (f₂ : ClassFunction ℂ (GL (Fin (n - a.val)) k)) :
    harishChandraIndFin a (f₁ + f₁') f₂ =
      harishChandraIndFin a f₁ f₂ + harishChandraIndFin a f₁' f₂ := by
  refine Subtype.ext (funext fun g ↦ ?_)
  simp [harishChandraIndFin_apply]

/-- `harishChandraIndFin` is additive in its right argument. -/
@[simp]
theorem harishChandraIndFin_add_right {n : ℕ} (a : Fin (n + 1))
    (f₁ : ClassFunction ℂ (GL (Fin a.val) k))
    (f₂ f₂' : ClassFunction ℂ (GL (Fin (n - a.val)) k)) :
    harishChandraIndFin a f₁ (f₂ + f₂') =
      harishChandraIndFin a f₁ f₂ + harishChandraIndFin a f₁ f₂' := by
  refine Subtype.ext (funext fun g ↦ ?_)
  simp [harishChandraIndFin_apply]

/-- `harishChandraIndFin` commutes with complex scalar multiplication in its left argument. -/
@[simp]
theorem harishChandraIndFin_smul_left {n : ℕ} (a : Fin (n + 1)) (c : ℂ)
    (f₁ : ClassFunction ℂ (GL (Fin a.val) k))
    (f₂ : ClassFunction ℂ (GL (Fin (n - a.val)) k)) :
    harishChandraIndFin a (c • f₁) f₂ = c • harishChandraIndFin a f₁ f₂ := by
  refine Subtype.ext (funext fun g ↦ ?_)
  simp [harishChandraIndFin_apply]

/-- `harishChandraIndFin` commutes with complex scalar multiplication in its right argument. -/
@[simp]
theorem harishChandraIndFin_smul_right {n : ℕ} (a : Fin (n + 1)) (c : ℂ)
    (f₁ : ClassFunction ℂ (GL (Fin a.val) k))
    (f₂ : ClassFunction ℂ (GL (Fin (n - a.val)) k)) :
    harishChandraIndFin a f₁ (c • f₂) = c • harishChandraIndFin a f₁ f₂ := by
  refine Subtype.ext (funext fun g ↦ ?_)
  simp [harishChandraIndFin_apply]

/-- Harish-Chandra restriction of a class function on `GL (n₁ ⊕ n₂) k` to `GL n₁ k × GL n₂ k`,
defined as the mean over the upper-right unipotent block `Matrix n₁ n₂ k`. -/
noncomputable def harishChandraRes {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f : ClassFunction ℂ (GL (n₁ ⊕ n₂) k))
    (a : GL n₁ k) (b : GL n₂ k) : ℂ :=
  𝔼 M : Matrix n₁ n₂ k, f.val (blockUpperGL a M b)

/-- `harishChandraRes f a b` is the mean of `f (blockUpperGL a M b)` over `M : Matrix n₁ n₂ k`. -/
theorem harishChandraRes_def {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f : ClassFunction ℂ (GL (n₁ ⊕ n₂) k))
    (a : GL n₁ k) (b : GL n₂ k) :
    harishChandraRes f a b = 𝔼 M : Matrix n₁ n₂ k, f.val (blockUpperGL a M b) :=
  (rfl)

/-- Harish-Chandra restriction of `0` is `0`. -/
@[simp]
theorem harishChandraRes_zero {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (a : GL n₁ k) (b : GL n₂ k) :
    harishChandraRes (0 : ClassFunction ℂ (GL (n₁ ⊕ n₂) k)) a b = 0 := by
  simp [harishChandraRes_def]

/-- Harish-Chandra restriction is additive in the class function. -/
@[simp]
theorem harishChandraRes_add {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f₁ f₂ : ClassFunction ℂ (GL (n₁ ⊕ n₂) k))
    (a : GL n₁ k) (b : GL n₂ k) :
    harishChandraRes (f₁ + f₂) a b = harishChandraRes f₁ a b + harishChandraRes f₂ a b := by
  simp [harishChandraRes_def, Finset.expect_add_distrib]

/-- Harish-Chandra restriction commutes with complex scalar multiplication. -/
@[simp]
theorem harishChandraRes_smul {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (c : ℂ) (f : ClassFunction ℂ (GL (n₁ ⊕ n₂) k))
    (a : GL n₁ k) (b : GL n₂ k) :
    harishChandraRes (c • f) a b = c * harishChandraRes f a b := by
  simp [harishChandraRes_def, Finset.mul_expect]

/-- Harish-Chandra restriction is invariant under independent conjugation in `GL n₁ k` and
`GL n₂ k`. -/
theorem harishChandraRes_conj {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f : ClassFunction ℂ (GL (n₁ ⊕ n₂) k))
    (a x : GL n₁ k) (b y : GL n₂ k) :
    harishChandraRes f (x * a * x⁻¹) (y * b * y⁻¹) = harishChandraRes f a b := by
  let eM : Matrix n₁ n₂ k ≃ Matrix n₁ n₂ k :=
    { toFun := fun M ↦ (x : Matrix n₁ n₁ k) * M * ((y⁻¹ : GL n₂ k) : Matrix n₂ n₂ k)
      invFun := fun M ↦ ((x⁻¹ : GL n₁ k) : Matrix n₁ n₁ k) * M * (y : Matrix n₂ n₂ k)
      left_inv := fun M ↦ by simp [Matrix.mul_assoc]
      right_inv := fun M ↦ by simp [Matrix.mul_assoc] }
  let d : GL (n₁ ⊕ n₂) k := blockUpperGL x 0 y
  rw [harishChandraRes_def, harishChandraRes_def]
  refine (Fintype.expect_equiv eM _ _ fun M ↦ ?_).symm
  have hconj : d * blockUpperGL a M b * d⁻¹ =
      blockUpperGL (x * a * x⁻¹) (eM M) (y * b * y⁻¹) := by
    rw [mul_inv_eq_iff_eq_mul]
    ext i j
    simp [d, eM, fromBlocks_multiply, Matrix.mul_assoc]
  exact (ClassFunction.apply_conj f d (blockUpperGL a M b)).symm.trans (congrArg f.val hconj)

/-- Harish-Chandra restriction bundled as a class function on `GL n₁ k × GL n₂ k`. -/
noncomputable def harishChandraResClassFunction {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f : ClassFunction ℂ (GL (n₁ ⊕ n₂) k)) :
    ClassFunction ℂ (GL n₁ k × GL n₂ k) :=
  ⟨fun p ↦ harishChandraRes f p.fst p.snd, ClassFunction.mem_iff.mpr fun ⟨x, y⟩ ⟨a, b⟩ ↦
    harishChandraRes_conj f x a y b⟩

/-- Evaluation of `harishChandraResClassFunction` at `(a, b)` is `harishChandraRes f a b`. -/
@[simp]
theorem harishChandraResClassFunction_apply {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f : ClassFunction ℂ (GL (n₁ ⊕ n₂) k))
    (a : GL n₁ k) (b : GL n₂ k) :
    (harishChandraResClassFunction f).val (a, b) = harishChandraRes f a b := by
  rw [harishChandraResClassFunction]

/-- `harishChandraResClassFunction` maps `0` to `0`. -/
@[simp]
theorem harishChandraResClassFunction_zero {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] :
    harishChandraResClassFunction (0 : ClassFunction ℂ (GL (n₁ ⊕ n₂) k)) = 0 := by
  refine Subtype.ext (funext fun ⟨a, b⟩ ↦ ?_)
  simp

/-- `harishChandraResClassFunction` is additive. -/
@[simp]
theorem harishChandraResClassFunction_add {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f₁ f₂ : ClassFunction ℂ (GL (n₁ ⊕ n₂) k)) :
    harishChandraResClassFunction (f₁ + f₂) =
      harishChandraResClassFunction f₁ + harishChandraResClassFunction f₂ := by
  refine Subtype.ext (funext fun ⟨a, b⟩ ↦ ?_)
  simp

/-- `harishChandraResClassFunction` commutes with complex scalar multiplication. -/
@[simp]
theorem harishChandraResClassFunction_smul {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (c : ℂ) (f : ClassFunction ℂ (GL (n₁ ⊕ n₂) k)) :
    harishChandraResClassFunction (c • f) = c • harishChandraResClassFunction f := by
  refine Subtype.ext (funext fun ⟨a, b⟩ ↦ ?_)
  simp [smul_eq_mul]

/-- Restricting the Hall-algebra product `rankPart #n₁ F * rankPart #n₂ H` to `GL (n₁ ⊕ n₂) k`
gives the Harish-Chandra induction `harishChandraInd (F.toClassFunction n₁) (H.toClassFunction n₂)`.
-/
theorem toClassFunction_rankPart_mul_rankPart_eq_harishChandraInd {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (F H : HallAlgebra k) :
    (rankPart (Fintype.card n₁) F * rankPart (Fintype.card n₂) H).toClassFunction (n₁ ⊕ n₂) =
      harishChandraInd (F.toClassFunction n₁) (H.toClassFunction n₂) := by
  let e₁ : {i : n₁ ⊕ n₂ // Sum.isRight i = false} ≃ n₁ :=
    (Equiv.subtypeEquivRight fun _ ↦ Sum.isRight_eq_false).trans Equiv.sumIsLeft
  have hc₁ : Fintype.card {i : n₁ ⊕ n₂ // Sum.isRight i = false} = Fintype.card n₁ :=
    Fintype.card_congr e₁
  have hc₂ : Fintype.card {i : n₁ ⊕ n₂ // Sum.isRight i = true} = Fintype.card n₂ :=
    Fintype.card_congr Equiv.sumIsRight
  have hprod := toClassFunction_prod_rankPart_eq_indClassFun (Sum.isRight : n₁ ⊕ n₂ → Bool)
    (fun t : Bool ↦ if t then H else F) (s := Finset.univ) (fun _ ↦ Finset.mem_univ _)
  simp only [Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true, hc₁, hc₂] at hprod
  rw [mul_comm (rankPart (Fintype.card n₂) H)] at hprod
  refine Subtype.ext (funext fun g ↦ (congrFun hprod g).trans ?_)
  rw [harishChandraInd_apply]
  refine congrFun (congrArg _ (funext fun p ↦ ?_)) g
  rw [sumIsRightLeviEquiv_apply_fst, sumIsRightLeviEquiv_apply_snd, mul_comm,
    toClassFunction_reindexGL F e₁, toClassFunction_reindexGL H Equiv.sumIsRight]
  refine congrArg₂ (· * ·) (congrArg (F.toClassFunction n₁).val ?_)
    (congrArg (H.toClassFunction n₂).val ?_) <;>
    exact Units.ext (Matrix.ext fun i j ↦ by
      simp [e₁, Matrix.GeneralLinearGroup.reindex, Equiv.coe_reindexGL])

/-- Restricting the Hall-algebra product `F * H` to `GL (Fin n) k` gives the sum over `a + b = n`
of the Harish-Chandra inductions `harishChandraIndFin a (F|_{GL_a}) (H|_{GL_b})`. -/
theorem toClassFunction_mul_eq_sum_harishChandraIndFin (F H : HallAlgebra k) (n : ℕ) :
    (F * H).toClassFunction (Fin n) =
      ∑ a : Fin (n + 1), harishChandraIndFin a
        (F.toClassFunction (Fin a.val)) (H.toClassFunction (Fin (n - a.val))) := by
  rw [← toClassFunction_rankPart (F * H) (Fin n), Fintype.card_fin, rankPart_mul,
    toClassFunction_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let e : Fin a.val ⊕ Fin (n - a.val) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (Nat.le_of_lt_succ a.isLt)))
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [toClassFunction_reindexGL _ e.symm, harishChandraIndFin_apply]
  have h := toClassFunction_rankPart_mul_rankPart_eq_harishChandraInd
    (n₁ := Fin a.val) (n₂ := Fin (n - a.val)) F H
  simp only [Fintype.card_fin] at h
  exact congrFun (congrArg Subtype.val h) (e.symm.reindexGL k g)

/-! ### The commutative ring of class functions under Harish-Chandra convolution -/

/-- The sequence of spaces `∏_{n ≥ 0} ClassFunction ℂ (GL (Fin n) k)`, endowed with pointwise
addition and Harish-Chandra convolution as multiplication. -/
@[ext]
structure GLClassFunctionSeq (k : Type*) [Field k] [Fintype k] where
  /-- The component class function on `GL (Fin n) k`. -/
  toFun : ∀ n : ℕ, ClassFunction ℂ (GL (Fin n) k)

namespace GLClassFunctionSeq

instance : Zero (GLClassFunctionSeq k) := ⟨⟨fun _ ↦ 0⟩⟩
instance : Add (GLClassFunctionSeq k) := ⟨fun f g ↦ ⟨fun n ↦ f.toFun n + g.toFun n⟩⟩
instance : Neg (GLClassFunctionSeq k) := ⟨fun f ↦ ⟨fun n ↦ -f.toFun n⟩⟩
instance : Sub (GLClassFunctionSeq k) := ⟨fun f g ↦ ⟨fun n ↦ f.toFun n - g.toFun n⟩⟩
instance : SMul ℕ (GLClassFunctionSeq k) := ⟨fun m f ↦ ⟨fun n ↦ m • f.toFun n⟩⟩
instance : SMul ℤ (GLClassFunctionSeq k) := ⟨fun m f ↦ ⟨fun n ↦ m • f.toFun n⟩⟩

noncomputable instance : One (GLClassFunctionSeq k) :=
  ⟨⟨fun n ↦ (1 : HallAlgebra k).toClassFunction (Fin n)⟩⟩

noncomputable instance : Mul (GLClassFunctionSeq k) :=
  ⟨fun f g ↦ ⟨fun n ↦ ∑ a : Fin (n + 1),
    harishChandraIndFin a (f.toFun a.val) (g.toFun (n - a.val))⟩⟩

noncomputable instance : Pow (GLClassFunctionSeq k) ℕ := ⟨fun f m ↦ npowRec m f⟩
noncomputable instance : NatCast (GLClassFunctionSeq k) :=
  ⟨fun m ↦ ⟨fun n ↦ (m : HallAlgebra k).toClassFunction (Fin n)⟩⟩
noncomputable instance : IntCast (GLClassFunctionSeq k) :=
  ⟨fun m ↦ ⟨fun n ↦ (m : HallAlgebra k).toClassFunction (Fin n)⟩⟩

/-- Componentwise value of `0 : GLClassFunctionSeq k`. -/
@[simp] theorem toFun_zero (n : ℕ) : (0 : GLClassFunctionSeq k).toFun n = 0 := (rfl)

/-- Componentwise value of `f + g` in `GLClassFunctionSeq k`. -/
@[simp] theorem toFun_add (f g : GLClassFunctionSeq k) (n : ℕ) :
    (f + g).toFun n = f.toFun n + g.toFun n := (rfl)

/-- Componentwise value of `-f` in `GLClassFunctionSeq k`. -/
@[simp] theorem toFun_neg (f : GLClassFunctionSeq k) (n : ℕ) : (-f).toFun n = -f.toFun n := (rfl)

/-- Componentwise value of `f - g` in `GLClassFunctionSeq k`. -/
@[simp] theorem toFun_sub (f g : GLClassFunctionSeq k) (n : ℕ) :
    (f - g).toFun n = f.toFun n - g.toFun n := (rfl)

-- Not `@[simp]`: in a `CommRing`, `simp` rewrites `m • f` via `nsmul_eq_mul` / `zsmul_eq_mul`
-- and `toFun_mul`, so tagging `toFun_nsmul` / `toFun_zsmul` with `@[simp]` fails `simpNF`.

/-- Componentwise value of `m • f` for `m : ℕ` in `GLClassFunctionSeq k`. -/
theorem toFun_nsmul (m : ℕ) (f : GLClassFunctionSeq k) (n : ℕ) :
    (m • f).toFun n = m • f.toFun n := (rfl)

/-- Componentwise value of `m • f` for `m : ℤ` in `GLClassFunctionSeq k`. -/
theorem toFun_zsmul (m : ℤ) (f : GLClassFunctionSeq k) (n : ℕ) :
    (m • f).toFun n = m • f.toFun n := (rfl)

/-- Componentwise value of `1 : GLClassFunctionSeq k`. -/
@[simp] theorem toFun_one (n : ℕ) :
    (1 : GLClassFunctionSeq k).toFun n = (1 : HallAlgebra k).toClassFunction (Fin n) := (rfl)

/-- Componentwise value of the Harish-Chandra convolution `f * g` in `GLClassFunctionSeq k`. -/
@[simp] theorem toFun_mul (f g : GLClassFunctionSeq k) (n : ℕ) :
    (f * g).toFun n = ∑ a : Fin (n + 1),
      harishChandraIndFin a (f.toFun a.val) (g.toFun (n - a.val)) := (rfl)

/-- Componentwise value of `(m : GLClassFunctionSeq k)` for `m : ℕ`. -/
@[simp] theorem toFun_natCast (m : ℕ) (n : ℕ) :
    (m : GLClassFunctionSeq k).toFun n = (m : HallAlgebra k).toClassFunction (Fin n) := (rfl)

/-- Componentwise value of `(m : GLClassFunctionSeq k)` for `m : ℤ`. -/
@[simp] theorem toFun_intCast (m : ℤ) (n : ℕ) :
    (m : GLClassFunctionSeq k).toFun n = (m : HallAlgebra k).toClassFunction (Fin n) := (rfl)

private theorem mk_toClassFunction_zero :
    (⟨fun n ↦ (0 : HallAlgebra k).toClassFunction (Fin n)⟩ : GLClassFunctionSeq k) = 0 :=
  GLClassFunctionSeq.ext (funext fun n ↦ toClassFunction_zero (Fin n))

private theorem mk_toClassFunction_add (F H : HallAlgebra k) :
    (⟨fun n ↦ (F + H).toClassFunction (Fin n)⟩ : GLClassFunctionSeq k) =
      ⟨fun n ↦ F.toClassFunction (Fin n)⟩ + ⟨fun n ↦ H.toClassFunction (Fin n)⟩ :=
  GLClassFunctionSeq.ext (funext fun n ↦ toClassFunction_add F H (Fin n))

private theorem mk_toClassFunction_mul (F H : HallAlgebra k) :
    (⟨fun n ↦ (F * H).toClassFunction (Fin n)⟩ : GLClassFunctionSeq k) =
      ⟨fun n ↦ F.toClassFunction (Fin n)⟩ * ⟨fun n ↦ H.toClassFunction (Fin n)⟩ :=
  GLClassFunctionSeq.ext (funext fun n ↦ toClassFunction_mul_eq_sum_harishChandraIndFin F H n)

private theorem mk_toClassFunction_surjective :
    Function.Surjective (fun F : HallAlgebra k ↦
      (⟨fun n ↦ F.toClassFunction (Fin n)⟩ : GLClassFunctionSeq k)) := fun f ↦
  ⟨ofClassFunction f.toFun, GLClassFunctionSeq.ext (funext fun n ↦
    toClassFunction_ofClassFunction f.toFun n)⟩

noncomputable instance : CommRing (GLClassFunctionSeq k) :=
  let φ : HallAlgebra k → GLClassFunctionSeq k := fun F ↦ ⟨fun n ↦ F.toClassFunction (Fin n)⟩
  let fAdd (n : ℕ) : HallAlgebra k →+ ClassFunction ℂ (GL (Fin n) k) :=
    { toFun := fun F ↦ F.toClassFunction (Fin n)
      map_zero' := toClassFunction_zero (Fin n)
      map_add' := fun F H ↦ toClassFunction_add F H (Fin n) }
  have hneg (F : HallAlgebra k) : φ (-F) = -φ F :=
    GLClassFunctionSeq.ext (funext fun n ↦ (fAdd n).map_neg F)
  have hsub (F H : HallAlgebra k) : φ (F - H) = φ F - φ H :=
    GLClassFunctionSeq.ext (funext fun n ↦ (fAdd n).map_sub F H)
  have hnsmul (m : ℕ) (F : HallAlgebra k) : φ (m • F) = m • φ F :=
    GLClassFunctionSeq.ext (funext fun n ↦ (fAdd n).map_nsmul m F)
  have hzsmul (m : ℤ) (F : HallAlgebra k) : φ (m • F) = m • φ F :=
    GLClassFunctionSeq.ext (funext fun n ↦ (fAdd n).map_zsmul m F)
  have hmul (F H : HallAlgebra k) : φ (F * H) = φ F * φ H := by exact mk_toClassFunction_mul F H
  have hpow (F : HallAlgebra k) (m : ℕ) : φ (F ^ m) = (φ F) ^ m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      -- `Pow (GLClassFunctionSeq k) ℕ` is defined via `npowRec`, so `x ^ (m + 1) = x ^ m * x`.
      rw [pow_succ, hmul, ih]
      rfl
  (by exact mk_toClassFunction_surjective : Function.Surjective φ).commRing φ
    (by exact mk_toClassFunction_zero) rfl
    (by exact mk_toClassFunction_add) hmul
    hneg hsub hnsmul hzsmul hpow (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Componentwise value of `f ^ (m + 1)` in `GLClassFunctionSeq k`. -/
@[simp] theorem toFun_pow_succ (f : GLClassFunctionSeq k) (m n : ℕ) :
    (f ^ (m + 1)).toFun n = ∑ a : Fin (n + 1),
      harishChandraIndFin a ((f ^ m).toFun a.val) (f.toFun (n - a.val)) := by
  rw [pow_succ, toFun_mul]

end GLClassFunctionSeq

/-- Restriction from `HallAlgebra k` to the ring `GLClassFunctionSeq k` of class functions on all
`GL (Fin n) k` with Harish-Chandra convolution. -/
noncomputable def toClassFunctionRingHom : HallAlgebra k →+* GLClassFunctionSeq k where
  toFun F := ⟨fun n ↦ F.toClassFunction (Fin n)⟩
  map_one' := rfl
  map_mul' F H := GLClassFunctionSeq.mk_toClassFunction_mul F H
  map_zero' := GLClassFunctionSeq.mk_toClassFunction_zero
  map_add' F H := GLClassFunctionSeq.mk_toClassFunction_add F H

/-- The `n`-th component of `toClassFunctionRingHom F` is `F.toClassFunction (Fin n)`. -/
@[simp]
theorem toClassFunctionRingHom_apply (F : HallAlgebra k) (n : ℕ) :
    (toClassFunctionRingHom F).toFun n = F.toClassFunction (Fin n) :=
  (rfl)

/-- `toClassFunctionRingHom` is surjective. -/
theorem toClassFunctionRingHom_surjective :
    Function.Surjective (toClassFunctionRingHom (k := k)) :=
  GLClassFunctionSeq.mk_toClassFunction_surjective

/-- The kernel of `toClassFunctionRingHom` consists of the functions vanishing on every invertible
similarity class. -/
theorem mem_ker_toClassFunctionRingHom_iff (F : HallAlgebra k) :
    F ∈ RingHom.ker (toClassFunctionRingHom (k := k)) ↔
      ∀ c : SimilarityClass k, IsUnit c.rep → F c = 0 := by
  rw [RingHom.mem_ker, GLClassFunctionSeq.ext_iff, funext_iff]
  exact forall_toClassFunction_eq_zero_iff F

/-! ### Cuspidality and Harish-Chandra adjunction -/

/-- On invertible classes, the Hall block average `δF(a, b)` equals the Harish-Chandra restriction
`harishChandraRes (F.toClassFunction (n₁ ⊕ n₂)) a b`. -/
theorem blockAverage_toLin'_eq_harishChandraRes {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (F : HallAlgebra k) (a : GL n₁ k) (b : GL n₂ k) :
    blockAverage F (ofEnd (toLin' (a : Matrix n₁ n₁ k))) (ofEnd (toLin' (b : Matrix n₂ n₂ k))) =
      harishChandraRes (F.toClassFunction (n₁ ⊕ n₂)) a b := by
  rw [blockAverage_toLin', harishChandraRes_def]
  refine Finset.expect_congr rfl fun M _ ↦ ?_
  rw [toClassFunction_apply F (blockUpperGL a M b), coe_blockUpperGL]

/-- If `F : HallAlgebra k` is Hall-cuspidal, then `harishChandraRes (F.toClassFunction (n₁ ⊕ n₂))`
vanishes whenever `n₁` and `n₂` are nonempty. -/
theorem IsCuspidal.harishChandraRes_eq_zero {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Nonempty n₁] [Nonempty n₂] {F : HallAlgebra k}
    (hF : F.IsCuspidal) (a : GL n₁ k) (b : GL n₂ k) :
    harishChandraRes (F.toClassFunction (n₁ ⊕ n₂)) a b = 0 := by
  rw [← blockAverage_toLin'_eq_harishChandraRes]
  exact hF.blockAverage_eq_zero (by simp [Fintype.card_ne_zero]) (by simp [Fintype.card_ne_zero])

/-- A class function `Y` on `GL (Fin n) k` has cuspidal extension by zero to `HallAlgebra k` if and
only if its Harish-Chandra restrictions `harishChandraRes` vanish for every nontrivial split
`m₁ + m₂ = n`. -/
theorem isCuspidal_extendByZero_iff {n : ℕ} (Y : ClassFunction ℂ (GL (Fin n) k)) :
    (extendByZero (Fin n) Y).IsCuspidal ↔
      ∀ (m₁ m₂ : ℕ) (h : m₁ + m₂ = n), m₁ ≠ 0 → m₂ ≠ 0 →
        ∀ (a : GL (Fin m₁) k) (b : GL (Fin m₂) k),
          harishChandraRes
            (ClassFunction.comap ((finSumFinEquiv.trans (finCongr h)).reindexGL k).toMonoidHom Y)
            a b = 0 := by
  refine ⟨fun hY m₁ m₂ h hm₁ hm₂ a b ↦ ?_, fun hY ↦ isCuspidal_iff.mpr fun a b ha hb ↦ ?_⟩
  · have : Nonempty (Fin m₁) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm₁)
    have : Nonempty (Fin m₂) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm₂)
    let e : Fin m₁ ⊕ Fin m₂ ≃ Fin n := finSumFinEquiv.trans (finCongr h)
    have heq : (extendByZero (Fin n) Y).toClassFunction (Fin m₁ ⊕ Fin m₂) =
        ClassFunction.comap (e.reindexGL k).toMonoidHom Y := Subtype.ext (funext fun g ↦ by
      rw [toClassFunction_reindexGL _ e, toClassFunction_extendByZero, ClassFunction.comap_apply,
        MulEquiv.coe_toMonoidHom])
    rw [← heq]
    exact hY.harishChandraRes_eq_zero a b
  · -- Rewrite `blockAverage` in matrix coordinates using the chosen representatives of `a` and `b`.
    rw [← ofEnd_rep a, ← ofEnd_rep b, ← LinearMap.mulVecLin_toMatrix' a.rep,
      ← LinearMap.mulVecLin_toMatrix' b.rep, ← Matrix.toLin'_apply', ← Matrix.toLin'_apply',
      blockAverage_toLin']
    -- Case 1: dimension mismatch (`a.dim + b.dim ≠ n`), so every block summand lies outside the
    -- support of `extendByZero (Fin n) Y`.
    by_cases hdim : a.dim + b.dim = n
    · -- Case 2: both diagonal blocks are invertible, so the average reduces to `harishChandraRes`.
      by_cases hunit : IsUnit (LinearMap.toMatrix' a.rep) ∧ IsUnit (LinearMap.toMatrix' b.rep)
      · let e : Fin a.dim ⊕ Fin b.dim ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
        have hzero := hY a.dim b.dim hdim ha hb hunit.left.unit hunit.right.unit
        rw [harishChandraRes_def] at hzero
        refine (Finset.expect_congr rfl fun M _ ↦ ?_).trans hzero
        let g : GL (Fin a.dim ⊕ Fin b.dim) k := blockUpperGL hunit.left.unit M hunit.right.unit
        have hg : ofEnd (toLin' (fromBlocks (LinearMap.toMatrix' a.rep) M 0
            (LinearMap.toMatrix' b.rep))) = ofEnd (toLin' ((e.reindexGL k g : GL (Fin n) k) :
            Matrix (Fin n) (Fin n) k)) := by
          rw [Equiv.coe_reindexGL, ofEnd_toLin'_submatrix e.symm, coe_blockUpperGL,
            IsUnit.unit_spec, IsUnit.unit_spec]
        rw [hg, Matrix.toLin'_apply', extendByZero_ofEnd_mulVecLin, ClassFunction.comap_apply,
          MulEquiv.coe_toMonoidHom]
      · -- Case 3: at least one diagonal block is singular, so no upper-triangular extension is a
        -- unit and `extendByZero` vanishes on every summand.
        exact Finset.expect_eq_zero fun M _ ↦ extendByZero_eq_zero_of_not_isUnit Y fun hu ↦
          hunit (isUnit_of_isUnit_rep_ofEnd_fromBlocks_zero₂₁ hu)
    · refine Finset.expect_eq_zero fun M _ ↦ extendByZero_eq_zero_of_dim_ne Y ?_
      simpa only [dim_ofEnd_toLin', Fintype.card_sum, Fintype.card_fin] using hdim

/-- On invertible classes, `mulAdjoint #n₂ f F` pairs `f` on `GL n₂ k` with the Harish-Chandra
restriction `harishChandraRes (F.toClassFunction (n₁ ⊕ n₂))`. -/
theorem mulAdjoint_toLin'_eq_expect_harishChandraRes [DecidableEq k] {n₁ n₂ : Type*} [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (f F : HallAlgebra k) (a : GL n₁ k) :
    mulAdjoint (Fintype.card n₂) f F (ofEnd (toLin' (a : Matrix n₁ n₁ k))) =
      𝔼 b : GL n₂ k, conj ((f.toClassFunction n₂).val b) *
        harishChandraRes (F.toClassFunction (n₁ ⊕ n₂)) a b := by
  rw [mulAdjoint_apply, ← expect_toClassFunction_eq_rankInner n₂]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  rw [toClassFunction_apply (blockAverage F _), blockAverage_toLin'_eq_harishChandraRes]

/-- **Harish-Chandra adjunction on invertible class functions.** On `GL (n₁ ⊕ n₂) k`, two-block
Harish-Chandra induction `harishChandraInd` is left adjoint to Harish-Chandra restriction
`harishChandraRes`. -/
theorem expect_conj_harishChandraInd_mul [DecidableEq k] {n₁ n₂ : Type*} [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (f₁ : ClassFunction ℂ (GL n₁ k))
    (f₂ : ClassFunction ℂ (GL n₂ k)) (h : ClassFunction ℂ (GL (n₁ ⊕ n₂) k)) :
    𝔼 g : GL (n₁ ⊕ n₂) k, conj ((harishChandraInd f₁ f₂).val g) * h.val g =
      𝔼 a : GL n₁ k, 𝔼 b : GL n₂ k, conj (f₁.val a * f₂.val b) * harishChandraRes h a b := by
  let F₁ := extendByZero n₁ f₁
  let F₂ := extendByZero n₂ f₂
  let H := extendByZero (n₁ ⊕ n₂) h
  have hind : (F₁ * F₂).toClassFunction (n₁ ⊕ n₂) = harishChandraInd f₁ f₂ := by
    have h1 : F₁ = rankPart (Fintype.card n₁) F₁ := (rankPart_extendByZero f₁).symm
    have h2 : F₂ = rankPart (Fintype.card n₂) F₂ := (rankPart_extendByZero f₂).symm
    rw [h1, h2, toClassFunction_rankPart_mul_rankPart_eq_harishChandraInd,
      toClassFunction_extendByZero, toClassFunction_extendByZero]
  have hadj := rankInner_mul_eq_rankInner_mulAdjoint (d := Fintype.card n₂) (Fintype.card n₁)
    (f := F₂) (fun _ hc ↦ extendByZero_eq_zero_of_dim_ne f₂ hc) F₁ H
  rw [mul_comm F₂ F₁, add_comm, ← Fintype.card_sum, ← expect_toClassFunction_eq_rankInner (n₁ ⊕ n₂),
    hind, toClassFunction_extendByZero, ← expect_toClassFunction_eq_rankInner n₁] at hadj
  rw [hadj]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  rw [toClassFunction_extendByZero, toClassFunction_apply,
    mulAdjoint_toLin'_eq_expect_harishChandraRes, toClassFunction_extendByZero,
    toClassFunction_extendByZero, Finset.mul_expect]
  exact Finset.expect_congr rfl fun b _ ↦ by rw [map_mul, mul_assoc]

end TauCeti.HallAlgebra
