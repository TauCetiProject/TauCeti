/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Logic.Equiv.Sum
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction

/-!
# Harish-Chandra induction, restriction, and the ring of class functions on `GL_n(k)`

Let `k` be a finite field. For finite index types `n₁` and `n₂`, the two-block upper-triangular
parabolic subgroup `P = blockTriangularGroup k (Sum.elim (fun _ : n₁ ↦ false) (fun _ : n₂ ↦ true))`
of `GL (n₁ ⊕ n₂) k` defines Harish-Chandra induction `hcInd` from pairs of class functions on
`GL n₁ k` and `GL n₂ k` to class functions on `GL (n₁ ⊕ n₂) k`, and Harish-Chandra restriction
`hcRes` (bundled as a class function `hcResClassFunction` on `GL n₁ k × GL n₂ k`) in the reverse
direction by averaging over the upper-right unipotent block `Matrix n₁ n₂ k`.

This file compares the Hall algebra `TauCeti.HallAlgebra k` with the commutative ring
`GLClassFunctionSeq k` of sequences of complex class functions on `GL (Fin n) k` equipped with
Harish-Chandra convolution:

* `TauCeti.HallAlgebra.hcInd`, `TauCeti.HallAlgebra.hcRes`, `TauCeti.HallAlgebra.hcRes_conj`, and
  `TauCeti.HallAlgebra.hcResClassFunction`: two-block Harish-Chandra induction and restriction.
* `TauCeti.HallAlgebra.toClassFunction_rankPart_mul_rankPart_eq_hcInd` and
  `TauCeti.HallAlgebra.toClassFunction_mul_eq_sum_hcInd`: restriction sends the Hall-algebra
  product `F * H` in rank `n` to the sum over `a + b = n` of `hcInd (F|_{GL_a}) (H|_{GL_b})`.
* `TauCeti.HallAlgebra.GLClassFunctionSeq`, `TauCeti.HallAlgebra.toClassFunctionRingHom`,
  `TauCeti.HallAlgebra.surjective_toClassFunctionRingHom`, and
  `TauCeti.HallAlgebra.mem_ker_toClassFunctionRingHom_iff`: the commutative ring of sequences of
  class functions on `GL (Fin n) k` with Harish-Chandra convolution, and the surjective ring
  homomorphism from `HallAlgebra k` whose kernel consists of functions vanishing on all invertible
  similarity classes.
* `TauCeti.HallAlgebra.blockAverage_toLin'_eq_hcRes`,
  `TauCeti.HallAlgebra.IsCuspidal.hcRes_eq_zero`,
  `TauCeti.HallAlgebra.isCuspidal_extendByZero_iff`, and
  `TauCeti.HallAlgebra.mulAdjoint_toLin'_eq_expect_hcRes`: on invertible classes, the Hall block
  average `δA` is Harish-Chandra restriction `hcRes`, Hall cuspidality agrees with cuspidality of
  class functions on `GL_n(k)`, and `∂_{d,f} A` pairs `f` with `hcRes`.
* `TauCeti.HallAlgebra.expect_conj_hcInd_mul`: Harish-Chandra adjunction between `hcInd` and
  `hcRes` on invertible class functions.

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
`GL (n₁ ⊕ n₂) k`, induced from the two-block upper-triangular parabolic subgroup. -/
noncomputable def hcInd {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (f₁ : ClassFunction ℂ (GL n₁ k)) (f₂ : ClassFunction ℂ (GL n₂ k)) :
    ClassFunction ℂ (GL (n₁ ⊕ n₂) k) :=
  let b : n₁ ⊕ n₂ → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
  (blockTriangularGroup k b).indClassFunction
    ⟨fun p ↦ f₁.val ((Equiv.sumElimFalseEquiv n₁ n₂).reindexGL k
          (BlockTriangularGroup.diagBlock b false p)) *
        f₂.val ((Equiv.sumElimTrueEquiv n₁ n₂).reindexGL k
          (BlockTriangularGroup.diagBlock b true p)),
      ClassFunction.mem_iff.mpr fun p q ↦ by
        simp only [map_mul, map_inv]
        exact congrArg₂ (· * ·) (ClassFunction.apply_conj f₁ _ _)
          (ClassFunction.apply_conj f₂ _ _)⟩

/-- Harish-Chandra restriction of a class function on `GL (n₁ ⊕ n₂) k` to `GL n₁ k × GL n₂ k`,
defined as the mean over the upper-right unipotent block `Matrix n₁ n₂ k`. -/
noncomputable def hcRes {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (f : ClassFunction ℂ (GL (n₁ ⊕ n₂) k)) (a : GL n₁ k) (b : GL n₂ k) : ℂ :=
  𝔼 M : Matrix n₁ n₂ k, f.val ((isUnit_fromBlocks_zero₂₁
    (A := (a : Matrix n₁ n₁ k)) (B := M) (D := (b : Matrix n₂ n₂ k))).mpr ⟨a.isUnit, b.isUnit⟩).unit

/-- Harish-Chandra restriction is invariant under independent conjugation in `GL n₁ k` and
`GL n₂ k`. -/
theorem hcRes_conj {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (f : ClassFunction ℂ (GL (n₁ ⊕ n₂) k)) (a x : GL n₁ k) (b y : GL n₂ k) :
    hcRes f (x * a * x⁻¹) (y * b * y⁻¹) = hcRes f a b := by
  let eM : Matrix n₁ n₂ k ≃ Matrix n₁ n₂ k :=
    { toFun := fun M ↦ (x : Matrix n₁ n₁ k) * M * ((y⁻¹ : GL n₂ k) : Matrix n₂ n₂ k)
      invFun := fun M ↦ ((x⁻¹ : GL n₁ k) : Matrix n₁ n₁ k) * M * (y : Matrix n₂ n₂ k)
      left_inv := fun M ↦ by simp [Matrix.mul_assoc]
      right_inv := fun M ↦ by simp [Matrix.mul_assoc] }
  let d : GL (n₁ ⊕ n₂) k := (isUnit_fromBlocks_zero₂₁ (A := (x : Matrix n₁ n₁ k)) (B := 0)
    (D := (y : Matrix n₂ n₂ k)).mpr ⟨x.isUnit, y.isUnit⟩).unit
  rw [hcRes, hcRes]
  refine (Fintype.expect_equiv eM _ _ fun M ↦ ?_).symm
  let g : GL (n₁ ⊕ n₂) k := (isUnit_fromBlocks_zero₂₁ (A := (a : Matrix n₁ n₁ k)) (B := M)
    (D := (b : Matrix n₂ n₂ k)).mpr ⟨a.isUnit, b.isUnit⟩).unit
  let g' : GL (n₁ ⊕ n₂) k := (isUnit_fromBlocks_zero₂₁ (A := ((x * a * x⁻¹ : GL n₁ k) :
    Matrix n₁ n₁ k)) (B := eM M) (D := ((y * b * y⁻¹ : GL n₂ k) : Matrix n₂ n₂ k)).mpr
    ⟨(x * a * x⁻¹).isUnit, (y * b * y⁻¹).isUnit⟩).unit
  have hconj : d * g * d⁻¹ = g' := by
    rw [mul_inv_eq_iff_eq_mul]
    ext i j
    simp [d, g, g', eM, fromBlocks_multiply, Matrix.mul_assoc]
  exact (ClassFunction.apply_conj f d g).symm.trans (congrArg f.val hconj)

/-- Harish-Chandra restriction bundled as a class function on `GL n₁ k × GL n₂ k`. -/
noncomputable def hcResClassFunction {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f : ClassFunction ℂ (GL (n₁ ⊕ n₂) k)) :
    ClassFunction ℂ (GL n₁ k × GL n₂ k) :=
  ⟨fun p ↦ hcRes f p.fst p.snd, ClassFunction.mem_iff.mpr fun ⟨x, y⟩ ⟨a, b⟩ ↦
    hcRes_conj f x a y b⟩

/-- Evaluation of `hcResClassFunction` at `(a, b)` is `hcRes f a b`. -/
@[simp]
theorem hcResClassFunction_apply {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f : ClassFunction ℂ (GL (n₁ ⊕ n₂) k))
    (a : GL n₁ k) (b : GL n₂ k) : (hcResClassFunction f).val (a, b) = hcRes f a b := by
  rw [hcResClassFunction]

/-- Restricting the Hall-algebra product `rankPart #n₁ F * rankPart #n₂ H` to `GL (n₁ ⊕ n₂) k`
gives the Harish-Chandra induction `hcInd (F.toClassFunction n₁) (H.toClassFunction n₂)`. -/
theorem toClassFunction_rankPart_mul_rankPart_eq_hcInd {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (F H : HallAlgebra k) :
    (rankPart (Fintype.card n₁) F * rankPart (Fintype.card n₂) H).toClassFunction (n₁ ⊕ n₂) =
      hcInd (F.toClassFunction n₁) (H.toClassFunction n₂) := by
  let b : n₁ ⊕ n₂ → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
  have hc₁ : Fintype.card {i : n₁ ⊕ n₂ // b i = false} = Fintype.card n₁ :=
    Fintype.card_congr (Equiv.sumElimFalseEquiv n₁ n₂)
  have hc₂ : Fintype.card {i : n₁ ⊕ n₂ // b i = true} = Fintype.card n₂ :=
    Fintype.card_congr (Equiv.sumElimTrueEquiv n₁ n₂)
  have hprod := toClassFunction_prod_rankPart_eq_indClassFun b
    (fun t : Bool ↦ if t then H else F) (s := Finset.univ) (fun _ ↦ Finset.mem_univ _)
  simp only [Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true, hc₁, hc₂] at hprod
  rw [mul_comm (rankPart (Fintype.card n₂) H)] at hprod
  refine Subtype.ext (hprod.trans ?_)
  ext g
  rw [hcInd, Subgroup.indClassFunction_apply]
  congr 1
  ext p
  rw [toClassFunction_reindexGL F (Equiv.sumElimFalseEquiv n₁ n₂),
    toClassFunction_reindexGL H (Equiv.sumElimTrueEquiv n₁ n₂), mul_comm]

/-- Restricting the Hall-algebra product `F * H` to `GL (Fin n) k` gives the sum over `a + b = n`
of the Harish-Chandra inductions `hcInd (F|_{GL_a}) (H|_{GL_b})`. -/
theorem toClassFunction_mul_eq_sum_hcInd (F H : HallAlgebra k) (n : ℕ) :
    (F * H).toClassFunction (Fin n) =
      ∑ a : Fin (n + 1), ClassFunction.comap
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel'
          (Nat.le_of_lt_succ a.isLt)))).symm.reindexGL k).toMonoidHom
        (hcInd (F.toClassFunction (Fin a.val)) (H.toClassFunction (Fin (n - a.val)))) := by
  rw [← toClassFunction_rankPart (F * H) (Fin n), Fintype.card_fin, rankPart_mul,
    toClassFunction_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let e : Fin a.val ⊕ Fin (n - a.val) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (Nat.le_of_lt_succ a.isLt)))
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [toClassFunction_reindexGL _ e.symm]
  have h := toClassFunction_rankPart_mul_rankPart_eq_hcInd
    (n₁ := Fin a.val) (n₂ := Fin (n - a.val)) F H
  simp only [Fintype.card_fin] at h
  simpa only [ClassFunction.comap_apply, MulEquiv.coe_toMonoidHom] using
    congrFun (congrArg Subtype.val h) (e.symm.reindexGL k g)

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

noncomputable instance : One (GLClassFunctionSeq k) :=
  ⟨⟨fun n ↦ (1 : HallAlgebra k).toClassFunction (Fin n)⟩⟩

noncomputable instance : Mul (GLClassFunctionSeq k) :=
  ⟨fun f g ↦ ⟨fun n ↦ ∑ a : Fin (n + 1), ClassFunction.comap
    ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel'
      (Nat.le_of_lt_succ a.isLt)))).symm.reindexGL k).toMonoidHom
    (hcInd (f.toFun a.val) (g.toFun (n - a.val)))⟩⟩

noncomputable instance : CommRing (GLClassFunctionSeq k) :=
  let φ : HallAlgebra k → GLClassFunctionSeq k := fun F ↦ ⟨fun n ↦ F.toClassFunction (Fin n)⟩
  have hφ : Function.Surjective φ := fun f ↦
    ⟨ofClassFunction f.toFun, GLClassFunctionSeq.ext (funext fun n ↦
      toClassFunction_ofClassFunction f.toFun n)⟩
  have h0 : φ 0 = 0 := GLClassFunctionSeq.ext (funext fun n ↦ toClassFunction_zero (Fin n))
  have hadd (F H : HallAlgebra k) : φ (F + H) = φ F + φ H :=
    GLClassFunctionSeq.ext (funext fun n ↦ toClassFunction_add F H (Fin n))
  have hmul (F H : HallAlgebra k) : φ (F * H) = φ F * φ H :=
    GLClassFunctionSeq.ext (funext fun n ↦ toClassFunction_mul_eq_sum_hcInd F H n)
  { add_assoc := fun a b c ↦ by
      obtain ⟨A, rfl⟩ := hφ a; obtain ⟨B, rfl⟩ := hφ b; obtain ⟨C, rfl⟩ := hφ c
      simp only [← hadd, add_assoc]
    zero_add := fun a ↦ by obtain ⟨A, rfl⟩ := hφ a; simp only [← h0, ← hadd, zero_add]
    add_zero := fun a ↦ by obtain ⟨A, rfl⟩ := hφ a; simp only [← h0, ← hadd, add_zero]
    add_comm := fun a b ↦ by
      obtain ⟨A, rfl⟩ := hφ a; obtain ⟨B, rfl⟩ := hφ b; simp only [← hadd, add_comm]
    neg_add_cancel := fun a ↦ by
      obtain ⟨A, rfl⟩ := hφ a
      exact GLClassFunctionSeq.ext (funext fun n ↦ neg_add_cancel (A.toClassFunction (Fin n)))
    nsmul := nsmulRec
    zsmul := zsmulRec
    mul_assoc := fun a b c ↦ by
      obtain ⟨A, rfl⟩ := hφ a; obtain ⟨B, rfl⟩ := hφ b; obtain ⟨C, rfl⟩ := hφ c
      simp only [← hmul, mul_assoc]
    one_mul := fun a ↦ by obtain ⟨A, rfl⟩ := hφ a; exact (hmul 1 A).symm.trans (by rw [one_mul])
    mul_one := fun a ↦ by obtain ⟨A, rfl⟩ := hφ a; exact (hmul A 1).symm.trans (by rw [mul_one])
    left_distrib := fun a b c ↦ by
      obtain ⟨A, rfl⟩ := hφ a; obtain ⟨B, rfl⟩ := hφ b; obtain ⟨C, rfl⟩ := hφ c
      simp only [← hadd, ← hmul, left_distrib]
    right_distrib := fun a b c ↦ by
      obtain ⟨A, rfl⟩ := hφ a; obtain ⟨B, rfl⟩ := hφ b; obtain ⟨C, rfl⟩ := hφ c
      simp only [← hadd, ← hmul, right_distrib]
    zero_mul := fun a ↦ by obtain ⟨A, rfl⟩ := hφ a; rw [← h0, ← hmul, zero_mul]
    mul_zero := fun a ↦ by obtain ⟨A, rfl⟩ := hφ a; rw [← h0, ← hmul, mul_zero]
    mul_comm := fun a b ↦ by
      obtain ⟨A, rfl⟩ := hφ a; obtain ⟨B, rfl⟩ := hφ b; rw [← hmul, ← hmul, mul_comm] }

end GLClassFunctionSeq

/-- Restriction from `HallAlgebra k` to the ring `GLClassFunctionSeq k` of class functions on all
`GL (Fin n) k` with Harish-Chandra convolution. -/
noncomputable def toClassFunctionRingHom : HallAlgebra k →+* GLClassFunctionSeq k where
  toFun F := ⟨fun n ↦ F.toClassFunction (Fin n)⟩
  map_one' := rfl
  map_mul' F H := GLClassFunctionSeq.ext (funext fun n ↦ toClassFunction_mul_eq_sum_hcInd F H n)
  map_zero' := GLClassFunctionSeq.ext (funext fun n ↦ toClassFunction_zero (Fin n))
  map_add' F H := GLClassFunctionSeq.ext (funext fun n ↦ toClassFunction_add F H (Fin n))

/-- The `n`-th component of `toClassFunctionRingHom F` is `F.toClassFunction (Fin n)`. -/
@[simp]
theorem toClassFunctionRingHom_apply (F : HallAlgebra k) (n : ℕ) :
    (toClassFunctionRingHom F).toFun n = F.toClassFunction (Fin n) :=
  (rfl)

/-- `toClassFunctionRingHom` is surjective. -/
theorem surjective_toClassFunctionRingHom :
    Function.Surjective (toClassFunctionRingHom (k := k)) := fun f ↦
  ⟨ofClassFunction f.toFun, GLClassFunctionSeq.ext (funext fun n ↦
    toClassFunction_ofClassFunction f.toFun n)⟩

/-- The kernel of `toClassFunctionRingHom` consists of the functions vanishing on every invertible
similarity class. -/
theorem mem_ker_toClassFunctionRingHom_iff (F : HallAlgebra k) :
    F ∈ RingHom.ker (toClassFunctionRingHom (k := k)) ↔
      ∀ c : SimilarityClass k, IsUnit c.rep → F c = 0 := by
  rw [RingHom.mem_ker, GLClassFunctionSeq.ext_iff, funext_iff]
  exact toClassFunction_eq_zero_iff F

/-! ### Cuspidality and Harish-Chandra adjunction -/

/-- On invertible classes, the Hall block average `δF(a, b)` equals the Harish-Chandra restriction
`hcRes (F.toClassFunction (n₁ ⊕ n₂)) a b`. -/
theorem blockAverage_toLin'_eq_hcRes {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (F : HallAlgebra k) (a : GL n₁ k) (b : GL n₂ k) :
    blockAverage F (ofEnd (toLin' (a : Matrix n₁ n₁ k))) (ofEnd (toLin' (b : Matrix n₂ n₂ k))) =
      hcRes (F.toClassFunction (n₁ ⊕ n₂)) a b := by
  rw [blockAverage_toLin', hcRes]
  refine Finset.expect_congr rfl fun M _ ↦ ?_
  let u : GL (n₁ ⊕ n₂) k :=
    ((isUnit_fromBlocks_zero₂₁ (A := (a : Matrix n₁ n₁ k)) (B := M)
      (D := (b : Matrix n₂ n₂ k))).mpr ⟨a.isUnit, b.isUnit⟩).unit
  exact (toClassFunction_apply F u).symm

/-- If `F : HallAlgebra k` is Hall-cuspidal, then `hcRes (F.toClassFunction (n₁ ⊕ n₂))` vanishes
whenever `n₁` and `n₂` are nonempty. -/
theorem IsCuspidal.hcRes_eq_zero {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Nonempty n₁] [Nonempty n₂] {F : HallAlgebra k}
    (hF : F.IsCuspidal) (a : GL n₁ k) (b : GL n₂ k) :
    hcRes (F.toClassFunction (n₁ ⊕ n₂)) a b = 0 := by
  rw [← blockAverage_toLin'_eq_hcRes]
  exact hF.blockAverage_eq_zero
    (by rw [dim_ofEnd, Module.finrank_fintype_fun_eq_card]; exact Fintype.card_ne_zero)
    (by rw [dim_ofEnd, Module.finrank_fintype_fun_eq_card]; exact Fintype.card_ne_zero)

/-- A class function `Y` on `GL (Fin n) k` has cuspidal extension by zero to `HallAlgebra k` if and
only if its Harish-Chandra restrictions `hcRes` vanish for every nontrivial split `m₁ + m₂ = n`. -/
theorem isCuspidal_extendByZero_iff {n : ℕ} (Y : ClassFunction ℂ (GL (Fin n) k)) :
    (extendByZero (Fin n) Y).IsCuspidal ↔
      ∀ (m₁ m₂ : ℕ) (h : m₁ + m₂ = n), m₁ ≠ 0 → m₂ ≠ 0 →
        ∀ (a : GL (Fin m₁) k) (b : GL (Fin m₂) k),
          hcRes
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
    exact hY.hcRes_eq_zero a b
  · rw [← ofEnd_rep a, ← ofEnd_rep b, ← LinearMap.mulVecLin_toMatrix' a.rep,
      ← LinearMap.mulVecLin_toMatrix' b.rep, ← Matrix.toLin'_apply', ← Matrix.toLin'_apply',
      blockAverage_toLin']
    by_cases hdim : a.dim + b.dim = n
    · by_cases hunit : IsUnit (LinearMap.toMatrix' a.rep) ∧ IsUnit (LinearMap.toMatrix' b.rep)
      · let e : Fin a.dim ⊕ Fin b.dim ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
        have hzero := hY a.dim b.dim hdim ha hb hunit.left.unit hunit.right.unit
        rw [hcRes] at hzero
        refine (Finset.expect_congr rfl fun M _ ↦ ?_).trans hzero
        let g : GL (Fin a.dim ⊕ Fin b.dim) k :=
          (isUnit_fromBlocks_zero₂₁ (B := M).mpr ⟨hunit.left, hunit.right⟩).unit
        have hg : ofEnd (toLin' (fromBlocks (LinearMap.toMatrix' a.rep) M 0
            (LinearMap.toMatrix' b.rep))) = ofEnd (toLin' ((e.reindexGL k g : GL (Fin n) k) :
            Matrix (Fin n) (Fin n) k)) := by
          rw [Equiv.coe_reindexGL, ofEnd_toLin'_submatrix e.symm]
          rfl
        rw [hg, ← toClassFunction_apply (extendByZero (Fin n) Y), toClassFunction_extendByZero,
          ClassFunction.comap_apply, MulEquiv.coe_toMonoidHom]
        rfl
      · refine Finset.expect_eq_zero fun M _ ↦ extendByZero_eq_zero_of_not_isUnit Y fun hu ↦ ?_
        have hlin := (Module.End.isUnit_rep_ofEnd_iff _).mp hu
        have hmat : IsUnit (fromBlocks (LinearMap.toMatrix' a.rep) M 0
            (LinearMap.toMatrix' b.rep)) := by
          simpa using hlin.map Matrix.toLinAlgEquiv'.symm.toRingEquiv
        exact hunit (isUnit_fromBlocks_zero₂₁.mp hmat)
    · refine Finset.expect_eq_zero fun M _ ↦ ?_
      rw [← rankPart_extendByZero Y, rankPart_apply, Fintype.card_fin, dim_ofEnd,
        Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      exact ite_eq_right_iff.mpr fun h ↦ (hdim h).elim

/-- On invertible classes, `mulAdjoint #n₂ f F` pairs `f` on `GL n₂ k` with the Harish-Chandra
restriction `hcRes (F.toClassFunction (n₁ ⊕ n₂))`. -/
theorem mulAdjoint_toLin'_eq_expect_hcRes [DecidableEq k] {n₁ n₂ : Type*} [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (f F : HallAlgebra k) (a : GL n₁ k) :
    mulAdjoint (Fintype.card n₂) f F (ofEnd (toLin' (a : Matrix n₁ n₁ k))) =
      𝔼 b : GL n₂ k, conj ((f.toClassFunction n₂).val b) *
        hcRes (F.toClassFunction (n₁ ⊕ n₂)) a b := by
  rw [mulAdjoint_apply, ← expect_toClassFunction_eq_rankInner n₂]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  rw [toClassFunction_apply (blockAverage F _), blockAverage_toLin'_eq_hcRes]

/-- **Harish-Chandra adjunction on invertible class functions.** On `GL (n₁ ⊕ n₂) k`, two-block
Harish-Chandra induction `hcInd` is left adjoint to Harish-Chandra restriction `hcRes`. -/
theorem expect_conj_hcInd_mul [DecidableEq k] {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (f₁ : ClassFunction ℂ (GL n₁ k))
    (f₂ : ClassFunction ℂ (GL n₂ k)) (h : ClassFunction ℂ (GL (n₁ ⊕ n₂) k)) :
    𝔼 g : GL (n₁ ⊕ n₂) k, conj ((hcInd f₁ f₂).val g) * h.val g =
      𝔼 a : GL n₁ k, 𝔼 b : GL n₂ k, conj (f₁.val a * f₂.val b) * hcRes h a b := by
  let F₁ := extendByZero n₁ f₁
  let F₂ := extendByZero n₂ f₂
  let H := extendByZero (n₁ ⊕ n₂) h
  have hind : (F₁ * F₂).toClassFunction (n₁ ⊕ n₂) = hcInd f₁ f₂ := by
    have h1 : F₁ = rankPart (Fintype.card n₁) F₁ := (rankPart_extendByZero f₁).symm
    have h2 : F₂ = rankPart (Fintype.card n₂) F₂ := (rankPart_extendByZero f₂).symm
    rw [h1, h2, toClassFunction_rankPart_mul_rankPart_eq_hcInd,
      toClassFunction_extendByZero, toClassFunction_extendByZero]
  have hadj := rankInner_mul_eq_rankInner_mulAdjoint (d := Fintype.card n₂) (Fintype.card n₁)
    (f := F₂) (fun c hc ↦ by
      dsimp only [F₂]
      rw [← rankPart_extendByZero f₂, rankPart_apply]
      exact ite_eq_right_iff.mpr fun h ↦ (hc h).elim) F₁ H
  rw [mul_comm F₂ F₁, add_comm, ← Fintype.card_sum, ← expect_toClassFunction_eq_rankInner (n₁ ⊕ n₂),
    hind, toClassFunction_extendByZero, ← expect_toClassFunction_eq_rankInner n₁] at hadj
  rw [hadj]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  rw [toClassFunction_extendByZero, toClassFunction_apply, mulAdjoint_toLin'_eq_expect_hcRes,
    toClassFunction_extendByZero, toClassFunction_extendByZero, Finset.mul_expect]
  exact Finset.expect_congr rfl fun b _ ↦ by rw [map_mul, mul_assoc]

end TauCeti.HallAlgebra
