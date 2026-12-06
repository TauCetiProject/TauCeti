/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction

/-!
# Harish-Chandra induction, restriction, and the ring of class functions on `GL_n(k)`

Let `k` be a finite field. For finite index types `n₁` and `n₂`, the two-block upper-triangular
parabolic subgroup `P = blockTriangularGroup k (Sum.elim (fun _ : n₁ ↦ false) (fun _ : n₂ ↦ true))`
of `GL (n₁ ⊕ n₂) k` defines Harish-Chandra induction `hcInd` from pairs of class functions on
`GL n₁ k` and `GL n₂ k` to class functions on `GL (n₁ ⊕ n₂) k`, and Harish-Chandra restriction
`hcRes` in the reverse direction by averaging over the upper-right unipotent block `Matrix n₁ n₂ k`.

This file compares the Hall algebra `TauCeti.HallAlgebra k` with the sequence of spaces of complex
class functions on `GL_n(k)`:

* `TauCeti.HallAlgebra.extendByZero` and `TauCeti.HallAlgebra.ofClassFunction`: extension by zero
  of a class function on `GL n k` (or a sequence of class functions on `GL (Fin n) k`) to
  `HallAlgebra k`, showing that `F ↦ fun n ↦ F.toClassFunction (Fin n)` is surjective
  (`TauCeti.HallAlgebra.toClassFunction_ofClassFunction`).
* `TauCeti.HallAlgebra.toClassFunction_eq_zero_iff`: the kernel of restriction to all `GL_n(k)` is
  the ideal of functions vanishing on all invertible similarity classes.
* `TauCeti.HallAlgebra.toClassFunction_rankPart_mul_rankPart_eq_hcInd` and
  `TauCeti.HallAlgebra.toClassFunction_mul_eq_sum_hcInd`: restriction sends the Hall-algebra
  product `F * H` in rank `n` to the sum over `a + b = n` of the Harish-Chandra induced class
  functions `hcInd (F|_{GL_a}) (H|_{GL_b})`.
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

variable {k : Type*} [Field k]

/-! ### Extension by zero and kernel of restriction -/

/-- Extend a class function `Y` on `GL n k` by zero to a function on all similarity classes over
`k`. -/
noncomputable def extendByZero (n : Type*) [Fintype n] [DecidableEq n]
    (Y : ClassFunction ℂ (GL n k)) : HallAlgebra k :=
  fun c ↦
    open scoped Classical in
    if h : ∃ g : GL n k, ofEnd (toLin' (g : Matrix n n k)) = c then Y.val h.choose else 0

/-- Restricting `extendByZero n Y` back to `GL n k` recovers `Y`. -/
@[simp]
theorem toClassFunction_extendByZero {n : Type*} [Fintype n] [DecidableEq n]
    (Y : ClassFunction ℂ (GL n k)) : (extendByZero n Y).toClassFunction n = Y := by
  classical
  refine Subtype.ext (funext fun g ↦ ?_)
  have h : ∃ g' : GL n k, ofEnd (toLin' (g' : Matrix n n k)) =
      ofEnd (toLin' (g : Matrix n n k)) := ⟨g, rfl⟩
  simp only [toClassFunction_apply, extendByZero, h, ↓reduceDIte]
  exact ClassFunction.eq_of_isConj Y (isConj_of_ofEnd_toLin'_eq h.choose_spec)

/-- `extendByZero n Y` is supported in rank `Fintype.card n`. -/
@[simp]
theorem rankPart_extendByZero {n : Type*} [Fintype n] [DecidableEq n]
    (Y : ClassFunction ℂ (GL n k)) :
    rankPart (Fintype.card n) (extendByZero n Y) = extendByZero n Y := by
  classical
  refine ext fun c ↦ ?_
  rw [rankPart_apply]
  split_ifs with hdim
  · rfl
  · rw [extendByZero, dite_eq_right_iff.mpr]
    rintro ⟨g, rfl⟩
    exact absurd (by rw [dim_ofEnd, Module.finrank_fintype_fun_eq_card]) hdim

/-- Extend a sequence of class functions on `GL (Fin n) k` (for all `n : ℕ`) by zero on
non-invertible similarity classes. -/
noncomputable def ofClassFunction (f : ∀ n : ℕ, ClassFunction ℂ (GL (Fin n) k)) :
    HallAlgebra k :=
  fun c ↦ extendByZero (Fin c.dim) (f c.dim) c

/-- Restricting `ofClassFunction f` to `GL (Fin n) k` recovers `f n`, so the restriction map from
`HallAlgebra k` to `∀ n, ClassFunction ℂ (GL (Fin n) k)` is surjective. -/
@[simp]
theorem toClassFunction_ofClassFunction (f : ∀ n : ℕ, ClassFunction ℂ (GL (Fin n) k)) (n : ℕ) :
    (ofClassFunction f).toClassFunction (Fin n) = f n := by
  refine Subtype.ext (funext fun g ↦ ?_)
  have hdim : (ofEnd (toLin' (g : Matrix (Fin n) (Fin n) k))).dim = n := by
    rw [dim_ofEnd, Module.finrank_fin_fun]
  rw [toClassFunction_apply, ofClassFunction]
  have h : ∀ (m : ℕ) (_ : m = n) (c : SimilarityClass k),
      c = ofEnd (toLin' (g : Matrix (Fin n) (Fin n) k)) →
      extendByZero (Fin m) (f m) c = (f n).val g := by
    rintro m rfl _ rfl
    have hval := congrFun (congrArg Subtype.val (toClassFunction_extendByZero (f m))) g
    rw [toClassFunction_apply] at hval
    exact hval
  exact h _ hdim _ rfl

/-- An endomorphism `f` is invertible if and only if the representative of its similarity class
`ofEnd f` is invertible. -/
theorem isUnit_rep_ofEnd_iff {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : Module.End k V) : IsUnit (ofEnd f).rep ↔ IsUnit f := by
  obtain ⟨e, he⟩ := ofEnd_eq_iff.mp (ofEnd_rep (ofEnd f))
  have hconj : f = e.conj (ofEnd f).rep := LinearMap.ext fun x ↦ by
    have hx := (he (e.symm x)).symm
    rw [e.apply_symm_apply] at hx
    exact hx
  refine ⟨fun h ↦ hconj ▸ h.map (LinearEquiv.conjRingEquiv e), fun h ↦ ?_⟩
  rw [hconj] at h
  have hmap := h.map (LinearEquiv.conjRingEquiv e).symm
  rw [← (LinearEquiv.conjRingEquiv e).symm_apply_apply (ofEnd f).rep]
  exact hmap

/-- A similarity class `c` has an invertible representative if and only if it is the class of some
`g : GL (Fin c.dim) k`. -/
theorem isUnit_rep_iff (c : SimilarityClass k) :
    IsUnit c.rep ↔
      ∃ g : GL (Fin c.dim) k, ofEnd (toLin' (g : Matrix (Fin c.dim) (Fin c.dim) k)) = c := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · refine ⟨(Matrix.GeneralLinearGroup.toLin (R := k) (n := Fin c.dim)).symm hc.unit, ?_⟩
    have hcoe : toLin' (((Matrix.GeneralLinearGroup.toLin (R := k) (n := Fin c.dim)).symm hc.unit :
        GL (Fin c.dim) k) : Matrix (Fin c.dim) (Fin c.dim) k) = c.rep := by
      rw [Matrix.toLin'_apply', ← Matrix.GeneralLinearGroup.coe_toLin, MulEquiv.apply_symm_apply,
        IsUnit.unit_spec]
    rw [hcoe, ofEnd_rep]
  · rintro ⟨g, hg⟩
    obtain ⟨e, he⟩ := ofEnd_eq_iff.mp ((ofEnd_rep c).trans hg.symm)
    have hconj : c.rep = e.symm.conj (toLin' (g : Matrix (Fin c.dim) (Fin c.dim) k)) := by
      refine LinearMap.ext fun x ↦ ?_
      exact e.injective (by simpa [LinearEquiv.conj_apply] using he x)
    rw [hconj]
    exact (Matrix.GeneralLinearGroup.toLin g).isUnit.map (LinearEquiv.conjRingEquiv e.symm)

/-- A function `F : HallAlgebra k` vanishes on `GL (Fin n) k` for every `n` if and only if it
vanishes on every invertible similarity class. -/
theorem toClassFunction_eq_zero_iff (F : HallAlgebra k) :
    (∀ n : ℕ, F.toClassFunction (Fin n) = 0) ↔ ∀ c : SimilarityClass k, IsUnit c.rep → F c = 0 := by
  refine ⟨fun h c hc ↦ ?_, fun h n ↦ Subtype.ext (funext fun g ↦ ?_)⟩
  · obtain ⟨g, hg⟩ := (isUnit_rep_iff c).mp hc
    rw [← hg, ← toClassFunction_apply F g, h c.dim]
    rfl
  · rw [toClassFunction_apply]
    refine h _ ((isUnit_rep_iff _).mpr ?_)
    have hdim : (ofEnd (toLin' (g : Matrix (Fin n) (Fin n) k))).dim = n := by
      rw [dim_ofEnd, Module.finrank_fin_fun]
    refine ⟨(finCongr hdim.symm).reindexGL k g, ?_⟩
    rw [Equiv.coe_reindexGL, ofEnd_toLin'_submatrix (finCongr hdim.symm).symm]

/-- `extendByZero n Y` vanishes on every similarity class whose representative is not invertible. -/
theorem extendByZero_eq_zero_of_not_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (Y : ClassFunction ℂ (GL n k)) {c : SimilarityClass k} (hc : ¬ IsUnit c.rep) :
    extendByZero n Y c = 0 := by
  classical
  rw [extendByZero, dite_eq_right_iff.mpr]
  rintro ⟨g, rfl⟩
  exfalso
  refine hc ((isUnit_rep_iff _).mpr ?_)
  have hdim : (ofEnd (toLin' (g : Matrix n n k))).dim = Fintype.card n := by
    rw [dim_ofEnd, Module.finrank_fintype_fun_eq_card]
  let e : n ≃ Fin (ofEnd (toLin' (g : Matrix n n k))).dim :=
    (Fintype.equivFin n).trans (finCongr hdim.symm)
  exact ⟨e.reindexGL k g, by rw [Equiv.coe_reindexGL, ofEnd_toLin'_submatrix e.symm]⟩

/-! ### Harish-Chandra induction and restriction -/

variable [Fintype k]

/-- Equivalence between the `false`-fiber of `Sum.elim (fun _ ↦ false) (fun _ ↦ true)` and `n₁`. -/
def sumFalseEquiv (n₁ n₂ : Type*) :
    {i : n₁ ⊕ n₂ // Sum.elim (fun _ : n₁ ↦ false) (fun _ : n₂ ↦ true) i = false} ≃ n₁ where
  toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inl a, _ => a
  invFun := fun a ↦ ⟨Sum.inl a, rfl⟩
  left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢
  right_inv := fun _ ↦ rfl

/-- Equivalence between the `true`-fiber of `Sum.elim (fun _ ↦ false) (fun _ ↦ true)` and `n₂`. -/
def sumTrueEquiv (n₁ n₂ : Type*) :
    {i : n₁ ⊕ n₂ // Sum.elim (fun _ : n₁ ↦ false) (fun _ : n₂ ↦ true) i = true} ≃ n₂ where
  toFun := fun ⟨x, hx⟩ ↦ match x, hx with | Sum.inr a, _ => a
  invFun := fun a ↦ ⟨Sum.inr a, rfl⟩
  left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx ⊢
  right_inv := fun _ ↦ rfl

/-- Harish-Chandra induction of a pair of class functions on `GL n₁ k` and `GL n₂ k` to
`GL (n₁ ⊕ n₂) k`, induced from the two-block upper-triangular parabolic subgroup. -/
noncomputable def hcInd {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (f₁ : ClassFunction ℂ (GL n₁ k)) (f₂ : ClassFunction ℂ (GL n₂ k)) :
    ClassFunction ℂ (GL (n₁ ⊕ n₂) k) :=
  let b : n₁ ⊕ n₂ → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
  (blockTriangularGroup k b).indClassFunction
    ⟨fun p ↦ f₁.val ((sumFalseEquiv n₁ n₂).reindexGL k (BlockTriangularGroup.diagBlock b false p)) *
        f₂.val ((sumTrueEquiv n₁ n₂).reindexGL k (BlockTriangularGroup.diagBlock b true p)),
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

/-- Restricting the Hall-algebra product `rankPart #n₁ F * rankPart #n₂ H` to `GL (n₁ ⊕ n₂) k`
gives the Harish-Chandra induction `hcInd (F.toClassFunction n₁) (H.toClassFunction n₂)`. -/
theorem toClassFunction_rankPart_mul_rankPart_eq_hcInd {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (F H : HallAlgebra k) :
    (rankPart (Fintype.card n₁) F * rankPart (Fintype.card n₂) H).toClassFunction (n₁ ⊕ n₂) =
      hcInd (F.toClassFunction n₁) (H.toClassFunction n₂) := by
  let b : n₁ ⊕ n₂ → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
  have hc₁ : Fintype.card {i : n₁ ⊕ n₂ // b i = false} = Fintype.card n₁ :=
    Fintype.card_congr (sumFalseEquiv n₁ n₂)
  have hc₂ : Fintype.card {i : n₁ ⊕ n₂ // b i = true} = Fintype.card n₂ :=
    Fintype.card_congr (sumTrueEquiv n₁ n₂)
  have hprod := toClassFunction_prod_rankPart_eq_indClassFun b
    (fun t : Bool ↦ if t then H else F) (s := Finset.univ) (fun _ ↦ Finset.mem_univ _)
  simp only [Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true, hc₁, hc₂] at hprod
  rw [mul_comm (rankPart (Fintype.card n₂) H)] at hprod
  refine Subtype.ext (hprod.trans ?_)
  ext g
  rw [hcInd, Subgroup.indClassFunction_apply]
  congr 1
  ext p
  rw [toClassFunction_reindexGL F (sumFalseEquiv n₁ n₂),
    toClassFunction_reindexGL H (sumTrueEquiv n₁ n₂), mul_comm]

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
        have hlin := (isUnit_rep_ofEnd_iff _).mp hu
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
