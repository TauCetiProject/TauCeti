/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.LinearAlgebra.Finsupp.LSum
import TauCeti.Data.Fin.SuccAbove
import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex

/-!
# Contracting the extra summands of a split Čech complex

Suppose a cochain complex in degree `n` is a direct sum of copies of the degree-`n` term
of a cosimplicial module, indexed by words of length `n + 1` in a pointed set. Suppose its
differential is the alternating sum of cofaces inserting the base point in the word.
The all-zero summand is a deformation retract. On a nonzero word we use the codegeneracy
just before its first nonzero entry, with the appropriate sign.

This is the cochain argument in Bhatt–Scholze, *Prisms and prismatic cohomology*, Lemma 5.4.
Only the coefficients need codegeneracies. In the application a codegeneracy may add
two residues with a carry, so the splitting need not respect it.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial

universe u v

namespace CategoryTheory.CosimplicialObject

variable {k : Type u} [Ring k] (X : CosimplicialObject (ModuleCat.{v} k))
  (Y : CochainComplex (ModuleCat.{v} k) ℕ) (S : Type v) [Zero S]

/-- A decomposition by words with cofaces inserting a zero. No conditions on
codegeneracies of the target are required. -/
structure CofaceSplitting where
  /-- Identify each term with the direct sum of copies of the coefficients. -/
  equiv (n : ℕ) : ((Fin (n + 1) → S) →₀ X.obj ⦋n⦌) ≃ₗ[k] Y.X n
  /-- The differential on a single summand. -/
  d_single (n : ℕ) (a : Fin (n + 1) → S) (x : X.obj ⦋n⦌) :
    (Y.d n (n + 1)).hom (equiv n (.single a x)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        equiv (n + 1) (.single (i.insertNth 0 a) ((X.δ i).hom x))

namespace CofaceSplitting

variable {X Y S} (e : CofaceSplitting X Y S) {n : ℕ}

private def First (a : Fin n → S) (i : Fin n) : Prop :=
  a i ≠ 0 ∧ ∀ j < i, a j = 0

private lemma First.unique {a : Fin n → S} {i j : Fin n} (hi : First a i) (hj : First a j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hi.1 (hj.2 _ h)).elim
  · exact h
  · exact (hj.1 (hi.2 _ h)).elim

private lemma exists_first {a : Fin n → S} (ha : a ≠ 0) : ∃ i, First a i := by
  classical
  let A := Finset.univ.filter fun i ↦ a i ≠ 0
  have hA : A.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨A.min' hA, (Finset.mem_filter.mp (A.min'_mem hA)).2, fun j hj ↦ ?_⟩
  by_contra h
  exact hj.not_ge (A.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

private lemma First.insert {a : Fin n → S} {i : Fin n} (hi : First a i) (j : Fin (n + 1)) :
    First (j.insertNth 0 a) (j.succAbove i) := by
  refine ⟨by simpa using hi.1, fun l hl ↦ ?_⟩
  rcases j.eq_self_or_eq_succAbove l with rfl | ⟨m, rfl⟩
  · simp
  · rw [Fin.insertNth_apply_succAbove]
    exact hi.2 _ ((Fin.strictMono_succAbove j).lt_iff_lt.mp hl)

private lemma insert_zero (i : Fin (n + 1)) :
    i.insertNth 0 (0 : Fin n → S) = (0 : Fin (n + 1) → S) := by
  rw [Fin.insertNth_eq_iff]
  exact ⟨rfl, rfl⟩

private lemma insert_ne_zero (i : Fin (n + 1)) {a : Fin n → S} (ha : a ≠ 0) :
    (i.insertNth 0 a : Fin (n + 1) → S) ≠ 0 := by
  rw [← insert_zero i]
  exact (Fin.insertNth_right_injective 0).ne ha

/-- The injection of a word summand. -/
def ι (a : Fin (n + 1) → S) : X.obj ⦋n⦌ →ₗ[k] Y.X n :=
  (e.equiv n).toLinearMap.comp (Finsupp.lsingle a)

/-- The differential inserts a zero in every possible position. -/
lemma d_ι (a : Fin (n + 1) → S) (x : X.obj ⦋n⦌) :
    (Y.d n (n + 1)).hom (e.ι a x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • e.ι (i.insertNth 0 a) ((X.δ i).hom x) :=
  e.d_single n a x

/-- It suffices to check equality on each word. -/
lemma hom_ext {Z : ModuleCat.{v} k} {f g : Y.X n ⟶ Z}
    (h : ∀ a (x : X.obj ⦋n⦌), f (e.ι a x) = g (e.ι a x)) : f = g := by
  have he : f.hom.comp (e.equiv n).toLinearMap = g.hom.comp (e.equiv n).toLinearMap :=
    Finsupp.lhom_ext h
  apply ModuleCat.hom_ext
  ext x
  obtain ⟨x, rfl⟩ := (e.equiv n).surjective x
  exact LinearMap.congr_fun he x

private lemma d_apply (n : ℕ) (x : X.obj ⦋n⦌) :
    (((alternatingCofaceMapComplex _).obj X).d n (n + 1)).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (X.δ i).hom x := by
  rw [AlternatingCofaceMapComplex.obj_d_eq]
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • X.δ i).hom x = _
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]

/-- Include the summand of constant zero words. -/
def inclusion : (alternatingCofaceMapComplex _).obj X ⟶ Y :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (e.ι (0 : Fin (n + 1) → S))) fun n ↦ by
    apply ModuleCat.hom_ext
    ext x
    change X.obj ⦋n⦌ at x
    change e.ι 0 ((((alternatingCofaceMapComplex _).obj X).d n (n + 1)).hom x) =
      (Y.d n (n + 1)).hom (e.ι 0 x)
    rw [d_apply, map_sum, e.d_ι]
    simp only [map_zsmul, insert_zero]

@[simp]
lemma inclusion_f_apply (n : ℕ) (x : X.obj ⦋n⦌) :
    (e.inclusion.f n).hom x = e.equiv n (.single 0 x) := by rfl

/-- Extract the coefficient of the zero word. -/
def π (n : ℕ) : Y.X n →ₗ[k] X.obj ⦋n⦌ :=
  (FunLike.evalLinearMap k ((Fin (n + 1) → S) →₀ X.obj ⦋n⦌) 0).comp
    (e.equiv n).symm.toLinearMap

@[simp]
lemma π_ι_zero (x : X.obj ⦋n⦌) : e.π n (e.ι 0 x) = x := by
  simp [π, ι]

lemma π_ι_of_ne {a : Fin (n + 1) → S} (ha : a ≠ 0) (x : X.obj ⦋n⦌) :
    e.π n (e.ι a x) = 0 := by
  simp [π, ι, Finsupp.single_eq_of_ne (Ne.symm ha)]

/-- Project onto the all-zero summand. -/
def projection : Y ⟶ (alternatingCofaceMapComplex _).obj X :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (e.π n)) fun n ↦ by
    apply e.hom_ext
    intro a x
    change e.π _ ((Y.d n (n + 1)).hom (e.ι a x)) =
      (((alternatingCofaceMapComplex _).obj X).d n (n + 1)).hom (e.π _ (e.ι a x))
    rw [e.d_ι, map_sum]
    by_cases ha : a = 0
    · subst a
      simp only [insert_zero, map_zsmul, π_ι_zero, d_apply]
    · simp only [map_zsmul, π_ι_of_ne _ ha, π_ι_of_ne _ (insert_ne_zero _ ha),
        d_apply, map_zero, smul_zero, Finset.sum_const_zero]

@[simp]
lemma inclusion_projection : e.inclusion ≫ e.projection = 𝟙 _ := by
  ext n x
  exact e.π_ι_zero x

private def step (a : Fin (n + 2) → S) : X.obj ⦋n + 1⦌ →ₗ[k] Y.X n := by
  classical
  exact if h : ∃ i : Fin (n + 1), First a i.succ then
    (-1 : ℤ) ^ h.choose.val •
      (e.ι (a ∘ h.choose.castSucc.succAbove)).comp (X.σ h.choose).hom
    else 0

/-- The contraction in degree `n + 1`. If the first nonzero letter is at `i + 1`, delete
the preceding zero and apply the signed codegeneracy at `i`. Otherwise return zero. -/
def contraction (n : ℕ) : Y.X (n + 1) →ₗ[k] Y.X n :=
  (Finsupp.lsum ℤ e.step).comp (e.equiv _).symm.toLinearMap

private lemma contraction_ι (a : Fin (n + 2) → S) (x : X.obj ⦋n + 1⦌) :
    e.contraction n (e.ι a x) = e.step a x := by
  simp [contraction, ι]

private lemma contraction_first {a : Fin (n + 2) → S} {i : Fin (n + 1)}
    (hi : First a i.succ) (x : X.obj ⦋n + 1⦌) :
    e.contraction n (e.ι a x) =
      (-1 : ℤ) ^ i.val • e.ι (a ∘ i.castSucc.succAbove) ((X.σ i).hom x) := by
  have h : ∃ j : Fin (n + 1), First a j.succ := ⟨i, hi⟩
  rw [contraction_ι, step, dite_eq_left h, Fin.succ_injective _ (h.choose_spec.unique hi)]
  rfl

private lemma contraction_start {a : Fin (n + 2) → S} (ha : a 0 ≠ 0)
    (x : X.obj ⦋n + 1⦌) : e.contraction n (e.ι a x) = 0 := by
  rw [contraction_ι, step, dite_eq_right]
  · rfl
  · rintro ⟨i, hi⟩
    exact ha (hi.2 0 (Fin.succ_pos _))

private lemma contraction_zero (x : X.obj ⦋n + 1⦌) : e.contraction n (e.ι 0 x) = 0 := by
  rw [contraction_ι, step, dite_eq_right]
  · rfl
  · rintro ⟨i, hi⟩
    exact hi.1 rfl

private lemma contraction_diagonal {a : Fin (n + 1) → S} {i : Fin (n + 1)}
    (hi : First a i) (x : X.obj ⦋n⦌) :
    (-1 : ℤ) ^ i.castSucc.val • e.contraction n
      (e.ι (i.castSucc.insertNth 0 a) ((X.δ i.castSucc).hom x)) = e.ι a x := by
  have h := hi.insert i.castSucc
  rw [Fin.succAbove_castSucc_self] at h
  have hσ : (X.σ i).hom ((X.δ i.castSucc).hom x) = x :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (X.δ_comp_σ_self (i := i))) x
  rw [e.contraction_first h, Fin.insertNth_comp_succAbove, hσ, Fin.val_castSucc,
    smul_smul, ← pow_add, (Even.add_self _).neg_one_pow, one_smul]

private lemma contraction_d_start {a : Fin (n + 1) → S} (ha : a 0 ≠ 0) (x : X.obj ⦋n⦌) :
    e.contraction n ((Y.d n (n + 1)).hom (e.ι a x)) = e.ι a x := by
  have h : First a 0 := ⟨ha, by simp⟩
  rw [e.d_ι, map_sum, Finset.sum_eq_single_of_mem (0 : Fin (n + 1)).castSucc
    (Finset.mem_univ _), map_zsmul, e.contraction_diagonal h]
  intro i _ hi
  have h' := h.insert i
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.pos_of_ne_zero hi)] at h'
  rw [map_zsmul, e.contraction_start h'.1, smul_zero]

private lemma contraction_d_zero (x : X.obj ⦋n⦌) :
    e.contraction n ((Y.d n (n + 1)).hom (e.ι 0 x)) = 0 := by
  simp only [e.d_ι, map_sum, insert_zero, map_zsmul, contraction_zero, smul_zero,
    Finset.sum_const_zero]

private lemma remove_insert {a : Fin (n + 2) → S} {i : Fin (n + 1)}
    (hi : First a i.succ) (j : Fin (n + 3)) :
    (j.insertNth 0 a : Fin (n + 3) → S) ∘ (j.succAbove i.castSucc).succAbove =
      (i.castSucc.predAbove j).insertNth 0 (a ∘ i.castSucc.succAbove) := by
  have h : i.castSucc.insertNth 0 (a ∘ i.castSucc.succAbove) = a :=
    Fin.insertNth_eq_iff.mpr ⟨(hi.2 _ Fin.castSucc_lt_succ).symm, rfl⟩
  have h' := Fin.insertNth_insertNth j i.castSucc 0 0 (a ∘ i.castSucc.succAbove)
  rw [h] at h'
  rw [h', Fin.insertNth_comp_succAbove]

private lemma contraction_before {a : Fin (n + 2) → S} {i : Fin (n + 1)}
    (hi : First a i.succ) {j : Fin (n + 2)} (hj : j ≤ i.castSucc) (x : X.obj ⦋n + 1⦌) :
    e.contraction (n + 1) (e.ι (j.castSucc.insertNth 0 a) ((X.δ j.castSucc).hom x)) =
      (-1 : ℤ) ^ i.succ.val •
        e.ι (j.insertNth 0 (a ∘ i.castSucc.succAbove)) ((X.δ j).hom ((X.σ i).hom x)) := by
  have h := hi.insert j.castSucc
  rw [Fin.succAbove_castSucc_of_le _ _ (hj.trans (Fin.castSucc_le_succ _))] at h
  have h' := remove_insert hi j.castSucc
  rw [Fin.succAbove_castSucc_of_le _ _ hj, Fin.succ_castSucc,
    Fin.predAbove_castSucc_of_le _ _ hj] at h'
  have hσ : (X.σ i.succ).hom ((X.δ j.castSucc).hom x) =
      (X.δ j).hom ((X.σ i).hom x) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (X.δ_comp_σ_of_le hj)) x
  rw [e.contraction_first h, h', hσ]

private lemma contraction_after {a : Fin (n + 2) → S} {i : Fin (n + 1)}
    (hi : First a i.succ) {j : Fin (n + 2)} (hj : i.castSucc < j) (x : X.obj ⦋n + 1⦌) :
    e.contraction (n + 1) (e.ι (j.succ.insertNth 0 a) ((X.δ j.succ).hom x)) =
      (-1 : ℤ) ^ i.val •
        e.ι (j.insertNth 0 (a ∘ i.castSucc.succAbove)) ((X.δ j).hom ((X.σ i).hom x)) := by
  have h := hi.insert j.succ
  rw [Fin.succAbove_succ_of_le _ _ (Fin.castSucc_lt_iff_succ_le.mp hj), Fin.castSucc_succ] at h
  have h' := remove_insert hi j.succ
  rw [Fin.succAbove_succ_of_le _ _ hj.le, Fin.predAbove_succ_of_le _ _ hj.le] at h'
  have hσ : (X.σ i.castSucc).hom ((X.δ j.succ).hom x) =
      (X.δ j).hom ((X.σ i).hom x) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (X.δ_comp_σ_of_gt hj)) x
  rw [e.contraction_first h, h', hσ, Fin.val_castSucc]

private lemma contraction_d_succ {a : Fin (n + 2) → S} {i : Fin (n + 1)}
    (hi : First a i.succ) (x : X.obj ⦋n + 1⦌) :
    e.contraction (n + 1) ((Y.d (n + 1) (n + 2)).hom (e.ι a x)) =
      e.ι a x - (Y.d n (n + 1)).hom (e.contraction n (e.ι a x)) := by
  rw [e.d_ι, map_sum, Fin.sum_univ_succAbove _ i.succ.castSucc, map_zsmul,
    e.contraction_diagonal hi, e.contraction_first hi, map_zsmul, e.d_ι, sub_eq_add_neg,
    Finset.smul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases le_or_gt j i.castSucc with h | h
  · rw [Fin.succAbove_castSucc_of_lt _ _ (h.trans_lt Fin.castSucc_lt_succ),
      map_zsmul, e.contraction_before hi h, Fin.val_castSucc, Fin.val_succ,
      pow_succ, mul_neg_one, neg_smul, smul_neg, smul_comm]
  · rw [Fin.succAbove_castSucc_of_le _ _ (Fin.castSucc_lt_iff_succ_le.mp h),
      map_zsmul, e.contraction_after hi h, Fin.val_succ, pow_succ, mul_neg_one,
      neg_smul, smul_comm]

private def hom (i j : ℕ) : Y.X i ⟶ Y.X j :=
  if h : j + 1 = i then eqToHom (by rw [h]) ≫ ModuleCat.ofHom (e.contraction j) else 0

private lemma hom_succ (i : ℕ) : e.hom (i + 1) i = ModuleCat.ofHom (e.contraction i) := by
  simp [hom]

/-- The projection followed by inclusion is homotopic to the identity. -/
def homotopy : Homotopy (𝟙 Y) (e.projection ≫ e.inclusion) where
  hom := e.hom
  zero i j hij := dite_eq_right hij
  comm n := by
    rw [dNext_eq (i' := n + 1) (w := rfl), hom_succ]
    cases n with
    | zero =>
      rw [prevD_eq_zero _ _ (by simp), add_zero]
      apply e.hom_ext
      intro a x
      change e.ι a x = e.contraction 0 ((Y.d 0 1).hom (e.ι a x)) + e.ι 0 (e.π 0 (e.ι a x))
      by_cases ha : a = 0
      · subst a
        rw [contraction_d_zero, π_ι_zero]
        exact (zero_add _).symm
      · have h : a 0 ≠ 0 := fun h ↦ ha (funext fun i ↦ by rw [Fin.eq_zero i]; exact h)
        rw [e.contraction_d_start h, e.π_ι_of_ne ha, map_zero, add_zero]
    | succ n =>
      rw [prevD_eq (j' := n) (w := rfl), hom_succ]
      apply e.hom_ext
      intro a x
      change e.ι a x = e.contraction (n + 1) ((Y.d (n + 1) (n + 2)).hom (e.ι a x)) +
        (Y.d n (n + 1)).hom (e.contraction n (e.ι a x)) + e.ι 0 (e.π _ (e.ι a x))
      by_cases ha : a = 0
      · subst a
        rw [contraction_d_zero, contraction_zero, map_zero, π_ι_zero, zero_add, zero_add]
      rw [e.π_ι_of_ne ha, map_zero, add_zero]
      obtain ⟨i, hi⟩ := exists_first ha
      refine Fin.cases ?_ (fun j hj ↦ ?_) i hi
      · intro h
        rw [e.contraction_d_start h.1, e.contraction_start h.1, map_zero, add_zero]
      · rw [e.contraction_d_succ hj, sub_add_cancel]

/-- Deformation retraction onto the unnormalized cochain complex of the coefficients. -/
def homotopyEquiv : HomotopyEquiv ((alternatingCofaceMapComplex _).obj X) Y where
  hom := e.inclusion
  inv := e.projection
  homotopyHomInvId := Homotopy.ofEq e.inclusion_projection
  homotopyInvHomId := e.homotopy.symm

instance : QuasiIso e.inclusion := e.homotopyEquiv.quasiIso_hom

end CofaceSplitting

end CategoryTheory.CosimplicialObject
