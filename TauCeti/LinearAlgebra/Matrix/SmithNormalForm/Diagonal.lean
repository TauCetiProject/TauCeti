/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Diagonalization and invariant-factor chains of matrices over a PID

Every square matrix over a principal ideal domain admits unimodular row and column
transformations to a diagonal matrix, including matrices with nontrivial kernel
(`Matrix.exists_mul_mul_eq_diagonal`). When a diagonal matrix over a PID has all diagonal entries
nonzero, special-linear Bézout pivot operations arrange the diagonal entries into a divisibility
chain `d' 0 ∣ d' 1 ∣ ⋯` (`Matrix.exists_SL_diagonal_dvd_of_ne_zero`). Consequently, every
full-rank submodule of a finite free module over a PID admits an aligned basis with a divisibility
chain of nonzero invariant factors (`Submodule.exists_basis_dvd_of_isPrincipalIdealRing`).

## Main results

* `Matrix.exists_mul_mul_eq_diagonal`: every square matrix over a PID is equivalent by
  unit-determinant row and column transformations to a diagonal matrix.
* `Matrix.exists_SL_diagonal_dvd_of_ne_zero`: every diagonal matrix over a PID whose diagonal
  entries are all nonzero is `SL`-equivalent to a diagonal matrix with nonzero entries forming a
  divisibility chain.
* `Submodule.exists_basis_dvd_of_isPrincipalIdealRing`: over a PID, a full submodule of a finite
  free module has an aligned basis with a divisibility chain of nonzero invariant factors.

## Implementation notes

The basis-level Smith form in `Matrix.exists_mul_mul_eq_diagonal` is due to Mathlib's finite-free
PID development (`Submodule.smithNormalForm`). The kernel/image basis assembly uses
`Module.Basis.ofExactLift`, and the matrix conversion uses `Module.Basis.toMatrix_eq_diagonal_iff`,
change-of-basis identities and `Equiv.Perm.exists_extending_pair` to align the nonzero diagonal
positions. The Bézout divisibility-chain step (`Matrix.exists_SL_diagonal_dvd_of_ne_zero`) was
moved from `TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int` and generalized to any PID.
-/

public section

namespace Matrix

/-- Every square matrix over a principal ideal domain is equivalent to a diagonal
matrix by transformations of unit determinant. The matrix may be singular, and
zero diagonal entries are allowed; no divisibility chain is asserted. -/
theorem exists_mul_mul_eq_diagonal {R ι : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    ∃ (L Q : Matrix ι ι R) (d : ι → R),
      IsUnit L.det ∧ IsUnit Q.det ∧ L * A * Q = diagonal d := by
  classical
  let f := A.mulVecLin
  let e₀ := Pi.basisFun R ι
  obtain ⟨n, snf⟩ := (LinearMap.range f).smithNormalForm e₀
  -- Split the map onto its free image, keeping the kernel as a separate summand.
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let K := LinearMap.ker f.rangeRestrict
  -- Align the lifted image basis with the target Smith positions; the remaining
  -- source basis vectors lie in the kernel and therefore have diagonal entry zero.
  let bK := Module.Free.chooseBasis R K
  let b := Module.Basis.ofExactLift K.injective_subtype
    (LinearMap.exact_subtype_ker_map f.rangeRestrict) bK snf.bN
    (fun j ↦ s (snf.bN j)) (fun j ↦ LinearMap.congr_fun hs (snf.bN j))
  let e := b.indexEquiv e₀
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun j : Fin n ↦ e (Sum.inr j)) snf.f (e.injective.comp Sum.inr_injective)
    snf.f.injective
  let r := b.reindex e
  let c := snf.bM.reindex σ.symm
  let d : ι → R := fun i ↦ Sum.elim (fun _ ↦ 0) snf.a (e.symm i)
  have hr (j) : r (e j) = b j := by simp [r]
  have hc (j) : c (e (Sum.inr j)) = snf.bM (snf.f j) := by simp [c, hσ]
  have hdK (j) : d (e (Sum.inl j)) = 0 := by simp [d]
  have hdN (j) : d (e (Sum.inr j)) = snf.a j := by simp [d]
  have hscale (i : ι) : f (r i) = d i • c i := by
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [hr]
    cases j with
    | inl j =>
      simp only [b, Module.Basis.ofExactLift_inl, hdK, zero_smul]
      exact congrArg Subtype.val (bK j).property
    | inr j =>
      simp only [b, Module.Basis.ofExactLift_inr, hdN, hc]
      exact (congrArg Subtype.val (LinearMap.congr_fun hs (snf.bN j))).trans (snf.snf j)
  -- Convert the diagonal basis equations to unimodular matrix transformations.
  have hdiag := (Module.Basis.toMatrix_eq_diagonal_iff r c f d).2 hscale
  refine ⟨c.toMatrix e₀, e₀.toMatrix r, d, ?_, ?_, ?_⟩
  · exact isUnit_det_of_right_inverse (c.toMatrix_mul_toMatrix_flip e₀)
  · exact isUnit_det_of_right_inverse (e₀.toMatrix_mul_toMatrix_flip r)
  · have hA : LinearMap.toMatrix e₀ e₀ f = A := by
      simp only [f, e₀, LinearMap.toMatrix_eq_toMatrix', ← Matrix.toLin'_apply',
        LinearMap.toMatrix'_toLin']
    rw [← hdiag, ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix r e₀ c e₀, hA]

section DivChainPID

private noncomputable def finEquivSum (k : ℕ) : Fin (k + 2) ≃ Fin 2 ⊕ Fin k :=
  (Fin.castOrderIso (by omega : k + 2 = 2 + k)).toEquiv.trans finSumFinEquiv.symm

private noncomputable def fin1Sum (k : ℕ) : Fin (k + 1) ≃ Fin 1 ⊕ Fin k :=
  (Fin.castOrderIso (show k + 1 = 1 + k by omega)).toEquiv.trans finSumFinEquiv.symm

private lemma fin1Sum_zero (k : ℕ) : fin1Sum k (0 : Fin (k + 1)) = Sum.inl (0 : Fin 1) := by
  -- Definitional: `fin1Sum k 0` reduces through `finSumFinEquiv.symm` to `Sum.inl 0`.
  rfl

private lemma fin1Sum_succ (k : ℕ) (i : Fin k) :
    fin1Sum k ⟨i.val + 1, by omega⟩ = Sum.inr i := by
  unfold fin1Sum; simp only [Equiv.trans_apply, Fin.castOrderIso]; rw [Equiv.symm_apply_eq]
  simp only [finSumFinEquiv, Fin.addCases, Equiv.coe_fn_mk, Fin.cast_mk, Order.lt_one_iff,
    Fin.val_eq_zero_iff, eq_rec_constant, Sum.elim_inr]
  ext; simp only [Fin.val_natAdd]; omega

private lemma fin1Sum_symm_inl (k : ℕ) :
    (fin1Sum k).symm (Sum.inl (0 : Fin 1)) = (0 : Fin (k + 1)) :=
  (fin1Sum k).symm_apply_eq.mpr (fin1Sum_zero k).symm

private lemma fin1Sum_symm_inr (k : ℕ) (i : Fin k) :
    (fin1Sum k).symm (Sum.inr i) = ⟨i.val + 1, by omega⟩ :=
  (fin1Sum k).symm_apply_eq.mpr (fin1Sum_succ k i).symm

/-- Rewriting a diagonal matrix along `fin1Sum` splits off the leading `1 × 1` entry as a
block-diagonal matrix. -/
private lemma diagonal_comp_fin1Sum_symm {α : Type*} [Zero α] {k : ℕ} (f : Fin (k + 1) → α) :
    diagonal (f ∘ (fin1Sum k).symm) =
      fromBlocks (diagonal (fun _ : Fin 1 ↦ f 0)) 0 0
        (diagonal (fun i : Fin k ↦ f ⟨i.val + 1, by omega⟩)) := by
  rw [fromBlocks_diagonal]
  congr 1
  funext x
  cases x with
  | inl i => fin_cases i; simp [fin1Sum_symm_inl]
  | inr i => simp [fin1Sum_symm_inr]

private noncomputable def genEquiv (k : ℕ) (j : Fin (k + 2)) (_hj : j.val ≠ 0) :
    Fin (k + 2) ≃ Fin 2 ⊕ Fin k :=
  (Equiv.swap (⟨1, by omega⟩ : Fin (k + 2)) j).trans (finEquivSum k)

private lemma genEquiv_zero (k : ℕ) (j : Fin (k + 2)) (hj : j.val ≠ 0) :
    genEquiv k j hj ⟨0, by omega⟩ = Sum.inl ⟨0, by omega⟩ := by
  simp only [genEquiv, Equiv.trans_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (by intro h; simp at h) (fun h ↦ hj (by rw [← h]))]
  -- Definitional: `finEquivSum k 0` evaluates to `Sum.inl 0`.
  rfl

private lemma genEquiv_j (k : ℕ) (j : Fin (k + 2)) (hj : j.val ≠ 0) :
    genEquiv k j hj j = Sum.inl ⟨1, by omega⟩ := by
  simp only [genEquiv, Equiv.trans_apply, Equiv.swap_apply_right]
  -- Definitional: `finEquivSum k ⟨1, _⟩` evaluates to `Sum.inl 1`.
  rfl

private lemma genEquiv_symm_inl0 (k : ℕ) (j : Fin (k + 2)) (hj : j.val ≠ 0) :
    (genEquiv k j hj).symm (Sum.inl (0 : Fin 2)) = (0 : Fin (k + 2)) :=
  (genEquiv k j hj).symm_apply_eq.mpr (genEquiv_zero k j hj).symm

private lemma genEquiv_symm_inl1 (k : ℕ) (j : Fin (k + 2)) (hj : j.val ≠ 0) :
    (genEquiv k j hj).symm (Sum.inl (1 : Fin 2)) = j :=
  (genEquiv k j hj).symm_apply_eq.mpr (genEquiv_j k j hj).symm

private lemma genEquiv_symm_inr_ne_zero (k : ℕ) (j : Fin (k + 2)) (hj : j.val ≠ 0) (i : Fin k) :
    (genEquiv k j hj).symm (Sum.inr i) ≠ (0 : Fin (k + 2)) := fun h ↦ by
  have h0 := Equiv.apply_symm_apply (genEquiv k j hj) (Sum.inr i)
  rw [h, ← Fin.mk_zero, genEquiv_zero] at h0
  nomatch h0

private lemma genEquiv_symm_inr_ne_j (k : ℕ) (j : Fin (k + 2)) (hj : j.val ≠ 0) (i : Fin k) :
    (genEquiv k j hj).symm (Sum.inr i) ≠ j := fun h ↦ by
  have := Equiv.apply_symm_apply (genEquiv k j hj) (Sum.inr i)
  rw [h, genEquiv_j] at this; nomatch this

/-- Conjugating a diagonal matrix by `fromBlocks L22 0 0 1` permuted along `e` applies the
`2 × 2` transformation `L22 * H * R22` to the `Fin 2` block and leaves the `Fin k` tail fixed. -/
private lemma blockEmbed_mul_diagonal_eq {R : Type*} [CommRing R] (k : ℕ)
    (e : Fin (k + 2) ≃ Fin 2 ⊕ Fin k) (d d' : Fin (k + 2) → R)
    (L22 R22 H H' : Matrix (Fin 2) (Fin 2) R)
    (hH : diagonal (fun i : Fin 2 ↦ (d ∘ e.symm) (Sum.inl i)) = H)
    (hH' : diagonal (fun i : Fin 2 ↦ (d' ∘ e.symm) (Sum.inl i)) = H')
    (hmul : L22 * H * R22 = H')
    (htail : ∀ i : Fin k, (d' ∘ e.symm) (Sum.inr i) = (d ∘ e.symm) (Sum.inr i)) :
    ((fromBlocks L22 0 0 (1 : Matrix (Fin k) (Fin k) R)).submatrix e e) * diagonal d *
      ((fromBlocks R22 0 0 (1 : Matrix (Fin k) (Fin k) R)).submatrix e e) =
    diagonal d' := by
  have hsub : ∀ f : Fin (k + 2) → R,
      (diagonal (f ∘ e.symm)).submatrix e e = diagonal f := fun f ↦ by
    simp [Function.comp_def]
  rw [show diagonal d = (diagonal (d ∘ e.symm)).submatrix e e from (hsub d).symm]
  simp only [submatrix_mul_equiv]
  rw [show diagonal d' = (diagonal (d' ∘ e.symm)).submatrix e e from (hsub d').symm]
  congr 1
  have hdecomp : ∀ f : Fin (k + 2) → R, diagonal (f ∘ e.symm) =
      fromBlocks (diagonal (fun i : Fin 2 ↦ (f ∘ e.symm) (Sum.inl i)))
        0 0 (diagonal (fun i : Fin k ↦ (f ∘ e.symm) (Sum.inr i))) := by
    intro f
    rw [fromBlocks_diagonal]
    congr 1
    funext x
    cases x <;> rfl
  rw [hdecomp d, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, one_mul]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one]
  rw [hdecomp d']; congr 1
  · rw [hH, hmul, hH']
  · congr 1; ext i; exact (htail i).symm

private lemma bezout_2x2_mul {R : Type*} [CommRing R] {a b g p q u v : R}
    (hp : a = g * p) (hq : b = g * q) (hbez : u * p + v * q = 1) :
    !![u, v; -q, p] * !![a, (0 : R); 0, b] * !![1, -(v * q); 1, 1 - v * q] =
    (!![g, 0; 0, p * q * g] : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val',
      cons_val_fin_one, cons_val_zero, cons_val_one, Fin.sum_univ_two, mul_zero, add_zero,
      zero_add, mul_one, mul_neg, neg_mul, neg_neg]
  · calc u * a + v * b = g * (u * p + v * q) := by rw [hp, hq]; ring
      _ = g := by rw [hbez, mul_one]
  · calc -(u * a * (v * q)) + v * b * (1 - v * q) =
          v * q * g * (1 - (u * p + v * q)) := by rw [hp, hq]; ring
      _ = 0 := by rw [hbez, sub_self, mul_zero]
  · rw [hp, hq]; ring
  · rw [hp, hq]; ring

private lemma dvdNotUnit_gcd_left {R : Type*} [CommRing R]
    {a b g p q : R} (hg0 : g ≠ 0) (hp : a = g * p) (hq : b = g * q) (hndvd : ¬(a ∣ b)) :
    DvdNotUnit g a := by
  refine ⟨hg0, p, fun hunit ↦ hndvd ?_, hp⟩
  obtain ⟨p', hp'⟩ := hunit.exists_left_inv
  refine ⟨p' * q, ?_⟩
  calc b = g * q := hq
    _ = g * (p' * p) * q := by rw [hp', mul_one]
    _ = g * p * (p' * q) := by ring
    _ = a * (p' * q) := by rw [← hp]

private lemma gcd_step_general {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (k : ℕ) (d : Fin (k + 2) → R) (hd : ∀ i, d i ≠ 0) (j : Fin (k + 2)) (hj : j.val ≠ 0) :
    let a := d (0 : Fin (k + 2)); let b := d j; let g := IsBezout.gcd a b
    ∃ (L Q : SpecialLinearGroup (Fin (k + 2)) R) (d' : Fin (k + 2) → R),
      (∀ i, d' i ≠ 0) ∧ d' (0 : Fin (k + 2)) = g ∧
      (∀ i, i ≠ (0 : Fin (k + 2)) → i ≠ j → d' i = d i) ∧
      (¬(a ∣ b) → DvdNotUnit g a) ∧
      (L : Matrix _ _ R) * diagonal d * (Q : Matrix _ _ R) = diagonal d' := by
  intro a b g
  obtain ⟨p, hp⟩ := IsBezout.gcd_dvd_left a b
  obtain ⟨q, hq⟩ := IsBezout.gcd_dvd_right a b
  obtain ⟨u, v, huv⟩ := IsBezout.gcd_eq_sum a b
  have ha0 : a ≠ 0 := hd 0
  have hb0 : b ≠ 0 := hd j
  have hg0 : g ≠ 0 := fun hg ↦ ha0 (by dsimp [g] at hg; rw [hp, hg, zero_mul])
  have hp0 : p ≠ 0 := fun h ↦ ha0 (by rw [hp, h, mul_zero])
  have hq0 : q ≠ 0 := fun h ↦ hb0 (by rw [hq, h, mul_zero])
  have hbez : u * p + v * q = 1 := mul_left_cancel₀ hg0 <| by
    calc g * (u * p + v * q) = u * (g * p) + v * (g * q) := by ring
      _ = u * a + v * b := by rw [← hp, ← hq]
      _ = g * 1 := by rw [huv, mul_one]
  set e := genEquiv k j hj
  set d' : Fin (k + 2) → R := fun i ↦ if i = 0 then g else if i = j then p * q * g else d i
  have hd'_ne : ∀ i, d' i ≠ 0 := fun i ↦ by
    dsimp [d']; split_ifs <;> [exact hg0; exact mul_ne_zero (mul_ne_zero hp0 hq0) hg0; exact hd i]
  set L22 : Matrix (Fin 2) (Fin 2) R := !![u, v; -q, p]
  set R22 : Matrix (Fin 2) (Fin 2) R := !![1, -(v * q); 1, 1 - v * q]
  have hL22_det : L22.det = 1 := by simp [L22, det_fin_two_of, hbez]
  have hR22_det : R22.det = 1 := by simp only [R22, det_fin_two_of]; ring
  set L_big := (fromBlocks L22 0 0 (1 : Matrix (Fin k) (Fin k) R)).submatrix e e
  set R_big := (fromBlocks R22 0 0 (1 : Matrix (Fin k) (Fin k) R)).submatrix e e
  have hL_det_big : L_big.det = 1 := by
    simp [L_big, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, hL22_det]
  have hR_det_big : R_big.det = 1 := by
    simp [R_big, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, hR22_det]
  refine ⟨⟨L_big, hL_det_big⟩, ⟨R_big, hR_det_big⟩, d', hd'_ne, by simp [d'],
    fun i hi0 hij ↦ by simp [d', hi0, hij],
    fun hndvd ↦ dvdNotUnit_gcd_left hg0 hp hq hndvd, ?_⟩
  dsimp only
  have hH : diagonal (fun i : Fin 2 ↦ (d ∘ e.symm) (Sum.inl i)) = !![a, (0 : R); 0, b] := by
    ext i m; fin_cases i <;> fin_cases m <;>
      simp [Function.comp, e, genEquiv_symm_inl0, genEquiv_symm_inl1, a, b]
  have hH' : diagonal (fun i : Fin 2 ↦ (d' ∘ e.symm) (Sum.inl i)) =
      !![g, (0 : R); 0, p * q * g] := by
    have hd'0 : d' (0 : Fin (k + 2)) = g := by simp [d']
    have hd'j : d' j = p * q * g := by
      dsimp only [d']
      rw [ite_eq_right (fun h ↦ hj (congrArg Fin.val h)), ite_eq_left rfl]
    ext i m; fin_cases i <;> fin_cases m <;>
      simp [Function.comp, e, genEquiv_symm_inl0, genEquiv_symm_inl1, hd'0, hd'j]
  exact blockEmbed_mul_diagonal_eq k e d d' L22 R22 _ _ hH hH' (bezout_2x2_mul hp hq hbez)
    (fun i ↦ by simp [d', e, genEquiv_symm_inr_ne_zero, genEquiv_symm_inr_ne_j])

private lemma make_first_divide_all {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (k : ℕ) (d : Fin (k + 2) → R) (hd : ∀ i, d i ≠ 0) :
    ∃ (d' : Fin (k + 2) → R) (_ : ∀ i, d' i ≠ 0) (_ : ∀ j, d' (0 : Fin (k + 2)) ∣ d' j),
    ∃ (L Q : SpecialLinearGroup (Fin (k + 2)) R),
      (L : Matrix _ _ R) * diagonal d * (Q : Matrix _ _ R) = diagonal d' := by
  suffices h : ∀ a₀ : R, ∀ d : Fin (k + 2) → R, (∀ i, d i ≠ 0) → d (0 : Fin (k + 2)) = a₀ →
      ∃ (d' : Fin (k + 2) → R) (_ : ∀ i, d' i ≠ 0) (_ : ∀ j, d' (0 : Fin (k + 2)) ∣ d' j),
      ∃ (L Q : SpecialLinearGroup (Fin (k + 2)) R),
        (L : Matrix _ _ R) * diagonal d * (Q : Matrix _ _ R) = diagonal d' from
    h (d 0) d hd rfl
  intro a₀
  induction a₀ using (wellFounded_dvdNotUnit (α := R)).induction with
  | _ a₀ ih =>
    intro d hd ha₀
    by_cases hall : ∀ j, d (0 : Fin (k + 2)) ∣ d j
    · exact ⟨d, hd, hall, 1, 1, by simp⟩
    · push Not at hall
      obtain ⟨j, hj_ndvd⟩ := hall
      have hj_ne : j.val ≠ 0 := fun h ↦ hj_ndvd ((Fin.ext h : j = 0) ▸ dvd_refl _)
      obtain ⟨L₁, R₁, d₁, hd₁_ne, hd₁_zero, _, hlt, hmul₁⟩ :=
        gcd_step_general k d hd j hj_ne
      have hdvd : DvdNotUnit (d₁ (0 : Fin (k + 2))) a₀ := by
        rw [hd₁_zero, ← ha₀]
        exact hlt hj_ndvd
      obtain ⟨d₂, hd₂_ne, hd₂_div, L₂, R₂, hmul₂⟩ := ih _ hdvd d₁ hd₁_ne rfl
      refine ⟨d₂, hd₂_ne, hd₂_div, L₂ * L₁, R₁ * R₂, ?_⟩
      simp only [SpecialLinearGroup.coe_mul]
      rw [show ((L₂ : Matrix _ _ R) * (L₁ : Matrix _ _ R)) * diagonal d *
          ((R₁ : Matrix _ _ R) * (R₂ : Matrix _ _ R)) = (L₂ : Matrix _ _ R) *
          ((L₁ : Matrix _ _ R) * diagonal d * (R₁ : Matrix _ _ R)) * (R₂ : Matrix _ _ R)
          by simp [mul_assoc], hmul₁, hmul₂]

private noncomputable def slSuccEmbed {R : Type*} [CommRing R] {k : ℕ}
    (M : SpecialLinearGroup (Fin (k + 1)) R) :
    SpecialLinearGroup (Fin (k + 2)) R := by
  let e := fin1Sum (k + 1)
  refine ⟨(fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R)).submatrix e e, ?_⟩
  rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, one_mul, M.prop]

@[simp]
private lemma coe_slSuccEmbed {R : Type*} [CommRing R] {k : ℕ}
    (M : SpecialLinearGroup (Fin (k + 1)) R) :
    (slSuccEmbed M : Matrix (Fin (k + 2)) (Fin (k + 2)) R) =
      (fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0
        (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R)).submatrix
        (fin1Sum (k + 1)) (fin1Sum (k + 1)) :=
  rfl

private lemma slSuccEmbed_mul_diagonal {R : Type*} [CommRing R] (k : ℕ) (d : Fin (k + 2) → R)
    (L Q : SpecialLinearGroup (Fin (k + 1)) R) (d'_tail : Fin (k + 1) → R)
    (hmul : (L : Matrix _ _ R) * diagonal (fun i : Fin (k + 1) ↦ d ⟨i.val + 1, by omega⟩) *
      (Q : Matrix _ _ R) = diagonal d'_tail) :
    let d_out : Fin (k + 2) → R := fun i ↦
      if i = (0 : Fin (k + 2)) then d 0 else d'_tail ⟨i.val - 1, by omega⟩
    (slSuccEmbed L : Matrix _ _ R) * diagonal d *
      (slSuccEmbed Q : Matrix _ _ R) = diagonal d_out := by
  intro d_out
  have hsub : ∀ f : Fin (k + 2) → R,
      (diagonal (f ∘ (fin1Sum (k + 1)).symm)).submatrix (fin1Sum (k + 1))
        (fin1Sum (k + 1)) = diagonal f := fun f ↦ by
    simp [Function.comp_def]
  rw [coe_slSuccEmbed, coe_slSuccEmbed,
    show diagonal d =
      (diagonal (d ∘ (fin1Sum (k + 1)).symm)).submatrix (fin1Sum (k + 1)) (fin1Sum (k + 1))
      from (hsub d).symm]
  simp only [submatrix_mul_equiv]
  rw [diagonal_comp_fin1Sum_symm d]
  rw [fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    one_mul]
  rw [fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    mul_one]
  rw [show diagonal d_out =
      (diagonal (d_out ∘ (fin1Sum (k + 1)).symm)).submatrix (fin1Sum (k + 1))
        (fin1Sum (k + 1))
      from (hsub d_out).symm]; congr 1
  have h_out_decomp : diagonal (d_out ∘ (fin1Sum (k + 1)).symm) =
      fromBlocks (diagonal (fun _ : Fin 1 ↦ d 0)) 0 0 (diagonal d'_tail) := by
    rw [diagonal_comp_fin1Sum_symm d_out]
    have h0 : d_out 0 = d 0 := by simp [d_out]
    have htail : (fun i : Fin (k + 1) ↦ d_out ⟨i.val + 1, by omega⟩) = d'_tail := by
      funext i; simp [d_out]
    rw [h0, htail]
  rw [h_out_decomp, hmul]

private lemma divChain_prepend {R : Type*} [CommRing R] (k : ℕ) (c : R) (d_tail' : Fin (k + 1) → R)
    (hc : ∀ i, c ∣ d_tail' i)
    (htail : ∀ (i : ℕ) (hi : i + 1 < k + 1), d_tail' ⟨i, by omega⟩ ∣ d_tail' ⟨i + 1, hi⟩)
    (i : ℕ) (hi : i + 1 < k + 2) :
    (if (⟨i, by omega⟩ : Fin (k + 2)) = 0 then c else d_tail' ⟨i - 1, by omega⟩) ∣
    (if (⟨i + 1, hi⟩ : Fin (k + 2)) = 0 then c else d_tail' ⟨i + 1 - 1, by omega⟩) := by
  cases i with
  | zero =>
    rw [ite_eq_left (show (⟨0, by omega⟩ : Fin (k + 2)) = 0 from rfl),
      ite_eq_right (show (⟨1, hi⟩ : Fin (k + 2)) ≠ 0 from
        fun h ↦ absurd (Fin.ext_iff.mp h) (by simp))]
    exact hc ⟨0, by omega⟩
  | succ i =>
    rw [ite_eq_right (show (⟨i + 1, by omega⟩ : Fin (k + 2)) ≠ 0 from
        fun h ↦ absurd (Fin.ext_iff.mp h) (by simp)),
      ite_eq_right (show (⟨i + 2, hi⟩ : Fin (k + 2)) ≠ 0 from
        fun h ↦ absurd (Fin.ext_iff.mp h) (by simp))]
    simp only [Nat.add_sub_cancel]
    exact htail i (by omega)

private lemma exists_divChain_of_diagonal_succ {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {k : ℕ}
    (ih : ∀ d : Fin (k + 1) → R, (∀ i, d i ≠ 0) →
      ∃ (d' : Fin (k + 1) → R) (_ : ∀ i, d' i ≠ 0)
        (_ : ∀ (i : ℕ) (hi : i + 1 < k + 1), d' ⟨i, by omega⟩ ∣ d' ⟨i + 1, hi⟩),
      ∃ (L Q : SpecialLinearGroup (Fin (k + 1)) R),
        (L : Matrix (Fin (k + 1)) (Fin (k + 1)) R) * diagonal d *
          (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) R) = diagonal d')
    (d : Fin (k + 2) → R) (hd : ∀ i, d i ≠ 0) :
    ∃ (d' : Fin (k + 2) → R) (_ : ∀ i, d' i ≠ 0)
      (_ : ∀ (i : ℕ) (hi : i + 1 < k + 2), d' ⟨i, by omega⟩ ∣ d' ⟨i + 1, hi⟩),
    ∃ (L Q : SpecialLinearGroup (Fin (k + 2)) R),
      (L : Matrix (Fin (k + 2)) (Fin (k + 2)) R) * diagonal d *
        (Q : Matrix (Fin (k + 2)) (Fin (k + 2)) R) = diagonal d' := by
  obtain ⟨d₁, hd₁_ne, hd₁_div, L₁, R₁, hmul₁⟩ := make_first_divide_all k d hd
  obtain ⟨d_tail', hd_tail'_ne, hd_tail'_chain, L_tail, R_tail, hmul_tail⟩ :=
    ih (fun i : Fin (k + 1) ↦ d₁ ⟨i.val + 1, by omega⟩)
      (fun i ↦ hd₁_ne ⟨i.val + 1, by omega⟩)
  set d₂ : Fin (k + 2) → R := fun i ↦
    if i = (0 : Fin (k + 2)) then d₁ 0
    else d_tail' ⟨i.val - 1, by omega⟩
  have hd₂_ne : ∀ i, d₂ i ≠ 0 := by
    intro i; simp only [d₂]; split_ifs <;> [exact hd₁_ne 0; exact hd_tail'_ne _]
  have hd₂_chain : ∀ (i : ℕ) (hi : i + 1 < k + 2),
      d₂ ⟨i, by omega⟩ ∣ d₂ ⟨i + 1, hi⟩ :=
    divChain_prepend k (d₁ 0) d_tail'
      (fun i ↦ dvd_diag_of_dvd_entries
        (diagonal fun i : Fin (k + 1) ↦ d₁ ⟨i.val + 1, by omega⟩) (d₁ 0) d_tail'
        (L_tail : Matrix _ _ R) (R_tail : Matrix _ _ R) hmul_tail
        (fun p q ↦ by
          rcases eq_or_ne p q with rfl | hpq
          · simpa using hd₁_div ⟨p.val + 1, by omega⟩
          · simp [diagonal_apply_ne _ hpq]) i) hd_tail'_chain
  refine ⟨d₂, hd₂_ne, hd₂_chain, slSuccEmbed L_tail * L₁, R₁ * slSuccEmbed R_tail, ?_⟩
  simp only [SpecialLinearGroup.coe_mul]
  rw [show ((slSuccEmbed L_tail : Matrix _ _ R) * (L₁ : Matrix _ _ R)) * diagonal d *
    ((R₁ : Matrix _ _ R) * (slSuccEmbed R_tail : Matrix _ _ R)) =
    (slSuccEmbed L_tail : Matrix _ _ R) * ((L₁ : Matrix _ _ R) * diagonal d *
    (R₁ : Matrix _ _ R)) * (slSuccEmbed R_tail : Matrix _ _ R)
    by simp [mul_assoc], hmul₁,
    slSuccEmbed_mul_diagonal k d₁ L_tail R_tail d_tail' hmul_tail]

private lemma dvd_of_le_of_chain {R : Type*} [CommRing R] {n : ℕ} {d : Fin n → R}
    (hchain : ∀ (i : ℕ) (hi : i + 1 < n), d ⟨i, by omega⟩ ∣ d ⟨i + 1, hi⟩)
    {i j : Fin n} (hij : i ≤ j) : d i ∣ d j := by
  suffices h : ∀ (t : ℕ) (ht : i.val + t < n), d i ∣ d ⟨i.val + t, ht⟩ by
    simpa [Nat.add_sub_cancel' (Fin.val_le_of_le hij)] using h (j.val - i.val) (by omega)
  intro t
  induction t with
  | zero => intro _; exact dvd_rfl
  | succ m ih => exact fun ht ↦ dvd_trans (ih (by omega)) (hchain (i.val + m) ht)

/-- **Divisibility-chain normalization for diagonal matrices over a PID.** Every diagonal matrix
over a principal ideal domain whose diagonal entries are all nonzero is equivalent under `SL_n`
row and column operations to a diagonal matrix with nonzero entries forming a divisibility chain
`d' 0 ∣ d' 1 ∣ ⋯`. -/
theorem exists_SL_diagonal_dvd_of_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {n : ℕ} (d : Fin n → R) (hd : ∀ i, d i ≠ 0) :
    ∃ (L Q : SpecialLinearGroup (Fin n) R) (d' : Fin n → R),
      (∀ i, d' i ≠ 0) ∧ (∀ ⦃i j : Fin n⦄, i ≤ j → d' i ∣ d' j) ∧
      (L : Matrix (Fin n) (Fin n) R) * diagonal d * (Q : Matrix (Fin n) (Fin n) R) =
        diagonal d' := by
  suffices h : ∀ (m : ℕ) (d : Fin m → R), (∀ i, d i ≠ 0) →
      ∃ (d' : Fin m → R) (_ : ∀ i, d' i ≠ 0)
        (_ : ∀ (i : ℕ) (hi : i + 1 < m), d' ⟨i, by omega⟩ ∣ d' ⟨i + 1, hi⟩),
      ∃ (L Q : SpecialLinearGroup (Fin m) R),
        (L : Matrix (Fin m) (Fin m) R) * diagonal d *
          (Q : Matrix (Fin m) (Fin m) R) = diagonal d' by
    obtain ⟨d', hd', hchain, L, Q, hmul⟩ := h n d hd
    exact ⟨L, Q, d', hd', fun _ _ hij ↦ dvd_of_le_of_chain hchain hij, hmul⟩
  intro m
  induction m with
  | zero => exact fun d hd ↦ ⟨d, hd, fun _ hi ↦ by omega, 1, 1, by simp⟩
  | succ m ih =>
    cases m with
    | zero => exact fun d hd ↦ ⟨d, hd, fun _ hi ↦ by omega, 1, 1, by simp⟩
    | succ k => exact exists_divChain_of_diagonal_succ ih

end DivChainPID

end Matrix

namespace Submodule

/-- **Divisibility-chain Smith normal form over a PID.** If `N ≤ M` is a submodule of equal rank
in a finite free module over a principal ideal domain, there exist bases of `M` and `N` such that
each basis vector of `N` is a scalar multiple `d i • b i` with nonzero `d 0 ∣ d 1 ∣ ⋯ ∣ d (n-1)`. -/
theorem exists_basis_dvd_of_isPrincipalIdealRing {A : Type*} [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] {n : ℕ} {M : Type*} [AddCommGroup M] [Module A M]
    (N : Submodule A M) (b₀ : Module.Basis (Fin n) A M)
    (h : Module.finrank A N = Module.finrank A M) :
    ∃ (b : Module.Basis (Fin n) A M) (d : Fin n → A) (bN : Module.Basis (Fin n) A N),
      (∀ i, d i ≠ 0) ∧ (∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) ∧ ∀ i, (bN i : M) = d i • b i := by
  classical
  let snf := N.smithNormalFormOfRankEq b₀ h
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Equiv.ofBijective snf.f
      ((Fintype.bijective_iff_injective_and_card snf.f).mpr ⟨snf.f.injective, Fintype.card_fin _⟩)
  let b₁ := snf.bM
  let a : Fin n → A := snf.a ∘ e.symm
  let bN₁ : Module.Basis (Fin n) A N := snf.bN.reindex e
  have hdef (i : Fin n) : (bN₁ i : M) = a i • b₁ i := by
    have hf : snf.f (e.symm i) = i := e.apply_symm_apply i
    have hsnf := snf.snf (e.symm i)
    rw [hf] at hsnf
    simpa [bN₁, a] using hsnf
  have ha (i : Fin n) : a i ≠ 0 := fun hi ↦
    bN₁.ne_zero i (Subtype.ext (by simp [hdef i, hi]))
  obtain ⟨L, R, d, hd0, hdchain, hLR⟩ := Matrix.exists_SL_diagonal_dvd_of_ne_zero a ha
  have hL : IsUnit (L : Matrix (Fin n) (Fin n) A).det := by rw [L.prop]; exact isUnit_one
  have hR : IsUnit (R : Matrix (Fin n) (Fin n) A).det := by rw [R.prop]; exact isUnit_one
  let b := b₁.map
    (Matrix.toLinearEquiv b₁ (L : Matrix _ _ A)⁻¹ (Matrix.isUnit_nonsing_inv_det _ hL))
  let bN := bN₁.map (Matrix.toLinearEquiv bN₁ (R : Matrix _ _ A) hR)
  have hbb₁ : b.toMatrix b₁ = (L : Matrix _ _ A) := by
    have hb₁b : b₁.toMatrix b = (L : Matrix _ _ A)⁻¹ := by
      ext i j; simp [b, Module.Basis.toMatrix_apply, Matrix.toLin_self, Finsupp.single_apply]
    rw [← Matrix.mul_nonsing_inv_cancel_left (A := (L : Matrix _ _ A)) (b.toMatrix b₁) hL,
      ← hb₁b, b₁.toMatrix_mul_toMatrix_flip, Matrix.mul_one]
  have hbNbN₁ : bN₁.toMatrix bN = (R : Matrix _ _ A) := by
    ext i j; simp [bN, Module.Basis.toMatrix_apply, Matrix.toLin_self, Finsupp.single_apply]
  refine ⟨b, d, bN, hd0, hdchain, (Module.Basis.toMatrix_eq_diagonal_iff bN b N.subtype d).mp ?_⟩
  rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      (b := bN) (b' := bN₁) (c := b) (c' := b₁) (f := N.subtype),
    hbb₁, hbNbN₁, (Module.Basis.toMatrix_eq_diagonal_iff bN₁ b₁ N.subtype a).mpr hdef, hLR]

end Submodule
