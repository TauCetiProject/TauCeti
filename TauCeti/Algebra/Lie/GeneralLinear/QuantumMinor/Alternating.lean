/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.LinearCombination

/-!
# Column alternation of quantum minors

A family `E` satisfies the matrix-unit relations when its ring commutators are those of the
general linear matrix units (`Matrix.HasMatrixUnitLieRelations`). The matrix units themselves
satisfy them, and so does every image of such a family under a map carrying ring commutators to
ring commutators, such as a ring homomorphism. For a `2 × 2` family they are six commutation
relations (`Matrix.hasMatrixUnitLieRelations_fin_two_iff`).

The matrix-unit relations give an exchange identity for the two factors at consecutive
spectral parameters. Pairing the Leibniz terms that swap the two selected rows makes the
quantum minor alternating in its column tuple as well as in its row tuple. In particular,
a repeated column kills the minor, without an assumption on the characteristic.

See A. Molev, M. Nazarov and G. Olshanski, *Yangians and classical Lie algebras*, §2,
and L. Alpöge's `Formalism.REAL.QSkewRow` for the column alternation identity.
-/

public section

namespace Matrix

open Equiv Equiv.Perm

variable {ι K A : Type*} [DecidableEq ι] [CommRing K] [Ring A] [Algebra K A]

/-- A family of elements whose ring commutators are those of the general linear matrix units:
`E a b * E c d - E c d * E a b = δ_{bc} E a d - δ_{da} E c b`. -/
def HasMatrixUnitLieRelations (E : Matrix ι ι A) : Prop :=
  ∀ a b c d, E a b * E c d - E c d * E a b =
    (if b = c then E a d else 0) - (if d = a then E c b else 0)

/-- The entrywise characterization of the matrix-unit relations. -/
theorem hasMatrixUnitLieRelations_iff {E : Matrix ι ι A} : E.HasMatrixUnitLieRelations ↔
    ∀ a b c d, E a b * E c d - E c d * E a b =
      (if b = c then E a d else 0) - (if d = a then E c b else 0) :=
  (Iff.rfl)

/-- The matrix-unit relations for a `2 × 2` family `!![a, u; w, d]` are the six commutation
relations `[a, d] = 0`, `[a, u] = u`, `[d, u] = -u`, `[a, w] = -w`, `[d, w] = w` and
`[u, w] = a - d` of the matrix units `E₀₀, E₁₁, E₀₁, E₁₀`. -/
theorem hasMatrixUnitLieRelations_fin_two_iff {a d u w : A} :
    HasMatrixUnitLieRelations !![a, u; w, d] ↔
      a * d = d * a ∧ a * u - u * a = u ∧ d * u - u * d = -u ∧ a * w - w * a = -w ∧
        d * w - w * d = w ∧ u * w - w * u = a - d := by
  simp only [hasMatrixUnitLieRelations_iff, Fin.forall_fin_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    sub_self, sub_zero, zero_sub, neg_zero, true_and, and_true]
  grind

/-- A family multiplying like matrix units, `E i j * E k l = δ_{jk} E i l`, satisfies the
matrix-unit relations. -/
theorem HasMatrixUnitLieRelations.of_mul_eq_ite {E : Matrix ι ι A}
    (h : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) :
    E.HasMatrixUnitLieRelations := by
  intro a b c d
  rw [h a b c d, h c d a b]

/-- The matrix units `single i j 1` satisfy the matrix-unit relations. -/
theorem hasMatrixUnitLieRelations_single [Fintype ι] (R : Type*) [Ring R] :
    HasMatrixUnitLieRelations (of fun i j ↦ (single i j 1 : Matrix ι ι R)) := by
  refine .of_mul_eq_ite fun a b c d ↦ ?_
  simp only [of_apply]
  split_ifs with h
  · subst h
    simp
  · exact single_mul_single_of_ne (h := h) ..

/-- The matrix-unit relations pass to the image under any additive map carrying ring commutators
to ring commutators, such as the map of `𝔤𝔩ₙ` into its universal enveloping algebra. -/
theorem HasMatrixUnitLieRelations.map_of_commutator {B F : Type*} [Ring B] [FunLike F A B]
    [AddMonoidHomClass F A B] {E : Matrix ι ι A} (hE : E.HasMatrixUnitLieRelations) (f : F)
    (hf : ∀ x y, f (x * y - y * x) = f x * f y - f y * f x) :
    (E.map f).HasMatrixUnitLieRelations := by
  intro a b c d
  simp only [map_apply]
  rw [← hf, hE, map_sub]
  split_ifs <;> simp

/-- The matrix-unit relations pass to the image under a ring homomorphism. -/
theorem HasMatrixUnitLieRelations.map {B F : Type*} [Ring B] [FunLike F A B]
    [RingHomClass F A B] {E : Matrix ι ι A} (hE : E.HasMatrixUnitLieRelations) (f : F) :
    (E.map f).HasMatrixUnitLieRelations :=
  hE.map_of_commutator f fun x y ↦ by simp only [map_sub, map_mul]

/-- Negative transpose preserves the matrix-unit commutator relations. -/
theorem HasMatrixUnitLieRelations.neg_transpose {E : Matrix ι ι A}
    (hE : E.HasMatrixUnitLieRelations) : (-Eᵀ).HasMatrixUnitLieRelations := by
  intro a b c d
  simp only [Matrix.neg_apply, transpose_apply, neg_mul_neg]
  rw [hE b a d c]
  simp only [eq_comm (a := a) (b := d), eq_comm (a := c) (b := b)]
  split_ifs <;> simp [sub_eq_add_neg, add_comm]

/-- Adding a diagonal with constant entry `c` preserves the matrix-unit relations when `c`
commutes with each generator. -/
theorem HasMatrixUnitLieRelations.add_diagonal {E : Matrix ι ι A}
    (hE : E.HasMatrixUnitLieRelations) (c : A) (hc : ∀ i j, Commute (E i j) c) :
    (E + diagonal (fun _ ↦ c)).HasMatrixUnitLieRelations := by
  rw [hasMatrixUnitLieRelations_iff] at hE ⊢
  intro i j k l
  have hcomm (a b d e : ι) : Commute (E a b) (diagonal (fun _ : ι ↦ c) d e) := by
    by_cases h : d = e <;> simp [h, hc]
  have hdiag (a b d e : ι) :
      Commute (diagonal (fun _ : ι ↦ c) a b) (diagonal (fun _ : ι ↦ c) d e) := by
    by_cases h : a = b <;> by_cases h' : d = e <;> simp [h, h', Commute.refl]
  -- The mixed terms cancel on the left, and the two diagonal corrections cancel on the right.
  have hm : (E i j + diagonal (fun _ ↦ c) i j) * (E k l + diagonal (fun _ ↦ c) k l) -
      (E k l + diagonal (fun _ ↦ c) k l) * (E i j + diagonal (fun _ ↦ c) i j) =
      E i j * E k l - E k l * E i j := by
    simp only [add_mul, mul_add, (hcomm i j k l).eq, (hcomm k l i j).eq, (hdiag i j k l).eq]
    abel
  simp only [Matrix.add_apply, hm, hE]
  by_cases h : j = k <;> by_cases h' : i = l <;>
    simp [h, h', Ne.symm]

section Alternation

attribute [local instance 100] LieRing.ofAssociativeRing

-- Only used to compare the two positions in a Leibniz product.
private def shifted (E : Matrix ι ι A) (s : K) (a b : ι) : A :=
  (if a = b then algebraMap K A s else 0) + E a b

private theorem shifted_pair (E : Matrix ι ι A) (hE : E.HasMatrixUnitLieRelations)
    (s : K) (a b c d : ι) :
    shifted E s a c * shifted E (s - 1) b d -
      shifted E s b c * shifted E (s - 1) a d =
    shifted E (s - 1) b d * shifted E s a c -
      shifted E (s - 1) b c * shifted E s a d := by
  have hcentral (u : K) (i j : ι) (x : A) : ⁅(if i = j then algebraMap K A u else 0), x⁆ = 0 := by
    split <;> simp [Commute.lie_eq (Algebra.commutes u x)]
  have hcentral' (u : K) (i j : ι) (x : A) : ⁅x, (if i = j then algebraMap K A u else 0)⁆ = 0 := by
    rw [← lie_skew, hcentral, neg_zero]
  have hcomm : ⁅shifted E s a c, shifted E (s - 1) b d⁆ = ⁅E a c, E b d⁆ := by
    simp only [shifted, add_lie, lie_add, hcentral, hcentral', zero_add]
  have hstep i j : shifted E (s - 1) i j = shifted E s i j - (if i = j then 1 else 0) := by
    by_cases hij : i = j
    · simp [shifted, hij]
      abel
    · simp [shifted, hij]
  have hcross : shifted E s b c * shifted E (s - 1) a d -
      shifted E (s - 1) b c * shifted E s a d = E a c * E b d - E b d * E a c := by
    rw [hstep b c, hstep a d, hE]
    simp only [mul_sub, sub_mul]
    by_cases hbc : b = c <;> by_cases had : d = a <;>
      simp [hbc, had, eq_comm (a := a) (b := d), eq_comm (a := c) (b := b), shifted]
  simp only [Ring.lie_def] at hcomm
  rw [← hcross] at hcomm
  linear_combination (norm := abel) hcomm

-- The matrix of shifted entries whose column determinant is the quantum minor.
private def shiftedMatrix (E : Matrix ι ι A) (u : K) {n : ℕ} (a b : Fin n → ι) :
    Matrix (Fin n) (Fin n) A :=
  of fun r k ↦ shifted E (u - (k.val : K)) (a r) (b k)

-- Unfolding `quantumMinor` and `shifted` gives the same matrix.
private theorem quantumMinor_eq_columnDet_shiftedMatrix (E : Matrix ι ι A) (u : K) {n : ℕ}
    (a b : Fin n → ι) : E.quantumMinor u a b = (shiftedMatrix E u a b).columnDet :=
  quantumMinor_eq_columnDet E u a b

-- `shifted_pair` for the two-row minor of `shiftedMatrix` in the adjacent columns `i, i + 1`.
private theorem shiftedMatrix_pair (E : Matrix ι ι A) (hE : E.HasMatrixUnitLieRelations)
    (u : K) {n : ℕ} (a b : Fin (n + 1) → ι) (i : Fin n) (r s : Fin (n + 1)) :
    shiftedMatrix E u a b r i.castSucc * shiftedMatrix E u a b s i.succ -
      shiftedMatrix E u a b s i.castSucc * shiftedMatrix E u a b r i.succ =
    shifted E (u - i.val - 1) (a s) (b i.succ) * shifted E (u - i.val) (a r) (b i.castSucc) -
      shifted E (u - i.val - 1) (a s) (b i.castSucc) *
        shifted E (u - i.val) (a r) (b i.succ) := by
  simp only [shiftedMatrix, of_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
    ← sub_sub]
  exact shifted_pair E hE (u - i.val) (a r) (a s) (b i.castSucc) (b i.succ)

private theorem quantumMinor_comp_swap_right (E : Matrix ι ι A)
    (hE : E.HasMatrixUnitLieRelations) (u : K) {n : ℕ} (a b : Fin (n + 1) → ι) (i : Fin n) :
    E.quantumMinor u a (b ∘ swap i.castSucc i.succ) = -E.quantumMinor u a b := by
  simp only [quantumMinor_eq_columnDet_shiftedMatrix]
  rw [← neg_one_smul ℤ]
  apply columnDet_eq_zsmul_of_adjacent _ _ _ (i := i.castSucc) (j := i.succ) (by simp)
  · intro r k hi hj
    simp [shiftedMatrix, swap_apply_of_ne_of_ne hi hj]
  · intro r s _
    rw [shiftedMatrix_pair E hE, shiftedMatrix_pair E hE, neg_one_smul, neg_sub]
    simp only [Function.comp_apply, swap_apply_left, swap_apply_right]

/-- Permuting the columns of a quantum minor multiplies it by the sign of the permutation. -/
@[simp] theorem quantumMinor_comp_perm_right (E : Matrix ι ι A)
    (hE : E.HasMatrixUnitLieRelations) (u : K) {n : ℕ} (a b : Fin n → ι) (e : Perm (Fin n)) :
    E.quantumMinor u a (b ∘ e) = sign e • E.quantumMinor u a b := by
  cases n with
  | zero => rw [Subsingleton.elim e 1]; simp
  | succ n =>
    induction (mclosure_swap_castSucc_succ n).ge (Submonoid.mem_top e) using
      Submonoid.closure_induction_left generalizing b with
    | one => simp
    | mul_left x hx y _ ih =>
      obtain ⟨i, rfl⟩ := hx
      rw [Perm.coe_mul, ← Function.comp_assoc, ih,
        quantumMinor_comp_swap_right E hE u a b i, sign_mul,
        sign_swap i.castSucc_lt_succ.ne]
      simp [Units.smul_def]

/-- Moving column `i` to the end of the tuple multiplies the minor by `(-1)^(n - i)`. -/
theorem quantumMinor_snoc_removeNth_right (E : Matrix ι ι A)
    (hE : E.HasMatrixUnitLieRelations) (u : K) {n : ℕ} (a b : Fin (n + 1) → ι)
    (i : Fin (n + 1)) :
    E.quantumMinor u a (Fin.snoc (i.removeNth b) (b i)) =
      (-1 : ℤ) ^ (n - i.val) • E.quantumMinor u a b := by
  -- Conjugate the permutation that moves a column to the front by reversal of the tuple.
  let e : Perm (Fin (n + 1)) := Fin.revPerm * (i.rev.cycleRange)⁻¹ * Fin.revPerm⁻¹
  have hb : Fin.snoc (i.removeNth b) (b i) = b ∘ e := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [e, Fin.revPerm_symm, Fin.cycleRange_symm_zero]
    · simp [e, Fin.revPerm_symm, Fin.rev_castSucc,
        Fin.cycleRange_symm_succ, Fin.rev_succAbove, Fin.removeNth]
  have hs : sign e = (-1) ^ (n - i.val) := by
    simp [e, sign_mul, sign_inv, Fin.sign_cycleRange, Fin.val_rev, mul_comm, mul_left_comm]
  rw [hb, E.quantumMinor_comp_perm_right hE, hs, Units.smul_def]
  simp

private theorem quantumMinor_eq_zero_of_adjacent_eq (E : Matrix ι ι A)
    (hE : E.HasMatrixUnitLieRelations) (u : K) {n : ℕ} (a b : Fin (n + 1) → ι) (i : Fin n)
    (h : b i.castSucc = b i.succ) : E.quantumMinor u a b = 0 := by
  rw [quantumMinor_eq_columnDet_shiftedMatrix]
  refine (columnDet_eq_zsmul_of_adjacent _ _ 0 (i := i.castSucc) (j := i.succ) (by simp)
    (fun _ _ _ _ ↦ rfl) ?_).trans (zero_smul _ _)
  intro r s _
  rw [shiftedMatrix_pair E hE, h, sub_self, zero_smul]

/-- A quantum minor with a repeated column index vanishes. -/
theorem quantumMinor_eq_zero_of_not_injective_right (E : Matrix ι ι A)
    (hE : E.HasMatrixUnitLieRelations) (u : K) {n : ℕ} (a b : Fin n → ι)
    (h : ¬ Function.Injective b) : E.quantumMinor u a b = 0 := by
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp h
  have hn : 2 ≤ n := by omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hn)
    (Fin.cases i fun _ ↦ j) (Fin.castLE_injective hn) (by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hne hxy).elim
      · exact (hne hxy.symm).elim
      · rfl)
  have h₀ : e 0 = i := he 0
  have h₁ : e 1 = j := he 1
  have hzero := quantumMinor_eq_zero_of_adjacent_eq E hE u a (b ∘ e) 0
    (by simpa [Function.comp_apply, h₀, h₁] using heq)
  rw [quantumMinor_comp_perm_right E hE] at hzero
  simpa [smul_smul] using congrArg (fun x : A ↦ (sign e)⁻¹ • x) hzero

end Alternation

end Matrix
