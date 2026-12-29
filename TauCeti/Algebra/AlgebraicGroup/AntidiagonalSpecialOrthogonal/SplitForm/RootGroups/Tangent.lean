/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.RootGroups.Index
public import Mathlib.Algebra.DualNumber
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DualNumber

/-!
# The infinitesimal matrices preserving the split quadratic form

Let `q_l` be the standard split form on `Rˡ` over a commutative ring `R`, with no assumption on `2`,
and write `i' = l - 1 - i`. A matrix `1 + ε M` over the dual numbers `R[ε]` which preserves `q_l`
and has determinant one satisfies `M_{j' i'} = -M_{ij}` for indices different from the middle one,
`M_{i m} = -2 M_{m i'}` for the middle index `m`, `M_{i' i} = 0`, and `M_{m m} = 0`. So `M` is a
linear combination of the diagonal matrices `E_ii - E_{i' i'}`, the matrices `E_ij - E_{j' i'}`,
and, for odd `l`, the matrices `2 E_im - E_{m i'}`. The last two families consist of the
derivatives at `0` of the root matrices.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `splitFormRootTangent`: the derivative at `0` of a root matrix.
* `snd_splitFormRootMatrix_inr`: its characterization over the dual numbers.
* `mem_of_forall_polar_splitForm_eq_zero_of_trace_eq_zero`: the decomposition of `M`.
* `polar_splitForm_mulVec_eq_zero_of_dualNumber`: if `1 + ε M` preserves `q_l`, then `x` and `M x`
  are orthogonal for the polar form, for every `x`.
-/

public section

open Matrix DualNumber
open TauCeti.QuadraticForm (splitForm polar_splitForm_single map_splitForm map_polar_splitForm)

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe w

variable {l : ℕ} {A : Type w} [CommRing A]

/-! ### Derivatives of the root matrices -/

/-- **The derivative at `0` of a root matrix**: `E_ij - E_{j' i'}` for a long root `(i, j)`, and
`2 E_im - E_{m i'}` for a short root `(i, m)`. -/
def splitFormRootTangent : SplitFormRootIndex l → Matrix (Fin l) (Fin l) A
  | .long r => rootNilpotent r.i r.j
  | .short s => single s.i s.m 2 - single s.m s.i.rev 1

@[simp]
theorem splitFormRootTangent_long (r : RootSubgroupIndex l) :
    splitFormRootTangent (A := A) (.long r) = rootNilpotent r.i r.j :=
  (rfl)

@[simp]
theorem splitFormRootTangent_short (s : ShortRootIndex l) :
    splitFormRootTangent (A := A) (.short s) = single s.i s.m 2 - single s.m s.i.rev 1 :=
  (rfl)

/-- Over the dual numbers, the infinitesimal part of `x_α(ε a)` is `a` times the derivative of `x_α`
at `0`. -/
theorem snd_splitFormRootMatrix_inr (α : SplitFormRootIndex l) (a : A) (i j : Fin l) :
    TrivSqZeroExt.snd (splitFormRootMatrix α (TrivSqZeroExt.inr a : A[ε]) i j) =
      a * splitFormRootTangent α i j := by
  have h1 : TrivSqZeroExt.snd ((1 : Matrix (Fin l) (Fin l) A[ε]) i j) = 0 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  cases α with
  | long r =>
    simp only [splitFormRootMatrix_long, rootMatrix_def, rootNilpotent_def, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, TrivSqZeroExt.snd_add, h1, zero_add,
      splitFormRootTangent_long, single_apply, smul_eq_mul]
    split_ifs <;> simp
  | short s =>
    simp only [splitFormRootMatrix_short, splitFormShortRootMatrix_def, Matrix.add_apply,
      Matrix.sub_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, h1, zero_add,
      splitFormRootTangent_short, single_apply, TrivSqZeroExt.inr_mul_inr]
    have h2 : (2 : A) - 1 = 1 := by norm_num
    split_ifs <;> simp [two_mul, mul_two, h2]

/-! ### The equations of the Lie algebra -/

/-- If the matrix `N = 1 + ε M` over the dual numbers preserves `q_l`, then `x` and `M x` are
orthogonal for the polar form of `q_l`, for every `x`. -/
theorem polar_splitForm_mulVec_eq_zero_of_dualNumber {N : Matrix (Fin l) (Fin l) A[ε]}
    (hN : N.map TrivSqZeroExt.fst = 1)
    (h : ∀ x, splitForm A[ε] l (N *ᵥ x) = splitForm A[ε] l x) (x : Fin l → A) :
    QuadraticMap.polar (splitForm A l) x (N.map TrivSqZeroExt.snd *ᵥ x) = 0 := by
  let f : A →+* A[ε] := TrivSqZeroExt.inlHom A A
  have hx : N *ᵥ (f ∘ x) = f ∘ x + (ε : A[ε]) • (f ∘ (N.map TrivSqZeroExt.snd *ᵥ x)) := by
    funext i
    refine TrivSqZeroExt.ext ?_ ?_
    · have h1 := congrFun (congrArg (· *ᵥ x) hN) i
      simp only [one_mulVec] at h1
      simpa [mulVec, dotProduct, f, TrivSqZeroExt.fst_sum] using h1
    · simp [mulVec, dotProduct, f, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, mul_comm]
  have h2 := h (f ∘ x)
  rw [hx, QuadraticMap.map_add (splitForm A[ε] l), QuadraticMap.map_smul,
    QuadraticMap.polar_smul_right, ← map_polar_splitForm, DualNumber.eps_mul_eps, zero_smul,
    add_zero, add_eq_left] at h2
  simpa [f] using congrArg TrivSqZeroExt.snd h2

section Decomposition

variable {M : Matrix (Fin l) (Fin l) A}
  (hM : ∀ x, QuadraticMap.polar (splitForm A l) x (M *ᵥ x) = 0)

include hM

/-- The entry of `M` at `(i', i)` vanishes, for `i` not the middle index. -/
private theorem apply_rev_self_eq_zero {i : Fin l} (hi : i ≠ i.rev) : M i.rev i = 0 := by
  have h := hM (Pi.single i 1)
  rw [QuadraticMap.polar_comm, polar_splitForm_single, ite_eq_right hi, mulVec_single_one,
    mul_one] at h
  exact h

/-- The polar form of `e_i` and `M e_j` is antisymmetric in `i` and `j`. -/
private theorem polar_single_mulVec_single_add (i j : Fin l) :
    QuadraticMap.polar (splitForm A l) (M *ᵥ Pi.single j 1) (Pi.single i 1) +
      QuadraticMap.polar (splitForm A l) (M *ᵥ Pi.single i 1) (Pi.single j 1) = 0 := by
  have h := hM (Pi.single i 1 + Pi.single j 1)
  rw [mulVec_add, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_add_right, hM, hM, zero_add, add_zero] at h
  rw [QuadraticMap.polar_comm, QuadraticMap.polar_comm _ (M *ᵥ Pi.single i 1)]
  exact h

/-- The entries of `M` at `(i, j)` and `(j', i')` are opposite, away from the middle index. -/
private theorem apply_rev_rev {i j : Fin l} (hi : i ≠ i.rev) (hj : j ≠ j.rev) :
    M j.rev i.rev = -M i j := by
  have h := polar_single_mulVec_single_add hM i.rev j
  rw [polar_splitForm_single, polar_splitForm_single, Fin.rev_rev, ite_eq_right hi.symm,
    ite_eq_right hj, mulVec_single_one, mulVec_single_one, mul_one, mul_one] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The entry of `M` at `(i, m)` is `-2` times that at `(m, i')`, for `m` the middle index. -/
private theorem apply_middle {i m : Fin l} (hi : i ≠ i.rev) (hm : m = m.rev) :
    M i m = -(2 * M m i.rev) := by
  have h := polar_single_mulVec_single_add hM m i.rev
  rw [polar_splitForm_single, polar_splitForm_single, Fin.rev_rev, ite_eq_left hm,
    ite_eq_right hi.symm, mulVec_single_one, mulVec_single_one, mul_one, mul_one] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The entry of `M` at `(m, m)`, for `m` the middle index, is its trace. -/
private theorem apply_middle_middle {m : Fin l} (hm : m = m.rev) : M m m = M.trace := by
  rw [trace, ← Finset.add_sum_erase _ _ (Finset.mem_univ m), diag_apply, left_eq_add]
  have hne {i : Fin l} (h : i ≠ m) : i ≠ i.rev := fun e ↦ h <| by
    have e1 := congrArg Fin.val e
    have e2 := congrArg Fin.val hm
    rw [Fin.val_rev] at e1 e2
    exact Fin.ext (by omega)
  refine Finset.sum_involution (fun i _ ↦ i.rev) (fun i hi ↦ ?_) (fun i hi _ ↦ ?_) (fun i hi ↦ ?_)
    (fun i _ ↦ Fin.rev_rev i)
  · have h := hne (Finset.ne_of_mem_erase hi)
    rw [diag_apply, diag_apply, apply_rev_rev hM h h, add_neg_cancel]
  · exact (hne (Finset.ne_of_mem_erase hi)).symm
  · refine Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hi ?_, Finset.mem_univ _⟩
    rw [← Fin.rev_rev i, h, ← hm]

/-- The part of `M` at the positions `(i, j)` and `(j', i')`, for `i < j'`, is a multiple of
`E_ii - E_{i' i'}` or of the derivative of a root matrix. -/
private theorem add_single_rev_mem {W : Submodule A (Matrix (Fin l) (Fin l) A)}
    (hdiag : ∀ i : Fin l, i ≠ i.rev → single i i (1 : A) - single i.rev i.rev 1 ∈ W)
    (hroot : ∀ α : SplitFormRootIndex l, α.IsStandard → splitFormRootTangent α ∈ W)
    {i j : Fin l} (hij : i < j.rev) :
    single i j (M i j) + single j.rev i.rev (M j.rev i.rev) ∈ W := by
  by_cases hi : i = i.rev
  · -- The row index is the middle one: the short root `(j', i)`.
    have hj : j ≠ j.rev := fun hj ↦ by
      have e1 := congrArg Fin.val hi
      have e2 := congrArg Fin.val hj
      have e3 := Fin.lt_def.mp hij
      rw [Fin.val_rev] at e1 e2 e3
      omega
    have h := hroot (.short ⟨j.rev, i, hi.symm, hij.ne'⟩) (SplitFormRootIndex.isStandard_short _)
    convert W.smul_mem (-M i j) h using 1
    have hm := apply_middle hM (i := j.rev) (by rw [Fin.rev_rev]; exact hj.symm) hi
    rw [Fin.rev_rev] at hm
    have hr : single j.rev i.rev (M j.rev i.rev) = single j.rev i (M j.rev i) := by rw [← hi]
    rw [hr, hm, splitFormRootTangent_short]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, Fin.rev_rev,
      smul_eq_mul]
    split_ifs <;> ring
  by_cases hj : j = j.rev
  · -- The column index is the middle one: the short root `(i, j)`.
    have h := hroot (.short ⟨i, j, hj.symm, fun h ↦ hi (h ▸ hj)⟩)
      (SplitFormRootIndex.isStandard_short _)
    convert W.smul_mem (-M j i.rev) h using 1
    have hr : single j.rev i.rev (M j.rev i.rev) = single j i.rev (M j i.rev) := by rw [← hj]
    rw [hr, apply_middle hM hi hj, splitFormRootTangent_short]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [apply_rev_rev hM hi hj]
  by_cases hne : i = j
  · subst hne
    convert W.smul_mem (M i i) (hdiag i hi) using 1
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul]
    split_ifs <;> ring
  · have h := hroot (.long ⟨i, j, hne, hi, hj, fun h ↦ hij.ne (by rw [h, Fin.rev_rev])⟩)
      ((SplitFormRootIndex.isStandard_long _).mpr hij)
    convert W.smul_mem (M i j) h using 1
    rw [splitFormRootTangent_long, rootNilpotent_def]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul]
    split_ifs <;> ring

/-- **The infinitesimal matrices of determinant one preserving `q_l`** are linear combinations of
the diagonal matrices `E_ii - E_{i' i'}` and the derivatives of the root matrices of the standard
indices. -/
theorem mem_of_forall_polar_splitForm_eq_zero_of_trace_eq_zero (htr : M.trace = 0)
    {W : Submodule A (Matrix (Fin l) (Fin l) A)}
    (hdiag : ∀ i : Fin l, i ≠ i.rev → single i i (1 : A) - single i.rev i.rev 1 ∈ W)
    (hroot : ∀ α : SplitFormRootIndex l, α.IsStandard → splitFormRootTangent α ∈ W) : M ∈ W := by
  let f (p : Fin l × Fin l) : Matrix (Fin l) (Fin l) A := single p.1 p.2 (M p.1 p.2)
  let σ : Fin l × Fin l ≃ Fin l × Fin l :=
    (Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)
  have hσ (p : Fin l × Fin l) : σ p = (p.2.rev, p.1.rev) := rfl
  -- Entries at `(i, i')` vanish.
  have hzero (p : Fin l × Fin l) (hp : p.1 = p.2.rev) : f p = 0 := by
    simp only [f, hp]
    by_cases h : p.2 = p.2.rev
    · rw [← h, apply_middle_middle hM h, htr, single_zero]
    · rw [apply_rev_self_eq_zero hM h, single_zero]
  -- Collect the entries at `(i, j)` and `(j', i')`.
  have hsum : M = ∑ p, if p.1 < p.2.rev then f p + f (σ p) else 0 := by
    have h1 : ∑ p, (if p.2.rev < p.1 then f p else 0) =
        ∑ p, if p.1 < p.2.rev then f (σ p) else 0 := by
      rw [← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun p _ ↦ by simp only [hσ, Fin.rev_rev]
    calc
      M = ∑ p, f p := by
        rw [Fintype.sum_prod_type]
        exact matrix_eq_sum_single M
      _ = ∑ p, ((if p.1 < p.2.rev then f p else 0) + if p.2.rev < p.1 then f p else 0) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rcases lt_trichotomy p.1 p.2.rev with h | h | h
        · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
        · rw [hzero p h, ite_self, ite_self, add_zero]
        · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add]
      _ = _ := by
        rw [Finset.sum_add_distrib, h1, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  rw [hsum]
  refine sum_mem fun p _ ↦ ?_
  obtain ⟨i, j⟩ := p
  split_ifs with hij
  · simp only [f, hσ]
    simp only at hij
    exact add_single_rev_mem hM hdiag hroot hij
  · exact zero_mem _

end Decomposition

end TauCeti.AntidiagonalSpecialOrthogonal
