/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Cyclic contractions of matrix entries

Let `Y` be a multiplicative family of square matrices over a commutative semiring. A permutation
`σ` of `Fin d` contracts the entries `Y (w l) (i (σ l)) (i l)` along the cycles of `σ`: the sum
over all index tuples `i` is a product of traces of products of the matrices `Y (w l)`. This file
proves the consequence that is used to express cycle-trace functions through traces of words:
the contraction lies in every subsemiring that contains the traces of the family.

## Main results

* `Matrix.sum_prod_apply_mem`: for a multiplicative family `Y` of matrices, the sum over index
  tuples `i : Fin d → ι` of `∏ l, Y (w l) (i (σ l)) (i l)` lies in every subsemiring that
  contains `trace (Y a)` for all `a`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 11 (Remark 11.8).
-/

public section

open Equiv

namespace Matrix

variable {ι : Type*} [Fintype ι] {R : Type*} [CommSemiring R] {d : ℕ}

/-- Sum out the index in the first position of a nontrivial cycle. -/
private theorem sum_join (Y : Fin (d + 1) → Matrix ι ι R) (τ : Perm (Fin d))
    (p : Fin d) (j : Fin d → ι) :
    (∑ a : ι, Y 0 (j p) a * ∏ l : Fin d, Y l.succ
      (Fin.cons (α := fun _ => ι) a j (Equiv.swap 0 p.succ (τ l).succ)) (j l)) =
    ∏ l, (if τ l = p then Y 0 * Y l.succ else Y l.succ) (j (τ l)) (j l) := by
  let r := τ.symm p
  have hr : τ r = p := τ.apply_symm_apply _
  simp_rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  simp only [hr, ite_true, swap_apply_right, Fin.cons_zero, Matrix.mul_apply, Finset.sum_mul,
    mul_assoc]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) (congrArg (_ * ·) ?_)
  refine Finset.prod_congr rfl fun l hl => ?_
  have h : τ l ≠ p := fun e => (Finset.mem_erase.mp hl).1 (τ.injective (e.trans hr.symm))
  rw [ite_eq_right h, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using h), Fin.cons_succ]

/-- For a multiplicative family `Y` of matrices, the sum over index tuples of the entries
`Y (w l) (i (σ l)) (i l)` contracted along a permutation `σ` lies in every subsemiring that
contains the traces of the matrices `Y a`. -/
theorem sum_prod_apply_mem {H : Type*} [Mul H] (Y : H → Matrix ι ι R)
    (hm : ∀ a b, Y (a * b) = Y a * Y b) (S : Subsemiring R) (ht : ∀ a, (Y a).trace ∈ S)
    (w : Fin d → H) (σ : Perm (Fin d)) :
    ∑ i : Fin d → ι, ∏ l, Y (w l) (i (σ l)) (i l) ∈ S := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨⟨p, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
    simp_rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ι)).sum_comp,
      Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ,
      Fin.cons_zero, Fin.cons_succ]
    cases p using Fin.cases with
    | zero =>
      have h := S.mul_mem (ht (w 0)) (ih (fun l => w l.succ) τ)
      simp only [Matrix.trace, diag_apply, Finset.sum_mul] at h
      simpa [Finset.mul_sum] using h
    | succ p =>
      let v (l : Fin d) := if τ l = p then w 0 * w l.succ else w l.succ
      refine Eq.subst (motive := (· ∈ S)) ?_ (ih v τ)
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.cons_succ]
      rw [sum_join (fun l => Y (w l)) τ p j]
      refine Finset.prod_congr rfl fun l _ => ?_
      dsimp [v]
      split <;> simp [hm]

end Matrix
