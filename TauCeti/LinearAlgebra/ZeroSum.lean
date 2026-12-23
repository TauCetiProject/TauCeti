/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.Algebra.BigOperators.Finset.PartialSum

/-!
# Consecutive coordinate differences in the zero-sum hyperplane

The vectors `eᵢ - eᵢ₊₁` form a basis of the zero-sum hyperplane. This is the classical
coordinate basis of the type-A root lattice. The coefficients in this basis are the
partial sums of the coordinates, and its dot products give the type-A Cartan matrix.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, plate I.
-/

public section

namespace TauCeti

open Finset Matrix Module

variable {R : Type*} [Ring R] (n : ℕ)

/-! ## The simple roots in classical coordinates -/

/-- The `i`-th Bourbaki simple root `eᵢ - eᵢ₊₁` of type `Aₙ` in the classical coordinates of
`R^{n+1}`. -/
def zeroSumSimpleRoot (i : Fin n) : Fin (n + 1) → R :=
  Pi.single i.castSucc 1 - Pi.single i.succ 1

theorem zeroSumSimpleRoot_apply (i : Fin n) (j : Fin (n + 1)) :
    zeroSumSimpleRoot (R := R) n i j =
      (if j = i.castSucc then 1 else 0) - if j = i.succ then 1 else 0 := by
  simp [zeroSumSimpleRoot, Pi.single_apply]

/-- Every simple root has coordinate sum zero. -/
theorem zeroSumSimpleRoot_mem_singleParityCheckCode (i : Fin n) :
    zeroSumSimpleRoot (R := R) n i ∈ singleParityCheckCode R (Fin (n + 1)) := by
  exact single_sub_single_mem_singleParityCheckCode i.castSucc i.succ

/-- **The dot products of the simple roots are the entries of the Cartan matrix of type `Aₙ`.** -/
theorem zeroSumSimpleRoot_dotProduct_zeroSumSimpleRoot (i j : Fin n) :
    zeroSumSimpleRoot (R := R) n i ⬝ᵥ zeroSumSimpleRoot (R := R) n j =
      (CartanMatrix.A n i j : R) := by
  simp only [zeroSumSimpleRoot, dotProduct_sub, dotProduct_single, mul_one]
  simp only [Pi.sub_apply, Pi.single_apply, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- The simple roots are consecutive differences of coordinate vectors. -/
theorem zeroSumSimpleRoot_eq (i : Fin n) :
    zeroSumSimpleRoot (R := R) n i = Pi.single i.castSucc 1 - Pi.single i.succ 1 := (rfl)

/-- The sum of the consecutive differences along an interval of the type-A chain telescopes
to the difference of the endpoint coordinate vectors. -/
theorem sum_ite_zeroSumSimpleRoot {a c : Fin (n + 1)} (hac : a ≤ c) :
    (∑ k : Fin n, if a.val ≤ k.val ∧ k.val < c.val then zeroSumSimpleRoot (R := R) n k else 0) =
      Pi.single a 1 - Pi.single c 1 := by
  have hprefix (j : Fin (n + 1)) :
      (∑ k : Fin n, if k.val < j.val then zeroSumSimpleRoot (R := R) n k else 0) =
        Pi.single 0 1 - Pi.single j 1 := by
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.val_succ, Nat.lt_succ_iff, ← Fin.le_def, ← sum_filter]
      have hf : (univ.filter fun k : Fin n ↦ k ≤ j) = Iic j := by ext k; simp
      rw [hf]
      simpa only [zeroSumSimpleRoot_eq, ← Finset.sum_neg_distrib, neg_sub] using
        congrArg Neg.neg (Fin.sum_Iic_sub j (fun k ↦ (Pi.single k 1 : Fin (n + 1) → R)))
  calc
    _ = (∑ k : Fin n, if k.val < c.val then zeroSumSimpleRoot (R := R) n k else 0) -
        (∑ k : Fin n, if k.val < a.val then zeroSumSimpleRoot (R := R) n k else 0) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> first | omega | simp
    _ = _ := by rw [hprefix, hprefix]; abel

/-- The short axis of the even type-A reversal is the difference of the coordinate vectors
at opposite letters, numbered from the outside toward the middle. -/
def zeroSumFoldAxis (i : Fin n) : Fin (2 * n + 1) → R :=
  Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)) 1 -
    Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)).rev 1

/-- The short axis is the difference of opposite coordinate vectors. -/
theorem zeroSumFoldAxis_eq (i : Fin n) :
    zeroSumFoldAxis (R := R) n i = Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)) 1 -
      Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)).rev 1 := (rfl)

/-- Every short fold axis has coordinate sum zero. -/
theorem zeroSumFoldAxis_mem_singleParityCheckCode (i : Fin n) :
    zeroSumFoldAxis (R := R) n i ∈ singleParityCheckCode R (Fin (2 * n + 1)) := by
  rw [zeroSumFoldAxis_eq]
  exact single_sub_single_mem_singleParityCheckCode _ _

/-! ## Partial sums and the expansion in the simple roots -/

/-- The partial sum through coordinate `k < n` of a combination of consecutive differences
is its coefficient at `k`. -/
private theorem sum_Iic_castSucc_sum_smul (c : Fin n → R) (k : Fin n) :
    ∑ j ∈ Iic k.castSucc, (∑ i, c i • zeroSumSimpleRoot (R := R) n i) j = c k := by
  have hfilter : Iic k.castSucc = univ.filter (fun j : Fin (n + 1) ↦ j.val < k.val + 1) := by
    ext j
    simp [Fin.le_def]
  rw [hfilter, ← prefixSum_def]
  simp only [zeroSumSimpleRoot_eq, smul_sub, ← Pi.single_smul', smul_eq_mul, mul_one,
    prefixSum_sum_single_castSucc_sub_single_succ, sum_filter, Nat.add_right_cancel_iff,
    ← Fin.ext_iff, Fintype.sum_ite_eq']

/-- The full sum of a combination of consecutive differences is zero. -/
private theorem sum_Iic_last_sum_smul (c : Fin n → R) :
    ∑ j ∈ Iic (Fin.last n), (∑ i, c i • zeroSumSimpleRoot (R := R) n i) j = 0 := by
  have hmem : (∑ i, c i • zeroSumSimpleRoot (R := R) n i) ∈
      singleParityCheckCode R (Fin (n + 1)) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (zeroSumSimpleRoot_mem_singleParityCheckCode n i)
  simpa only [← Fin.top_eq_last, Iic_top, mem_singleParityCheckCode] using hmem

/-- **The partial-sum expansion.** A vector of `R^{n+1}` with coordinate sum zero is the
combination of the simple roots `αₖ = eₖ - eₖ₊₁` whose coefficients are its partial sums
`x₀ + ⋯ + xₖ`. -/
theorem sum_smul_zeroSumSimpleRoot {x : Fin (n + 1) → R}
    (hx : x ∈ singleParityCheckCode R (Fin (n + 1))) :
    ∑ k : Fin n, (∑ j ∈ Iic k.castSucc, x j) • zeroSumSimpleRoot (R := R) n k = x := by
  rw [mem_singleParityCheckCode] at hx
  refine (sub_eq_zero.mp (eq_zero_of_forall_sum_Iic_eq_zero fun k ↦ ?_)).symm
  simp only [Pi.sub_apply, sum_sub_distrib]
  induction k using Fin.lastCases with
  | last =>
    rw [sum_Iic_last_sum_smul, ← Fin.top_eq_last, Iic_top, hx, sub_zero]
  | cast k =>
    rw [sum_Iic_castSucc_sum_smul, sub_self]

/-- **The simple roots `eᵢ - eᵢ₊₁` are linearly independent over `R`.** -/
theorem linearIndependent_zeroSumSimpleRoot :
    LinearIndependent R (zeroSumSimpleRoot (R := R) n) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
  rw [← sum_Iic_castSucc_sum_smul n c k, hc]
  simp

/-! ## The simple roots as a basis of the hyperplane -/

/-- **The simple roots form a basis of the zero-sum hyperplane**
`TauCeti.singleParityCheckCode R (Fin (n + 1))`. -/
noncomputable def zeroSumBasis : Basis (Fin n) R (singleParityCheckCode R (Fin (n + 1))) :=
  Basis.mk (v := fun i ↦
      ⟨zeroSumSimpleRoot (R := R) n i, zeroSumSimpleRoot_mem_singleParityCheckCode n i⟩)
    (LinearIndependent.of_comp (singleParityCheckCode R (Fin (n + 1))).subtype
      (linearIndependent_zeroSumSimpleRoot n))
    fun x _ ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun k ↦ ∑ j ∈ Iic k.castSucc, (x : Fin (n + 1) → R) j, Subtype.ext <| by
        simpa using sum_smul_zeroSumSimpleRoot n x.property⟩

@[simp]
theorem coe_zeroSumBasis_apply (i : Fin n) :
    (zeroSumBasis (R := R) n i : Fin (n + 1) → R) = zeroSumSimpleRoot (R := R) n i := by
  simp [zeroSumBasis]

/-- The coefficient of the `k`-th simple root is the partial sum through coordinate `k`. -/
@[simp]
theorem zeroSumBasis_repr_apply (x : singleParityCheckCode R (Fin (n + 1))) (k : Fin n) :
    (zeroSumBasis n).repr x k = ∑ j ∈ Iic k.castSucc, (x : Fin (n + 1) → R) j := by
  have h : (∑ i, (zeroSumBasis n).repr x i • zeroSumSimpleRoot n i) =
      (x : Fin (n + 1) → R) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_zeroSumBasis_apply] using
      congrArg Subtype.val ((zeroSumBasis n).sum_repr x)
  rw [← h, sum_Iic_castSucc_sum_smul]

end TauCeti
