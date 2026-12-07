/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.HarishChandra
import TauCeti.LinearAlgebra.Charpoly.Inverse

/-!
# Harish-Chandra recursion for Green's cuspidal functions

Let `k` be a finite field, `K` an extension field of `k`, and `η : K → ℂ`. In the Hall algebra
`TauCeti.HallAlgebra k`, Green's cuspidal function `C_η = TauCeti.HallAlgebra.greenCuspidal K η`
vanishes in rank `0` and satisfies `C_η ∗ 𝟙 = -β_η`
(`TauCeti.HallAlgebra.greenCuspidal_mul_constOne`), where `β_η = eigenvalueSum K η` is the
eigenvalue sum.

Restricting this identity to `GL_n(k)` via `toClassFunction_mul_eq_sum_harishChandraIndFin`
expresses `β_η|_{GL_n(k)}` as the negative of the Harish-Chandra sum
`∑_{1 ≤ a ≤ n} harishChandraIndFin a (C_η|_{GL_a(k)}) 1`. Since `𝟙` is a unit in `HallAlgebra k`
(`TauCeti.HallAlgebra.isUnit_constOne`), its image under `toClassFunctionRingHom` cancels in
`GLClassFunctionSeq k`, uniquely characterizing `-C_η|_{GL_n(k)}` among all sequences of class
functions on `GL_n(k)` (`n ≥ 1`) satisfying the same Harish-Chandra recursion. This uniqueness
statement is the tool for identifying `C_η|_{GL_n(k)}` with minus a Deligne–Lusztig character of a
Coxeter torus once that character is shown to satisfy the same recursion. Likewise, specializing
`greenCuspidal_ofEnd_eq_mul` to invertible matrices shows that `C_η|_{GL n k}` depends only on the
values of `η` on nonzero elements of `K`.

## Main results

* `TauCeti.HallAlgebra.toClassFunction_eigenvalueSum_eq_neg_sum_harishChandraIndFin`:
  `β_η|_{GL_n(k)} = -∑_{1 ≤ a ≤ n} harishChandraIndFin a (C_η|_{GL_a(k)}) 1`.
* `TauCeti.HallAlgebra.toClassFunction_greenCuspidal_eq_neg_of_sum_harishChandraIndFin`: any
  sequence of class functions `R` on `GL_{m+1}(k)` whose Harish-Chandra sums against `1` equal
  `β_η|_{GL_n(k)}` satisfies `C_η|_{GL_{m+1}(k)} = -R m` for every `m`.
* `TauCeti.HallAlgebra.toClassFunction_greenCuspidal_congr`: on `GL n k` for any finite index type
  `n`, `greenCuspidal K η` depends only on the values of `η` on nonzero elements of `K`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447, Theorems 2, 12.
* P. Deligne and G. Lusztig, *Representations of reductive groups over finite fields*, Ann. of
  Math. (2) 103 (1976), 103–161.

## Provenance

Original formalization built on
`TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic` and
`TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.HarishChandra`.
-/

public section

open Matrix Module TauCeti.SimilarityClass

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k]
variable (K : Type*) [Field K] [Algebra k K]

/-- Restricting `C_η ∗ 𝟙 = -β_η` to `GL (Fin n) k` writes `β_η|_{GL_n(k)}` as the negative of the
Harish-Chandra sum `∑_{1 ≤ a ≤ n} harishChandraIndFin a (C_η|_{GL_a(k)}) 1`. -/
theorem toClassFunction_eigenvalueSum_eq_neg_sum_harishChandraIndFin [Fintype k] (η : K → ℂ)
    (n : ℕ) :
    (eigenvalueSum (k := k) K η).toClassFunction (Fin n) =
      -∑ a : Fin n,
        harishChandraIndFin a.succ
          ((greenCuspidal (k := k) K η).toClassFunction (Fin (a.val + 1)))
          ((constOne : HallAlgebra k).toClassFunction (Fin (n - (a.val + 1)))) := by
  have hmul := congrArg (fun F : HallAlgebra k ↦ F.toClassFunction (Fin n))
    (greenCuspidal_mul_constOne (k := k) K η)
  rw [toClassFunction_mul_eq_sum_harishChandraIndFin, toClassFunction_neg,
    Fin.sum_univ_succ] at hmul
  have : IsEmpty (Fin (0 : Fin (n + 1)).val) := by rw [Fin.val_zero]; infer_instance
  have hzero : (greenCuspidal (k := k) K η).toClassFunction (Fin (0 : Fin (n + 1)).val) = 0 :=
    toClassFunction_greenCuspidal_of_isEmpty K η (Fin (0 : Fin (n + 1)).val)
  rw [hzero, harishChandraIndFin_zero_left, zero_add] at hmul
  simpa only [Fin.val_succ] using neg_eq_iff_eq_neg.mp hmul.symm

/-- **Uniqueness of Green's cuspidal functions on `GL_n(k)` under Harish-Chandra recursion:**
if `R m` (`m ≥ 0`) is a sequence of class functions on `GL (Fin (m + 1)) k` whose Harish-Chandra
sums against the trivial character equal `β_η|_{GL_n(k)}` for every `n`, then
`C_η|_{GL_{m+1}(k)} = -R m` for every `m`. -/
theorem toClassFunction_greenCuspidal_eq_neg_of_sum_harishChandraIndFin [Fintype k] (η : K → ℂ)
    (R : ∀ m : ℕ, ClassFunction ℂ (GL (Fin (m + 1)) k))
    (hR : ∀ n : ℕ,
      ∑ a : Fin n,
        harishChandraIndFin a.succ (R a.val)
          ((constOne : HallAlgebra k).toClassFunction (Fin (n - (a.val + 1)))) =
        (eigenvalueSum (k := k) K η).toClassFunction (Fin n)) (m : ℕ) :
    (greenCuspidal (k := k) K η).toClassFunction (Fin (m + 1)) = -R m := by
  let s : GLClassFunctionSeq k := ⟨fun n ↦ Nat.casesOn n 0 R⟩
  have hs_zero : s.toFun 0 = 0 := by rfl
  have hs_succ (r : ℕ) : s.toFun (r + 1) = R r := by rfl
  have hs : s * toClassFunctionRingHom (constOne : HallAlgebra k) =
      toClassFunctionRingHom (eigenvalueSum (k := k) K η) := by
    refine GLClassFunctionSeq.ext (funext fun n ↦ ?_)
    rw [GLClassFunctionSeq.toFun_mul, Fin.sum_univ_succ, toClassFunctionRingHom_apply]
    -- `(0 : Fin (n + 1)).val = 0` definitionally, so `s.toFun (0 : Fin (n + 1)).val` reduces to
    -- `s.toFun 0 = 0` via `hs_zero`.
    have hzero : s.toFun (0 : Fin (n + 1)).val = 0 := hs_zero
    rw [hzero, harishChandraIndFin_zero_left, zero_add]
    simpa only [Fin.val_succ, hs_succ, toClassFunctionRingHom_apply] using hR n
  have hc : -toClassFunctionRingHom (greenCuspidal (k := k) K η) *
      toClassFunctionRingHom (constOne : HallAlgebra k) =
      toClassFunctionRingHom (eigenvalueSum (k := k) K η) := by
    rw [neg_mul, ← map_mul, greenCuspidal_mul_constOne, map_neg, neg_neg]
  have heq : -toClassFunctionRingHom (greenCuspidal (k := k) K η) = s :=
    (isUnit_constOne.map toClassFunctionRingHom).mul_right_cancel (hc.trans hs.symm)
  have hcomp := congrArg (fun x : GLClassFunctionSeq k ↦ x.toFun (m + 1)) heq
  rw [GLClassFunctionSeq.toFun_neg, toClassFunctionRingHom_apply] at hcomp
  exact neg_eq_iff_eq_neg.mp hcomp

/-- On `GL n k` for any finite index type `n`, Green's cuspidal function `greenCuspidal K η`
depends only on the values of `η` on nonzero elements of `K`. -/
theorem toClassFunction_greenCuspidal_congr [Finite k] {η₁ η₂ : K → ℂ}
    (hη : ∀ x : K, x ≠ 0 → η₁ x = η₂ x) (n : Type*) [Fintype n] [DecidableEq n] :
    (greenCuspidal (k := k) K η₁).toClassFunction n =
      (greenCuspidal (k := k) K η₂).toClassFunction n := by
  by_cases hn : IsEmpty n
  · rw [toClassFunction_greenCuspidal_of_isEmpty, toClassFunction_greenCuspidal_of_isEmpty]
  have : Nonempty n := not_isEmpty_iff.mp hn
  have : Fintype k := Fintype.ofFinite k
  refine Subtype.ext (funext fun g ↦ ?_)
  rw [toClassFunction_apply, toClassFunction_apply]
  refine (greenCuspidal_ofEnd_eq_mul (k := k) (K := K) (a := 1) fun z hz _ ↦ ?_).trans (one_mul _)
  have hunit : IsUnit (Matrix.toLin' (g : Matrix n n k)) := by
    rw [Matrix.toLin'_apply', ← Matrix.GeneralLinearGroup.coe_toLin]
    exact (Matrix.GeneralLinearGroup.toLin g).isUnit
  have h0 := LinearMap.zero_notMem_aroots_charpoly hunit K
  have hmem : z ∈ (Matrix.toLin' (g : Matrix n n k)).charpoly.aroots K := by
    rw [hz]
    refine Multiset.mem_map.mpr ⟨0, Multiset.mem_range.mpr ?_, by simp⟩
    rw [Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_pos
  rw [one_mul]
  exact hη z fun h ↦ h0 (h ▸ hmem)

end TauCeti.HallAlgebra
