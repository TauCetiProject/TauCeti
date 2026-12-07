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
`∑_{1 ≤ a ≤ n} harishChandraIndFin a (C_η|_{GL_a(k)}) 1`. By strong induction on `n`, this
recursion uniquely characterizes `-C_η|_{GL_n(k)}` among all sequences of class functions on
`GL_n(k)` (`n ≥ 1`), giving the comparison step identifying `C_η|_{GL_n(k)}` with `-R_{T_{(n)}}(θ)`
from the eigenvalue-sum expansion of Deligne–Lusztig characters of Coxeter tori. Since invertible
matrices have only nonzero eigenvalues, both `β_η|_{GL_n(k)}` and `C_η|_{GL_n(k)}` depend only on
the values of `η` on `Kˣ`.

## Main results

* `TauCeti.HallAlgebra.toClassFunction_eigenvalueSum_congr`: on `GL n k`, `eigenvalueSum K η`
  depends only on the values of `η` on nonzero elements of `K`.
* `TauCeti.HallAlgebra.toClassFunction_eigenvalueSum_eq_neg_sum_harishChandraIndFin`:
  `β_η|_{GL_n(k)} = -∑_{1 ≤ a ≤ n} harishChandraIndFin a (C_η|_{GL_a(k)}) 1`.
* `TauCeti.HallAlgebra.toClassFunction_greenCuspidal_eq_neg_of_sum_harishChandraIndFin`: any
  sequence of class functions `R` on `GL_{m+1}(k)` whose Harish-Chandra sums against `1` equal
  `β_η|_{GL_n(k)}` satisfies `C_η|_{GL_{m+1}(k)} = -R m` for every `m`.
* `TauCeti.HallAlgebra.toClassFunction_greenCuspidal_congr`: on `GL (Fin n) k`, `greenCuspidal K η`
  depends only on the values of `η` on nonzero elements of `K`.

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

/-- On invertible matrices `GL n k`, the eigenvalue sum `eigenvalueSum K η` depends only on the
values of `η` on nonzero elements of `K`. -/
theorem toClassFunction_eigenvalueSum_congr {η₁ η₂ : K → ℂ} (hη : ∀ x : K, x ≠ 0 → η₁ x = η₂ x)
    (n : Type*) [Fintype n] [DecidableEq n] :
    (eigenvalueSum (k := k) K η₁).toClassFunction n =
      (eigenvalueSum (k := k) K η₂).toClassFunction n := by
  refine Subtype.ext (funext fun g ↦ ?_)
  simp only [toClassFunction_apply, eigenvalueSum_ofEnd]
  have hunit : IsUnit (Matrix.toLin' (g : Matrix n n k)) :=
    isUnit_iff_exists.mpr ⟨Matrix.toLin' ((g⁻¹ : GL n k) : Matrix n n k),
      LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec],
      LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec]⟩
  have h0 := LinearMap.zero_notMem_aroots_charpoly hunit K
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun α hα ↦ hη α fun h ↦ h0 (h ▸ hα))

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
  have hzero : (greenCuspidal (k := k) K η).toClassFunction (Fin (0 : Fin (n + 1)).val) = 0 := by
    refine Subtype.ext (funext fun g ↦ ?_)
    have hdim : (ofEnd (Matrix.toLin' (g : Matrix (Fin (0 : Fin (n + 1)).val) _ k))).dim = 0 := by
      rw [dim_ofEnd, Module.finrank_fin_fun, Fin.val_zero]
    rw [toClassFunction_apply, greenCuspidal_eq_zero_of_dim_eq_zero (k := k) K η hdim]
    rfl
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
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have h1 := toClassFunction_eigenvalueSum_eq_neg_sum_harishChandraIndFin (k := k) K η (m + 1)
    rw [← hR (m + 1)] at h1
    have h2 := neg_eq_iff_eq_neg.mp h1.symm
    rw [← Finset.sum_neg_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h2
    have hprev :
        ∑ a : Fin m, harishChandraIndFin a.castSucc.succ
            ((greenCuspidal (k := k) K η).toClassFunction (Fin (a.castSucc.val + 1)))
            ((constOne : HallAlgebra k).toClassFunction (Fin (m + 1 - (a.castSucc.val + 1)))) =
          ∑ a : Fin m, -harishChandraIndFin a.castSucc.succ (R a.castSucc.val)
            ((constOne : HallAlgebra k).toClassFunction (Fin (m + 1 - (a.castSucc.val + 1)))) :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [ih a.castSucc.val a.isLt, ← neg_one_smul ℂ (R a.castSucc.val),
          harishChandraIndFin_smul_left]
        exact neg_one_smul ℂ (_ : ClassFunction ℂ _)
    rw [hprev] at h2
    have hlast := add_left_cancel h2
    have hid (f : ClassFunction ℂ (GL (Fin (m + 1)) k)) :
        harishChandraIndFin (Fin.last (m + 1)) f
          ((constOne : HallAlgebra k).toClassFunction (Fin (m + 1 - (m + 1)))) = f := by
      let s : GLClassFunctionSeq k := ⟨fun r ↦ if h : r = m + 1 then h ▸ f else 0⟩
      have hs := congrArg (fun x : GLClassFunctionSeq k ↦ x.toFun (m + 1)) (mul_one s)
      rw [GLClassFunctionSeq.toFun_mul, Finset.sum_eq_single (Fin.last (m + 1))] at hs
      · have h0 : (1 : GLClassFunctionSeq k).toFun (m + 1 - (m + 1)) =
            (constOne : HallAlgebra k).toClassFunction (Fin (m + 1 - (m + 1))) := by
          refine Subtype.ext (funext fun g ↦ ?_)
          have hdim : (ofEnd (Matrix.toLin' (g : Matrix (Fin (m + 1 - (m + 1))) _ k))).dim = 0 := by
            rw [dim_ofEnd, Module.finrank_fin_fun, Nat.sub_self]
          rw [GLClassFunctionSeq.toFun_one, toClassFunction_apply, toClassFunction_apply,
            one_apply, constOne_apply, ite_eq_left hdim]
        rw [← h0]; simpa [s] using hs
      · intro a _ ha
        have hne : a.val ≠ m + 1 := fun h ↦ ha (Fin.ext h)
        simp [s, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa only [Fin.succ_last, Fin.val_last, hid] using hlast

/-- On `GL (Fin n) k`, Green's cuspidal function `greenCuspidal K η` depends only on the values of
`η` on nonzero elements of `K`. -/
theorem toClassFunction_greenCuspidal_congr [Finite k] {η₁ η₂ : K → ℂ}
    (hη : ∀ x : K, x ≠ 0 → η₁ x = η₂ x) (n : ℕ) :
    (greenCuspidal (k := k) K η₁).toClassFunction (Fin n) =
      (greenCuspidal (k := k) K η₂).toClassFunction (Fin n) := by
  have : Fintype k := Fintype.ofFinite k
  cases n with
  | zero =>
    refine Subtype.ext (funext fun g ↦ ?_)
    have hdim : (ofEnd (Matrix.toLin' (g : Matrix (Fin 0) (Fin 0) k))).dim = 0 := by
      rw [dim_ofEnd, Module.finrank_fin_fun]
    rw [toClassFunction_apply, toClassFunction_apply,
      greenCuspidal_eq_zero_of_dim_eq_zero (k := k) K η₁ hdim,
      greenCuspidal_eq_zero_of_dim_eq_zero (k := k) K η₂ hdim]
  | succ m =>
    let R : ∀ r : ℕ, ClassFunction ℂ (GL (Fin (r + 1)) k) :=
      fun r ↦ -(greenCuspidal (k := k) K η₂).toClassFunction (Fin (r + 1))
    have hR : ∀ r : ℕ,
        ∑ a : Fin r,
          harishChandraIndFin a.succ (R a.val)
            ((constOne : HallAlgebra k).toClassFunction (Fin (r - (a.val + 1)))) =
          (eigenvalueSum (k := k) K η₁).toClassFunction (Fin r) := fun r ↦ by
      rw [toClassFunction_eigenvalueSum_congr (k := k) K hη (Fin r),
        toClassFunction_eigenvalueSum_eq_neg_sum_harishChandraIndFin (k := k) K η₂ r,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [R]
      rw [← neg_one_smul ℂ ((greenCuspidal (k := k) K η₂).toClassFunction (Fin (a.val + 1))),
        harishChandraIndFin_smul_left]
      exact neg_one_smul ℂ (_ : ClassFunction ℂ _)
    simpa only [R, neg_neg] using
      toClassFunction_greenCuspidal_eq_neg_of_sum_harishChandraIndFin (k := k) K η₁ R hR m

end TauCeti.HallAlgebra
