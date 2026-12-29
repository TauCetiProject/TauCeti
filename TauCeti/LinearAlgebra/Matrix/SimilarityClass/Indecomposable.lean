/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Module.AEval
public import TauCeti.LinearAlgebra.Matrix.SimilarityClass
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import TauCeti.Algebra.Module.PID
import TauCeti.Algebra.Polynomial.Module.Torsion
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-!
# Similarity classes with indecomposable module

An endomorphism `g` of a finite-dimensional space `V` over a field `k` makes `V` into the
`k[X]`-module `Module.AEval' g`, on which `X` acts by `g`. If this module is decomposable, `g` is
similar to a block diagonal map `a ⊕ b` with blocks of positive size. If it is indecomposable, it is
`k[X] ⧸ (P ^ e)` for a monic irreducible `P` and some `e ≠ 0`, by the structure theorem for modules
over a principal ideal domain, and the similarity class of `g` is determined by `P` and `dim V`.

## Main results

* `TauCeti.SimilarityClass.exists_ofEnd_prodMap_eq`: an endomorphism with decomposable module is
  similar to `a ⊕ b` for some `a` and `b` of positive size.
* `TauCeti.SimilarityClass.exists_nonempty_linearEquiv_quotient`: an indecomposable class has module
  `k[X] ⧸ (P ^ e)`.
* `TauCeti.SimilarityClass.eq_of_linearEquiv_quotient`: classes of the same size with modules
  `k[X] ⧸ (P ^ e)` and `k[X] ⧸ (P ^ e')` are equal.
-/

public section

open Module Polynomial

namespace TauCeti.SimilarityClass

variable {k : Type*} [Field k]

/-- An endomorphism whose `k[X]`-module is decomposable is similar to `a ⊕ b` for some `a` and `b`
of positive size. -/
theorem exists_ofEnd_prodMap_eq {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {g : Module.End k V} [Nontrivial V]
    (hg : ¬ IsIndecomposableModule k[X] (AEval' g)) :
    ∃ a b : SimilarityClass k, a.dim ≠ 0 ∧ b.dim ≠ 0 ∧ ofEnd (a.rep.prodMap b.rep) = ofEnd g := by
  have : FiniteDimensional k (AEval' g) := .equiv (AEval'.of g)
  have : Nontrivial (AEval' g) := (AEval'.of g).symm.nontrivial
  obtain ⟨N, P, hNP, hN, hP⟩ : ∃ N P : Submodule k[X] (AEval' g), IsCompl N P ∧ N ≠ ⊥ ∧ P ≠ ⊥ := by
    by_contra! h
    exact hg (isIndecomposableModule_of_forall_isCompl fun N P hNP ↦
      or_iff_not_imp_left.2 (h N P hNP))
  have hdim {N : Submodule k[X] (AEval' g)} (hN : N ≠ ⊥) :
      (ofEnd (Algebra.lsmul k k N (X : k[X]))).dim ≠ 0 := by
    have := Submodule.nontrivial_iff_ne_bot.2 hN
    rw [dim_ofEnd]
    exact (finrank_pos (R := k) (M := N)).ne'
  refine ⟨_, _, hdim hN, hdim hP, (ofEnd_prodMap_congr (ofEnd_rep _) (ofEnd_rep _)).trans ?_⟩
  refine ofEnd_eq_of_apply_eq (((N.prodEquivOfIsCompl P hNP).restrictScalars k).trans
    (AEval'.of g).symm) fun q ↦ ?_
  have hX (y : AEval' g) : g ((AEval'.of g).symm y) = (AEval'.of g).symm ((X : k[X]) • y) :=
    (AEval'.of_symm_X_smul g y).symm
  have hq : (Algebra.lsmul k k N (X : k[X])).prodMap (Algebra.lsmul k k P (X : k[X])) q =
      (X : k[X]) • q := by
    ext <;> simp only [LinearMap.prodMap_apply, Algebra.lsmul_coe, Prod.smul_fst, Prod.smul_snd]
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, hX, ← map_smul, hq]

/-- A similarity class with indecomposable `k[X]`-module has the module `k[X] ⧸ (P ^ e)` for a monic
irreducible `P` and some `e ≠ 0`. -/
theorem exists_nonempty_linearEquiv_quotient {c : SimilarityClass k}
    (hc : IsIndecomposableModule k[X] (AEval' c.rep)) :
    ∃ P : k[X], Irreducible P ∧ P.Monic ∧ ∃ e : ℕ, e ≠ 0 ∧
      Nonempty (AEval' c.rep ≃ₗ[k[X]] k[X] ⧸ Ideal.span {P ^ e}) := by
  classical
  obtain ⟨p, hp, e, he, ⟨φ⟩⟩ := exists_linearEquiv_quotient_pow_of_isIndecomposableModule
    (AEval.isTorsion_of_finiteDimensional k (Fin c.dim → k) c.rep) hc
  have hspan : k[X] ∙ p ^ e = Ideal.span {normalize p ^ e} :=
    Ideal.span_singleton_eq_span_singleton.2 ((associated_normalize p).pow_pow)
  exact ⟨normalize p, (associated_normalize p).irreducible hp, monic_normalize hp.ne_zero, e,
    he.ne', ⟨φ.trans (Submodule.quotEquivOfEq _ _ hspan)⟩⟩

/-- Classes of the same size with modules `k[X] ⧸ (P ^ e)` and `k[X] ⧸ (P ^ e')` are equal. -/
theorem eq_of_linearEquiv_quotient {c c' : SimilarityClass k} (hdim : c.dim = c'.dim)
    {P : k[X]} {e e' : ℕ}
    (φ : AEval' c.rep ≃ₗ[k[X]] k[X] ⧸ Ideal.span {P ^ e})
    (φ' : AEval' c'.rep ≃ₗ[k[X]] k[X] ⧸ Ideal.span {P ^ e'}) : c = c' := by
  have h {c : SimilarityClass k} {e : ℕ} (φ : AEval' c.rep ≃ₗ[k[X]] k[X] ⧸ Ideal.span {P ^ e}) :
      c.dim = e * P.natDegree := by
    have := ((AEval'.of c.rep).trans (φ.restrictScalars k)).finrank_eq
    rwa [Module.finrank_fin_fun, finrank_quotient_span_eq_natDegree, natDegree_pow] at this
  obtain hP | hP := P.natDegree.eq_zero_or_pos
  · exact eq_of_dim_eq_zero (by rw [h φ, hP, mul_zero]) (by rw [h φ', hP, mul_zero])
  obtain rfl : e = e' := Nat.eq_of_mul_eq_mul_right hP (by rw [← h φ, ← h φ', hdim])
  rw [← ofEnd_rep c, ← ofEnd_rep c', ofEnd_eq_iff]
  exact AEval'.nonempty_linearEquiv_iff.1 ⟨φ.trans φ'.symm⟩

end TauCeti.SimilarityClass
