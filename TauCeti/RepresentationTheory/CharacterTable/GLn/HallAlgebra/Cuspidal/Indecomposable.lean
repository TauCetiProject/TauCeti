/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import TauCeti.Algebra.Module.PID
import TauCeti.Algebra.Polynomial.Module.Torsion
import TauCeti.LinearAlgebra.Matrix.SimilarityClass.Extension
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Values

/-!
# Every cuspidal function is one of Green's

Let `k` be a finite field. A cuspidal element `F` of the Hall algebra `TauCeti.HallAlgebra k` of
class functions on all square matrices over `k` is one whose block averages, the means
`𝔼 x, F(blockTriangular a b x)` over the upper right block, vanish as soon as both blocks `a` and
`b` have positive size. This file shows that in each positive rank `n` such a function is one of
Green's cuspidal functions `C_η = TauCeti.HallAlgebra.greenCuspidal K η`.

First, `F` is determined in rank `n` by its values at the indecomposable endomorphisms `g`, those
for which `k^n` is an indecomposable `k[X]`-module with `X` acting by `g`. Indeed, if `g` is similar
to `a ⊕ b` with `a` and `b` of positive size, each block triangular map with blocks `a` and `b` is
either similar to `g` or has a centralizer of smaller dimension
(`TauCeti.SimilarityClass.ofEnd_blockTriangular_eq_or_finrank_end_lt`). By induction on the
dimension of the centralizer, `F` vanishes at the maps of the second kind if it vanishes at the
indecomposable ones, and then the vanishing of the block average at `(a, b)` gives `F(g) = 0`.

Second, the indecomposable `k[X]`-modules of dimension `n` are the `k[X] ⧸ (P ^ e)` with `P` monic
irreducible and `n = e deg P`, and there `C_η` takes the value `-∑_α η(α)`, the sum over the roots
`α` of `P`. So a function `η`, constant on the roots of each irreducible polynomial, can be chosen
to give `C_η` the same values as `F` at the indecomposable endomorphisms.

## Main results

* `TauCeti.HallAlgebra.IsCuspidal.eq_zero_of_forall_isIndecomposableModule`: a cuspidal function
  vanishing at the indecomposable classes of size `n` vanishes at all classes of size `n`.
* `TauCeti.HallAlgebra.IsCuspidal.exists_rankPart_eq_rankPart_greenCuspidal`: in positive rank, a
  cuspidal function agrees with `C_η` for some `η` constant on conjugates over `k`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* A. V. Zelevinsky, *Representations of finite classical groups. A Hopf algebra approach*, Lecture
  Notes in Math. 869 (1981), for the primitive elements of the Hall algebra.
-/

public section

open Module Polynomial TauCeti.SimilarityClass
open scoped BigOperators

open Module.End (blockTriangular)

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k]

/-- An endomorphism whose `k[X]`-module is decomposable is similar to `a ⊕ b` for some `a` and `b`
of positive size. -/
private theorem exists_ofEnd_prodMap_eq {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {g : Module.End k V} [Nontrivial V]
    (hg : ¬ IsIndecomposableModule k[X] (AEval' g)) :
    ∃ a b : SimilarityClass k, a.dim ≠ 0 ∧ b.dim ≠ 0 ∧ ofEnd (a.rep.prodMap b.rep) = ofEnd g := by
  have : FiniteDimensional k (AEval' g) := .equiv (AEval'.of g)
  have : Nontrivial (AEval' g) := (AEval'.of g).symm.nontrivial
  obtain ⟨N, P, hNP, hN, hP⟩ : ∃ N P : Submodule k[X] (AEval' g), IsCompl N P ∧ N ≠ ⊥ ∧ P ≠ ⊥ := by
    by_contra! h
    exact hg (isIndecomposableModule_of_forall_isCompl fun N P hNP ↦
      or_iff_not_imp_left.2 (h N P hNP))
  have hfin (N : Submodule k[X] (AEval' g)) : Module.Finite k N :=
    .of_injective (N.subtype.restrictScalars k) N.injective_subtype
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
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, hX, ← map_smul]
  exact congrArg _ (congrArg _ (Prod.ext rfl rfl))

variable [Fintype k]

/-- **A cuspidal function is determined by its values at the indecomposable classes.** If a cuspidal
function vanishes at every class of positive size `n` whose `k[X]`-module is indecomposable, it
vanishes at every class of size `n`. -/
theorem IsCuspidal.eq_zero_of_forall_isIndecomposableModule {F : HallAlgebra k}
    (hF : F.IsCuspidal) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ c : SimilarityClass k, c.dim = n → IsIndecomposableModule k[X] (AEval' c.rep) → F c = 0)
    {c : SimilarityClass k} (hc : c.dim = n) : F c = 0 := by
  classical
  -- Induct on the dimension of the centralizer of the class.
  induction hd : finrank k (Module.End k[X] (AEval' c.rep)) using Nat.strong_induction_on
    generalizing c with
  | _ d ih =>
  by_cases hind : IsIndecomposableModule k[X] (AEval' c.rep)
  · exact h c hc hind
  have : Nontrivial (Fin c.dim → k) := by
    have : Nonempty (Fin c.dim) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero (hc ▸ hn))
    infer_instance
  obtain ⟨a, b, ha, hb, hab⟩ := exists_ofEnd_prodMap_eq hind
  rw [ofEnd_rep] at hab
  -- The dimension of the centralizer only depends on the similarity class.
  have hdim (e : SimilarityClass k) (V : Type _) [AddCommGroup V] [Module k V] [Module.Finite k V]
      (g : Module.End k V) (hg : ofEnd g = e) :
      finrank k (Module.End k[X] (AEval' g)) = finrank k (Module.End k[X] (AEval' e.rep)) := by
    obtain ⟨φ⟩ := AEval'.nonempty_linearEquiv_iff.2 (ofEnd_eq_iff.1 (hg.trans (ofEnd_rep e).symm))
    exact (φ.conjAlgEquiv k).toLinearEquiv.finrank_eq
  have : Finite ((Fin b.dim → k) →ₗ[k] Fin a.dim → k) := Module.finite_of_finite k
  have := Fintype.ofFinite ((Fin b.dim → k) →ₗ[k] Fin a.dim → k)
  -- In the block average at `(a, b)`, only the block maps in the class `c` of `a ⊕ b` contribute.
  have hterm (x : (Fin b.dim → k) →ₗ[k] Fin a.dim → k) :
      F (ofEnd (blockTriangular a.rep b.rep x)) =
        if ofEnd (blockTriangular a.rep b.rep x) = c then F c else 0 := by
    split_ifs with hx
    · rw [hx]
    · have hlt := (ofEnd_blockTriangular_eq_or_finrank_end_lt a.rep b.rep x).resolve_left
        fun h ↦ hx (h.trans hab)
      rw [hdim _ _ _ hab, hdim _ _ _ rfl, hd] at hlt
      refine ih _ hlt ?_ rfl
      rw [dim_ofEnd_blockTriangular, ← hc, ← hab]
      simp
  have havg := hF.blockAverage_eq_zero ha hb
  rw [← ofEnd_rep a, ← ofEnd_rep b, blockAverage_ofEnd, Finset.expect_eq_sum_div_card,
    Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.sum_filter, Finset.sum_const,
    div_eq_zero_iff, smul_eq_zero, Finset.card_eq_zero] at havg
  have h₀ : ofEnd (blockTriangular a.rep b.rep 0) = c := by
    rw [← hab]
    exact congrArg ofEnd (LinearMap.ext fun p ↦ by simp)
  have hne : (Finset.univ.filter fun x ↦ ofEnd (blockTriangular a.rep b.rep x) = c) ≠ ∅ :=
    Finset.Nonempty.ne_empty ⟨0, by simpa using h₀⟩
  simpa [hne, Fintype.card_ne_zero] using havg

omit [Fintype k] in
/-- A similarity class with indecomposable `k[X]`-module has the module `k[X] ⧸ (P ^ e)` for a monic
irreducible `P` and some `e ≠ 0`. -/
private theorem exists_nonempty_linearEquiv_quotient {c : SimilarityClass k}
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

omit [Fintype k] in
/-- At the class with module `k[X] ⧸ (P ^ e)`, Green's cuspidal function `C_η` takes the value
`-∑_α η(α)`, the sum over the roots `α` of `P` in `K`. -/
private theorem greenCuspidal_of_linearEquiv [Finite k] (K : Type*) [Field K] [Algebra k K]
    (η : K → ℂ)
    {c : SimilarityClass k} {P : k[X]} (hP : Irreducible P) (hPm : P.Monic) {e : ℕ} (he : e ≠ 0)
    (φ : AEval' c.rep ≃ₗ[k[X]] k[X] ⧸ Ideal.span {P ^ e}) :
    greenCuspidal K η c = -((P.aroots K).map η).sum := by
  classical
  have hker : finrank k (LinearMap.ker (aeval c.rep P)) = P.natDegree := by
    have := finrank_torsionBy_quotient_span_pow
      (⟨P, hPm, hP⟩ : Polynomial.MonicIrreducible k)
      ⟨P, hPm, hP⟩ e 1
    rw [pow_one] at this
    rw [Module.End.finrank_ker_aeval_eq_finrank_torsionBy φ]
    simpa [Nat.one_le_iff_ne_zero.2 he] using this
  have hnil : IsNilpotent (aeval c.rep P) := by
    refine ⟨e, LinearMap.ext fun v ↦ (AEval'.of c.rep).injective (φ.injective ?_)⟩
    rw [← map_pow, ← Module.End.smul_def, AEval.of_aeval_smul, map_smul, LinearMap.zero_apply,
      map_zero, map_zero]
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (φ (AEval'.of c.rep v))
    rw [← hq, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Nontrivial (Fin c.dim → k) := by
    have : Nontrivial (LinearMap.ker (aeval c.rep P)) :=
      nontrivial_of_finrank_pos (R := k) (hker ▸ hP.natDegree_pos)
    exact (Submodule.subtype_injective (LinearMap.ker (aeval c.rep P))).nontrivial
  have := greenCuspidal_ofEnd_of_isNilpotent_aeval K η hP hnil
  rw [ofEnd_rep, hker, Nat.div_self hP.natDegree_pos] at this
  simpa using this

omit [Fintype k] in
/-- Classes of the same size with modules `k[X] ⧸ (P ^ e)` and `k[X] ⧸ (P ^ e')` are equal. -/
private theorem eq_of_linearEquiv_quotient {c c' : SimilarityClass k} (hdim : c.dim = c'.dim)
    {P : k[X]} (hP : Irreducible P) {e e' : ℕ}
    (φ : AEval' c.rep ≃ₗ[k[X]] k[X] ⧸ Ideal.span {P ^ e})
    (φ' : AEval' c'.rep ≃ₗ[k[X]] k[X] ⧸ Ideal.span {P ^ e'}) : c = c' := by
  have h {c : SimilarityClass k} {e : ℕ} (φ : AEval' c.rep ≃ₗ[k[X]] k[X] ⧸ Ideal.span {P ^ e}) :
      c.dim = e * P.natDegree := by
    have := ((AEval'.of c.rep).trans (φ.restrictScalars k)).finrank_eq
    rwa [Module.finrank_fin_fun, finrank_quotient_span_eq_natDegree, natDegree_pow] at this
  obtain rfl : e = e' := Nat.eq_of_mul_eq_mul_right hP.natDegree_pos (by rw [← h φ, ← h φ', hdim])
  rw [← ofEnd_rep c, ← ofEnd_rep c', ofEnd_eq_iff]
  exact AEval'.nonempty_linearEquiv_iff.1 ⟨φ.trans φ'.symm⟩

/-- **Every cuspidal function is one of Green's.** Let `K` be an algebraically closed extension of
the finite field `k`. In each positive rank `n`, a cuspidal function agrees with Green's cuspidal
function `C_η` for some `η : K → ℂ` constant on conjugates over `k`. -/
theorem IsCuspidal.exists_rankPart_eq_rankPart_greenCuspidal (K : Type*) [Field K] [Algebra k K]
    [IsAlgClosed K] {F : HallAlgebra k} (hF : F.IsCuspidal) {n : ℕ} (hn : n ≠ 0) :
    ∃ η : K → ℂ, (∀ x y : K, minpoly k x = minpoly k y → η x = η y) ∧
      HallAlgebra.rankPart n F = HallAlgebra.rankPart n (greenCuspidal K η) := by
  classical
  -- `J P c` says that the class `c` has size `n` and module `k[X] ⧸ (P ^ e)`; there is at most one
  -- such class, and `v P` is the value which `η` has to take at the roots of `P`.
  let J (P : k[X]) (c : SimilarityClass k) : Prop :=
    c.dim = n ∧ ∃ e : ℕ, Nonempty (AEval' c.rep ≃ₗ[k[X]] k[X] ⧸ Ideal.span {P ^ e})
  let v (P : k[X]) : ℂ := if h : ∃ c, J P c then -F h.choose / P.natDegree else 0
  refine ⟨fun x ↦ v (minpoly k x), fun x y h ↦ congrArg v h, ?_⟩
  rw [← sub_eq_zero, ← map_sub]
  ext c
  rw [rankPart_apply, zero_apply]
  split_ifs with hc
  swap; · rfl
  refine (hF.sub (isCuspidal_greenCuspidal K _)).eq_zero_of_forall_isIndecomposableModule hn
    (fun c hc hind ↦ ?_) hc
  obtain ⟨P, hP, hPm, e, he, ⟨φ⟩⟩ := exists_nonempty_linearEquiv_quotient hind
  have hJ : ∃ c, J P c := ⟨c, hc, e, ⟨φ⟩⟩
  have hv : v P = -F c / P.natDegree := by
    obtain ⟨hc', e', ⟨φ'⟩⟩ := hJ.choose_spec
    simp only [v, hJ, ↓reduceDIte]
    rw [eq_of_linearEquiv_quotient (hc'.trans hc.symm) hP φ' φ]
  have hroots : (P.aroots K).map (fun x ↦ v (minpoly k x)) = (P.aroots K).map fun _ ↦ v P :=
    Multiset.map_congr rfl fun x hx ↦ by
      rw [← minpoly.eq_of_irreducible_of_monic hP (mem_aroots.1 hx).2 hPm]
  have hcard : Multiset.card (P.aroots K) = P.natDegree :=
    IsAlgClosed.card_aroots_eq_natDegree
  have hdeg : (P.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.natDegree_pos.ne'
  rw [sub_apply, greenCuspidal_of_linearEquiv K _ hP hPm he φ, hroots, Multiset.map_const',
    Multiset.sum_replicate, hcard, hv, nsmul_eq_mul, mul_div_cancel₀ _ hdeg]
  ring

end TauCeti.HallAlgebra
