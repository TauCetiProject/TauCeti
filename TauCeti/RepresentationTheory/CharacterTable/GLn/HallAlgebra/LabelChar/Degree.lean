/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Green's degree formula for `Ξ_c = labelChar T c`

For a finite field `k`, extension `K / k`, `T : MulChar K ℂ`, nonzero `c ∈ k[X]` splitting over
`K`, and finite type `n` with `|n| = deg c`, `toClassFunction_labelChar_one_mul_prod` proves
`Ξ_c(1) · ∏_{P ∈ normalizedFactors c} (|k| ^ deg P - 1) = ∏_{i < |n|} (|k| ^ (i + 1) - 1)`
(product over irreducible factors counted with multiplicity).

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. AMS 80 (1955), 402–447.
* Adapted from `New.labelChar_degree_bounds` in `grh/src/Lib/LocalGL/Green/TauFunctions.lean`
  (`https://github.com/lsernau/grh-lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to the exact degree formula.
-/

public section
open Module Polynomial UniqueFactorizationMonoid Finset ComplexConjugate TauCeti.SimilarityClass
namespace TauCeti.HallAlgebra
variable {k : Type*} [Field k]

private theorem rep_ofEnd_eq_one_iff {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {g : End k V} : (ofEnd g).rep = 1 ↔ g = 1 :=
  let ⟨e, he⟩ := ofEnd_eq_iff.1 (ofEnd_rep (ofEnd g))
  ⟨fun h ↦ LinearMap.ext fun x ↦ by simpa [h] using (he (e.symm x)).symm,
    fun h ↦ LinearMap.ext fun y ↦ e.injective (by simpa [h] using he y)⟩

private theorem toLin'_coe_eq_one_iff {d : ℕ} (g : GL (Fin d) k) :
    Matrix.toLin' (g : Matrix (Fin d) (Fin d) k) = 1 ↔ g = 1 :=
  ⟨fun h ↦ Units.ext (Matrix.toLin'.injective (h.trans Matrix.mulVecLin_one.symm)),
    fun h ↦ by subst h; simp; rfl⟩

variable [Finite k]
open scoped Classical in
private noncomputable def idMoebius : HallAlgebra k := fun c ↦ if c.rep = 1 then moebius c else 0

private theorem moebius_ofEnd_one {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] :
    moebius (ofEnd (1 : End k V)) =
      (-1 : ℂ) ^ finrank k V * (Nat.card k : ℂ) ^ (finrank k V).choose 2 := by
  have hz : Algebra.adjoin k {(1 : k)} = ⊤ := eq_top_iff.2 fun x _ ↦ by
    have := (Algebra.adjoin k {(1 : k)}).smul_mem (one_mem _) x; simp_all
  have h := moebius_ofEnd_lsmul (V := V) hz
  rwa [(by ext; simp : Algebra.lsmul k k V (1 : k) = 1), Lagrange.eval_nodal, prod_congr rfl fun _ _
    ↦ zero_sub _, prod_neg, card_range, prod_pow_eq_pow_sum, sum_range_id, ← Nat.choose_two_right]
    at h

open scoped Classical in
private theorem blockAverage_idMoebius [Fintype k] (a : SimilarityClass k) {d : ℕ}
    (g : End k (Fin d → k)) : blockAverage (idMoebius (k := k)) a (ofEnd g) =
      if g = 1 then idMoebius a * moebius (ofEnd (1 : End k (Fin d → k))) else 0 := by
  classical
  have := Fintype.ofEquiv _ (Matrix.toLin' (R := k) (m := Fin a.dim) (n := Fin d)).toEquiv
  have hiff (x : (Fin d → k) →ₗ[k] (Fin a.dim → k)) :
      End.blockTriangular a.rep g x = 1 ↔ a.rep = 1 ∧ g = 1 ∧ x = 0 := by
    refine ⟨fun h ↦ ⟨LinearMap.ext fun u ↦ ?_, LinearMap.ext fun v ↦ ?_, LinearMap.ext fun v ↦ ?_⟩,
      fun ⟨ha, hg, hx⟩ ↦ by ext ⟨u, v⟩ <;> simp [End.blockTriangular_apply, ha, hg, hx]⟩
    · simpa [End.blockTriangular_apply] using congrArg Prod.fst (DFunLike.congr_fun h (u, 0))
    · simpa [End.blockTriangular_apply] using congrArg Prod.snd (DFunLike.congr_fun h (0, v))
    · simpa [End.blockTriangular_apply] using congrArg Prod.fst (DFunLike.congr_fun h (0, v))
  rw [← ofEnd_rep a, blockAverage_ofEnd, expect_univ, sum_eq_single_of_mem 0 (mem_univ _)]
  · simp only [idMoebius, rep_ofEnd_eq_one_iff, hiff, and_true]
    by_cases ha : a.rep = 1 <;> by_cases hg : g = 1 <;>
      simp only [ha, hg, and_self, and_false, false_and, ↓reduceIte, zero_mul, smul_zero]
    have hch (m n : ℕ) : (m + n).choose 2 = m.choose 2 + n.choose 2 + m * n := by
      induction n <;> simp [← Nat.add_assoc, Nat.choose_succ_succ, *]; ring
    rw [(by rw [← ha, ← hg]; exact (hiff 0).2 ⟨ha, hg, rfl⟩ : End.blockTriangular 1 1 0 = 1),
      NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, ← Nat.card_eq_fintype_card,
      natCard_eq_pow_finrank (K := k), finrank_linearMap, mul_comm, Nat.cast_pow]
    simp only [moebius_ofEnd_one, finrank_prod, finrank_fin_fun, hch, pow_add]
    field_simp [Nat.cast_ne_zero.mpr (Nat.card_pos (α := k)).ne']; ring
  · exact fun x _ hx ↦ by simp [idMoebius, rep_ofEnd_eq_one_iff, hiff, hx]

open LinearMap.GeneralLinearGroup Matrix.GeneralLinearGroup in
private theorem rankInner_greenTau_mul_idMoebius [Fintype k] [DecidableEq k]
    {K : Type*} [Field K] [Algebra k K] (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) (m : ℕ) (F : HallAlgebra k) :
    rankInner (P.natDegree + m) (greenTau T P * F) idMoebius * ((Nat.card k : ℂ) ^ P.natDegree - 1)
      = (-1 : ℂ) ^ P.natDegree * rankInner m F idMoebius := by
  classical
  rw [rankInner_mul_eq_rankInner_mulAdjoint m (fun _ hc ↦ greenTau_eq_zero_of_dim_ne T P hc)]
  set d := P.natDegree
  have hmul (a : SimilarityClass k) : mulAdjoint d (greenTau T P) idMoebius a *
      ((Nat.card k : ℂ) ^ d - 1) = (-1 : ℂ) ^ d * idMoebius a := by
    rw [mulAdjoint_apply, rankInner_def, expect_univ, sum_eq_single_of_mem 1 (mem_univ _)]
    · simp only [(toLin'_coe_eq_one_iff 1).2 rfl, blockAverage_idMoebius, greenTau_eq T hP hx,
        NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, ← Nat.card_eq_fintype_card,
        moebius_ofEnd_one, finrank_fin_fun, smul_apply, rankPart_apply, dim_ofEnd, d, ↓reduceIte,
        map_mul, map_pow, map_neg, map_one]
      have : Nonempty (Fin d) := ⟨⟨0, hP.natDegree_pos⟩⟩
      have hgc := congrArg star (greenCuspidal_mul_moebius_ofEnd_lsmul (k := k) (F := k) (K := K)
        (z := (1 : k)) (V := Fin d → k) (T.thetaChar (Nat.card k ^ d - 1) x))
      have hcard := Nat.card_congr <| (Equiv.subtypeUnivEquiv
        (p := fun h : (Fin d → k) ≃ₗ[k] (Fin d → k) ↦ ∀ v, h ((1 : k) • v) = (1 : k) • h v)
        fun _ _ ↦ by simp).trans
        ((generalLinearEquiv k _).symm.trans (toLin' (Pi.basisFun k (Fin d))).symm).toEquiv
      rw [minpoly.eq_X_sub_C', aroots_X_sub_C] at hgc
      simp only [(by ext; simp : Algebra.lsmul k k (Fin d → k) (1 : k) = 1),
        Multiset.map_singleton, Multiset.sum_singleton, map_one, one_mul, Nat.card_fun,
        Nat.card_fin, hcard, Nat.cast_sub (Nat.one_le_pow d _ Nat.card_pos), Nat.cast_pow,
        Nat.cast_one, star_mul, Complex.star_def, map_sub, map_pow, Complex.conj_natCast,
        moebius_ofEnd_one, finrank_fin_fun, map_neg, d] at hgc
      have hGL0 : (Nat.card (GL (Fin d) k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      field_simp [hGL0]; linear_combination idMoebius a * hgc
    · exact fun g _ hg ↦ by
        rw [blockAverage_idMoebius, ite_eq_right ((toLin'_coe_eq_one_iff g).not.2 hg), mul_zero]
  simp only [rankInner_def, expect_univ, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
  rw [mul_assoc, mul_left_comm ((-1 : ℂ) ^ d)]; refine congrArg _ ?_; rw [sum_mul, mul_sum]
  exact sum_congr rfl fun g _ ↦ by
    linear_combination conj (F (ofEnd (Matrix.toLin' (g : Matrix (Fin m) (Fin m) k)))) *
      hmul (ofEnd (Matrix.toLin' (g : Matrix (Fin m) (Fin m) k)))

private theorem rankInner_prod_greenTau_idMoebius [Fintype k] [DecidableEq k]
    {K : Type*} [Field K] [Algebra k K] (T : MulChar K ℂ) (s : Multiset k[X])
    (hs : ∀ P ∈ s, Irreducible P ∧ ∃ x : K, aeval x P = 0) :
    rankInner (s.map natDegree).sum ((s.map (greenTau T)).prod) idMoebius *
      (s.map fun P ↦ (Nat.card k : ℂ) ^ P.natDegree - 1).prod = (-1) ^ (s.map natDegree).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero, mul_one, pow_zero]
    rw [rankInner_zero _ _ (o := ofEnd (1 : End k (Fin 0 → k))) (by simp [dim_ofEnd])]
    simp [one_apply, idMoebius, rep_ofEnd_eq_one_iff, moebius_ofEnd_one]
  | cons P s ih =>
    obtain ⟨hP, x, hx⟩ := hs P (Multiset.mem_cons_self P s)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    rw [← mul_assoc, rankInner_greenTau_mul_idMoebius T hP hx, mul_assoc,
      ih fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ), pow_add]

open scoped Classical in
/-- **Green's degree formula** for `Ξ_c = labelChar T c`: for nonzero `c ∈ k[X]` splitting over `K`
and finite type `n` with `|n| = deg c`,
`Ξ_c(1) · ∏_{P ∈ normalizedFactors c} (|k| ^ deg P - 1) = ∏_{i < |n|} (|k| ^ (i + 1) - 1)`. -/
theorem toClassFunction_labelChar_one_mul_prod {K : Type*} [Field K] [Algebra k K]
    (T : MulChar K ℂ) {c : k[X]} (hc : c ≠ 0) (hsplits : (c.map (algebraMap k K)).Splits)
    {n : Type*} [Fintype n] [DecidableEq n] (hn : Fintype.card n = c.natDegree) :
    ((labelChar T c).toClassFunction n).val 1 *
        ((normalizedFactors c).map fun P ↦ (Nat.card k : ℂ) ^ P.natDegree - 1).prod =
      ∏ i ∈ range (Fintype.card n), ((Nat.card k : ℂ) ^ (i + 1) - 1) := by
  have := Fintype.ofFinite k
  obtain ⟨u, hu⟩ := prod_normalizedFactors hc
  have h0 : (0 : k[X]) ∉ normalizedFactors c := fun h ↦
    (irreducible_of_normalized_factor 0 h).ne_zero rfl
  have hdeg : ((normalizedFactors c).map natDegree).sum = c.natDegree := by
    simpa [natDegree_mul (Multiset.prod_ne_zero h0) u.ne_zero, natDegree_eq_zero_of_isUnit u.isUnit,
      natDegree_multiset_prod _ h0] using congrArg natDegree hu
  have h1 := rankInner_prod_greenTau_idMoebius T (normalizedFactors c) fun P hP ↦ by
    have hP' := irreducible_of_normalized_factor P hP
    obtain ⟨x, hx⟩ := (hsplits.of_dvd (map_ne_zero hc) (map_dvd _ <| dvd_of_mem_normalizedFactors
      hP)).exists_eval_eq_zero (by
      rw [degree_map_eq_of_injective (algebraMap k K).injective]; exact hP'.degree_pos.ne')
    exact ⟨hP', x, by rwa [aeval_def, ← eval_map]⟩
  rw [hdeg, ← labelChar_apply_of_ne_zero T hc, ← hn, rankInner_def, expect_univ,
    sum_eq_single_of_mem 1 (mem_univ _)] at h1
  · have hval : ((labelChar T c).toClassFunction n).val 1 =
        labelChar T c (ofEnd (1 : End k (Fin (Fintype.card n) → k))) := by
      rw [toClassFunction_apply]; exact congrArg _ (ofEnd_eq_of_apply_eq
        (LinearEquiv.funCongrLeft k k (Fintype.equivFin n).symm) fun x ↦ by simp)
    rw [(toLin'_coe_eq_one_iff 1).2 rfl, idMoebius, ite_eq_left (rep_ofEnd_eq_one_iff.2 rfl),
      moebius_ofEnd_one, finrank_fin_fun, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast,
      ← Nat.card_eq_fintype_card, natCard_GL_fin] at h1; replace h1 := congrArg star h1
    simp only [map_mul, map_inv₀, map_pow, map_neg, map_one, Complex.star_def, Complex.conj_conj,
      Complex.conj_natCast, map_prod, map_multiset_prod, Multiset.map_map, Function.comp_def,
      map_sub, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_one,
      Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos)] at h1
    have hN0 : ∏ i ∈ range (Fintype.card n), ((Nat.card k : ℂ) ^ (i + 1) - 1) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ ↦ sub_ne_zero.2 <| by exact_mod_cast (one_lt_pow₀
        (Nat.one_lt_cast.2 (Finite.one_lt_card (α := k)) : (1 : ℝ) < _) i.succ_ne_zero).ne'
    rw [hval]; field_simp [Nat.cast_ne_zero.mpr (Nat.card_pos (α := k)).ne', hN0] at h1; exact h1
  · exact fun g _ hg ↦ by rw [idMoebius,
      ite_eq_right (rep_ofEnd_eq_one_iff.not.2 ((toLin'_coe_eq_one_iff g).not.2 hg)), mul_zero]
end TauCeti.HallAlgebra
