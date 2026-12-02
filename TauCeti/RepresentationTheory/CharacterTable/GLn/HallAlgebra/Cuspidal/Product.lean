/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau

import TauCeti.RingTheory.Derivation.Basic

/-!
# Orthonormality of parabolic induction products of cuspidal functions

In `TauCeti.HallAlgebra k` over a finite field `k`, the multiplication adjoint `∂_{d, c}` of a
cuspidal element `c` in positive rank `d` is a `ℂ`-derivation (`mulAdjointDerivation`), so
`Derivation.leibniz_prod` computes `∂_{d, c}` on finite products of cuspidal functions
(`mulAdjoint_prod_of_isCuspidal`). Together with Hall-algebra adjunction
(`rankInner_mul_eq_rankInner_mulAdjoint`), this implies that finite products of pairwise orthogonal
cuspidal functions supported in positive ranks are orthogonal, with squared norm equal to the
product of the individual squared norms (`rankInner_prod_of_isCuspidal`).

Specializing to Green's cuspidal functions `τ_P = greenTau T P` attached to monic irreducible
polynomials with nonzero constant terms yields the vanishing of `∂_{deg P, τ_P} (∏ Q ∈ s, τ_Q)` for
`P ∉ s` (`mulAdjoint_greenTau_prod_eq_zero`) and the orthonormality of parabolic products
`∏ P ∈ s, τ_P` (`rankInner_prod_greenTau`).

## Main results

* `TauCeti.HallAlgebra.mulAdjoint_prod_of_isCuspidal`: Leibniz rule for `∂_{d, c}` on a finite
  product of cuspidal functions.
* `TauCeti.HallAlgebra.rankInner_prod_of_isCuspidal`: orthogonality and norm formula for finite
  products of pairwise orthogonal cuspidal functions.
* `TauCeti.HallAlgebra.mulAdjoint_greenTau_prod_eq_zero`: `∂_{deg P, τ_P} (∏ Q ∈ s, τ_Q) = 0` when
  `P ∉ s`.
* `TauCeti.HallAlgebra.rankInner_prod_greenTau`: orthonormality
  `⟨∏ P ∈ s, τ_P, ∏ Q ∈ t, τ_Q⟩_{∑ P ∈ s, deg P} = if s = t then 1 else 0`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from `src/Lib/LocalGL/Green/LabelCharacters.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.skew_greenTau_labelChar_eq_zero` and `New.rankInner_labelChar`, generalized to finite
  products of arbitrary pairwise orthogonal cuspidal functions in `TauCeti.HallAlgebra`.
-/

public section

open Polynomial TauCeti.SimilarityClass
open scoped BigOperators

namespace TauCeti.HallAlgebra

section General

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- For `d ≠ 0` and `c` with cuspidal rank-`d` part,
`∂_{d, c} (∏ i ∈ s, f i) = ∑ i ∈ s, ⟨c, f i⟩_d • ∏ j ∈ s.erase i, f j`. -/
theorem mulAdjoint_prod_of_isCuspidal {ι : Type*} [DecidableEq ι] {c : HallAlgebra k} {d : ℕ}
    (hc : (rankPart d c).IsCuspidal) (hd : d ≠ 0) (s : Finset ι) {f : ι → HallAlgebra k}
    (hf : ∀ i ∈ s, (f i).IsCuspidal) :
    mulAdjoint d c (∏ i ∈ s, f i) = ∑ i ∈ s, rankInner d c (f i) • ∏ j ∈ s.erase i, f j := by
  rw [← mulAdjointDerivation_apply hc hd, Derivation.leibniz_prod]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mulAdjointDerivation_apply, mulAdjoint_of_isCuspidal (hf i hi) hd, smul_eq_mul,
    mul_smul_comm, mul_one]

/-- **Orthogonality of products of cuspidal functions.** For cuspidal `f i` (`i ∈ s ∪ t`) supported
in positive ranks `d i ≠ 0` with `⟨f i, f j⟩_{d i} = 0` for distinct `i ∈ s, j ∈ t`,
`⟨∏ i ∈ s, f i, ∏ j ∈ t, f j⟩_{∑ d i} = if s = t then ∏ i ∈ s, ⟨f i, f i⟩_{d i} else 0`. -/
theorem rankInner_prod_of_isCuspidal {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    {f : ι → HallAlgebra k} {d : ι → ℕ}
    (hf_cusp : ∀ i ∈ s ∪ t, (f i).IsCuspidal)
    (hf_dim : ∀ i ∈ s ∪ t, ∀ a : SimilarityClass k, a.dim ≠ d i → f i a = 0)
    (hd : ∀ i ∈ s ∪ t, d i ≠ 0)
    (h_orth : ∀ i ∈ s, ∀ j ∈ t, i ≠ j → rankInner (d i) (f i) (f j) = 0) :
    rankInner (∑ i ∈ s, d i) (∏ i ∈ s, f i) (∏ j ∈ t, f j) =
      if s = t then ∏ i ∈ s, rankInner (d i) (f i) (f i) else 0 := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    by_cases ht : t = ∅
    · subst ht; simp [rankInner_zero _ _ (o := ofEnd (0 : Module.End k (Fin 0 → k))) (by simp)]
    · rw [ite_eq_right (Ne.symm ht)]
      obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp ht
      have h_pos : 0 < d j := Nat.pos_of_ne_zero (hd j (Finset.mem_union_right _ hj))
      refine rankInner_eq_zero_of_right _ fun a ha ↦ ?_
      rw [← Finset.mul_prod_erase t f hj]
      exact mul_apply_eq_zero_of_dim_lt
        (fun c hc ↦ hf_dim j (Finset.mem_union_right _ hj) c hc.ne)
        (fun _ hc ↦ absurd hc (Nat.not_lt_zero _)) a (by omega)
  | insert i s hi ih =>
    have hi_mem : i ∈ insert i s ∪ t := Finset.mem_union_left _ (Finset.mem_insert_self i s)
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      rankInner_mul_eq_rankInner_mulAdjoint _ (hf_dim i hi_mem),
      mulAdjoint_prod_of_isCuspidal ((hf_cusp i hi_mem).rankPart _) (hd i hi_mem) t
        fun j hj ↦ hf_cusp j (Finset.mem_union_right _ hj)]
    by_cases hit : i ∈ t
    · rw [Finset.sum_eq_single i (fun j hj hji ↦ by
          rw [h_orth i (Finset.mem_insert_self i s) j hj hji.symm, zero_smul])
        (fun h ↦ absurd hit h), rankInner_smul_right]
      have h_sub : s ∪ t.erase i ⊆ insert i s ∪ t :=
        Finset.union_subset_union (Finset.subset_insert i s) (Finset.erase_subset i t)
      rw [ih (t.erase i) (fun x hx ↦ hf_cusp x (h_sub hx)) (fun x hx ↦ hf_dim x (h_sub hx))
        (fun x hx ↦ hd x (h_sub hx)) (fun x hx y hy hxy ↦
          h_orth x (Finset.mem_insert_of_mem hx) y (Finset.mem_of_mem_erase hy) hxy)]
      have h_iff : s = t.erase i ↔ insert i s = t :=
        ⟨fun h ↦ h ▸ Finset.insert_erase hit, fun h ↦ h ▸ (Finset.erase_insert hi).symm⟩
      by_cases hst : s = t.erase i
      · rw [ite_eq_left hst, ite_eq_left (h_iff.mp hst), Finset.prod_insert hi]
      · rw [ite_eq_right hst, ite_eq_right (mt h_iff.mpr hst), mul_zero]
    · have h_sum : ∑ j ∈ t, rankInner (d i) (f i) (f j) • ∏ x ∈ t.erase j, f x = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [h_orth i (Finset.mem_insert_self i s) j hj (fun h ↦ hit (h ▸ hj)), zero_smul]
      rw [h_sum, ite_eq_right (fun h : insert i s = t ↦ hit (h ▸ Finset.mem_insert_self i s))]
      exact rankInner_eq_zero_of_right _ fun a _ ↦ zero_apply a

end General

section GreenTau

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k] [Field K] [Algebra k K]

/-- If `P` is monic irreducible with `P(0) ≠ 0`, a root in `K`, and `P ∉ s` for a finite set `s` of
monic irreducibles with nonzero constant terms, then `∂_{deg P, τ_P} (∏ Q ∈ s, τ_Q) = 0` whenever
`T` is injective on the `(|k| ^ deg P - 1)`-th roots of unity. -/
theorem mulAdjoint_greenTau_prod_eq_zero {T : MulChar K ℂ} {P : k[X]}
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hP : Irreducible P) (hPm : P.Monic) (hP0 : P.coeff 0 ≠ 0) (hPK : ∃ x : K, aeval x P = 0)
    {s : Finset k[X]} (hs : ∀ Q ∈ s, Irreducible Q ∧ Q.Monic ∧ Q.coeff 0 ≠ 0) (hPs : P ∉ s) :
    mulAdjoint P.natDegree (greenTau T P) (∏ Q ∈ s, greenTau T Q) = 0 := by
  rw [mulAdjoint_prod_of_isCuspidal ((isCuspidal_greenTau T P).rankPart _) hP.natDegree_pos.ne' s
    fun Q _ ↦ isCuspidal_greenTau T Q]
  refine Finset.sum_eq_zero fun Q hQ ↦ ?_
  obtain ⟨hQ_irred, hQ_monic, hQ0⟩ := hs Q hQ
  rw [rankInner_greenTau hT hP hPm hP0 hPK hQ_irred hQ_monic hQ0,
    ite_eq_right (fun h : P = Q ↦ hPs (h ▸ hQ)), zero_smul]

/-- **Orthonormality of parabolic products of Green's cuspidal functions.** For finite sets `s, t`
of monic irreducibles over `k` with nonzero constant terms, such that every `P ∈ s` has a root in
`K` and `T` is injective on the `(|k| ^ deg P - 1)`-th roots of unity,
`⟨∏ P ∈ s, τ_P, ∏ Q ∈ t, τ_Q⟩_{∑ P ∈ s, deg P} = if s = t then 1 else 0`. -/
theorem rankInner_prod_greenTau {T : MulChar K ℂ} {s t : Finset k[X]}
    (hT : ∀ P ∈ s, Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hs : ∀ P ∈ s, Irreducible P ∧ P.Monic ∧ P.coeff 0 ≠ 0 ∧ ∃ x : K, aeval x P = 0)
    (ht : ∀ Q ∈ t, Irreducible Q ∧ Q.Monic ∧ Q.coeff 0 ≠ 0) :
    rankInner (∑ P ∈ s, P.natDegree) (∏ P ∈ s, greenTau T P) (∏ Q ∈ t, greenTau T Q) =
      if s = t then 1 else 0 := by
  rw [rankInner_prod_of_isCuspidal s t (f := greenTau T) (d := Polynomial.natDegree)
    (fun P _ ↦ isCuspidal_greenTau T P) (fun P _ _ ha ↦ greenTau_eq_zero_of_dim_ne T P ha)
    (fun P hP ↦ (Finset.mem_union.mp hP).elim (fun h ↦ (hs P h).left) (fun h ↦ (ht P h).left)
      |>.natDegree_pos.ne')
    (fun P hP Q hQ hPQ ↦ by
      obtain ⟨hPi, hPm, hP0, hPK⟩ := hs P hP
      obtain ⟨hQi, hQm, hQ0⟩ := ht Q hQ
      rw [rankInner_greenTau (hT P hP) hPi hPm hP0 hPK hQi hQm hQ0, ite_eq_right hPQ])]
  by_cases hst : s = t
  · rw [ite_eq_left hst, ite_eq_left hst]
    refine Finset.prod_eq_one fun P hP ↦ ?_
    obtain ⟨hPi, hPm, hP0, hPK⟩ := hs P hP
    rw [rankInner_greenTau (hT P hP) hPi hPm hP0 hPK hPi hPm hP0, ite_eq_left rfl]
  · rw [ite_eq_right hst, ite_eq_right hst]

end GreenTau

end TauCeti.HallAlgebra
