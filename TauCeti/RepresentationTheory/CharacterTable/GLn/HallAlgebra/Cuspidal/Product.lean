/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction

import TauCeti.RingTheory.Derivation.Basic

/-!
# Orthogonality of parabolic induction products of cuspidal functions

In `TauCeti.HallAlgebra k` over a finite field `k`, the multiplication adjoint `∂_{d, c}` of a
cuspidal element `c` in positive rank `d` is a `ℂ`-derivation (`mulAdjointDerivation`), so
`Derivation.leibniz_prod` computes `∂_{d, c}` on finite products of cuspidal functions
(`mulAdjoint_prod_of_isCuspidal`). Together with Hall-algebra adjunction
(`rankInner_mul_eq_rankInner_mulAdjoint`), this implies that finite products of pairwise orthogonal
cuspidal functions supported in positive ranks are orthogonal, with squared norm equal to the
product of the individual squared norms (`rankInner_prod_of_isCuspidal`).

## Main results

* `TauCeti.HallAlgebra.mulAdjoint_prod_of_isCuspidal`: Leibniz rule for `∂_{d, c}` on a finite
  product of cuspidal functions.
* `TauCeti.HallAlgebra.rankInner_prod_of_isCuspidal`: orthogonality and norm formula for finite
  products of pairwise orthogonal cuspidal functions.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Generalized from `New.skew_greenTau_labelChar_eq_zero` and `New.rankInner_labelChar` in
  `src/Lib/LocalGL/Green/LabelCharacters.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC) to finite
  products of arbitrary pairwise orthogonal cuspidal functions in `TauCeti.HallAlgebra`.
-/

public section

open TauCeti.SimilarityClass
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- For `d ≠ 0`, `c` with cuspidal rank-`d` part, and cuspidal `f i` for `i ∈ s`,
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

end TauCeti.HallAlgebra
