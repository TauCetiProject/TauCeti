/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.ParabolicInduction

import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic

/-!
# The Möbius inverse of the constant function and the Steinberg alternating sum

In Green's Hall algebra `TauCeti.HallAlgebra k` over a finite field `k`, strong induction from
`μ * 𝟙 = 1` and the graded convolution formula expands `rankPart (n + 1) μ` over cut sets
`s : Finset (Fin n)` of `Fin (n + 1)`. Parabolic induction then identifies
`moebius.toClassFunction (Fin (n + 1))` with the alternating sum of parabolic permutation
characters `∑ s : Finset (Fin n), (-1) ^ (s.card + 1) * P_s.indClassFun 1`, i.e. `(-1) ^ (n + 1)`
times the Steinberg character of `GL (Fin (n + 1)) k`.

## Main results

* `TauCeti.HallAlgebra.rankPart_mul`: graded convolution formula for `rankPart n (F * H)`.
* `TauCeti.HallAlgebra.sum_finset_fin_eq_empty_add`: decomposition of a sum over `Finset (Fin n)`
  into `∅` and nonempty subsets grouped by their maximum element.
* `TauCeti.HallAlgebra.prod_rankPart_insert_max`: block-size compatibility under inserting a
  maximum cut `j : Fin n`.
* `TauCeti.HallAlgebra.rankPart_moebius_succ`: alternating-sum expansion of `rankPart (n + 1) μ`.
* `TauCeti.HallAlgebra.toClassFunction_moebius_eq_sum_indClassFun`: Steinberg alternating sum for
  `moebius.toClassFunction (Fin (n + 1))`.

## References

* R. W. Carter, *Finite groups of Lie type: conjugacy classes and complex characters*, Wiley (1985).
* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Builds on `TauCeti.HallAlgebra.moebius` and `TauCeti.HallAlgebra.constOne` (adapted from
  `src/Lib/LocalGL/Green/HallAlgebra.lean` and `src/Lib/LocalGL/Green/CuspidalFunctions.lean` in
  grh-lean, https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k]

/-- Graded convolution formula for `rankPart`: the rank-`n` component of `F * H` is the sum of
`rankPart d F * rankPart (n - d) H` over `d ≤ n`. -/
theorem rankPart_mul (n : ℕ) (F H : HallAlgebra k) :
    rankPart n (F * H) = ∑ d ∈ Finset.range (n + 1), rankPart d F * rankPart (n - d) H := by
  ext c; rw [rankPart_apply, finset_sum_apply]
  by_cases hc : c.dim = n
  · simp only [hc, ↓reduceIte]
    have htrunc (G : HallAlgebra k) (c' : SimilarityClass k) (hc' : c'.dim ≤ n) :
        G c' = (∑ a ∈ Finset.range (n + 1), rankPart a G) c' := by
      rw [finset_sum_apply, Finset.sum_eq_single c'.dim]
      · simp
      · exact fun a _ ha ↦ by simp [ha.symm]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
    have hEq : (F * H) c = ((∑ a ∈ Finset.range (n + 1), rankPart a F) *
        ∑ b ∈ Finset.range (n + 1), rankPart b H) c := by
      rw [← SimilarityClass.ofEnd_rep c, mul_ofEnd, mul_ofEnd]
      refine finsum_congr fun W ↦ ?_
      rw [htrunc F _ (by simpa [hc] using Submodule.finrank_le (W : Submodule k (Fin c.dim → k))),
        htrunc H _ (by simpa [hc] using (W : Submodule k (Fin c.dim → k)).finrank_quotient_le)]
    rw [hEq, Finset.sum_mul, finset_sum_apply]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mul_sum, finset_sum_apply, Finset.sum_eq_single (n - a)]
    · exact fun b _ hba ↦ by rw [← rankPart_mul_rankPart a b F H, rankPart_apply,
        ite_eq_right (by have := Finset.mem_range.mp ha; omega)]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega)) h
  · simp only [hc, ↓reduceIte]
    refine (Finset.sum_eq_zero fun d hd ↦ ?_).symm
    have hd' : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [← rankPart_mul_rankPart d (n - d) F H, Nat.add_sub_of_le hd', rankPart_apply,
      ite_eq_right hc]

/-- Splitting a sum over all subsets `s : Finset (Fin n)` into `s = ∅` and nonempty subsets grouped
by their maximum element `j : Fin n`. -/
theorem sum_finset_fin_eq_empty_add {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Finset (Fin n) → α) :
    ∑ s : Finset (Fin n), f s =
      f ∅ + ∑ j : Fin n, ∑ t : Finset (Fin j.val),
        f (insert j (t.map (Fin.castLEEmb j.isLt.le))) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n))), ← Fintype.sum_sigma']
  congr 1; symm
  have hnotmem (j : Fin n) (t : Finset (Fin j.val)) : j ∉ t.map (Fin.castLEEmb j.isLt.le) := by
    intro h; obtain ⟨y, _, hy⟩ := Finset.mem_map.mp h
    exact absurd (congrArg Fin.val hy) (Nat.ne_of_lt y.isLt)
  refine Finset.sum_bij (fun p _ ↦ insert p.fst (p.snd.map (Fin.castLEEmb p.fst.isLt.le)))
    (fun p _ ↦ Finset.mem_erase.mpr ⟨(Finset.insert_nonempty _ _).ne_empty, Finset.mem_univ _⟩)
    (fun p₁ _ p₂ _ heq ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  · have hmax (p : (j : Fin n) × Finset (Fin j.val)) :
        (insert p.fst (p.snd.map (Fin.castLEEmb p.fst.isLt.le))).max'
          (Finset.insert_nonempty _ _) = p.fst :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ le_rfl)
        fun hx' ↦ by obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx'; exact le_of_lt y.isLt)
        (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
    have hfst : p₁.fst = p₂.fst := by
      simpa [Finset.insert_nonempty, hmax] using congrArg
        (fun u : Finset (Fin n) ↦ if h : u.Nonempty then u.max' h else p₁.fst) heq
    cases p₁ with | mk j₁ t₁ => cases p₂ with | mk j₂ t₂ =>
    simp only at hfst; subst hfst; congr 1
    have herase := congrArg (·.erase j₁) heq
    rw [Finset.erase_insert (hnotmem j₁ t₁), Finset.erase_insert (hnotmem j₁ t₂)] at herase
    exact Finset.map_injective _ herase
  · have hne : s.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hs).left
    let j : Fin n := s.max' hne
    refine ⟨⟨j, Finset.univ.filter fun x : Fin j.val ↦ Fin.castLE j.isLt.le x ∈ s⟩,
      Finset.mem_univ _, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.castLEEmb_apply]
    exact ⟨fun h ↦ h.elim (· ▸ Finset.max'_mem s hne) (fun ⟨_, hy, hx⟩ ↦ hx ▸ hy),
      fun hxs ↦ if hxj : x = j then Or.inl hxj else Or.inr
        ⟨⟨x.val, lt_of_le_of_ne (Finset.le_max' s x hxs) (fun h ↦ hxj (Fin.ext h))⟩, hxs, rfl⟩⟩

/-- Inserting a maximum cut `j : Fin n` above `t : Finset (Fin j.val)` preserves the first
`t.card + 1` block sizes of `i ↦ (s.filter (·.castSucc < i)).card` and appends `n - j.val`. -/
theorem prod_rankPart_insert_max (n : ℕ) (j : Fin n) (t : Finset (Fin j.val)) :
    (∏ a ∈ Finset.range (t.card + 1),
        rankPart (Fintype.card {i : Fin (j.val + 1) // (t.filter (·.castSucc < i)).card = a})
          (constOne : HallAlgebra k)) *
      rankPart (n - j.val) constOne =
      ∏ a ∈ Finset.range ((insert j (t.map (Fin.castLEEmb j.isLt.le))).card + 1),
        rankPart (Fintype.card {i : Fin (n + 1) //
          ((insert j (t.map (Fin.castLEEmb j.isLt.le))).filter (·.castSucc < i)).card = a})
          constOne := by
  set s : Finset (Fin n) := insert j (t.map (Fin.castLEEmb j.isLt.le))
  have hcard_s : s.card = t.card + 1 := by
    rw [Finset.card_insert_of_notMem fun h ↦ let ⟨y, _, hy⟩ := Finset.mem_map.mp h
        absurd (congrArg Fin.val hy) y.isLt.ne, Finset.card_map]
  have hcount_le (i : Fin (j.val + 1)) :
      (s.filter (·.castSucc < Fin.castLE (Nat.succ_le_succ j.isLt.le) i)).card =
        (t.filter (·.castSucc < i)).card := by
    rw [← Finset.card_map (Fin.castLEEmb j.isLt.le)]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, Fin.castLEEmb_apply, s]
    exact ⟨fun ⟨hx, hxi⟩ ↦ hx.elim
      (fun h ↦ absurd (h ▸ hxi) (not_lt_of_ge (Nat.le_of_lt_succ i.isLt)))
      (fun ⟨y, hyt, hyx⟩ ↦ ⟨y, ⟨hyt, by subst hyx; exact hxi⟩, hyx⟩),
      fun ⟨y, ⟨hyt, hyi⟩, hyx⟩ ↦ ⟨Or.inr ⟨y, hyt, hyx⟩, by subst hyx; exact hyi⟩⟩
  have hcount_gt (i : Fin (n + 1)) (hi : j.castSucc < i) :
      (s.filter (·.castSucc < i)).card = t.card + 1 := by
    rw [Finset.filter_true_of_mem fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ hi) fun hx' ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx'
      exact lt_trans (Fin.castSucc_lt_castSucc_iff.mpr y.isLt) hi, hcard_s]
  have hgt_of_eq (i : Fin (n + 1)) (hi : (s.filter (·.castSucc < i)).card = t.card + 1) :
      j.val < i.val := by
    by_contra h
    have hle := hcount_le ⟨i.val, by omega⟩
    have hle' := Finset.card_filter_le t (·.castSucc < ⟨i.val, by omega⟩)
    have heq : Fin.castLE (Nat.succ_le_succ j.isLt.le) ⟨i.val, by omega⟩ = i := Fin.ext rfl
    rw [heq, hi] at hle; omega
  rw [hcard_s]; rw [Finset.prod_range_succ (n := t.card + 1)]; congr 1
  · refine Finset.prod_congr rfl fun a ha ↦ congrArg (fun d ↦ rankPart d constOne) <|
      Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ ↦ ⟨Fin.castLE (Nat.succ_le_succ j.isLt.le) i, (hcount_le i).trans hi⟩
        invFun := fun ⟨i, hi⟩ ↦
          have hlt : i.val < j.val + 1 := by
            by_contra h; have := hcount_gt i (Fin.lt_def.mpr (by dsimp; omega))
            have := Finset.mem_range.mp ha; omega
          ⟨⟨i.val, hlt⟩, (hcount_le ⟨i.val, hlt⟩).symm.trans (by
            have heq : Fin.castLE (Nat.succ_le_succ j.isLt.le) ⟨i.val, hlt⟩ = i := Fin.ext rfl
            exact heq.symm ▸ hi)⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  · refine congrArg (fun d ↦ rankPart d constOne) <| (Fintype.card_fin (n - j.val)).symm.trans <|
      Fintype.card_congr
      { toFun := fun r ↦ ⟨⟨r.val + j.val + 1, by omega⟩,
          hcount_gt ⟨r.val + j.val + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨i.val - (j.val + 1), by have := hgt_of_eq i hi; omega⟩
        left_inv := fun r ↦ Fin.ext (by dsimp; omega)
        right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by have := hgt_of_eq i hi; dsimp; omega)) }

/-- Alternating-sum expansion of `rankPart (n + 1) moebius` over cut sets `s : Finset (Fin n)`. -/
theorem rankPart_moebius_succ (n : ℕ) :
    rankPart (n + 1) (moebius : HallAlgebra k) =
      ∑ s : Finset (Fin n), (-1 : ℂ) ^ (s.card + 1) •
        ∏ a ∈ Finset.range (s.card + 1),
          rankPart (Fintype.card {i : Fin (n + 1) // (s.filter (·.castSucc < i)).card = a})
            constOne := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hzero : rankPart (n + 1) ((moebius : HallAlgebra k) * constOne) = 0 := by
      rw [moebius_mul_constOne, one_eq_rankPart, rankPart_rankPart_of_ne (Nat.succ_ne_zero n)]
    rw [rankPart_mul, Finset.sum_range_succ, Nat.sub_self, ← one_eq_rankPart, mul_one,
      Finset.sum_range_succ'] at hzero
    have h0 : rankPart 0 (moebius : HallAlgebra k) = 1 := by
      ext c; simp only [rankPart_apply, one_apply]
      split_ifs with hc; exacts [moebius_eq_one_of_dim_eq_zero hc, rfl]
    rw [h0, one_mul, Nat.sub_zero, ← Fin.sum_univ_eq_sum_range] at hzero
    simp only [Nat.add_sub_add_right] at hzero
    have hrec : rankPart (n + 1) (moebius : HallAlgebra k) = -rankPart (n + 1) constOne -
        ∑ j : Fin n, rankPart (j.val + 1) moebius * rankPart (n - j.val) constOne := by
      rw [eq_neg_of_add_eq_zero_right hzero]; abel
    rw [hrec, sum_finset_fin_eq_empty_add]
    have hempty : (-1 : ℂ) ^ ((∅ : Finset (Fin n)).card + 1) •
        ∏ a ∈ Finset.range ((∅ : Finset (Fin n)).card + 1),
          rankPart (Fintype.card {i : Fin (n + 1) //
            ((∅ : Finset (Fin n)).filter (·.castSucc < i)).card = a})
            (constOne : HallAlgebra k) = -rankPart (n + 1) constOne := by simp
    rw [hempty, sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j.val j.isLt, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hnotmem : j ∉ t.map (Fin.castLEEmb j.isLt.le) := fun h ↦ by
      obtain ⟨y, _, hy⟩ := Finset.mem_map.mp h
      exact absurd (congrArg Fin.val hy) (Nat.ne_of_lt y.isLt)
    rw [smul_mul_assoc, ← neg_smul, prod_rankPart_insert_max,
      Finset.card_insert_of_notMem hnotmem, Finset.card_map]
    congr 1; ring

/-- **Steinberg alternating sum for `moebius` on `GL (Fin (n + 1)) k`.** The restriction of
`μ = constOne⁻¹` to `GL (Fin (n + 1)) k` is the alternating sum over all cut sets
`s : Finset (Fin n)` of `(-1) ^ (s.card + 1)` times the parabolic permutation character induced
from `blockTriangularGroup k (fun i ↦ (s.filter (·.castSucc < i)).card)`. -/
theorem toClassFunction_moebius_eq_sum_indClassFun (n : ℕ) (g : GL (Fin (n + 1)) k) :
    (moebius.toClassFunction (Fin (n + 1))).val g =
      ∑ s : Finset (Fin n), (-1 : ℂ) ^ (s.card + 1) *
        (blockTriangularGroup k
          (fun i : Fin (n + 1) ↦ (s.filter (·.castSucc < i)).card)).indClassFun 1 g := by
  let _ := Fintype.ofFinite k
  rw [← toClassFunction_rankPart]; simp only [Fintype.card_fin]
  rw [rankPart_moebius_succ, toClassFunction_apply, finset_sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_apply, ← toClassFunction_apply (∏ a ∈ Finset.range (s.card + 1), _)]
  have hmem : ∀ i : Fin (n + 1), (s.filter (·.castSucc < i)).card ∈ Finset.range (s.card + 1) :=
    fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
  rw [toClassFunction_prod_rankPart_eq_indClassFun
    (fun i : Fin (n + 1) ↦ (s.filter (·.castSucc < i)).card) (fun _ ↦ constOne) hmem]
  congr 2; funext p; simp [toClassFunction_apply, constOne_apply]

end TauCeti.HallAlgebra
