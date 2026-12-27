/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import TauCeti.ModelTheory.OMinimal.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Order.Monoid.Unbundled.Pow
import TauCeti.ModelTheory.OMinimal.OneVariable

/-!
# O-minimal structures on ordered groups

Let `R` be a linearly ordered group with an o-minimal structure `S`. A definable subgroup of `R` is
convex and has no upper bound unless it is trivial, so it is `0` or `R`. If `R` is abelian and the
graph `{x ∈ R³ | x 2 = x 0 + x 1}` of addition is definable, this applies to the subgroups `k • R`.
Hence `R` is divisible, and halving the sum of two elements shows that it is densely ordered. The
monotonicity and cell decomposition theorems need a dense order, and divisibility supplies the
midpoints used in definable choice.

## Main results

* `TauCeti.OMinimalStructure.Definable.addSubgroup_eq_bot_or_eq_top`: a definable subgroup is
  trivial or everything.
* `TauCeti.OMinimalStructure.exists_nsmul_eq_of_definable_add`: if addition is definable, `R` is
  divisible.
* `TauCeti.OMinimalStructure.denselyOrdered_of_definable_add`: if addition is definable, `R` is
  densely ordered.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 1, §4.
-/

public section

open Set

namespace TauCeti.OMinimalStructure

section Subgroup

variable {R : Type*} [AddGroup R] [LinearOrder R] [AddLeftMono R]
  {S : OMinimalStructure R}

/-- A definable subgroup `H` is convex: it contains every `x` with `0 ≤ x ≤ h` for some `h ∈ H`. -/
private theorem Definable.mem_addSubgroup_of_le {H : AddSubgroup R}
    (hH : S.Definable 1 {x | x 0 ∈ (H : Set R)}) {h x : R} (hh : h ∈ H) (hx : 0 ≤ x)
    (hxh : x ≤ h) : x ∈ H := by
  obtain rfl | hxh := hxh.eq_or_lt
  · exact hh
  -- Some interval `[k • h, k • h + x]` avoids the finite exceptional set, so it lies in `H`.
  obtain ⟨F, hF⟩ := hH.exists_finset_forall_subset_or_disjoint
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Disjoint (Icc (k • h) (k • h + x)) (F : Set R) := by
    by_contra! hyp
    simp only [not_disjoint_iff] at hyp
    choose q hq hqF using hyp
    have hle {k l : ℕ} (hkl : q k = q l) : k ≤ l := by
      have := ((hq k).1.trans (hkl.trans_le (hq l).2)).trans_lt (add_lt_add_right hxh (l • h))
      rw [← succ_nsmul, nsmul_lt_nsmul_iff_left (hx.trans_lt hxh)] at this
      exact Nat.lt_succ_iff.1 this
    exact not_injective_infinite_finite (fun k => (⟨q k, hqF k⟩ : F))
      fun k l hkl => (hle (congrArg Subtype.val hkl)).antisymm (hle (congrArg Subtype.val hkl).symm)
  have hkH := H.nsmul_mem hh k
  have hle := le_add_of_nonneg_right (a := k • h) hx
  refine (H.add_mem_cancel_left hkH).1 ((hF _ ordConnected_Icc hk).resolve_right (fun hd => ?_)
    (right_mem_Icc.2 hle))
  exact disjoint_left.1 hd (left_mem_Icc.2 hle) hkH

/-- A definable subgroup of a linearly ordered group with an o-minimal structure is trivial or the
whole group (van den Dries, Chapter 1, §4). The order need only be invariant under left
translations, and addition itself need not be definable. -/
theorem Definable.addSubgroup_eq_bot_or_eq_top {H : AddSubgroup R}
    (hH : S.Definable 1 {x | x 0 ∈ (H : Set R)}) : H = ⊥ ∨ H = ⊤ := by
  refine or_iff_not_imp_left.2 fun hbot => (AddSubgroup.eq_top_iff' H).2 ?_
  obtain ⟨h, hh, h0⟩ := (H.bot_or_exists_ne_zero).resolve_left hbot
  suffices key : ∀ x, 0 ≤ x → x ∈ H from fun x =>
    (le_total 0 x).elim (key x) fun hx => H.neg_mem_iff.1 (key _ (Left.nonneg_neg_iff.2 hx))
  intro x hx0
  by_contra hx
  -- Otherwise `x` bounds `H`, and the least upper bound of `H` is invariant under `H`.
  have hb : BddAbove (H : Set R) := ⟨x, fun y hy => le_of_not_gt fun hxy =>
    hx (hH.mem_addSubgroup_of_le hy hx0 hxy.le)⟩
  obtain ⟨s, hs⟩ := hH.exists_isLUB ⟨0, H.zero_mem⟩ hb
  have hle {g : R} (hg : g ∈ H) : s ≤ g + s := hs.2 fun y hy =>
    neg_add_le_iff_le_add.1 (hs.1 (H.add_mem (H.neg_mem hg) hy))
  exact h0 <| add_eq_right.1 <|
    (le_neg_add_iff_add_le.1 (hle (H.neg_mem hh))).antisymm (hle hh)

end Subgroup

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
  {S : OMinimalStructure R}

/-- An ordered abelian group carrying an o-minimal structure in which addition is definable is
divisible. -/
theorem exists_nsmul_eq_of_definable_add (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) {k : ℕ}
    (hk : k ≠ 0) (x : R) : ∃ y, k • y = x := by
  have hdef : S.Definable 1 {x | x 0 ∈ ((nsmulAddMonoidHom k : R →+ R).range : Set R)} := by
    convert ((definableFunOn_apply (S.definable_univ 1) 0).nsmul hadd k).definable_image using 3
    exact ⟨fun ⟨y, hy⟩ => ⟨fun _ => y, mem_univ _, hy⟩, fun ⟨y, _, hy⟩ => ⟨y 0, hy⟩⟩
  obtain h | h := hdef.addSubgroup_eq_bot_or_eq_top
  · have hx : k • x = 0 := by
      simpa [h] using (nsmulAddMonoidHom k : R →+ R).mem_range.2 ⟨x, rfl⟩
    exact ⟨0, by simpa [hk, eq_comm] using hx⟩
  · simpa using AddMonoidHom.range_eq_top.1 h x

/-- An ordered abelian group carrying an o-minimal structure in which addition is definable is
densely ordered. -/
theorem denselyOrdered_of_definable_add (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) :
    DenselyOrdered R := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨m, hm⟩ := exists_nsmul_eq_of_definable_add hadd two_ne_zero (a + b)
  exact ⟨m, mem_Ioo_of_two_nsmul_eq_add hab hm⟩

end TauCeti.OMinimalStructure
