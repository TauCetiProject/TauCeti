/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.Basic
-- Non-public, used only in the proofs: counting cosets through a function.
import TauCeti.GroupTheory.Index.NatCard

/-!
# Line congruence subgroups of the Borel subgroup of `GSp`

Let `B` be the Borel subgroup of `GSp(l ⊕ l, R)` over a commutative ring `R`, and let `I` be an
ideal of `R`. For a basis vector `e_j`, the elements of `B` whose column with index `j.swap`
vanishes outside `j.swap` modulo `I` form the intersection of `B` with a line congruence subgroup
(`TauCeti.lineCongruenceSubgroup`). In flag order, the column of an element of `B` is `0` after
`j.swap`, and before `j.swap` its entries, divided by the one at `j.swap`, are arbitrary. So the
index of the intersection is `|R ⧸ I| ^ n`, where `n` is the number of indices before `j.swap`. This
holds for every subgroup of `B` that contains the elements stabilising the line of `e_j`.

## Main results

* `TauCeti.GSp.exists_mem_apply_swap_eq_of_borel_inf_le`: elements of such a subgroup with a
  prescribed column with index `j.swap`.
* `TauCeti.GSp.relIndex_lineCongruenceSubgroup`: the index of a line congruence subgroup in such a
  subgroup.
-/

public section

open Matrix

namespace TauCeti

namespace GSp

variable {l R : Type*} [Fintype l] [LinearOrder l] [CommRing R] {j : l ⊕ l}
  {J : Subgroup (GSp l R)}

/-- Suppose that `J` contains the elements of the Borel subgroup that stabilise the line of `e_j`.
Every vector with coordinate `1` at `j.swap` and coordinates `0` after `j.swap` in flag order is the
column with index `j.swap` of an element of `J`. -/
theorem exists_mem_apply_swap_eq_of_borel_inf_le
    (hJ : borel l R ⊓ (lineCongruenceSubgroup j ⊥).comap (GSp l R).subtype ≤ J) {x : l ⊕ l → R}
    (hx : x j.swap = 1) (hx' : ∀ d, flagRank l j.swap < flagRank l d → x d = 0) :
    ∃ b ∈ J, ∀ d, (b : GL (l ⊕ l) R).val d j.swap = x d := by
  obtain ⟨b, hb, h₁, h₂⟩ := exists_mem_borel_mulVec_single_eq 1 hx hx'
  rw [mulVec_single_one] at h₁ h₂
  exact ⟨b, hJ ⟨hb, mem_lineCongruenceSubgroup_iff.2 fun d hd ↦ by
    simpa [hd] using congrFun h₂ d⟩, congrFun h₁⟩

/-- **The index of a line congruence subgroup in the Borel subgroup.** Let `J` be a subgroup of the
Borel subgroup over `R` that contains the elements stabilising the line of `e_j`. The elements of
`J` whose column with index `j.swap` vanishes outside `j.swap` modulo an ideal `I` form a subgroup
of index `|R ⧸ I| ^ n`, where `n` is the number of indices before `j.swap` in flag order. -/
theorem relIndex_lineCongruenceSubgroup (hJB : J ≤ borel l R)
    (hJ : borel l R ⊓ (lineCongruenceSubgroup j ⊥).comap (GSp l R).subtype ≤ J) (I : Ideal R) :
    ((lineCongruenceSubgroup j.swap I).comap (GSp l R).subtype).relIndex J =
      Nat.card (R ⧸ I) ^
        (Finset.univ.filter fun d ↦ flagRank l d < flagRank l j.swap).card := by
  classical
  -- The coset of `b` is determined by the column of `b` with index `j.swap`, scaled to have entry
  -- `1` at `j.swap`, modulo `I`.
  let u (b : J) : Rˣ := borelDiag l R ⟨b, hJB b.property⟩ j.swap
  have hu (b : J) : ((b : GSp l R) : GL (l ⊕ l) R).val j.swap j.swap = u b := by simp [u]
  rw [Subgroup.relIndex_eq_natCard_of_surjective
    (f := fun (b : J) (d : {d // flagRank l d < flagRank l j.swap}) ↦
      Ideal.Quotient.mk I (↑(u b)⁻¹ * ((b : GSp l R) : GL (l ⊕ l) R).val d j.swap)), Nat.card_fun,
    Nat.card_eq_fintype_card (α := {d // _}), Fintype.card_subtype]
  · intro q
    obtain ⟨b, hb, h⟩ := exists_mem_apply_swap_eq_of_borel_inf_le hJ
      (x := fun d ↦ if h : flagRank l d < flagRank l j.swap then (q ⟨d, h⟩).out else
        if d = j.swap then 1 else 0) (by simp) fun d hd ↦ by
          simp [hd.not_gt, show d ≠ j.swap by rintro rfl; exact lt_irrefl _ hd]
    have hu₁ : u ⟨b, hb⟩ = 1 := Units.ext <| (hu ⟨b, hb⟩).symm.trans (by simp [h])
    exact ⟨⟨b, hb⟩, funext fun d ↦ by simp [hu₁, h, d.property]⟩
  · intro b b'
    rw [Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv,
      inv_mul_mem_lineCongruenceSubgroup_iff]
    refine ⟨fun h ↦ ⟨u b' * ↑(u b)⁻¹, fun d ↦ ?_⟩, fun ⟨r, hr⟩ ↦ funext fun d ↦ ?_⟩
    · obtain hd | hd | hd := lt_trichotomy (flagRank l d) (flagRank l j.swap)
      · convert I.mul_mem_left (u b' : R) (Ideal.Quotient.eq.1 (congrFun h ⟨d, hd⟩).symm) using 1
        linear_combination -(((b' : GSp l R) : GL (l ⊕ l) R).val d j.swap) * (u b').mul_inv
      · obtain rfl := flagRank_injective l hd
        simp [hu]
      · have hlast (b : J) : ((b : GSp l R) : GL (l ⊕ l) R).val d j.swap = 0 :=
          mem_borel_iff_blockTriangular.1 (hJB b.property) hd
        simp [hlast]
    · -- The two columns are proportional modulo `I`, and the entries at `j.swap` give the factor.
      have h₁ := I.sub_mem (I.mul_mem_left (u b : R) (hr d))
        (I.mul_mem_left (((b : GSp l R) : GL (l ⊕ l) R).val d j.swap) (hr j.swap))
      rw [hu, hu] at h₁
      refine (Ideal.Quotient.eq.2 ?_).symm
      convert I.mul_mem_left (↑(u b')⁻¹ * ↑(u b)⁻¹ : R) h₁ using 1
      linear_combination
        (-(↑(u b')⁻¹ * ((b' : GSp l R) : GL (l ⊕ l) R).val d j.swap)) * (u b).inv_mul +
          (↑(u b)⁻¹ * ((b : GSp l R) : GL (l ⊕ l) R).val d j.swap) * (u b').inv_mul

end GSp

end TauCeti
