/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BranchTuple.Hurwitz.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.SpecificGroups.Braid.Squares

/-!
# Pure braids on at most three strands act by conjugation on product-one tuples

The square `σ i ^ 2` of an elementary braid acts on a branch tuple by conjugating the two adjacent
entries `a = t i`, `b = t (i + 1)` by their product `a * b` and fixing the other entries. On at most
three strands, a branch tuple with ordered product one has at most one other entry, and it is the
inverse of `a * b` (on either side), so it commutes with `a * b`: the square acts on the whole tuple
by the inner automorphism of `a * b`.

So on at most three strands the squares `σ i ^ 2` fix every inner Nielsen class of product-one
tuples, and the Hurwitz action `TauCeti.NielsenClass.hurwitzAction` on these classes factors
through the strand permutation (`TauCeti.BraidGroup.pureSubgroup_le_ker_iff`). Hence on at most
three strands every pure braid acts on product-one tuples by simultaneous conjugation. This is
what makes the braid classes of generating vectors with three branch points of distinct periods
coincide with their classes up to simultaneous conjugation.

From four strands on this fails: `σ 0 ^ 2` conjugates the first two entries of
`((1 2), (2 3), (2 3), (1 2))` in `S₃` by a three-cycle and fixes the last two, whose common
centralizer is trivial.

## Main results

* `TauCeti.BranchTuple.hurwitzMove_hurwitzMove_apply`: on any number of strands, the square of a
  Hurwitz move conjugates the two moved entries by their product and fixes the others.
* `TauCeti.BranchTuple.hurwitzMove_hurwitzMove_of_le_three`: on at most three strands the square
  of a Hurwitz move acts on a product-one tuple by an inner automorphism.
* `TauCeti.BranchTuple.exists_hurwitzAction_eq_conj_smul_of_mem_pureSubgroup`: on at most three
  strands every pure braid acts on a product-one tuple by an inner automorphism.

## References

* S. A. Broughton, *Classifying finite group actions on surfaces of low genus*, J. Pure Appl.
  Algebra 69 (1991), §2.
* H. Völklein, *Groups as Galois groups*, Cambridge Stud. Adv. Math. 53 (1996), Chapter 9.
-/

public section

namespace TauCeti

namespace BranchTuple

open BraidGroup

variable {G : Type*} [Group G] {r : ℕ}

/-- Applying the `i`-th Hurwitz move twice to a branch tuple conjugates the two entries at
positions `strand i` and `strandSucc i` by their product and fixes the other entries. -/
theorem hurwitzMove_hurwitzMove_apply (i : Fin (r - 1)) (t : BranchTuple r G) (k : Fin r) :
    hurwitzMove i (hurwitzMove i t) k =
      if k = strand i ∨ k = strandSucc i then
        MulAut.conj (t (strand i) * t (strandSucc i)) (t k)
      else t k := by
  by_cases h₁ : k = strandSucc i
  · subst h₁
    simp only [hurwitzMove_apply_strandSucc, hurwitzMove_apply_strand, or_true, ↓reduceIte,
      MulAut.conj_apply]
    group
  by_cases h₀ : k = strand i
  · subst h₀
    simp only [hurwitzMove_apply_strand, hurwitzMove_apply_strandSucc, true_or, ↓reduceIte,
      MulAut.conj_apply]
    group
  simp only [hurwitzMove_apply_of_ne i _ h₀ h₁, h₀, h₁, or_self, ↓reduceIte]

/-- On at most three strands, applying the `i`-th Hurwitz move twice to a branch tuple with
ordered product one conjugates every entry by the product of the two entries at positions
`strand i` and `strandSucc i`. -/
theorem hurwitzMove_hurwitzMove_of_le_three (hr : r ≤ 3) (i : Fin (r - 1)) {t : BranchTuple r G}
    (ht : product t = 1) :
    hurwitzMove i (hurwitzMove i t) = MulAut.conj (t (strand i) * t (strandSucc i)) • t := by
  funext k
  rw [hurwitzMove_hurwitzMove_apply, smul_eq_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom]
  split_ifs with h
  · rfl
  obtain ⟨h₀, h₁⟩ := not_or.1 h
  rw [MulAut.conj_apply]
  -- The entry `t k` is the third one, so there are exactly three strands, and either `k = 2`
  -- follows the moved pair or `k = 0` precedes it. In both cases `t k` is the inverse of the
  -- product of the moved pair, by the product relation.
  have h₀' : (k : ℕ) ≠ i := fun h ↦ h₀ (Fin.ext (by simpa using h))
  have h₁' : (k : ℕ) ≠ i + 1 := fun h ↦ h₁ (Fin.ext (by simpa using h))
  have hi := i.isLt
  have hk := k.isLt
  obtain rfl : r = 3 := by omega
  simp only [product_def, List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at ht
  obtain ⟨hi0, hk2⟩ | ⟨hi1, hk0⟩ : (i : ℕ) = 0 ∧ (k : ℕ) = 2 ∨ (i : ℕ) = 1 ∧ (k : ℕ) = 0 := by
    omega
  · rw [show strand i = 0 from Fin.ext (by simp [hi0]),
      show strandSucc i = 1 from Fin.ext (by simp [hi0]), show k = 2 from Fin.ext hk2,
      eq_inv_of_mul_eq_one_right (a := t 0 * t 1) (b := t 2) (by rwa [← mul_assoc] at ht)]
    group
  · rw [show strand i = 1 from Fin.ext (by simp [hi1]),
      show strandSucc i = 2 from Fin.ext (by simp [hi1]), show k = 0 from Fin.ext hk0,
      eq_inv_of_mul_eq_one_left ht]
    group

/-- **On at most three strands, pure braids act on product-one tuples by conjugation.** A pure
braid acts on a branch tuple of length at most three with ordered product one by simultaneous
conjugation by some element of `G`. -/
theorem exists_hurwitzAction_eq_conj_smul_of_mem_pureSubgroup (hr : r ≤ 3) {b : BraidGroup r}
    (hb : b ∈ pureSubgroup r) {t : BranchTuple r G} (ht : product t = 1) :
    ∃ g : G, hurwitzAction b t = MulAut.conj g • t := by
  -- The Hurwitz action on the inner Nielsen classes of product-one tuples.
  let p (q : InnerNielsenClass r G) : Prop := ∃ t, Quotient.mk'' t = q ∧ product t = 1
  have hp (t : BranchTuple r G) : p (Quotient.mk'' t) ↔ product t = 1 :=
    ⟨fun ⟨_, h, h1⟩ ↦ (NielsenClass.product_eq_one_iff_of_mk_eq_mk h).1 h1, fun h ↦ ⟨t, rfl, h⟩⟩
  have hc (c : BraidGroup r) (q : InnerNielsenClass r G) :
      p (NielsenClass.hurwitzAction c q) ↔ p q := by
    induction q using Quotient.inductionOn with | h t => ?_
    rw [NielsenClass.hurwitzAction_mk, hp, hp, product_hurwitzAction]
  let f : BraidGroup r →* Equiv.Perm {q // p q} :=
    MonoidHom.mk' (fun c ↦ (NielsenClass.hurwitzAction c).subtypePerm (hc c)) fun c c' ↦
      Equiv.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (map_mul _ c c') x.val)
  -- Pure braids act trivially on these classes, as the squares of the elementary braids do.
  have hf : pureSubgroup r ≤ f.ker := by
    refine pureSubgroup_le_ker_iff.2 fun i ↦ Equiv.ext ?_
    rintro ⟨_, t, rfl, ht⟩
    refine Subtype.ext ?_
    simp only [f, MonoidHom.mk'_apply, Equiv.Perm.subtypePerm_apply, Equiv.Perm.one_apply,
      NielsenClass.hurwitzAction_mk, pow_two, map_mul, Equiv.Perm.mul_apply, hurwitzAction_sigma,
      hurwitzMove_hurwitzMove_of_le_three hr i ht]
    exact (NielsenClass.mk_eq_mk_iff_smul.2
      ⟨_, MonoidHom.mem_range.2 ⟨t (strand i) * t (strandSucc i), map_mul _ _ _⟩, rfl⟩).symm
  have := congrArg Subtype.val (Equiv.ext_iff.1 (hf hb) ⟨_, t, rfl, ht⟩)
  simp only [f, MonoidHom.mk'_apply, Equiv.Perm.subtypePerm_apply, Equiv.Perm.one_apply,
    NielsenClass.hurwitzAction_mk] at this
  obtain ⟨g, hg⟩ := InnerNielsenClass.mk_eq_mk_iff.1 this.symm
  exact ⟨g, funext fun i ↦ by simpa using hg i⟩

end BranchTuple

end TauCeti
