/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.RootSystem.Basic

/-!
# A symmetry criterion for reduced root pairings

A root pairing over a domain in which `2 ≠ 0` is reduced as soon as its pairing is symmetric on
roots and coroots. The weight module is perfectly paired with the coweight module, hence reflexive
and so torsion-free. Now if the roots indexed by `i` and
`j` are linearly dependent, then `P.pairing j i • P.root i = 2 • P.root j` and
`P.pairing i j • P.root j = 2 • P.root i`. Symmetry makes these two pairing values equal, so
their common value squares to `4` and is `2` or `-2`; cancelling the factor `2` then identifies
the two roots up to sign. No finiteness of the index type is needed.

This criterion is useful for root data presented in dual coordinate bases. Their roots and
coroots need not be equal as coordinate vectors, while the pairing can still visibly be the
symmetric form of a simply-laced Cartan matrix.

## Main results

* `RootPairing.isReduced_of_pairing_comm`: a root pairing with symmetric pairings is reduced.
* `RootPairing.root_eq_zero_of_root_eq_zero`: if a root of a reduced root pairing is zero, every
  root is zero.
* `RootPairing.eq_and_two_mul_eq_of_smul_root_eq_smul_root`: if `a α = b β` for two roots of a
  reduced root pairing and `2 (a + b) ≠ 0`, then `α = β` and `2 a = 2 b`.
* `RootPairing.flip_isReduced`: in characteristic zero, a reduced root pairing on a finite index
  type has reduced coroots.
* `RootPairing.ne_neg_of_root_eq_add_nsmul`: in a reduced root pairing in characteristic zero,
  taking nonnegative steps in the direction `s` from a root `j ≠ -s` never reaches `-s`.
* `RootPairing.root_ne_and_root_ne_neg_of_root_eq_add`: in a reduced root pairing in
  characteristic zero, a summand of a root that is a sum of two roots is neither that root nor its
  negative.
* `RootPairing.root_add_root_ne_zero_of_root_eq_add`: in a reduced root pairing in characteristic
  zero, if `γ = α + β` is a root, then `α + γ` is not zero.
* `RootPairing.two_smul_sub_coroot'_smul_root_mem_ker_coroot'` and
  `RootPairing.eq_or_eq_reflectionPerm_self_of_ker_coroot'_le`: in a root pairing with reduced
  coroots and `2 ≠ 0`, inclusion of coroot kernels forces the indices to agree up to root negation.
* `RootPairing.root_add_root_notMem_range_root_and_ne_zero_of_root_eq_add_of_root_eq_add`:
  if `γ = α + β` and `δ = α + γ` are roots, then `β + δ` is neither a root nor zero.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- A root pairing whose root--coroot pairing is symmetric is reduced. -/
theorem isReduced_of_pairing_comm
    (hcomm : ∀ i j, P.pairing i j = P.pairing j i) : P.IsReduced := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  refine ⟨fun i j hdependent => ?_⟩
  have hi := P.pairing_smul_root_eq_of_not_linearIndependent hdependent
  have hj := P.pairing_smul_root_eq_of_not_linearIndependent
    (by rwa [LinearIndependent.pair_symm_iff] at hdependent)
  rw [hcomm] at hj
  have hsquare : P.pairing j i * P.pairing j i = 2 * 2 := by
    refine smul_left_injective R (P.ne_zero i) ?_
    simp only [mul_smul, hi, hj, smul_comm (P.pairing j i) (2 : R)]
  rcases mul_self_eq_mul_self_iff.mp hsquare with htwo | hnegTwo
  · exact .inl (smul_right_injective M two_ne_zero (htwo ▸ hi))
  · rw [hnegTwo, neg_smul, neg_eq_iff_eq_neg, ← smul_neg] at hi
    exact .inr (smul_right_injective M two_ne_zero hi)

omit [IsDomain R] [NeZero (2 : R)] in
/-- If a root of a reduced root pairing is zero, every root is zero. -/
lemma root_eq_zero_of_root_eq_zero [P.IsReduced] {i : ι} (hi : P.root i = 0) (j : ι) :
    P.root j = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact (Module.subsingleton R M).elim _ _
  simpa only [hi, neg_zero, or_self] using
    IsReduced.eq_or_eq_neg (P := P) j i fun hl ↦ hl.ne_zero 1 hi

omit [IsDomain R] [NeZero (2 : R)] in
/-- **Proportional roots of a reduced root pairing.** If the multiples of two roots by `a` and `b`
agree, and `2 (a + b) ≠ 0`, then the roots agree and `2 a = 2 b`. The coefficient ring is arbitrary;
if `2` is not a zero divisor, then the condition is `a ≠ -b` and the conclusion is `a = b`. Without
reducedness a root can be twice another root, and `a = -b` is possible for opposite roots. -/
theorem eq_and_two_mul_eq_of_smul_root_eq_smul_root [P.IsReduced] {i j : ι} {a b : R}
    (hab : 2 * (a + b) ≠ 0) (h : a • P.root i = b • P.root j) : i = j ∧ 2 * a = 2 * b := by
  have hli : ¬LinearIndependent R ![P.root i, P.root j] := fun hli ↦ hab <| by
    rw [(hli.eq_zero_of_pair' h).1, (hli.eq_zero_of_pair' h).2, add_zero, mul_zero]
  have h' := congrArg (P.coroot' j) h
  obtain hij | hij := IsReduced.eq_or_eq_neg i j hli
  · exact ⟨P.root.injective hij, by simpa [hij, mul_comm] using h'⟩
  · simp only [hij, map_smul, map_neg, root_coroot'_eq_pairing, pairing_same, smul_eq_mul] at h'
    exact (hab (by linear_combination -h')).elim

omit [IsDomain R] [NeZero (2 : R)] in
/-- In a reduced root pairing in characteristic zero, a root `k = j + n • s` with `n` a natural
number and `j ≠ -s` is not `-s`: otherwise `-j` would be a positive multiple of `s`. -/
lemma ne_neg_of_root_eq_add_nsmul [CharZero R] [P.IsReduced] (s : ι) {j k : ι}
    (hj : let _i := P.indexNeg; j ≠ -s) {n : ℕ} (hkroot : P.root k = P.root j + n • P.root s) :
    let _i := P.indexNeg; k ≠ -s := by
  intro _i
  rintro rfl
  replace hkroot : P.root (-j) = (n + 1) • P.root s := by
    simp only [indexNeg_neg, root_reflectionPerm, reflection_apply_self,
      neg_eq_iff_add_eq_zero, add_smul, one_smul] at hkroot ⊢
    rw [← hkroot]
    module
  -- The roots `-j` and `s` are linearly dependent, so `-j = s` or `-j = -s`.
  have hdep : ¬LinearIndependent R ![P.root (-j), P.root s] := by
    rw [hkroot, LinearIndependent.pair_iff]
    push Not
    exact ⟨1, -((n + 1 : ℕ) : R), by push_cast; module, by simp⟩
  rcases IsReduced.eq_or_eq_neg (P := P) (-j) s hdep with h | h
  · apply hj
    rw [EmbeddingLike.apply_eq_iff_eq] at h
    simp [← h, -indexNeg_neg]
  · -- Here `(n + 1) • s = -s`, so `s` would have finite additive order.
    refine P.not_isOfFinAddOrder_root s
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n + 1 + 1, by omega, ?_⟩)
    rw [add_smul, one_smul, hkroot.symm.trans h, neg_add_cancel]

section Sum

variable [P.IsReduced]

omit [IsDomain R] [NeZero (2 : R)] in
/-- If a root `γ = α + β` is the sum of two roots, then `α + γ` is not zero. The coefficient ring
need not be a domain. -/
theorem root_add_root_ne_zero_of_root_eq_add [CharZero R] {α β γ : ι}
    (hγ : P.root γ = P.root α + P.root β) : P.root α + P.root γ ≠ 0 := by
  intro h
  have hrel : (2 : R) • P.root α + (1 : R) • P.root β = 0 := by
    rw [one_smul, two_smul, add_assoc, ← hγ, h]
  have hpair := congrArg (P.coroot' α) hrel
  -- The coroot of `α` is `-4` on `β`, but it is `2` or `-2` on `β`, since `β` is `α` or `-α`.
  rcases IsReduced.eq_or_eq_neg (P := P) β α fun hlin ↦
      one_ne_zero (LinearIndependent.pair_symm_iff.mp hlin |>.eq_zero_of_pair hrel).2 with e | e <;>
    norm_num [e] at hpair

omit [IsDomain R] in
/-- If a root is the sum of two roots, then each summand is neither that root nor its negative. -/
theorem root_ne_and_root_ne_neg_of_root_eq_add [CharZero R] {i j k : ι}
    (hk : P.root k = P.root i + P.root j) :
    P.root i ≠ P.root k ∧ P.root i ≠ -P.root k :=
  ⟨fun h ↦ P.ne_zero j (by simpa [hk] using h), fun h ↦
    P.root_add_root_ne_zero_of_root_eq_add hk (by rw [h, neg_add_cancel])⟩

omit [NeZero (2 : R)] in
/-- The sum of the initial and last roots of a double chain is twice its middle root,
and hence is neither a root nor zero. No bound on Cartan integers is needed. -/
theorem root_add_root_notMem_range_root_and_ne_zero_of_root_eq_add_of_root_eq_add [CharZero R]
    {α β γ δ : ι}
    (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) :
    P.root β + P.root δ ∉ Set.range P.root ∧ P.root β + P.root δ ≠ 0 := by
  let : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  let : HasUniqueDiv M := .of_isTorsionFree R M
  have heq : P.root β + P.root δ = 2 • P.root γ := by
    rw [hδ, hγ]
    abel
  rw [heq]
  exact ⟨P.nsmul_notMem_range_root, smul_ne_zero (by decide : (2 : ℕ) ≠ 0) (P.ne_zero γ)⟩

end Sum

omit [NeZero (2 : R)] in
/-- A reduced root pairing has reduced coroots: both the weight and the coweight module are
reflexive, being perfectly paired with each other, hence torsion free, which is what
`RootPairing.instFlipIsReduced` needs. So `P.flip.IsReduced` need not be assumed separately. -/
theorem flip_isReduced [Finite ι] [CharZero R] [P.IsReduced] : P.flip.IsReduced :=
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
  inferInstance

omit [IsDomain R] [NeZero (2 : R)] in
/-- For any root `α` and weight `x`, `2 • x - ⟨x, α^∨⟩ • α` lies in `ker (P.coroot' α)`. -/
theorem two_smul_sub_coroot'_smul_root_mem_ker_coroot' (α : ι) (x : M) :
    (2 : R) • x - P.coroot' α x • P.root α ∈ LinearMap.ker (P.coroot' α) := by
  simp [mul_comm]

omit [IsDomain R] in
/-- If `ker (P.coroot' α) ≤ ker (P.coroot' β)` in a root pairing with reduced coroots and `2 ≠ 0`,
then `β` is either `α` or its negated index `P.reflectionPerm α α`. -/
theorem eq_or_eq_reflectionPerm_self_of_ker_coroot'_le [P.flip.IsReduced] {α β : ι}
    (h : LinearMap.ker (P.coroot' α) ≤ LinearMap.ker (P.coroot' β)) :
    β = α ∨ β = P.reflectionPerm α α := by
  have hprop : (2 : R) • P.coroot' β = P.coroot' β (P.root α) • P.coroot' α := by
    ext x
    have hβx : P.coroot' β ((2 : R) • x - P.coroot' α x • P.root α) = 0 :=
      h (P.two_smul_sub_coroot'_smul_root_mem_ker_coroot' α x)
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hβx
    simp only [LinearMap.smul_apply, smul_eq_mul, hβx, mul_comm]
  have hcoroot : (2 : R) • P.coroot β = P.coroot' β (P.root α) • P.coroot α :=
    P.toLinearMap.flip.toPerfPair.injective (by simpa [map_smul] using hprop)
  have hdep : ¬ LinearIndependent R ![P.coroot α, P.coroot β] := by
    rw [LinearIndependent.pair_iff]
    push Not
    exact ⟨-P.coroot' β (P.root α), 2, by rw [neg_smul, ← hcoroot, neg_add_cancel],
      fun _ ↦ NeZero.ne (2 : R)⟩
  rcases IsReduced.eq_or_eq_neg (P := P.flip) α β hdep with hpos | hneg
  · exact Or.inl (P.coroot.injective hpos.symm)
  · refine Or.inr (P.coroot.injective ?_)
    simp only [flip_root] at hneg
    rw [coroot_reflectionPerm, coreflection_apply_self]
    exact neg_eq_iff_eq_neg.mp hneg.symm

end RootPairing
