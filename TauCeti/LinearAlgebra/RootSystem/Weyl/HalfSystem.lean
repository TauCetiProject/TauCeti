/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction

/-!
# The dot action on sums of positive roots

Let `ρ` be the half-sum of the positive roots of a root pairing. For a set `S` of positive roots,
`2 (ρ - ∑_{α ∈ S} α)` is the sum of the positive roots outside `S` and the negatives of the roots in
`S`. These roots form a half system: a set containing exactly one of `β` and `-β` for every root
`β`. The Weyl group permutes the half systems, and each of them comes from exactly one set of
positive roots. So the Weyl group permutes the vectors `ρ - ∑_{α ∈ S} α`. In terms of the dot
action, for `w` and `S` there is a set `A` of positive roots with
`w ⬝ (x - ∑_{α ∈ S} α) = w x - ∑_{α ∈ A} α` for every `x`.

## Main results

* `RootPairing.exists_dotAction_sub_sum_root`: the existence of `A`, and that `A` is empty exactly
  when `S` is the set of positive roots that `w` makes negative.
* `RootPairing.dotAction_eq_sub_sum_root_iff`: if `y - w⁻¹ x` lies in the positive root cone, then
  `w ⬝ y = x - ∑_{α ∈ S} α` exactly when `x = w y` and `S` is the set of positive roots that `w⁻¹`
  makes negative.

## References

* I. G. Macdonald, *The Poincaré series of a Coxeter group*, Math. Ann. **199** (1972), 161–174,
  §2.
-/

public section

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] (b : P.Base) [CharZero R]

/-- The half system of roots made of the positive roots outside `S` and the negatives of the
positive roots in `S`. -/
private def halfSystem (S : Finset ι) (j : ι) : Prop :=
  (b.IsPos j ∧ j ∉ S) ∨ (¬ b.IsPos j ∧ P.reflectionPerm j j ∈ S)

omit [Finite ι] in
/-- The half system of `S` contains exactly one of `β`, `-β` for every root `β`. -/
private lemma halfSystem_reflectionPerm_self_iff (S : Finset ι) (j : ι) :
    halfSystem P b S (P.reflectionPerm j j) ↔ ¬ halfSystem P b S j := by
  let := P.indexNeg
  simp only [halfSystem, ← indexNeg_neg, neg_neg, RootPairing.Base.IsPos.neg_iff_not, not_not]
  by_cases hj : b.IsPos j <;> simp [hj]

open Classical in
/-- The positive roots outside the half system of `S` are the roots of `S`. -/
private lemma filter_not_halfSystem {S : Finset ι} (hS : S ⊆ posRootsFinset P b) :
    (posRootsFinset P b).filter (fun j ↦ ¬ halfSystem P b S j) = S := by
  ext j
  by_cases hj : b.IsPos j
  · simp [halfSystem, hj, mem_posRoots]
  · simp only [Finset.mem_filter, mem_posRootsFinset, mem_posRoots, hj, false_and, false_iff]
    exact fun hjS ↦ hj (by simpa using hS hjS)

/-- The half system of `S`, moved by `w`, contains every positive root if and only if `S` is the
inversion set of `w`. -/
private lemma forall_halfSystem_iff {S : Finset ι} (hS : S ⊆ posRootsFinset P b)
    (w : P.weylGroup) : (∀ j, b.IsPos j → halfSystem P b S (P.weylGroupToPerm w⁻¹ j)) ↔
      S = inversionsFinset P b w := by
  let := P.indexNeg
  have hπ (j : ι) : P.weylGroupToPerm w⁻¹ (P.weylGroupToPerm w j) = j := by
    simp [map_inv, Equiv.Perm.inv_def]
  have hπ' (j : ι) : P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ j) = j := by
    simp [map_inv, Equiv.Perm.inv_def]
  constructor
  · intro hall
    ext i
    rw [mem_inversionsFinset, mem_inversions]
    constructor
    · intro hi
      have hipos : b.IsPos i := by simpa using hS hi
      refine ⟨hipos, fun hneg ↦ ?_⟩
      have := hall _ hneg
      simp only [hπ, halfSystem, hipos, true_and, not_true_eq_false, false_and, or_false] at this
      exact this hi
    · rintro ⟨hipos, hneg⟩
      have := hall _ ((RootPairing.Base.IsPos.neg_iff_not b _).mpr hneg)
      rw [← weylGroupToPerm_neg, hπ, indexNeg_neg, halfSystem_reflectionPerm_self_iff] at this
      simpa [halfSystem, hipos] using this
  · rintro rfl j hj
    by_cases hi : b.IsPos (P.weylGroupToPerm w⁻¹ j)
    · refine .inl ⟨hi, fun h ↦ ?_⟩
      rw [mem_inversionsFinset, mem_inversions, hπ'] at h
      exact h.2 hj
    · refine .inr ⟨hi, (mem_inversionsFinset P b _ _).mpr ((mem_inversions P b _ _).mpr ⟨?_, ?_⟩)⟩
      · rwa [← indexNeg_neg, RootPairing.Base.IsPos.neg_iff_not]
      · rwa [← indexNeg_neg, weylGroupToPerm_neg, hπ', RootPairing.Base.IsPos.neg_iff_not, not_not]

variable [Invertible (2 : R)]

/-- **The Weyl group permutes the vectors `ρ - ∑_{α ∈ S} α`**, for `S` a set of positive roots. The
element `w` sends the vector of `S` to the vector of the set of positive roots outside the half
system of `S` moved by `w`. -/
private lemma smul_weylVector_sub_sum_root (w : P.weylGroup) {S : Finset ι}
    (hS : S ⊆ posRootsFinset P b) :
    ∃ A ⊆ posRootsFinset P b,
      w • (weylVector P b - ∑ i ∈ S, P.root i) = weylVector P b - ∑ i ∈ A, P.root i ∧
        (A = ∅ ↔ S = inversionsFinset P b w) := by
  classical
  let := P.indexNeg
  have := Fintype.ofFinite ι
  have hp (j : ι) : halfSystem P b S (P.weylGroupToPerm w⁻¹ (P.reflectionPerm j j)) ↔
      ¬ halfSystem P b S (P.weylGroupToPerm w⁻¹ j) := by
    rw [← indexNeg_neg, weylGroupToPerm_neg, indexNeg_neg, halfSystem_reflectionPerm_self_iff]
  -- Twice the vector of `S` is the sum of its half system, which `w` moves to another half system.
  have h := congrArg (w • ·) (sum_root_filter_of_neg_iff P b (halfSystem P b S)
    (halfSystem_reflectionPerm_self_iff P b S))
  simp only [filter_not_halfSystem P b hS] at h
  rw [smul_sum_root_filter, sum_root_filter_of_neg_iff P b _ hp] at h
  refine ⟨(posRootsFinset P b).filter fun j ↦ ¬ halfSystem P b S (P.weylGroupToPerm w⁻¹ j),
    Finset.filter_subset _ _, ?_, ?_⟩
  · refine (isUnit_of_invertible (2 : R)).smul_left_cancel.mp ?_
    rw [← smul_comm w (2 : R), smul_sub (2 : R), two_smul_weylVector, ← h, smul_sub,
      two_smul_weylVector]
  · rw [← forall_halfSystem_iff P b hS w, Finset.filter_eq_empty_iff]
    simp [mem_posRoots]

/-- **The dot action on a vector minus a sum of distinct positive roots.** For an element `w` of
the Weyl group and a set `S` of positive roots there is a set `A` of positive roots with
`w ⬝ (x - ∑_{α ∈ S} α) = w x - ∑_{α ∈ A} α` for every `x`. It is empty exactly when `S` is the set
of positive roots that `w` makes negative. -/
theorem exists_dotAction_sub_sum_root (w : P.weylGroup) {S : Finset ι}
    (hS : S ⊆ posRootsFinset P b) :
    ∃ A ⊆ posRootsFinset P b,
      (∀ x, dotAction P b w (x - ∑ i ∈ S, P.root i) = w • x - ∑ i ∈ A, P.root i) ∧
        (A = ∅ ↔ S = inversionsFinset P b w) := by
  obtain ⟨A, hA, hSA, hA₀⟩ := smul_weylVector_sub_sum_root P b w hS
  refine ⟨A, hA, fun x ↦ ?_, hA₀⟩
  rw [dotAction_def, sub_add_eq_add_sub, add_sub_assoc, smul_add, hSA]
  abel

/-- Let `S` be a set of positive roots and let `y - w⁻¹ x` lie in the positive root cone. Then
`w ⬝ y = x - ∑_{α ∈ S} α` if and only if `x = w y` and `S` is the set of positive roots that `w⁻¹`
makes negative. -/
theorem dotAction_eq_sub_sum_root_iff {w : P.weylGroup} {S : Finset ι}
    (hS : S ⊆ posRootsFinset P b) {x y : M} (hxy : y - w⁻¹ • x ∈ posRootCone P b) :
    dotAction P b w y = x - ∑ i ∈ S, P.root i ↔
      x = w • y ∧ S = inversionsFinset P b w⁻¹ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hS⟩ ↦ by rw [hx, hS, dotAction_eq_smul_sub_sum]⟩
  obtain ⟨A, hA, hSA, hA₀⟩ := P.exists_dotAction_sub_sum_root b w⁻¹ hS
  have hA' (i : ι) (hi : i ∈ A) : i ∈ posRoots P b := (mem_posRootsFinset P b i).mp (hA hi)
  -- Applying `w⁻¹` gives `(y - w⁻¹ x) + ∑_{α ∈ A} α = 0`, so both summands vanish.
  have hy : dotAction P b w⁻¹ (x - ∑ i ∈ S, P.root i) = y := by
    rw [← h, ← dotAction_mul, inv_mul_cancel, dotAction_one]
  have hzero : y - w⁻¹ • x + ∑ i ∈ A, P.root i = 0 := by
    rw [sub_add, ← hSA, hy, sub_self]
  have hx := eq_zero_of_add_eq_zero_of_mem_posRootCone P b hxy
    (sum_mem fun i hi ↦ root_mem_posRootCone_of_mem_posRoots P b (hA' i hi)) hzero
  refine ⟨by rw [sub_eq_zero.mp hx, smul_inv_smul], hA₀.mp ?_⟩
  refine Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ ?_
  exact sum_root_ne_zero_of_mem_posRoots P b hne (f := id) hA' (by simpa [hx] using hzero)

end RootPairing
