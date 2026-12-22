/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# A root pairing with a base is crystallographic and reduced

Mathlib's `RootPairing.Base` has axioms on the coroots as well as on the roots: every root is a
nonnegative or a nonpositive integer combination of the simple roots, and every coroot is such a
combination of the simple coroots. The existence of such a base implies that the pairing is
crystallographic (`RootPairing.Base.isCrystallographic`), and, if it is finite and the coefficients
are a domain of characteristic zero, that it is reduced (`RootPairing.Base.isReduced`). So a
statement about a base `b` needs no separate hypotheses `P.IsCrystallographic` and `P.IsReduced`.

For reducedness the coefficients matter. Over `𝔽₅`, the roots `±1`, `±2` in `𝔽₅` with coroots `±2`,
`±1` have the base `{1}`, and `1` and `2` are proportional.

The condition on the coroots is what excludes the root system `BC_n`. For example, in
`{±α, ±2α}` the root `α` is a base in the usual sense, but the coroot of `2α` is `α^∨ / 2`, which is
not an integer multiple of `α^∨`.

## Implementation notes

The simple roots are indivisible, so `b` is also a base of the subsystem of the indivisible roots
(`RootPairing.indivisible`), which is reduced. By reflections in the simple roots, twice an
indivisible root is not a root, because this holds for the simple roots. So every root is
indivisible.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

open Function Module Set

namespace RootPairing.Base

/-- **A root pairing with a base is crystallographic**, over any commutative ring. For simple roots
`αᵢ ≠ αⱼ`, the root `sⱼ αᵢ = αᵢ - ⟨αᵢ, αⱼ^∨⟩ αⱼ` is an integer combination of the simple roots, and
these are linearly independent, so `⟨αᵢ, αⱼ^∨⟩` is an integer. -/
theorem isCrystallographic {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base) :
    P.IsCrystallographic := by
  classical
  let S : AddSubgroup R := (Int.castAddHom R).range
  have hsimple (i : ι) (hi : i ∈ b.support) (j : ι) (hj : j ∈ b.support) : P.pairing i j ∈ S := by
    obtain rfl | hij := eq_or_ne i j
    · exact ⟨2, by simp⟩
    obtain ⟨f, -, hf⟩ := b.exists_root_eq_sum_nat_or_neg (P.reflectionPerm j i)
    rw [root_reflectionPerm, reflection_apply_root] at hf
    obtain ⟨ε, hε⟩ : ∃ ε : ℤ, P.root i - P.pairing i j • P.root j =
        ∑ k ∈ b.support, ((ε * f k : ℤ) : R) • P.root k := by
      rcases hf with hf | hf
      · exact ⟨1, by simp [hf, Nat.cast_smul_eq_nsmul]⟩
      · exact ⟨-1, by simp [hf, Nat.cast_smul_eq_nsmul]⟩
    have h := linearIndepOn_finset_iffₛ.mp b.linearIndepOn_root
      (fun k ↦ (if k = i then 1 else 0) - if k = j then P.pairing i j else 0)
      (fun k ↦ ((ε * f k : ℤ) : R))
      (Eq.trans (by simp [sub_smul, Finset.sum_sub_distrib, ite_smul, hi, hj]) hε) j hj
    simp only [hij.symm, ite_false, ite_true, zero_sub] at h
    exact ⟨-(ε * f j), by rw [Int.coe_castAddHom, Int.cast_neg, ← h, neg_neg]⟩
  have hroot (i j : ι) (hj : j ∈ b.support) : P.toLinearMap (P.root i) (P.coroot j) ∈ S := by
    refine Submodule.span_induction (p := fun x _ ↦ P.toLinearMap x (P.coroot j) ∈ S)
      ?_ (by simp) (fun x y _ _ hx hy ↦ ?_) (fun n x _ hx ↦ ?_) (b.root_mem_span_int i)
    · rintro _ ⟨k, hk, rfl⟩
      exact hsimple k hk j hj
    · rw [map_add, LinearMap.add_apply]
      exact add_mem hx hy
    · rw [map_zsmul, LinearMap.smul_apply]
      exact zsmul_mem hx n
  refine ⟨fun i j ↦ ?_⟩
  suffices h : P.toLinearMap (P.root i) (P.coroot j) ∈ S by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by simpa using hn⟩
  refine Submodule.span_induction (p := fun y _ ↦ P.toLinearMap (P.root i) y ∈ S)
    ?_ (by simp) (fun x y _ _ hx hy ↦ ?_) (fun n x _ hx ↦ ?_) (b.coroot_mem_span_int j)
  · rintro _ ⟨k, hk, rfl⟩
    exact hroot i k hk
  · rw [map_add]
    exact add_mem hx hy
  · rw [map_zsmul]
    exact zsmul_mem hx n

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- Twice a simple root is not a root. -/
private theorem two_smul_root_notMem_range {i : ι} (hi : i ∈ b.support) :
    (2 : R) • P.root i ∉ range P.root := fun h ↦ by
  have : IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree R M
  have : HasUniqueDiv N := .of_isTorsionFree R N
  rcases b.eq_one_or_neg_one_of_mem_support_of_smul_mem i hi 2 h with h | h
  · norm_num at h
  · have h3 : ((3 : ℕ) : R) = 0 := by push_cast; linear_combination h
    exact absurd (Nat.cast_eq_zero.mp h3) (by norm_num)

/-- A simple root is not twice a root. -/
private theorem isIndivisible_of_mem_support {i : ι} (hi : i ∈ b.support) :
    P.IsIndivisible i := isIndivisible_iff.mpr fun j hj ↦ by
  have : IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree R M
  have : HasUniqueDiv N := .of_isTorsionFree R N
  exact b.flip.two_smul_root_notMem_range hi ⟨j, coroot_eq_smul_coroot_iff.mpr hj⟩

/-- A base of `P` is a base of the subsystem of the indivisible roots. -/
private noncomputable def indivisibleBase : P.indivisible.Base := by
  classical
  have hs (i : b.support) : P.IsIndivisible i := b.isIndivisible_of_mem_support i.property
  let f (i : (b.support.subtype P.IsIndivisible)) : b.support :=
    ⟨i, Finset.mem_subtype.mp i.property⟩
  have hf : Injective f := fun i j h ↦
    Subtype.ext (Subtype.ext (congrArg (fun k : b.support ↦ (k : ι)) h))
  have hroot : P.indivisible.root '' (b.support.subtype P.IsIndivisible) = P.root '' b.support := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_subtype.mp hi, (P.indivisible_root i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hs ⟨i, hi⟩⟩, Finset.mem_subtype.mpr hi, P.indivisible_root _⟩
  have hcoroot : P.indivisible.coroot '' (b.support.subtype P.IsIndivisible) =
      P.coroot '' b.support := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_subtype.mp hi, (P.indivisible_coroot i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hs ⟨i, hi⟩⟩, Finset.mem_subtype.mpr hi, P.indivisible_coroot _⟩
  exact
    { support := b.support.subtype P.IsIndivisible
      linearIndepOn_root := by
        simp only [LinearIndepOn, indivisible_root]
        exact LinearIndependent.comp b.linearIndepOn_root f hf
      linearIndepOn_coroot := by
        simp only [LinearIndepOn, indivisible_coroot]
        exact LinearIndependent.comp b.linearIndepOn_coroot f hf
      root_mem_or_neg_mem i := by
        rw [hroot, indivisible_root]
        exact b.root_mem_or_neg_mem i
      coroot_mem_or_neg_mem i := by
        rw [hcoroot, indivisible_coroot]
        exact b.coroot_mem_or_neg_mem i }

include b in
/-- **A root pairing with a base is reduced**, for a finite root pairing over a domain of
characteristic zero. A `RootPairing.Base` has axioms on the coroots too, so the root system `BC_n`
has none. -/
theorem isReduced : P.IsReduced := by
  classical
  have := b.isCrystallographic
  have key (i : {i // P.IsIndivisible i}) : (2 : R) • P.root i ∉ range P.root := by
    have hrefl (i j : {i // P.IsIndivisible i}) (h : (2 : R) • P.root i ∉ range P.root) :
        (2 : R) • P.root (P.indivisible.reflectionPerm j i) ∉ range P.root := by
      rintro ⟨k, hk⟩
      refine h ⟨P.reflectionPerm j k, ?_⟩
      rw [coe_indivisible_reflectionPerm, root_reflectionPerm] at hk
      rw [root_reflectionPerm, hk, map_smul, reflection_same]
    refine induction_reflect (b := indivisibleBase b) i
      (p := fun i ↦ (2 : R) • P.root i ∉ range P.root) (fun i h ↦ hrefl i i h) (fun i hi ↦ ?_)
      fun i j h _ ↦ hrefl i j h
    exact b.two_smul_root_notMem_range (Finset.mem_subtype.mp hi)
  refine P.isReduced_of_forall_isIndivisible fun i ↦ ?_
  by_contra hi
  obtain ⟨j, hj, h⟩ := P.exists_isIndivisible_root_eq_two_smul hi
  exact key ⟨j, hj⟩ ⟨i, h⟩

end RootPairing.Base
