/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# A root pairing with a base is crystallographic

Mathlib's `RootPairing.Base` has axioms on the coroots as well as on the roots: every root is a
nonnegative or a nonpositive integer combination of the simple roots, and every coroot is such a
combination of the simple coroots. The existence of such a base implies that the pairing is
crystallographic (`RootPairing.Base.isCrystallographic`), over any commutative ring. That it is also
reduced, for a finite root pairing over a domain of characteristic zero, is
`RootPairing.Base.isReduced` in `TauCeti.LinearAlgebra.RootSystem.Base.Reduced`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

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

end RootPairing.Base
