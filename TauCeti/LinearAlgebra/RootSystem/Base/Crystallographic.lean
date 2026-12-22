/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
import TauCeti.LinearAlgebra.RootSystem.Base.SimplePairing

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
  let B : M →ₗ[ℤ] N →ₗ[ℤ] R := P.toLinearMap.restrictScalars₁₂ ℤ ℤ
  let S : Submodule ℤ R := LinearMap.range (Algebra.linearMap ℤ R)
  have hsimple : ∀ x ∈ P.root '' b.support, ∀ y ∈ P.coroot '' b.support, B x y ∈ S := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    suffices h : ∃ n : ℤ, (n : R) = P.pairing i j by simpa [B, S] using h
    obtain rfl | hij := eq_or_ne i j
    · exact ⟨2, by simp⟩
    obtain ⟨f, -, hf⟩ := b.exists_root_eq_sum_nat_or_neg (P.reflectionPerm j i)
    rw [root_reflectionPerm, reflection_apply_root] at hf
    obtain ⟨ε, hε⟩ : ∃ ε : ℤ, P.root i - P.pairing i j • P.root j =
        (ε : R) • ∑ k ∈ b.support, f k • P.root k := by
      rcases hf with hf | hf
      · exact ⟨1, by simp [hf]⟩
      · exact ⟨-1, by simp [hf]⟩
    refine ⟨-(ε * f j), ?_⟩
    have h := (b.one_eq_and_neg_pairing_eq_of_root_sub_eq_smul_sum hij hi hj hε).2
    push_cast
    rw [← h, neg_neg]
  refine ⟨fun i j ↦ ?_⟩
  simpa [B, S] using LinearMap.BilinMap.apply_apply_mem_of_mem_span S _ _ B hsimple _ _
    (b.root_mem_span_int i) (b.coroot_mem_span_int j)

end RootPairing.Base
