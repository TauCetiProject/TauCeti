/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.Lift
import TauCeti.Analysis.CStarAlgebra.State.Space

/-!
# Unital completely positive liftings

Let `q : B → C` be a `⋆`-homomorphism of unital C⋆-algebras. A unital completely positive map
`A → C` that has a completely positive lifting `ψ : A → B` also has a unital one. Compressing `ψ` by
`1 - u` for a suitable `u` in the kernel of `q` gives a completely positive contraction `ψ₁` that
still lifts it, and `a ↦ ψ₁ a + ω(a) (1 - ψ₁ 1)` is a unital lifting for every state `ω` of `A`.

## Main statement

* `CompletelyPositiveMap.exists_unital_lift`: the unital lifting.
-/

public section

open scoped CStarAlgebra ComplexOrder

namespace CompletelyPositiveMap

variable {A B C F : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [CStarAlgebra C]
  [FunLike F B C] [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C]

/-- **Unital liftings.** Let `q : B → C` be a `⋆`-homomorphism of unital C⋆-algebras and `ψ` a
completely positive map from a nonzero unital C⋆-algebra into `B` with `q (ψ 1) = 1`. Then `q ∘ ψ`
also lifts to a unital completely positive map.

The domain must be nonzero: no map from the zero algebra to a nonzero `B` is unital, even
when `C = 0`. -/
theorem exists_unital_lift [Nontrivial A] (ψ : A →CP B) (q : F) (hq : q (ψ 1) = 1) :
    ∃ ψ' : A →CP B, ψ' 1 = 1 ∧ ∀ a, q (ψ' a) = q (ψ a) := by
  have hψ1 : 0 ≤ ψ 1 := map_nonneg ψ zero_le_one
  have hq1 : q 1 = 1 := by simpa [hq] using (map_mul q 1 (ψ 1)).symm
  -- Compress `ψ` by `1 - u`, where `q u = 0`, to get a contraction `ψ₁`.
  obtain ⟨u, hu, hqu, hu1⟩ := NonUnitalStarAlgHom.exists_apply_eq_zero_norm_compress_le q hψ1
    one_pos (hq ▸ CStarRing.norm_one_le)
  let ψ₁ : A →CP B := (conj (1 - u)).comp ψ
  have hψ₁ (a : A) : ψ₁ a = (1 - u) * ψ a * (1 - u) := by simp [ψ₁, hu.star_eq]
  have hqψ₁ (a : A) : q (ψ₁ a) = q (ψ a) := by simp [hψ₁, hq1, hqu]
  have h1 : 0 ≤ 1 - ψ₁ 1 := by
    refine sub_nonneg.2 <| (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (map_nonneg ψ₁ zero_le_one)).1 ?_
    convert hu1 using 2
    rw [hψ₁]
    noncomm_ring
  -- Add `θ a = ω(a) (1 - ψ₁ 1)` for a state `ω` of `A`.
  obtain ⟨f, hf⟩ := TauCeti.stateSpace_nonempty (A := A)
  obtain ⟨ω, -, hω⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hf
  have hω1 : ω 1 = 1 := by
    rw [← (TauCeti.mem_stateSpace_iff_map_one.mp hf).2, ← hω]
    simp
  let θ : A →CP B := (conj (CFC.sqrt (1 - ψ₁ 1))).comp (ω.toCompletelyPositiveMapOfId B)
  have hθ (a : A) : θ a = ω a • (1 - ψ₁ 1) := by
    simp [θ, (CFC.sqrt_nonneg (1 - ψ₁ 1)).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ h1]
  refine ⟨ψ₁ + θ, by simp [hθ, hω1], fun a => ?_⟩
  simp [hθ, hqψ₁, hq, hq1]

end CompletelyPositiveMap
