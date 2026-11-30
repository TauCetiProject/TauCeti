/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Prod

/-!
# Exactness of direct sums

If `A` and `A'` are exact C*-algebras, so is `A × A'` (`TauCeti.CStarAlgebra.IsExact.prod`).
Under the distributivity isomorphism `TauCeti.MinTensorProduct.prodLeft :
(A × A') ⊗min B ≃ (A ⊗min B) × (A' ⊗min B)`, the tensored quotient map acts on each component,
so an element of its kernel has components in the kernels for `A` and `A'`; their preimages in
`A ⊗min J` and `A' ⊗min J` assemble to a preimage in `(A × A') ⊗min J`.

This is permanence of exactness (CStarAlgebras C7.1) under finite direct sums, the step from
full matrix algebras (`TauCeti.CStarAlgebra.isExact_cstarMatrix`) to finite direct sums of them.
-/

public section

noncomputable section

universe w

namespace TauCeti.CStarAlgebra

open MinTensorProduct TwoSidedIdeal.Quotient

variable {A A' : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']

/-- **Exactness passes to direct sums**: if `A` and `A'` are exact, so is `A × A'`. -/
instance IsExact.prod [IsExact.{w} A] [IsExact.{w} A'] : IsExact.{w} (A × A') := by
  refine isExact_iff.2 fun B _ J _ u hu ↦ ?_
  have h₁ : map (.id ℂ A) (mkStarAlgHom J) (map (.fst ℂ A A') (.id ℂ B) u) = 0 := by
    simpa [map_map] using congrArg (map (.fst ℂ A A') (.id ℂ (B ⧸ J))) hu
  have h₂ : map (.id ℂ A') (mkStarAlgHom J) (map (.snd ℂ A A') (.id ℂ B) u) = 0 := by
    simpa [map_map] using congrArg (map (.snd ℂ A A') (.id ℂ (B ⧸ J))) hu
  obtain ⟨v₁, hv₁⟩ := (IsExact.exact_map (A := A) B J _).1 h₁
  obtain ⟨v₂, hv₂⟩ := (IsExact.exact_map (A := A') B J _).1 h₂
  refine ⟨map (.inl ℂ A A') (.id ℂ J) v₁ + map (.inr ℂ A A') (.id ℂ J) v₂, ?_⟩
  conv_rhs => rw [← (prodLeft A A' B).symm_apply_apply u]
  rw [prodLeft_apply, prodLeftHom_apply, prodLeft_symm_apply, ← hv₁, ← hv₂, map_add]
  simp [map_map]

end TauCeti.CStarAlgebra
