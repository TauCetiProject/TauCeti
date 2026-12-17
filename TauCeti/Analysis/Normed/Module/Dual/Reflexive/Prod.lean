/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Reflexivity of a product

The product `E × F` of two reflexive normed spaces is reflexive
(`TauCeti.surjective_inclusionInDoubleDual_prod`). A functional `Φ` on the dual of `E × F`
restricts, through the precompositions with the two projections, to functionals on the duals of
`E` and `F`. These are evaluations at some `x ∈ E` and `y ∈ F`. Since every functional `ℓ` on
`E × F` splits as `ℓ = ℓ ∘ inl ∘ fst + ℓ ∘ inr ∘ snd`, `Φ` is evaluation at `(x, y)`.

Together with the transfer of reflexivity along antilipschitz embeddings
(`ContinuousLinearMap.surjective_inclusionInDoubleDual_of_antilipschitz`), this shows that a space
embedded in a finite product of reflexive spaces with closed range, such as a Sobolev space
embedded in a product of `Lᵖ` spaces, is reflexive.
-/

public section

open Function NormedSpace

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The product of two reflexive normed spaces is reflexive. -/
theorem surjective_inclusionInDoubleDual_prod (hE : Surjective (inclusionInDoubleDual 𝕜 E))
    (hF : Surjective (inclusionInDoubleDual 𝕜 F)) :
    Surjective (inclusionInDoubleDual 𝕜 (E × F)) := by
  intro Φ
  -- Restrict `Φ` to the functionals factoring through each projection.
  obtain ⟨x, hx⟩ := hE <| Φ.comp
    ((ContinuousLinearMap.compL 𝕜 (E × F) E 𝕜).flip (ContinuousLinearMap.fst 𝕜 E F))
  obtain ⟨y, hy⟩ := hF <| Φ.comp
    ((ContinuousLinearMap.compL 𝕜 (E × F) F 𝕜).flip (ContinuousLinearMap.snd 𝕜 E F))
  refine ⟨(x, y), ContinuousLinearMap.ext fun ℓ => ?_⟩
  -- Every functional on `E × F` is the sum of its restrictions to the two factors.
  have hℓ : ℓ = (ℓ.comp (ContinuousLinearMap.inl 𝕜 E F)).comp (ContinuousLinearMap.fst 𝕜 E F) +
      (ℓ.comp (ContinuousLinearMap.inr 𝕜 E F)).comp (ContinuousLinearMap.snd 𝕜 E F) := by
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
    simp [← map_add]
  have hx' := congrArg (fun φ => φ (ℓ.comp (ContinuousLinearMap.inl 𝕜 E F))) hx
  have hy' := congrArg (fun φ => φ (ℓ.comp (ContinuousLinearMap.inr 𝕜 E F))) hy
  simp only [dual_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at hx' hy'
  rw [dual_def, hℓ, map_add, ← hx', ← hy']
  simp [← map_add]

end TauCeti
