/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Products of reflexive spaces

A normed space is reflexive when its canonical map into the continuous bidual is surjective. This
file proves that the product `E × F` of two reflexive spaces is reflexive
(`TauCeti.surjective_inclusionInDoubleDual_prod`). A functional `Φ` on the dual of `E × F`
restricts, through the projections, to functionals on the duals of `E` and `F`, which are
evaluations at some `x ∈ E` and `y ∈ F`. Every functional `g` on `E × F` is
`g ∘ inl ∘ fst + g ∘ inr ∘ snd`, so `Φ` is evaluation at `(x, y)`.

With `ContinuousLinearMap.surjective_inclusionInDoubleDual_of_antilipschitz`, this makes reflexive
every Banach space that embeds into a product of reflexive spaces by an antilipschitz map, such as
a Sobolev space embedded into a product of `Lᵖ` spaces by its derivatives.

## References

* R. E. Megginson, *An Introduction to Banach Space Theory*, §1.11.
-/

public section

open Function NormedSpace

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The product of two reflexive spaces is reflexive.** -/
theorem surjective_inclusionInDoubleDual_prod (hE : Surjective (inclusionInDoubleDual 𝕜 E))
    (hF : Surjective (inclusionInDoubleDual 𝕜 F)) :
    Surjective (inclusionInDoubleDual 𝕜 (E × F)) := by
  intro Φ
  -- Restrict `Φ` to the functionals that factor through either projection.
  obtain ⟨x, hx⟩ :=
    hE (Φ.comp ((ContinuousLinearMap.compL 𝕜 (E × F) E 𝕜).flip (.fst 𝕜 E F)))
  obtain ⟨y, hy⟩ :=
    hF (Φ.comp ((ContinuousLinearMap.compL 𝕜 (E × F) F 𝕜).flip (.snd 𝕜 E F)))
  refine ⟨(x, y), ContinuousLinearMap.ext fun g => ?_⟩
  have hgx := congrArg (fun χ => χ (g.comp (.inl 𝕜 E F))) hx
  have hgy := congrArg (fun χ => χ (g.comp (.inr 𝕜 E F))) hy
  simp only [dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] at hgx hgy
  rw [dual_def, ← g.comp_inl_add_comp_inr]
  simp only [ContinuousLinearMap.comp_apply, hgx, hgy, ← map_add]
  exact congrArg Φ (ContinuousLinearMap.ext fun v => by simpa using g.comp_inl_add_comp_inr v)

end TauCeti
