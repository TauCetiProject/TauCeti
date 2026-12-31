/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter
public import TauCeti.RepresentationTheory.Automorphic.SmoothFunction

/-!
# Smooth adelic functions with a central character as equivariant functions

Let `Γ` be a subgroup of `G × D`, such as the rational points, and `Z` a central subgroup. A smooth
function of finite level that transforms by a character `χ` under left multiplication by the group
`Δ = Γ Z`, where `χ` is trivial on `Γ`, is left `Γ`-invariant and has central character `χ|_Z`. This
file shows that these two conditions are equivalent to the equivariance under `Δ`.

## Main results

* `TauCeti.adelicSmoothFunctions.mem_leftEquivariant_iff_of_eq_sup`: the equivalence above.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {D : Type*} [Group D] [TopologicalSpace D] {Δ : Subgroup (G × D)}

/-- Let `Δ = Γ Z` with `Z` central, and let `χ` be a character of `Δ` that is trivial on `Γ`. The
functions that transform by `χ` under left multiplication by `Δ` are the left `Γ`-invariant
functions with central character `χ|_Z`. -/
theorem mem_leftEquivariant_iff_of_eq_sup {Γ Z : Subgroup (G × D)} (hΔ : Δ = Γ ⊔ Z)
    (hZ : Z ≤ Subgroup.center (G × D)) {χ : Δ →* ℂˣ} (hχ : ∀ γ : Δ, γ.val ∈ Γ → χ γ = 1)
    {f : adelicSmoothFunctions I G D} :
    f ∈ leftEquivariant I χ ↔ f ∈ leftInvariant I Γ ∧
      HasCentralCharacter Z (χ.comp (Subgroup.inclusion (hΔ ▸ le_sup_right))) f.val := by
  subst hΔ
  have hcomm (z : Z) (x : G × D) : x * z = z * x := Subgroup.mem_center_iff.1 (hZ z.property) x
  constructor
  · refine fun h ↦ ⟨mem_leftInvariant_iff.2 fun γ hγ x ↦ ?_,
      hasCentralCharacter_iff.2 fun z x ↦ ?_⟩
    · have := mem_leftEquivariant_iff.1 h ⟨γ, (le_sup_left : Γ ≤ Γ ⊔ Z) hγ⟩ x
      rwa [hχ _ hγ, Units.val_one, one_mul] at this
    · rw [hcomm]
      exact mem_leftEquivariant_iff.1 h (Subgroup.inclusion le_sup_right z) x
  · rintro ⟨hl, hc⟩
    refine mem_leftEquivariant_iff.2 fun ⟨δ, hδ⟩ x ↦ ?_
    have : Z.Normal := Subgroup.normal_of_le_center hZ
    obtain ⟨γ, hγ, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hδ
    have h : χ ⟨γ * z, hδ⟩ = χ (Subgroup.inclusion le_sup_right ⟨z, hz⟩) := by
      rw [← one_mul (χ (Subgroup.inclusion _ _)),
        ← hχ ⟨γ, (le_sup_left : Γ ≤ Γ ⊔ Z) hγ⟩ hγ, ← map_mul]
      exact congrArg χ (Subtype.ext (by simp))
    rw [h, mul_assoc, mem_leftInvariant_iff.1 hl γ hγ, ← hcomm ⟨z, hz⟩]
    exact hc.apply_mul ⟨z, hz⟩ x

end TauCeti.adelicSmoothFunctions
