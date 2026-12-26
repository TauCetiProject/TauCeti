/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.NormedSpace

/-!
# Cylindrical subsets at infinity

A cylindrical subset has constant membership along each forward trajectory starting outside
a fixed compact set. For the radial Liouville field this means constant membership under
all dilations by factors at least one. In particular, among the parallel lines `y = b` in
the real plane only the line through the origin is cylindrical.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on
  Liouville sectors*, Section 2.2.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset is **cylindrical at infinity** for a field `Z` if, outside one compact set,
membership is invariant under the forward flow. The intended field is a complete Liouville
field. Using an equivalence also controls trajectories starting outside the subset. -/
def IsCylindricalAtInfinity {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] (Z : (x : M) → TangentSpace I x) (s : Set M) : Prop :=
  ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, ∀ t : ℝ, 0 ≤ t → (flowOf Z t x ∈ s ↔ x ∈ s)

/-- For an expanding dilation field, cylindricality means that sufficiently far out
membership depends only on the ray. In particular this applies to the radial Liouville
field with `c = 1 / 2`. -/
theorem isCylindricalAtInfinity_dilation_iff {c : ℝ} (hc : 0 < c) {s : Set E} :
    IsCylindricalAtInfinity (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) s ↔
      ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, ∀ r : ℝ, 1 ≤ r → (r • x ∈ s ↔ x ∈ s) := by
  constructor
  · rintro ⟨K, hK, h⟩
    refine ⟨K, hK, fun x hx r hr ↦ ?_⟩
    have ht := h x hx (Real.log r / c) (div_nonneg (Real.log_nonneg hr) hc.le)
    rwa [flowOf_dilation, mul_div_cancel₀ _ hc.ne', Real.exp_log (zero_lt_one.trans_le hr)] at ht
  · rintro ⟨K, hK, h⟩
    refine ⟨K, hK, fun x hx t ht ↦ ?_⟩
    rw [flowOf_dilation]
    exact h x hx _ (Real.one_le_exp (mul_nonneg hc.le ht))

/-- Parallel slices of a product with noncompact first factor are cylindrical under
a nonstationary dilation exactly when they pass through zero. For `E = F = ℝ` and
`c = 1 / 2` this excludes the affine line `y = 1` in the symplectic plane. -/
theorem isCylindricalAtInfinity_dilation_snd_iff [NoncompactSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ} (hc : c ≠ 0) (b : F) :
    IsCylindricalAtInfinity (I := 𝓘(ℝ, E × F)) (fun x : E × F ↦ c • x)
      {x | x.2 = b} ↔ b = 0 := by
  constructor
  · rintro ⟨K, hK, h⟩
    by_contra hb
    apply (hK.image continuous_fst).ne_univ
    refine eq_univ_of_forall fun x ↦ ⟨(x, b), ?_, rfl⟩
    by_contra hx
    have he := (h (x, b) hx 1 zero_le_one).2 rfl
    rw [flowOf_dilation, mul_one] at he
    change Real.exp c • b = b at he
    have h1 : Real.exp c = 1 := smul_left_injective ℝ hb (he.trans (one_smul ℝ b).symm)
    exact hc (Real.exp_injective (h1.trans Real.exp_zero.symm))
  · rintro rfl
    refine ⟨∅, isCompact_empty, fun x _ t _ ↦ ?_⟩
    simp [flowOf_dilation, Real.exp_ne_zero]

end TauCeti
