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
all dilations by factors at least one.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on
  Liouville sectors*, Section 2.2.
-/

public section

open Filter Set
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Manifold

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A subset is **cylindrical at infinity** for a field `Z` if, outside one compact set,
membership is invariant under the forward flow. The intended field is a complete Liouville
field. Using an equivalence also controls trajectories starting outside the subset. -/
def IsCylindricalAtInfinity (Z : (x : M) → TangentSpace I x) (s : Set M) : Prop :=
  ∀ᶠ x in cocompact M, ∀ t : ℝ, 0 ≤ t → (flowOf Z t x ∈ s ↔ x ∈ s)

variable {Z : (x : M) → TangentSpace I x} {s u : Set M}

/-- Cylindricality in terms of eventual invariance, uniformly in forward time. -/
theorem isCylindricalAtInfinity_def :
    IsCylindricalAtInfinity Z s ↔
      ∀ᶠ x in cocompact M, ∀ t : ℝ, 0 ≤ t → (flowOf Z t x ∈ s ↔ x ∈ s) :=
  Iff.rfl

/-- A single exceptional compact set suffices for every forward time. -/
theorem isCylindricalAtInfinity_iff_exists_isCompact :
    IsCylindricalAtInfinity Z s ↔
      ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, ∀ t : ℝ, 0 ≤ t → (flowOf Z t x ∈ s ↔ x ∈ s) :=
  hasBasis_cocompact.eventually_iff

/-- Global invariance of membership implies cylindricality at infinity. -/
theorem IsCylindricalAtInfinity.of_forall
    (h : ∀ x, ∀ t : ℝ, 0 ≤ t → (flowOf Z t x ∈ s ↔ x ∈ s)) :
    IsCylindricalAtInfinity Z s :=
  Eventually.of_forall h

/-- The complement of a cylindrical set is cylindrical. -/
theorem IsCylindricalAtInfinity.compl (hs : IsCylindricalAtInfinity Z s) :
    IsCylindricalAtInfinity Z sᶜ :=
  (isCylindricalAtInfinity_def.mp hs).mono fun _ hx t ht ↦ (hx t ht).not

/-- The intersection of two cylindrical sets is cylindrical. -/
theorem IsCylindricalAtInfinity.inter (hs : IsCylindricalAtInfinity Z s)
    (hu : IsCylindricalAtInfinity Z u) : IsCylindricalAtInfinity Z (s ∩ u) := by
  rw [isCylindricalAtInfinity_def] at *
  filter_upwards [hs, hu] with x hx hy t ht using and_congr (hx t ht) (hy t ht)

/-- The union of two cylindrical sets is cylindrical. -/
theorem IsCylindricalAtInfinity.union (hs : IsCylindricalAtInfinity Z s)
    (hu : IsCylindricalAtInfinity Z u) : IsCylindricalAtInfinity Z (s ∪ u) := by
  rw [isCylindricalAtInfinity_def] at *
  filter_upwards [hs, hu] with x hx hy t ht using or_congr (hx t ht) (hy t ht)

end Manifold

/-- For an expanding dilation field, cylindricality means that sufficiently far out
membership depends only on the ray. In particular this applies to the radial Liouville
field with `c = 1 / 2`. -/
theorem isCylindricalAtInfinity_dilation_iff {c : ℝ} (hc : 0 < c) {s : Set E} :
    IsCylindricalAtInfinity (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) s ↔
      ∀ᶠ x in cocompact E, ∀ r : ℝ, 1 ≤ r → (r • x ∈ s ↔ x ∈ s) := by
  apply eventually_congr
  filter_upwards with x
  constructor
  · intro h r hr
    have ht := h (Real.log r / c) (div_nonneg (Real.log_nonneg hr) hc.le)
    rwa [flowOf_dilation, mul_div_cancel₀ _ hc.ne', Real.exp_log (zero_lt_one.trans_le hr)] at ht
  · intro h t ht
    rw [flowOf_dilation]
    exact h _ (Real.one_le_exp (mul_nonneg hc.le ht))

end TauCeti
