/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.GroupTheory.Coset.Pullback

/-!
# Uniform integral bounds for translated level conditions

Under a left invariant measure the preimages of translates of a subgroup are either empty or
have the measure of the pulled-back subgroup. In an unfolded period on a product of real and
finite adelic groups, the finite condition thus contributes at most one copy of the smaller
level's volume, even for a nonidentity summand. A majorant depending only on the real variable
can be integrated separately.

This is the finite-volume step in the estimate of nonidentity terms in
`New.Exchange.norm_poincare_period_sub_le` in [grh-lean, `DeepLevelPoincarePeriod.lean`][period].

[period]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean
-/

public section

open scoped Pointwise ENNReal
open Set

namespace MeasureTheory

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableMul G]

/-- A nonempty pullback of a translated subgroup has the same left invariant measure as the
pullback of the subgroup itself. -/
theorem Measure.measure_setOf_mul_mem_subgroup (ν : Measure G) [ν.IsMulLeftInvariant]
    (φ : G →* H) (K : Subgroup H) {a : H} {g : G} (hg : a * φ g ∈ K) :
    ν {x | a * φ x ∈ K} = ν (K.comap φ : Set G) := by
  have hcoset : g • (K.comap φ : Set G) = (fun x ↦ g⁻¹ * x) ⁻¹' (K.comap φ : Set G) :=
    Set.ext (fun _ ↦ mem_leftCoset_iff g)
  rw [φ.setOf_mul_mem_subgroup_eq_smul_comap K hg, hcoset, measure_preimage_mul]

/-- The nonnegative integral over a translated level condition in the second coordinate is
bounded by the finite measure of the pulled-back level times the integral of a majorant in the
first coordinate. The bound is uniform in the translate and requires no measurability of the
integrand or majorant. -/
theorem Measure.lintegral_indicator_mul_preimage_subgroup_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ν : Measure G) [ν.IsMulLeftInvariant]
    (φ : G →* H) (K : Subgroup H) (hK : ν (K.comap φ : Set G) ≠ ⊤) (a : H)
    {f : X × G → ℝ≥0∞} {B : X → ℝ≥0∞}
    (h : ∀ p : X × G, a * φ p.2 ∈ K → f p ≤ B p.1) :
    (∫⁻ p, {q : X × G | a * φ q.2 ∈ K}.indicator f p ∂(μ.prod ν)) ≤
      (∫⁻ r, B r ∂μ) * ν (K.comap φ : Set G) := by
  classical
  let S : Set G := {x | a * φ x ∈ K}
  by_cases hn : S.Nonempty
  · obtain ⟨g, hg⟩ := hn
    calc
      _ ≤ ∫⁻ r, ∫⁻ x, {q : X × G | a * φ q.2 ∈ K}.indicator f (r, x) ∂ν ∂μ :=
        lintegral_prod_le _
      _ ≤ ∫⁻ r, B r * ν S ∂μ := by
        apply lintegral_mono
        intro r
        refine (lintegral_mono (g := S.indicator fun _ ↦ B r) ?_).trans
          (lintegral_indicator_const_le S (B r))
        intro x
        by_cases hx : x ∈ S
        · have hp : (r, x) ∈ {q : X × G | a * φ q.2 ∈ K} := hx
          simpa only [indicator_of_mem hp, indicator_of_mem hx] using h (r, x) hx
        · have hp : (r, x) ∉ {q : X × G | a * φ q.2 ∈ K} := hx
          simp only [indicator_of_notMem hp, indicator_of_notMem hx, le_refl]
      _ = _ := by
        have hν : ν S = ν (K.comap φ : Set G) := ν.measure_setOf_mul_mem_subgroup φ K hg
        rw [hν, lintegral_mul_const' _ _ hK]
  · have hEmpty : {q : X × G | a * φ q.2 ∈ K} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun q hq ↦ hn ⟨q.2, hq⟩
    simp [hEmpty]

end MeasureTheory
