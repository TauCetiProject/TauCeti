/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.DiscreteFoelner
public import TauCeti.GroupTheory.Amenable.FreeGroup
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Foelner
public import TauCeti.RepresentationTheory.Continuous.SpectralGap

/-!
# Almost invariant vectors of the discrete regular representation

For a group `G`, the counting-measure regular representation on `ℓ²(G)` has almost invariant
vectors exactly when `G` has Følner sets, that is, exactly when `G` is amenable as a discrete
group. One direction, from Følner sets to normalized indicator vectors, is
`MeasureTheory.Measure.hasAlmostInvariantVectors_count_leftRegular`. The converse proved here
passes through Reiter's condition: an almost invariant unit vector `ξ ∈ ℓ²(G)` gives the
probability density `|ξ|²`, and

```text
∑_x | |ξ (g⁻¹ x)|² - |ξ x|² | ≤ 2 ‖λ g ξ - ξ‖₂
```

by the Cauchy–Schwarz inequality. Truncating `|ξ|²` to a finite set carrying almost all of its
mass gives a finitely supported almost invariant density, and its superlevel sets contain Følner
sets (`TauCeti.exists_finset_card_smul_symmDiff_lt_of_sum_tsum_lt`).

For an infinite group the regular representation has no nonzero invariant vector, so it has
spectral gap exactly when the group has no Følner sets. In particular the regular representation
of every nonamenable discrete group, such as a free group on at least two generators, has spectral
gap.

## Main statements

* `MeasureTheory.Measure.hasFoelnerSets_of_hasAlmostInvariantVectors_count_leftRegular`: almost
  invariant vectors in `ℓ²(G)` give Følner sets.
* `MeasureTheory.Measure.hasAlmostInvariantVectors_count_leftRegular_iff` and
  `MeasureTheory.Measure.amenable_iff_hasAlmostInvariantVectors_count_leftRegular`: the regular
  representation has almost invariant vectors exactly when `G` has Følner sets, exactly when `G`
  is amenable.
* `MeasureTheory.Measure.hasSpectralGap_count_leftRegular_iff`: for infinite `G`, spectral gap of
  the regular representation is equivalent to the absence of Følner sets.
* `MeasureTheory.Measure.hasSpectralGap_count_leftRegular_of_not_amenable` and
  `MeasureTheory.Measure.hasSpectralGap_count_leftRegular_freeGroup`: the regular representation of
  a nonamenable discrete group, and of a free group on at least two generators, has spectral gap.

## References

* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Theorem G.3.2 and the proof of
  Proposition G.5.2.
* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, Definition 15.1.1 and
  Remark 15.1.2.
-/

public section

open Finset
open scoped ENNReal Pointwise symmDiff

namespace MeasureTheory.Measure

variable {G 𝕜 : Type*}

/-- If a finite set `S` carries all but `η` of the mass of a summable nonnegative function `q` of
total mass one, then the tail of `q` off `S` has mass less than `η` on every finite set. -/
private theorem sum_indicator_compl_lt {q : G → ℝ} (hq0 : 0 ≤ q) (hq : HasSum q 1) {S : Finset G}
    {η : ℝ} (hS : 1 - η < ∑ x ∈ S, q x) (T : Finset G) :
    ∑ x ∈ T, (↑S : Set G)ᶜ.indicator q x < η := by
  classical
  have hle := sum_le_hasSum (T.filter (· ∉ S) ∪ S) (fun x _ ↦ hq0 x) hq
  rw [sum_union (disjoint_left.2 fun x hx ↦ (mem_filter.1 hx).2)] at hle
  have hT : ∑ x ∈ T, (↑S : Set G)ᶜ.indicator q x = ∑ x ∈ T.filter (· ∉ S), q x := by
    rw [sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]
  linarith

variable [MeasurableSpace G] [RCLike 𝕜]

/-- On any finite set, the squared moduli of two vectors of norm at most one in `ℓ²(G)` differ in
`ℓ¹` by at most twice the distance of the vectors. -/
private theorem sum_abs_norm_sq_sub_norm_sq_le {u v : Lp 𝕜 2 (count : Measure G)}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (T : Finset G) :
    ∑ x ∈ T, |‖u x‖ ^ 2 - ‖v x‖ ^ 2| ≤ 2 * ‖u - v‖ := by
  have hsub (x : G) : (u - v) x = u x - v x := ae_count_iff.mp (Lp.coeFn_sub u v) x
  have hsq (w : Lp 𝕜 2 (count : Measure G)) : ∑ x ∈ T, ‖w x‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    sum_le_hasSum T (fun _ _ ↦ by positivity) (L2.hasSum_norm_sq_apply w)
  have hsum : ∑ x ∈ T, (‖u x‖ + ‖v x‖) ^ 2 ≤ 2 ^ 2 := by
    calc ∑ x ∈ T, (‖u x‖ + ‖v x‖) ^ 2
        ≤ ∑ x ∈ T, (2 * ‖u x‖ ^ 2 + 2 * ‖v x‖ ^ 2) :=
          sum_le_sum fun x _ ↦ by nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)]
      _ = 2 * ∑ x ∈ T, ‖u x‖ ^ 2 + 2 * ∑ x ∈ T, ‖v x‖ ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 2 ^ 2 := by nlinarith [hsq u, hsq v, norm_nonneg u, norm_nonneg v]
  calc ∑ x ∈ T, |‖u x‖ ^ 2 - ‖v x‖ ^ 2|
      ≤ ∑ x ∈ T, ‖(u - v) x‖ * (‖u x‖ + ‖v x‖) := by
        gcongr with x
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), hsub, mul_comm]
        gcongr
        exact abs_norm_sub_norm_le _ _
    _ ≤ √(∑ x ∈ T, ‖(u - v) x‖ ^ 2) * √(∑ x ∈ T, (‖u x‖ + ‖v x‖) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ ‖u - v‖ * 2 := by
        gcongr
        · exact (Real.sqrt_le_sqrt (hsq _)).trans_eq (Real.sqrt_sq (norm_nonneg _))
        · exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq zero_le_two)
    _ = 2 * ‖u - v‖ := mul_comm _ _

variable [Group G] [MeasurableMul G]

/-- Truncating the density `|f|²` of a unit vector `f ∈ ℓ²(G)` to a finite set `S` carrying all
but `η` of its mass gives a function moved in `ℓ¹` by left translation by `g` by at most
`2 ‖λ g f - f‖ + 2η`. -/
private theorem tsum_abs_indicator_sub_le {f : Lp 𝕜 2 (count : Measure G)} (hf : ‖f‖ = 1)
    {S : Finset G} {η : ℝ} (hS : 1 - η < ∑ x ∈ S, ‖f x‖ ^ 2) (g : G) :
    ∑' x, |(↑S : Set G).indicator (‖f ·‖ ^ 2) (g⁻¹ • x) - (↑S : Set G).indicator (‖f ·‖ ^ 2) x|
      ≤ 2 * ‖(count : Measure G).leftRegular 𝕜 𝕜 2 g f - f‖ + 2 * η := by
  classical
  set q : G → ℝ := (‖f ·‖ ^ 2)
  have hq : HasSum q 1 := by simpa [q, hf] using L2.hasSum_norm_sq_apply f
  have hr := sum_indicator_compl_lt (fun x ↦ by positivity) hq hS
  have hr0 (x : G) : 0 ≤ (↑S : Set G)ᶜ.indicator q x := Set.indicator_nonneg (by simp [q]) x
  have hpr (x : G) : (↑S : Set G).indicator q x = q x - (↑S : Set G)ᶜ.indicator q x := by
    rw [eq_sub_iff_add_eq, Set.indicator_self_add_compl_apply]
  -- Off `T = S ∪ gS` both terms vanish.
  let T := S ∪ S.image (g * ·)
  rw [tsum_eq_sum (s := T) fun x hx ↦ ?_]; swap
  · have hxS : x ∉ S := fun h ↦ hx (mem_union_left _ h)
    have hgxS : g⁻¹ * x ∉ S := fun h ↦
      hx (mem_union_right _ (mem_image.2 ⟨g⁻¹ * x, h, mul_inv_cancel_left g x⟩))
    simp [hxS, hgxS]
  have hdisp : ∑ x ∈ T, |q (g⁻¹ * x) - q x| ≤
      2 * ‖(count : Measure G).leftRegular 𝕜 𝕜 2 g f - f‖ := by
    have hlam (x : G) : (count : Measure G).leftRegular 𝕜 𝕜 2 g f x = f (g⁻¹ * x) :=
      ae_count_iff.mp (coeFn_leftRegular (𝕜 := 𝕜) count 2 g f) x
    have := sum_abs_norm_sq_sub_norm_sq_le (u := (count : Measure G).leftRegular 𝕜 𝕜 2 g f)
      (v := f) (by simp [hf]) hf.le T
    simp only [hlam] at this
    exact this
  have hshift : ∑ x ∈ T, (↑S : Set G)ᶜ.indicator q (g⁻¹ * x) < η := by
    rw [← Finset.sum_image (f := (↑S : Set G)ᶜ.indicator q) (g := fun x ↦ g⁻¹ * x)
      fun x _ y _ hxy ↦ mul_left_cancel hxy]
    exact hr _
  calc ∑ x ∈ T, |(↑S : Set G).indicator q (g⁻¹ • x) - (↑S : Set G).indicator q x|
      ≤ ∑ x ∈ T, (|q (g⁻¹ * x) - q x| + (↑S : Set G)ᶜ.indicator q (g⁻¹ * x) +
          (↑S : Set G)ᶜ.indicator q x) := by
        gcongr with x
        rw [smul_eq_mul, hpr, hpr]
        exact abs_le.2 ⟨by linarith [neg_abs_le (q (g⁻¹ * x) - q x), hr0 (g⁻¹ * x), hr0 x],
          by linarith [le_abs_self (q (g⁻¹ * x) - q x), hr0 (g⁻¹ * x), hr0 x]⟩
    _ ≤ _ := by
        rw [sum_add_distrib, sum_add_distrib]
        linarith [hr T]

/-- **Almost invariant vectors in `ℓ²(G)` give Følner sets.** If the counting-measure regular
representation of `G` has almost invariant vectors, then `G` has Følner sets. This is the
discrete converse of the `P₂` criterion; no countability of `G` and no measurability of singletons
is needed. -/
theorem hasFoelnerSets_of_hasAlmostInvariantVectors_count_leftRegular
    (h : ((count : Measure G).leftRegular 𝕜 𝕜 2).HasAlmostInvariantVectors) :
    TauCeti.HasFoelnerSets G := by
  classical
  refine TauCeti.hasFoelnerSets_iff.2 fun K ε hε ↦ ?_
  set δ : ℝ := ε / (8 * (#K + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  have hη : 0 < min δ (1 / 2) := by positivity
  obtain ⟨f, hf, hfK⟩ := (ContRepresentation.hasAlmostInvariantVectors_def _).1 h K δ hδ
  have hq : HasSum (‖f ·‖ ^ 2) 1 := by simpa [hf] using L2.hasSum_norm_sq_apply f
  -- A finite set `S` carries all but `min δ (1 / 2)` of the mass of `|f|²`.
  obtain ⟨S, hS⟩ : ∃ S : Finset G, 1 - min δ (1 / 2) < ∑ x ∈ S, ‖f x‖ ^ 2 :=
    (hq.eventually (Ioi_mem_nhds (by linarith))).exists
  set p := (↑S : Set G).indicator (‖f ·‖ ^ 2)
  have hpS : ∑' x, p x = ∑ x ∈ S, ‖f x‖ ^ 2 := by
    rw [tsum_eq_sum (s := S) fun x hx ↦ by simp [p, hx]]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [p, hx]
  refine TauCeti.exists_finset_card_smul_symmDiff_lt_of_sum_tsum_lt (p := p)
    (Set.indicator_nonneg fun _ _ ↦ by positivity) (S.finite_toSet.subset
      Set.support_indicator_subset) ?_
  have hmove (g : G) (hg : g ∈ K) : ∑' x, |p (g⁻¹ • x) - p x| ≤ 4 * δ := by
    linarith [tsum_abs_indicator_sub_le hf hS g, hfK g hg, min_le_left δ (1 / 2)]
  have hK : (#K : ℝ) * (4 * δ) < ε / 2 := by
    rw [hδ_def]
    field_simp
    nlinarith
  calc ∑ g ∈ K, ∑' x, |p (g⁻¹ • x) - p x|
      ≤ ∑ _g ∈ K, 4 * δ := sum_le_sum hmove
    _ = #K * (4 * δ) := by rw [sum_const, nsmul_eq_mul]
    _ < ε / 2 := hK
    _ ≤ ε * ∑' x, p x := by
        rw [hpS]
        nlinarith [min_le_right δ (1 / 2)]

/-- The counting-measure regular representation on `ℓ²(G)` has almost invariant vectors exactly
when `G` has Følner sets. -/
theorem hasAlmostInvariantVectors_count_leftRegular_iff [MeasurableSingletonClass G] :
    ((count : Measure G).leftRegular 𝕜 𝕜 2).HasAlmostInvariantVectors ↔
      TauCeti.HasFoelnerSets G :=
  ⟨hasFoelnerSets_of_hasAlmostInvariantVectors_count_leftRegular,
    hasAlmostInvariantVectors_count_leftRegular⟩

/-- **The `P₂` criterion** (Hulanicki–Reiter) for discrete groups: a discrete group is amenable
exactly when its regular representation on `ℓ²(G)` has almost invariant vectors. -/
theorem amenable_iff_hasAlmostInvariantVectors_count_leftRegular [MeasurableSingletonClass G]
    [TopologicalSpace G] [DiscreteTopology G] :
    TauCeti.Amenable G ↔ ((count : Measure G).leftRegular 𝕜 𝕜 2).HasAlmostInvariantVectors := by
  rw [hasAlmostInvariantVectors_count_leftRegular_iff, TauCeti.amenable_iff_hasFoelnerSets]

/-- For an infinite group `G`, the regular representation on `ℓ²(G)` has spectral gap exactly
when `G` has no Følner sets. Finite groups have Følner sets and spectral gap, so the
infiniteness hypothesis is needed. -/
theorem hasSpectralGap_count_leftRegular_iff [MeasurableSingletonClass G] [Infinite G] :
    ((count : Measure G).leftRegular 𝕜 𝕜 2).HasSpectralGap ↔ ¬TauCeti.HasFoelnerSets G := by
  rw [ContRepresentation.hasSpectralGap_iff_not_hasAlmostInvariantVectors_of_invariants_eq_bot
    (invariants_count_leftRegular (p := 2) ENNReal.ofNat_ne_top),
    hasAlmostInvariantVectors_count_leftRegular_iff]

/-- **Spectral gap of the regular representation of a nonamenable group.** If a discrete group is
not amenable, its regular representation on `ℓ²(G)` has spectral gap. -/
theorem hasSpectralGap_count_leftRegular_of_not_amenable [TopologicalSpace G]
    [DiscreteTopology G] (hG : ¬TauCeti.Amenable G) :
    ((count : Measure G).leftRegular 𝕜 𝕜 2).HasSpectralGap :=
  ContRepresentation.hasSpectralGap_of_not_hasAlmostInvariantVectors fun h ↦
    hG (TauCeti.Amenable.of_hasFoelnerSets
      (hasFoelnerSets_of_hasAlmostInvariantVectors_count_leftRegular h))

/-- The regular representation on `ℓ²` of a free group on at least two generators has spectral
gap. -/
theorem hasSpectralGap_count_leftRegular_freeGroup {α : Type*} [Nontrivial α]
    [MeasurableSpace (FreeGroup α)] [MeasurableMul (FreeGroup α)] :
    ((count : Measure (FreeGroup α)).leftRegular 𝕜 𝕜 2).HasSpectralGap := by
  let : TopologicalSpace (FreeGroup α) := ⊥
  have : DiscreteTopology (FreeGroup α) := ⟨rfl⟩
  exact hasSpectralGap_count_leftRegular_of_not_amenable TauCeti.not_amenable_freeGroup

end MeasureTheory.Measure
