/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Torus.Slope
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Symmetry
public import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Window
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Basic

/-!
# Torus limits are translation-invariant Gibbs measures

Let the torus sizes `n₁`, `n₂` tend to infinity, and let `μ_k` be the uniform measure
`μ^{(a,b)}_{n₁,n₂}` on the torus tilings with an attainable height change `(a, b)`, all depending
on `k`. If the masses of all cylinders under `μ_k` converge to those of a probability measure `ν`,
then `ν` is a translation-invariant lozenge Gibbs measure
(`TauCeti.mem_lozengeGibbsInvariant_of_tendsto_torusHeightMeasure`); the existence of such a `ν`
is not proved here. Every finite window fits in a
box `[c, c + n₁ − 1) × [d, d + n₂ − 1)` once the torus is large enough, and then the cylinder
identities of lozenge Gibbs measures hold for it exactly
(`TauCeti.torusHeightMeasure_cylinder_eq`), so they pass to the limit
(`TauCeti.isLozengeGibbs_of_tendsto_of_eventually`); the torus measures are translation invariant,
and so is the limit (`TauCeti.vaddInvariantMeasure_of_tendsto`).

For `(s, t)` in the closed slope triangle this applies to `μ^{s,t}_n = μ^{(⌊ns⌋,⌊nt⌋)}_{n,n}`
along any `n = φ k` tending to infinity
(`TauCeti.mem_lozengeGibbsInvariant_of_tendsto_torusMeasure`). The slope of the limit is `(s, t)`
(`TauCeti.lozengeSlope_eq_of_tendsto_torusMeasure`): the two slope coordinates are cylinder masses,
and the slopes of `μ^{s,t}_n` tend to `(s, t)`. Since cylinders are clopen, every weak limit point
(cluster point) of `(μ^{s,t}_n)_n` gives such cylinder limits along a filter, so it lies in `𝒢_inv`
and has slope `(s, t)` (`TauCeti.mem_lozengeGibbsInvariant_of_mapClusterPt_torusMeasure`). The
space of probability measures on the compact space `TriEdge → Bool` is weakly compact, so a weak
limit point exists, and the fibre of `𝒢_inv` over every `(s, t)` of the closed slope triangle is
nonempty (`TauCeti.exists_mem_lozengeGibbsInvariant_lozengeSlope_eq`); with
`TauCeti.isCompact_setOf_mem_lozengeGibbsInvariant_lozengeSlope_eq` and
`TauCeti.convex_setOf_mem_lozengeGibbsInvariant_lozengeSlope_eq` it is nonempty, compact and
convex. Ergodicity of the limit is not asserted.

## Main statements

* `TauCeti.mem_lozengeGibbsInvariant_of_tendsto_torusHeightMeasure`: a cylinder limit of the
  torus measures `μ^{(a,b)}_{n₁,n₂}` with `n₁, n₂ → ∞` is an invariant lozenge Gibbs measure.
* `TauCeti.mem_lozengeGibbsInvariant_of_tendsto_torusMeasure`,
  `TauCeti.lozengeSlope_eq_of_tendsto_torusMeasure`: a cylinder limit of `μ^{s,t}_{φ k}` with
  `φ k → ∞` is an invariant lozenge Gibbs measure of slope `(s, t)`.
* `TauCeti.mem_lozengeGibbsInvariant_of_mapClusterPt_torusMeasure`: so is every weak limit point
  of `(μ^{s,t}_n)_n`.
* `TauCeti.exists_mem_lozengeGibbsInvariant_lozengeSlope_eq`: for every `(s, t)` in the closed
  slope triangle there is an invariant lozenge Gibbs probability measure of slope `(s, t)`.

## References

* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Section 5.4.
* R. Kenyon, A. Okounkov, S. Sheffield, *Dimers and amoebae*, Ann. of Math. 163 (2006),
  Theorem 2.1 (the existence part).
-/

public section

open MeasureTheory Set Filter Topology

namespace TauCeti

/-- Once the torus sizes are large, a finite window `E` lies in a box
`[c, c + n₁ − 1) × [d, d + n₂ − 1)`, for one `c` and `d`. -/
private theorem exists_eventually_mem_box {ι : Type*} {l : Filter ι} {n₁ n₂ : ι → ℕ}
    (hn₁ : Tendsto n₁ l atTop) (hn₂ : Tendsto n₂ l atTop) (E : Finset TriEdge) :
    ∃ c d : ℤ, ∀ᶠ k in l, ∀ e ∈ E,
      c ≤ e.v.1 ∧ e.v.1 < c + n₁ k - 1 ∧ d ≤ e.v.2 ∧ e.v.2 < d + n₂ k - 1 := by
  -- A bound `R` on the coordinates of the initial vertices of the edges of `E`.
  set R : ℕ := E.sup fun e => e.v.1.natAbs + e.v.2.natAbs
  have hR : ∀ e ∈ E, e.v.1.natAbs + e.v.2.natAbs ≤ R := fun e he =>
    Finset.le_sup (f := fun e => e.v.1.natAbs + e.v.2.natAbs) he
  refine ⟨-R, -R, ?_⟩
  filter_upwards [hn₁.eventually_ge_atTop (2 * R + 2), hn₂.eventually_ge_atTop (2 * R + 2)]
    with k h₁ h₂ e he
  have := hR e he
  omega

/-- **Torus limits are invariant lozenge Gibbs measures.** If the torus sizes `n₁`, `n₂` tend to
infinity, the height changes `(a, b)` are eventually attainable, and the masses of all cylinders
under the torus measures `μ^{(a,b)}_{n₁,n₂}` converge to their masses under `ν`, then `ν` is a
translation-invariant lozenge Gibbs measure. -/
theorem mem_lozengeGibbsInvariant_of_tendsto_torusHeightMeasure {ι : Type*} {l : Filter ι}
    [l.NeBot] {n₁ n₂ a b : ι → ℕ} (hn₁ : Tendsto n₁ l atTop) (hn₂ : Tendsto n₂ l atTop)
    (hab : ∀ᶠ k in l, n₂ k * a k + n₁ k * b k ≤ n₁ k * n₂ k) {ν : Measure (TriEdge → Bool)}
    (hν : ∀ (E : Finset TriEdge) (ω : TriEdge → Bool),
      Tendsto (fun k => torusHeightMeasure (n₁ k) (n₂ k) (a k) (b k) {η | ∀ e ∈ E, η e = ω e}) l
        (𝓝 (ν {η | ∀ e ∈ E, η e = ω e}))) :
    ν ∈ lozengeGibbsInvariant := by
  have hG : IsLozengeGibbs ν := by
    refine isLozengeGibbs_of_tendsto_of_eventually ?_
      (Eventually.of_forall fun k => torusHeightMeasure_setOf_not_isTiling _ _ _ _)
      (fun F E ω ω' hω hω' hF hE => ?_) hν
    · filter_upwards [hab, hn₁.eventually_gt_atTop 0, hn₂.eventually_gt_atTop 0]
        with k hk h₁ h₂
      exact isProbabilityMeasure_torusHeightMeasure h₁ h₂ hk
    · obtain ⟨c, d, hbox⟩ := exists_eventually_mem_box hn₁ hn₂ E
      exact hbox.mono fun k hk => torusHeightMeasure_cylinder_eq hω hω' hF hE hk
  have := hG.isProbabilityMeasure
  exact mem_lozengeGibbsInvariant_iff.2 ⟨hG, vaddInvariantMeasure_of_tendsto hν⟩

/-- **Torus limits of slope `(s, t)` are invariant lozenge Gibbs measures.** For `(s, t)` in the
closed slope triangle, a `φ` tending to infinity along a filter `l`, and a measure `ν` whose
cylinder masses are the limits along `l` of those of `μ^{s,t}_{φ k}`, `ν` is a
translation-invariant lozenge Gibbs measure. -/
theorem mem_lozengeGibbsInvariant_of_tendsto_torusMeasure {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1) {ι : Type*} {l : Filter ι} [l.NeBot] {φ : ι → ℕ} (hφ : Tendsto φ l atTop)
    {ν : Measure (TriEdge → Bool)} (hν : ∀ (E : Finset TriEdge) (ω : TriEdge → Bool),
      Tendsto (fun k => torusMeasure (φ k) s t {η | ∀ e ∈ E, η e = ω e}) l
        (𝓝 (ν {η | ∀ e ∈ E, η e = ω e}))) :
    ν ∈ lozengeGibbsInvariant := by
  simp_rw [torusMeasure_def] at hν
  exact mem_lozengeGibbsInvariant_of_tendsto_torusHeightMeasure hφ hφ
    (Eventually.of_forall fun k =>
      mul_natFloor_add_mul_natFloor_le_mul_self_of_add_le_one (φ k) hs ht hst) hν

/-- **Torus limits of slope `(s, t)` have slope `(s, t)`.** For `(s, t)` in the closed slope
triangle, a `φ` tending to infinity along a filter `l`, and a measure `ν` whose cylinder masses are
the limits along `l` of those of `μ^{s,t}_{φ k}`, the slope of `ν` is `(s, t)`. -/
theorem lozengeSlope_eq_of_tendsto_torusMeasure {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1) {ι : Type*} {l : Filter ι} [l.NeBot] {φ : ι → ℕ} (hφ : Tendsto φ l atTop)
    {ν : Measure (TriEdge → Bool)} (hν : ∀ (E : Finset TriEdge) (ω : TriEdge → Bool),
      Tendsto (fun k => torusMeasure (φ k) s t {η | ∀ e ∈ E, η e = ω e}) l
        (𝓝 (ν {η | ∀ e ∈ E, η e = ω e}))) :
    lozengeSlope ν = (s, t) := by
  have := (mem_lozengeGibbsInvariant_iff.1
    (mem_lozengeGibbsInvariant_of_tendsto_torusMeasure hs ht hst hφ hν)).1.isProbabilityMeasure
  -- The slope coordinates are the masses of the cylinders on a single edge.
  have hedge : ∀ k : Fin 3, Tendsto (fun n => lozengeEdgeDensity (torusMeasure (φ n) s t) k)
      l (𝓝 (lozengeEdgeDensity ν k)) := fun k => by
    have hcyl : {ω : TriEdge → Bool | ω ⟨0, k⟩ = true} =
        {η | ∀ e ∈ ({⟨0, k⟩} : Finset TriEdge), η e = (fun _ => true) e} := by
      simp
    simp only [lozengeEdgeDensity_def, measureReal_def, hcyl]
    exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp (hν _ _)
  have hslope : Tendsto (fun n => lozengeSlope (torusMeasure (φ n) s t)) l
      (𝓝 (lozengeSlope ν)) :=
    (Prod.tendsto_iff _ _).2 ⟨by simpa using hedge 0, by simpa using hedge 1⟩
  exact tendsto_nhds_unique hslope ((tendsto_lozengeSlope_torusMeasure hs ht hst).comp hφ)

/-! ### Weak limit points -/

/-- **Weak limit points of torus measures are invariant Gibbs measures of slope `(s, t)`.** For
`(s, t)` in the closed slope triangle, let `μ_n` be probability measures equal to `μ^{s,t}_n` for
all large `n`. Every weak limit point `ν` of `(μ_n)_n` is a translation-invariant lozenge Gibbs
measure of slope `(s, t)`: along the filter of large `n` with `μ_n` near `ν`, the masses of the
clopen cylinders converge. -/
theorem mem_lozengeGibbsInvariant_of_mapClusterPt_torusMeasure {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t ≤ 1) {μ : ℕ → ProbabilityMeasure (TriEdge → Bool)}
    (hμ : ∀ᶠ n in atTop, (μ n : Measure (TriEdge → Bool)) = torusMeasure n s t)
    {ν : ProbabilityMeasure (TriEdge → Bool)} (hν : MapClusterPt ν atTop μ) :
    (ν : Measure (TriEdge → Bool)) ∈ lozengeGibbsInvariant ∧
      lozengeSlope (ν : Measure (TriEdge → Bool)) = (s, t) := by
  set l : Filter ℕ := atTop ⊓ comap μ (𝓝 ν)
  have hl : l.NeBot := by
    refine inf_neBot_iff.2 fun A hA B hB => ?_
    obtain ⟨V, hV, hVB⟩ := mem_comap.1 hB
    obtain ⟨n, hnV, hnA⟩ := ((mapClusterPt_iff_frequently.1 hν) V hV).and_eventually hA |>.exists
    exact ⟨n, hnA, hVB hnV⟩
  have hT : Tendsto μ l (𝓝 ν) := tendsto_iff_comap.2 inf_le_right
  have hφ : Tendsto (fun n : ℕ => n) l atTop := tendsto_id.mono_left inf_le_left
  have hcyl : ∀ (E : Finset TriEdge) (ω : TriEdge → Bool),
      Tendsto (fun n => torusMeasure n s t {η | ∀ e ∈ E, η e = ω e}) l
        (𝓝 ((ν : Measure (TriEdge → Bool)) {η | ∀ e ∈ E, η e = ω e})) := fun E ω => by
    have hE : IsClopen {η : TriEdge → Bool | ∀ e ∈ E, η e = ω e} := by
      simp only [ofPred_forall]
      exact isClopen_biInter_finset fun e _ =>
        (isClopen_discrete {ω e}).preimage (continuous_apply e)
    refine (((ProbabilityMeasure.continuous_measure_of_isClopen hE).tendsto ν).comp
      hT).congr' ?_
    filter_upwards [hμ.filter_mono inf_le_left] with n hn
    simp [hn]
  exact ⟨mem_lozengeGibbsInvariant_of_tendsto_torusMeasure hs ht hst hφ hcyl,
    lozengeSlope_eq_of_tendsto_torusMeasure hs ht hst hφ hcyl⟩

/-- **The slope fibres of `𝒢_inv` are nonempty.** For every `(s, t)` in the closed slope triangle
there is a translation-invariant lozenge Gibbs probability measure of slope `(s, t)`: a weak limit
point of the torus measures `μ^{s,t}_n`, which exists because the space of probability measures on
`TriEdge → Bool` is weakly compact. -/
theorem exists_mem_lozengeGibbsInvariant_lozengeSlope_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1) :
    ∃ ν : ProbabilityMeasure (TriEdge → Bool),
      (ν : Measure (TriEdge → Bool)) ∈ lozengeGibbsInvariant ∧
        lozengeSlope (ν : Measure (TriEdge → Bool)) = (s, t) := by
  let μ : ℕ → ProbabilityMeasure (TriEdge → Bool) := fun n =>
    ⟨torusMeasure (max n 1) s t, isProbabilityMeasure_torusMeasure (by omega) hs ht hst⟩
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (map μ atTop)
  refine ⟨ν, mem_lozengeGibbsInvariant_of_mapClusterPt_torusMeasure hs ht hst ?_ hν⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [μ, max_eq_left hn]

end TauCeti
