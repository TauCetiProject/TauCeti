/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.Dynamics.TopologicalEntropy.DynamicalDistance
public import TauCeti.Dynamics.TopologicalEntropy.Flow
import Mathlib.Dynamics.TopologicalEntropy.Subset
import TauCeti.Dynamics.Entropy.FlowOrbitSegment

/-!
# The dynamical distance of a flow

For a flow `g` on a pseudometric space and a real horizon `t`, the *dynamical distance*
`Flow.dynamicalDistance g t x y` is the supremum of the distances `dist (g s x) (g s y)` over
`0 ≤ s ≤ t`. At the horizon `0` it is `dist`. For `t ≥ 0` the supremum is attained, so its open
balls of positive radius and its closed balls of nonnegative radius are the Bowen balls of
`Flow.flowBowenEntourage`.

The points whose orbit stays within `ε` of that of `x` at all real times form the *two-sided Bowen
ball* `Flow.twoSidedBowenBall g x ε`. It is closed, and compact in a proper space. On a compact
space, a two-sided Bowen ball inside a compact orbit segment has topological entropy `0` under every
time-`t` map.

## Main definitions

* `Flow.dynamicalDistance g t`: the dynamical distance over the times `[0, t]`.
* `Flow.dynamicalPseudoMetricSpace g t`: on a compact space, the dynamical distance over the horizon
  `|t|` as a pseudometric with the original uniformity.
* `Flow.twoSidedBowenBall g x ε`: the points `ε`-close to `x` along `g` at all real times.

## Main results

* `Flow.exists_dynamicalDistance_eq`: the supremum is attained.
* `Flow.dynamicalDistance_lt_iff`, `Flow.dynamicalDistance_le_iff`: comparison with a radius.
* `Flow.continuous_dynamicalDistance`: for each horizon, the dynamical distance is
  continuous in the pair of points.
* `Flow.dynamicalDistance_add`: the cocycle formula at a sum of horizons.
* `Flow.dynamicalDistance_natCast_mul_lt`: closeness for the dynamical distance of the time-`t` map
  over `n ≥ 1` steps gives closeness for the flow over the time `n * t`.
* `Flow.uniformity_eq_iInf_dynamicalDistance`: on a compact space, the dynamical distance over a
  horizon `t ≥ 0` generates the uniformity.
* `Flow.mem_twoSidedBowenBall_iff_dynamicalDistance_le`,
  `Flow.mem_twoSidedBowenBall_iff_forall_int`: two-sided Bowen balls by dynamical distances.
* `Flow.coverEntropy_twoSidedBowenBall_eq_zero`: a two-sided Bowen ball inside a compact orbit
  segment carries no entropy.
* `Flow.exists_forall_exists_mem_dist_lt_of_twoSidedBowenBall_subset`: finite time windows for
  two-sided Bowen balls on a compact space.
* `Flow.exists_apply_mem_of_dynamicalDistance_le`: finite-window image inclusion for close orbits.

## References

* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), §2.1, (2.1)–(2.2), for the dynamical distance and
  its Bowen balls, and §2.5, (2.12), for the two-sided Bowen balls.
-/

public section

open Filter Function Set
open scoped Uniformity

namespace Flow

variable {X : Type*} [PseudoMetricSpace X] (g : Flow ℝ X) {s t ε : ℝ} {x y : X}

/-- The *dynamical distance* of a flow `g` over the horizon `t`: the supremum of
`dist (g s x) (g s y)` over `0 ≤ s ≤ t`. At a negative horizon it is zero. -/
noncomputable def dynamicalDistance (t : ℝ) (x y : X) : ℝ :=
  sSup ((fun s ↦ dist (g s x) (g s y)) '' Icc 0 t)

/-- The dynamical distance of a flow as a supremum over the times `[0, t]`. -/
theorem dynamicalDistance_def (t : ℝ) (x y : X) :
    g.dynamicalDistance t x y = sSup ((fun s ↦ dist (g s x) (g s y)) '' Icc 0 t) := by
  rfl

/-- The distance between two orbits is a continuous function of time. -/
private theorem continuous_dist_apply (x y : X) : Continuous fun s ↦ dist (g s x) (g s y) :=
  (g.continuous continuous_id continuous_const).dist (g.continuous continuous_id continuous_const)

/-- The dynamical distance is zero at a negative horizon. -/
theorem dynamicalDistance_of_neg (ht : t < 0) (x y : X) : g.dynamicalDistance t x y = 0 := by
  rw [dynamicalDistance_def, Icc_eq_empty ht.not_ge, image_empty, Real.sSup_empty]

/-- The dynamical distance is nonnegative. -/
theorem dynamicalDistance_nonneg (t : ℝ) (x y : X) : 0 ≤ g.dynamicalDistance t x y := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨s, -, rfl⟩
  exact dist_nonneg

/-- At every time of the window the orbits are at most the dynamical distance apart. -/
theorem dist_apply_le_dynamicalDistance (hs : s ∈ Icc 0 t) (x y : X) :
    dist (g s x) (g s y) ≤ g.dynamicalDistance t x y :=
  le_csSup (isCompact_Icc.image (g.continuous_dist_apply x y)).bddAbove (mem_image_of_mem _ hs)

/-- The supremum defining the dynamical distance at a horizon `t ≥ 0` is attained. -/
theorem exists_dynamicalDistance_eq (ht : 0 ≤ t) (x y : X) :
    ∃ s ∈ Icc 0 t, g.dynamicalDistance t x y = dist (g s x) (g s y) := by
  obtain ⟨s, hs, h⟩ := (isCompact_Icc.image (g.continuous_dist_apply x y)).sSup_mem
    ((nonempty_Icc.2 ht).image _)
  exact ⟨s, hs, h.symm⟩

/-- The dynamical distance is at most a radius `ε ≥ 0` iff the orbits are `ε`-close at every time
of the window. -/
theorem dynamicalDistance_le_iff (hε : 0 ≤ ε) :
    g.dynamicalDistance t x y ≤ ε ↔ ∀ s ∈ Icc 0 t, dist (g s x) (g s y) ≤ ε :=
  ⟨fun h _ hs ↦ (g.dist_apply_le_dynamicalDistance hs x y).trans h,
    fun h ↦ Real.sSup_le (forall_mem_image.2 h) hε⟩

/-- The dynamical distance is less than a radius `ε > 0` iff the orbits are less than `ε` apart at
every time of the window. -/
theorem dynamicalDistance_lt_iff (hε : 0 < ε) :
    g.dynamicalDistance t x y < ε ↔ ∀ s ∈ Icc 0 t, dist (g s x) (g s y) < ε := by
  refine ⟨fun h _ hs ↦ (g.dist_apply_le_dynamicalDistance hs x y).trans_lt h, fun h ↦ ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · rwa [g.dynamicalDistance_of_neg ht]
  · obtain ⟨s, hs, hst⟩ := g.exists_dynamicalDistance_eq ht x y
    exact hst ▸ h s hs

/-- The dynamical distance over the horizon `0` is the original distance. -/
@[simp]
theorem dynamicalDistance_zero (x y : X) : g.dynamicalDistance 0 x y = dist x y := by
  simp [dynamicalDistance_def]

/-- The dynamical distance from a point to itself is zero. -/
@[simp]
theorem dynamicalDistance_self (t : ℝ) (x : X) : g.dynamicalDistance t x x = 0 :=
  ((g.dynamicalDistance_le_iff le_rfl).2 fun _ _ ↦ (dist_self _).le).antisymm
    (g.dynamicalDistance_nonneg t x x)

/-- The dynamical distance is symmetric. -/
theorem dynamicalDistance_comm (t : ℝ) (x y : X) :
    g.dynamicalDistance t x y = g.dynamicalDistance t y x := by
  simp only [dynamicalDistance_def, dist_comm]

/-- The dynamical distance satisfies the triangle inequality. -/
theorem dynamicalDistance_triangle (t : ℝ) (x y z : X) :
    g.dynamicalDistance t x z ≤ g.dynamicalDistance t x y + g.dynamicalDistance t y z :=
  (g.dynamicalDistance_le_iff (add_nonneg (g.dynamicalDistance_nonneg t x y)
    (g.dynamicalDistance_nonneg t y z))).2 fun s hs ↦
      (dist_triangle _ (g s y) _).trans (add_le_add (g.dist_apply_le_dynamicalDistance hs x y)
        (g.dist_apply_le_dynamicalDistance hs y z))

/-- The dynamical distance increases with the horizon. -/
theorem dynamicalDistance_monotone (x y : X) : Monotone fun t ↦ g.dynamicalDistance t x y :=
  fun _ _ hst ↦ (g.dynamicalDistance_le_iff (g.dynamicalDistance_nonneg _ x y)).2 fun _ hs ↦
    g.dist_apply_le_dynamicalDistance ⟨hs.1, hs.2.trans hst⟩ x y

/-- The dynamical distance over a horizon `t ≥ 0` is at least the original distance. -/
theorem dist_le_dynamicalDistance (ht : 0 ≤ t) (x y : X) :
    dist x y ≤ g.dynamicalDistance t x y := by
  simpa using g.dynamicalDistance_monotone x y ht

/-- For each horizon the dynamical distance is a continuous function of the two points. -/
theorem continuous_dynamicalDistance (t : ℝ) :
    Continuous fun p : X × X ↦ g.dynamicalDistance t p.1 p.2 := by
  simp only [dynamicalDistance_def]
  exact isCompact_Icc.continuous_sSup (f := fun (p : X × X) s ↦ dist (g s p.1) (g s p.2))
    ((g.continuous continuous_snd (continuous_fst.comp continuous_fst)).dist
      (g.continuous continuous_snd (continuous_snd.comp continuous_fst)))

/-- The open Bowen balls of a flow of radius `ε > 0` are the open balls of its dynamical
distance. -/
theorem mem_flowBowenEntourage_iff_dynamicalDistance_lt (hε : 0 < ε) :
    (x, y) ∈ g.flowBowenEntourage {p | dist p.1 p.2 < ε} t ↔ g.dynamicalDistance t x y < ε := by
  simp only [mem_flowBowenEntourage_iff, mem_ofPred_eq, g.dynamicalDistance_lt_iff hε]

/-- The closed Bowen balls of a flow of radius `ε ≥ 0` are the closed balls of its dynamical
distance. -/
theorem mem_flowBowenEntourage_iff_dynamicalDistance_le (hε : 0 ≤ ε) :
    (x, y) ∈ g.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} t ↔ g.dynamicalDistance t x y ≤ ε := by
  simp only [mem_flowBowenEntourage_iff, mem_ofPred_eq, g.dynamicalDistance_le_iff hε]

/-- **Cocycle formula.** The dynamical distance over the horizon `s + t` is the maximum of the one
over `s` and of the one over `t` between the images under `g s`. -/
theorem dynamicalDistance_add (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : X) :
    g.dynamicalDistance (s + t) x y =
      max (g.dynamicalDistance s x y) (g.dynamicalDistance t (g s x) (g s y)) := by
  have hm := (g.dynamicalDistance_nonneg s x y).trans
    (le_max_left _ (g.dynamicalDistance t (g s x) (g s y)))
  refine le_antisymm ((g.mem_flowBowenEntourage_iff_dynamicalDistance_le hm).1
    (g.mem_flowBowenEntourage_add
      ((g.mem_flowBowenEntourage_iff_dynamicalDistance_le hm).2 (le_max_left _ _))
      ((g.mem_flowBowenEntourage_iff_dynamicalDistance_le hm).2 (le_max_right _ _))))
    (max_le (g.dynamicalDistance_monotone x y (by linarith))
      ((g.dynamicalDistance_le_iff (g.dynamicalDistance_nonneg _ x y)).2 fun u hu ↦ ?_))
  rw [← g.map_add, ← g.map_add]
  exact g.dist_apply_le_dynamicalDistance ⟨by linarith [hu.1], by linarith [hu.2]⟩ x y

/-- Changing time by a factor `a ≥ 0` changes the horizon by the same factor. -/
theorem dynamicalDistance_timeChange {a : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (x y : X) :
    (g.timeChange a).dynamicalDistance t x y = g.dynamicalDistance (a * t) x y := by
  have h : (a * ·) '' Icc 0 t = Icc 0 (a * t) := by
    rw [image_mul_left_Icc ha ht, mul_zero]
  rw [dynamicalDistance_def, dynamicalDistance_def, ← h, image_image]
  simp only [timeChange_apply]

/-- The dynamical distance of a flow by isometries is the original distance at every horizon
`t ≥ 0`. -/
theorem dynamicalDistance_of_isometry (hg : ∀ s, Isometry (g s)) (ht : 0 ≤ t) (x y : X) :
    g.dynamicalDistance t x y = dist x y := by
  obtain ⟨s, -, h⟩ := g.exists_dynamicalDistance_eq ht x y
  rw [h, (hg s).dist_eq]

/-! ### Comparison with the time-`t` map -/

/-- The dynamical distance of the time-`t` map over `n` steps is at most that of the flow over the
horizon `n * t`. -/
theorem dynamicalDistance_apply_le_dynamicalDistance_natCast_mul (ht : 0 ≤ t) (n : ℕ) (x y : X) :
    TauCeti.dynamicalDistance (g t) n x y ≤ g.dynamicalDistance (n * t) x y := by
  have hd := g.dynamicalDistance_nonneg (n * t) x y
  rw [TauCeti.dynamicalDistance_le_iff hd]
  simpa only [Dynamics.mem_dynEntourage, mem_ofPred_eq] using
    g.flowBowenEntourage_subset_dynEntourage _ ht n
      ((g.mem_flowBowenEntourage_iff_dynamicalDistance_le hd).2 le_rfl)

/-- If `δ`-close points stay less than `ε` apart during the time `[0, t]`, then two points less than
`δ` apart for the dynamical distance of the time-`t` map over `n ≥ 1` steps are less than `ε` apart
for that of the flow over the horizon `n * t`. For `n = 0` this fails, since the left-hand distance
is then `0` for all points. -/
theorem dynamicalDistance_natCast_mul_lt {δ : ℝ} {n : ℕ} (hn : 0 < n) (hε : 0 < ε)
    (h : ∀ y z, dist y z < δ → ∀ s ∈ Icc 0 t, dist (g s y) (g s z) < ε)
    (hxy : TauCeti.dynamicalDistance (g t) n x y < δ) :
    g.dynamicalDistance (n * t) x y < ε :=
  (g.mem_flowBowenEntourage_iff_dynamicalDistance_lt hε).1 <|
    g.dynEntourage_subset_flowBowenEntourage (V := {p | dist p.1 p.2 < δ}) h hn <|
      Dynamics.mem_dynEntourage.2 <| (TauCeti.dynamicalDistance_lt_iff
        ((TauCeti.dynamicalDistance_nonneg _ _ _ _).trans_lt hxy)).1 hxy

/-- On a compact space, points close for the dynamical distance of the time-`t` map over `n ≥ 1`
steps are close for that of the flow over the horizon `n * t`, uniformly in `n`. -/
theorem exists_forall_dynamicalDistance_natCast_mul_lt [CompactSpace X] (t : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ n : ℕ, 0 < n → ∀ x y, TauCeti.dynamicalDistance (g t) n x y < δ →
      g.dynamicalDistance (n * t) x y < ε := by
  obtain ⟨V, hV, hVε⟩ := g.exists_mem_uniformity_forall_mem_flow_mem_of_isCompact
    (isCompact_Icc (a := (0 : ℝ)) (b := t)) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_uniformity_dist.1 hV
  exact ⟨δ, hδ, fun n hn x y ↦ g.dynamicalDistance_natCast_mul_lt hn hε
    fun y z hyz s hs ↦ hVε y z (hδV hyz) s hs⟩

/-! ### The dynamical distance as a pseudometric -/

section Compact

variable [CompactSpace X]

/-- On a compact space, close points are close for the dynamical distance over a given horizon. -/
theorem exists_forall_dynamicalDistance_lt (t : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, dist x y < δ → g.dynamicalDistance t x y < ε := by
  obtain ⟨δ, hδ, h⟩ := g.exists_forall_dynamicalDistance_natCast_mul_lt t hε
  exact ⟨δ, hδ, fun x y hxy ↦ by simpa using h 1 one_pos x y (by simpa using hxy)⟩

/-- On a compact space, the dynamical distance over a horizon `t ≥ 0` generates the uniformity. -/
theorem uniformity_eq_iInf_dynamicalDistance (ht : 0 ≤ t) :
    𝓤 X = ⨅ ε > 0, 𝓟 {p : X × X | g.dynamicalDistance t p.1 p.2 < ε} := by
  refine le_antisymm (le_iInf₂ fun ε hε ↦ le_principal_iff.2 ?_) ?_
  · obtain ⟨δ, hδ, h⟩ := g.exists_forall_dynamicalDistance_lt t hε
    exact Metric.mem_uniformity_dist.2 ⟨δ, hδ, fun x y hxy ↦ h x y hxy⟩
  · rw [PseudoMetricSpace.uniformity_dist]
    exact iInf₂_mono fun ε _ ↦ principal_mono.2 fun p hp ↦
      (g.dist_le_dynamicalDistance ht p.1 p.2).trans_lt hp

/-- The distance `Flow.dynamicalDistance g |t|` of a flow on a compact space, as a pseudometric. Its
uniformity, and so its topology, is definitionally the original one. -/
noncomputable abbrev dynamicalPseudoMetricSpace (t : ℝ) : PseudoMetricSpace X where
  dist := g.dynamicalDistance |t|
  dist_self := g.dynamicalDistance_self |t|
  dist_comm := g.dynamicalDistance_comm |t|
  dist_triangle := g.dynamicalDistance_triangle |t|
  toUniformSpace := inferInstance
  uniformity_dist := g.uniformity_eq_iInf_dynamicalDistance (abs_nonneg t)

/-- The distance of `Flow.dynamicalPseudoMetricSpace g t` is the dynamical distance over the horizon
`|t|`. -/
theorem dist_dynamicalPseudoMetricSpace (t : ℝ) (x y : X) :
    (letI := g.dynamicalPseudoMetricSpace t; dist x y) = g.dynamicalDistance |t| x y :=
  (rfl)

end Compact

/-! ### Two-sided Bowen balls -/

/-- The *two-sided Bowen ball* of a flow: the points whose orbit stays within `ε` of the orbit of
`x` at all real times. -/
def twoSidedBowenBall (x : X) (ε : ℝ) : Set X :=
  {y | ∀ t, dist (g t x) (g t y) ≤ ε}

/-- Membership in a two-sided Bowen ball. -/
@[simp]
theorem mem_twoSidedBowenBall_iff :
    y ∈ g.twoSidedBowenBall x ε ↔ ∀ t, dist (g t x) (g t y) ≤ ε :=
  Iff.rfl

/-- The centre lies in a two-sided Bowen ball of radius `ε ≥ 0`. -/
theorem mem_twoSidedBowenBall_self (hε : 0 ≤ ε) (x : X) : x ∈ g.twoSidedBowenBall x ε := by
  simpa using hε

/-- The roles of the centre and of a point of a two-sided Bowen ball are symmetric. -/
theorem mem_twoSidedBowenBall_comm :
    y ∈ g.twoSidedBowenBall x ε ↔ x ∈ g.twoSidedBowenBall y ε := by
  simp only [mem_twoSidedBowenBall_iff, dist_comm]

/-- Two-sided Bowen balls increase with the radius. -/
theorem twoSidedBowenBall_mono (x : X) : Monotone (g.twoSidedBowenBall x) :=
  fun _ _ h _ hy t ↦ (hy t).trans h

/-- A two-sided Bowen ball lies in the closed ball with the same centre and radius. -/
theorem twoSidedBowenBall_subset_closedBall (x : X) (ε : ℝ) :
    g.twoSidedBowenBall x ε ⊆ Metric.closedBall x ε := fun y hy ↦ by
  simpa [dist_comm] using hy 0

/-- Two-sided Bowen balls are closed. -/
theorem isClosed_twoSidedBowenBall (x : X) (ε : ℝ) : IsClosed (g.twoSidedBowenBall x ε) := by
  have : g.twoSidedBowenBall x ε = ⋂ t, {y | dist (g t x) (g t y) ≤ ε} := by
    ext y
    simp
  rw [this]
  exact isClosed_iInter fun t ↦
    isClosed_le (continuous_const.dist (g.continuous_toFun t)) continuous_const

/-- In a proper space two-sided Bowen balls are compact. -/
theorem isCompact_twoSidedBowenBall [ProperSpace X] (x : X) (ε : ℝ) :
    IsCompact (g.twoSidedBowenBall x ε) :=
  (isCompact_closedBall x ε).of_isClosed_subset (g.isClosed_twoSidedBowenBall x ε)
    (g.twoSidedBowenBall_subset_closedBall x ε)

/-- On a compact space, a two-sided Bowen ball of radius `ε ≥ 0` that lies in the orbit segment
of its centre over a compact set `K` of times has topological entropy `0` under every time map. -/
theorem coverEntropy_twoSidedBowenBall_eq_zero [CompactSpace X] {K : Set ℝ} (hK : IsCompact K)
    (hε : 0 ≤ ε) (hsub : g.twoSidedBowenBall x ε ⊆ (g · x) '' K) (t : ℝ) :
    Dynamics.coverEntropy (g t) (g.twoSidedBowenBall x ε) = 0 := by
  have hx := g.mem_twoSidedBowenBall_self hε x
  refine le_antisymm ?_ (Dynamics.coverEntropy_nonneg _ ⟨x, hx⟩)
  exact (Dynamics.coverEntropy_monotone _ hsub).trans
    (g.coverEntropy_image_eq_zero hK (image_nonempty.1 ⟨x, hsub hx⟩) x t).le

/-- The flow permutes the two-sided Bowen balls of a given radius. -/
theorem apply_mem_twoSidedBowenBall_iff (s : ℝ) :
    g s y ∈ g.twoSidedBowenBall (g s x) ε ↔ y ∈ g.twoSidedBowenBall x ε := by
  simp only [mem_twoSidedBowenBall_iff, ← g.map_add]
  exact ⟨fun h t ↦ by simpa using h (t - s), fun h t ↦ h (t + s)⟩

/-- Changing time by a nonzero factor does not change two-sided Bowen balls. -/
@[simp]
theorem twoSidedBowenBall_timeChange {a : ℝ} (ha : a ≠ 0) (x : X) (ε : ℝ) :
    (g.timeChange a).twoSidedBowenBall x ε = g.twoSidedBowenBall x ε := by
  ext y
  simp only [mem_twoSidedBowenBall_iff, timeChange_apply]
  exact ⟨fun h t ↦ by simpa [mul_div_cancel₀ _ ha] using h (t / a), fun h t ↦ h (a * t)⟩

/-- Reversing time does not change two-sided Bowen balls. -/
@[simp]
theorem twoSidedBowenBall_reverse (x : X) (ε : ℝ) :
    g.reverse.twoSidedBowenBall x ε = g.twoSidedBowenBall x ε := by
  rw [g.reverse_eq_timeChange_neg_one, g.twoSidedBowenBall_timeChange (by simp)]

/-- The two-sided Bowen balls of a flow by isometries are the closed balls. -/
theorem twoSidedBowenBall_of_isometry (hg : ∀ s, Isometry (g s)) (x : X) (ε : ℝ) :
    g.twoSidedBowenBall x ε = Metric.closedBall x ε := by
  ext y
  simp [(hg _).dist_eq, dist_comm]

/-- A point lies in the two-sided Bowen ball of `x` iff, for every `t ≥ 0`, its image under
`g (-t)` lies in the closed Bowen ball of `g (-t) x` over the horizon `2 * t`. -/
theorem mem_twoSidedBowenBall_iff_dynamicalDistance_le :
    y ∈ g.twoSidedBowenBall x ε ↔
      ∀ t, 0 ≤ t → g.dynamicalDistance (2 * t) (g (-t) x) (g (-t) y) ≤ ε := by
  rcases lt_or_ge ε 0 with hε | hε
  · exact iff_of_false (fun h ↦ hε.not_ge (dist_nonneg.trans (h 0)))
      fun h ↦ hε.not_ge ((g.dynamicalDistance_nonneg _ _ _).trans (h 0 le_rfl))
  simp only [g.dynamicalDistance_le_iff hε, ← g.map_add]
  refine ⟨fun h t _ s _ ↦ h _, fun h t ↦ ?_⟩
  have := h |t| (abs_nonneg t) (t + |t|) ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  simpa using this

/-- For `t > 0`, the two-sided Bowen ball of a flow is the set of points tracking the orbit of `x`
under the time-`t` map at all integer times, for the dynamical distance over the horizon `t`. -/
theorem mem_twoSidedBowenBall_iff_forall_int (ht : 0 < t) :
    y ∈ g.twoSidedBowenBall x ε ↔
      ∀ k : ℤ, g.dynamicalDistance t (g (k * t) x) (g (k * t) y) ≤ ε := by
  rcases lt_or_ge ε 0 with hε | hε
  · exact iff_of_false (fun h ↦ hε.not_ge (dist_nonneg.trans (h 0)))
      fun h ↦ hε.not_ge ((g.dynamicalDistance_nonneg _ _ _).trans (h 0))
  simp only [g.dynamicalDistance_le_iff hε, ← g.map_add]
  refine ⟨fun h k s _ ↦ h _, fun h s ↦ ?_⟩
  have := h ⌊s / t⌋ (s - ⌊s / t⌋ * t)
    ⟨sub_nonneg.2 ((le_div_iff₀ ht).1 (Int.floor_le _)), by
      have := (div_lt_iff₀ ht).1 (Int.lt_floor_add_one (s / t))
      linarith⟩
  simpa using this

/-- If a compact set `S` of pairs is disjoint from the two-sided Bowen-ball relation at radius `ε`,
then some finite window `[-m, m]` separates every pair in `S`. -/
private theorem exists_nat_not_forall_dist_le {S : Set (X × X)} (hS : IsCompact S)
    (hdisj : ∀ p ∈ S, p.2 ∉ g.twoSidedBowenBall p.1 ε) :
    ∃ m : ℕ, ∀ p ∈ S, ¬ ∀ t ∈ Icc (-(m : ℝ)) m, dist (g t p.1) (g t p.2) ≤ ε := by
  let F (n : ℕ) : Set (X × X) := {p | ∀ t ∈ Icc (-(n : ℝ)) n, dist (g t p.1) (g t p.2) ≤ ε}
  have hF (n : ℕ) : IsClosed (F n) := by
    have : F n = ⋂ t ∈ Icc (-(n : ℝ)) n, {p : X × X | dist (g t p.1) (g t p.2) ≤ ε} := by
      ext p; simp [F]
    rw [this]
    exact isClosed_biInter fun t _ ↦
      isClosed_le (((g.continuous_toFun t).comp continuous_fst).dist
        ((g.continuous_toFun t).comp continuous_snd)) continuous_const
  have hdisj' : Disjoint S (⋂ n : ℕ, F n) := disjoint_left.2 fun p hp hmem ↦
    hdisj p hp <| g.mem_twoSidedBowenBall_iff.2 fun t ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge |t|
      exact (mem_iInter.1 hmem n) t (abs_le.1 hn)
  have hanti : Antitone F := fun m n hmn p hp t ht ↦
    hp t (Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 hmn)) (Nat.cast_le.2 hmn) ht)
  obtain ⟨m, hm⟩ := hS.elim_directed_family_closed F hF hdisj' hanti.directed_ge
  exact ⟨m, fun p hp ↦ disjoint_left.1 hm hp⟩

/-- **Finite time windows for two-sided Bowen balls.** On a compact space, if every two-sided
Bowen ball of radius `ε` lies in the orbit segment over a set of times `K`, then for every `ρ > 0`
there is `m : ℕ` such that points staying `ε`-close on `[-m, m]` differ by a time shift in `K` up
to distance `ρ`. -/
theorem exists_forall_exists_mem_dist_lt_of_twoSidedBowenBall_subset [CompactSpace X]
    {K : Set ℝ} {ε : ℝ}
    (hsub : ∀ x, g.twoSidedBowenBall x ε ⊆ (fun u ↦ g u x) '' K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℕ, ∀ x y, (∀ t ∈ Icc (-(m : ℝ)) m, dist (g t x) (g t y) ≤ ε) →
      ∃ u ∈ K, dist y (g u x) < ρ := by
  let W : Set (X × X) := ⋃ u ∈ K, {p | dist p.2 (g u p.1) < ρ}
  have hW : IsOpen W := isOpen_biUnion fun u _ ↦
    isOpen_lt (continuous_snd.dist ((g.continuous_toFun u).comp continuous_fst)) continuous_const
  obtain ⟨m, hm⟩ := g.exists_nat_not_forall_dist_le hW.isClosed_compl.isCompact
    fun p hp hball ↦ hp <| by
      obtain ⟨u, hu, heq⟩ := hsub p.1 hball
      exact mem_biUnion hu (by simpa [← heq] using hρ)
  refine ⟨m, fun x y hxy ↦ ?_⟩
  have hWmem : (x, y) ∈ W := by_contra fun hn ↦ hm (x, y) hn hxy
  simpa only [W, mem_iUnion, mem_ofPred_eq, exists_prop] using hWmem

/-- **Finite-window image inclusion for close orbits.** On a compact space, let `K` be compact and
`U` open, and suppose the two-sided Bowen ball of radius `ε` at every point of `K` lies in `U`.
Then for some `m : ℕ`, whenever `m ≤ s`, `s + m ≤ T`, and `g.dynamicalDistance T y z ≤ ε`, having
`g s z ∈ K` implies `g s y ∈ U`. -/
theorem exists_apply_mem_of_dynamicalDistance_le [CompactSpace X]
    {K U : Set X} {ε : ℝ} (hK : IsCompact K) (hU : IsOpen U)
    (hsub : ∀ x ∈ K, g.twoSidedBowenBall x ε ⊆ U) :
    ∃ m : ℕ, ∀ {s T : ℝ}, (m : ℝ) ≤ s → s + m ≤ T → ∀ y z,
      g.dynamicalDistance T y z ≤ ε → g s z ∈ K → g s y ∈ U := by
  obtain ⟨m, hm⟩ := g.exists_nat_not_forall_dist_le (hK.prod hU.isClosed_compl.isCompact)
    fun p hp hball ↦ hp.2 (hsub p.1 hp.1 hball)
  refine ⟨m, fun {s T} hs hT y z hyz hz ↦ by_contra fun hy ↦
    hm (g s z, g s y) ⟨hz, hy⟩ fun t ht ↦ ?_⟩
  have ht' : t + s ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [← g.map_add, ← g.map_add, dist_comm]
  exact (g.dist_apply_le_dynamicalDistance ht' y z).trans hyz

end Flow
