/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Topology.Compactness.Compact

/-!
# Round subdiscs of the open unit disc

A round disc `B(c, r)` with `‖c‖ + r ≤ 1` lies in `𝔻`, and the affine map `z ↦ c + r z` parametrizes
it by `𝔻` (`TauCeti.Complex.UnitDisc.subdisc`), with inverse `w ↦ (w - c) / r`
(`TauCeti.Complex.UnitDisc.coe_subdisc_sub_div`); read in `ℂ` it is the restriction of the affine
homeomorphism `affineHomeomorph` of `ℂ` (`TauCeti.Complex.UnitDisc.coe_comp_subdisc`), hence an open
embedding (`TauCeti.Complex.UnitDisc.isOpenEmbedding_coe_comp_subdisc`), and so an open embedding of
`𝔻` into itself (`TauCeti.Complex.UnitDisc.isOpenEmbedding_subdisc`). These maps compose like affine
maps (`TauCeti.Complex.UnitDisc.subdisc_comp_subdisc`). If a compact subset `K` of `𝔻` meets no
point of the circle `‖z - c‖ = r`, then the points of `𝔻` that `subdisc c r` sends into `K` form a
compact set (`TauCeti.Complex.UnitDisc.isCompact_subdisc_preimage`): they are the rescaled points of
`K` inside the disc, and the points of `K` in `B(c, r)` are its points at distance at most `r` from
`c`, a compact set. This is what makes the restriction of a disc map to a round subdisc again a map
with compact preimage of a closed set, as in the theory of positive cohomology assignments. In
particular, if finitely many pairwise disjoint round discs contain a compact set, its preimage under
each of their subdisc maps is compact
(`TauCeti.Complex.UnitDisc.isCompact_subdisc_preimage_of_subset_iUnion`). Likewise, for a map `f`
on a disc of any radius `R` in `ℂ`, the rescaled disc `z ↦ f (R z)` has compact preimage of a closed
set which `f` meets only at parameters `‖z‖ ≤ ρ < R`
(`TauCeti.Complex.UnitDisc.isCompact_preimage_of_forall_norm_le`). Concentric discs
correspond under `subdisc c r` to discs about `0`: `subdisc c r` sends `w` into `B(c, r t)` exactly
when `‖w‖ < t` (`TauCeti.Complex.UnitDisc.coe_subdisc_mem_ball_mul_iff`).

Points of a finite subset of `𝔻` can be isolated in pairwise disjoint round discs inside `𝔻`, on
which a function continuous at these points varies arbitrarily little
(`Complex.UnitDisc.exists_isolating_radius`), and a point isolated among the points of any
property is isolated by a round disc (`Complex.UnitDisc.exists_pos_forall_eq_of_eventually_nhdsNE`).
A continuous map into `𝔻` with values in `B(c, r)` factors through `subdisc c r`
(`TauCeti.Complex.UnitDisc.exists_subdisc_comp_eq`).
-/

public section

noncomputable section

open Metric Set Topology
open scoped Complex.UnitDisc

namespace Complex.UnitDisc

/-- If `‖c‖ + r ≤ 1` and `r > 0`, then `c + r z` lies in the open unit disc for every `z ∈ 𝔻`. -/
theorem norm_add_mul_lt_one {c : ℂ} {r : ℝ} (hc : ‖c‖ + r ≤ 1) (hr : 0 < r) (z : 𝔻) :
    ‖c + r * (z : ℂ)‖ < 1 := by
  calc ‖c + r * (z : ℂ)‖ ≤ ‖c‖ + r * ‖(z : ℂ)‖ := by
        simpa [norm_mul, Complex.norm_real, abs_of_pos hr] using norm_add_le c (r * (z : ℂ))
    _ < ‖c‖ + r * 1 := by gcongr; exact z.norm_lt_one
    _ ≤ 1 := by linarith

/-- Every point `z` of the unit disc is the centre of round discs `B(z, r) ⊆ 𝔻` of every small
enough radius: for `ε > 0` there is such a radius `0 < r < ε`. -/
theorem exists_pos_lt_and_norm_add_le_one (z : 𝔻) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r < ε ∧ ‖(z : ℂ)‖ + r ≤ 1 := by
  have hz := z.norm_lt_one
  refine ⟨min (ε / 2) (1 - ‖(z : ℂ)‖), lt_min (by positivity) (by linarith),
    (min_le_left _ _).trans_lt (by linarith), ?_⟩
  linarith [min_le_right (ε / 2) (1 - ‖(z : ℂ)‖)]

/-- A function continuous at a point `z` of the disc is uniformly close to its value at `z` on a
round disc about `z`. -/
theorem exists_pos_forall_dist_lt {F : Type*} [PseudoMetricSpace F] {g : 𝔻 → F} {z : 𝔻}
    (hg : ContinuousAt g z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ x : 𝔻, (x : ℂ) ∈ ball (z : ℂ) ρ → dist (g x) (g z) < δ := by
  have hmem := hg (ball_mem_nhds (g z) hδ)
  rw [isEmbedding_coe.isInducing.nhds_eq_comap, Filter.mem_map, Filter.mem_comap] at hmem
  obtain ⟨t, ht, hts⟩ := hmem
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 ht
  exact ⟨ρ, hρ, fun x hx ↦ hts (hball hx)⟩

/-- A point `z` of the disc near which no other point satisfies `p` is isolated among the points
satisfying `p` by a round disc about `z`. -/
theorem exists_pos_forall_eq_of_eventually_nhdsNE {p : 𝔻 → Prop} {z : 𝔻}
    (h : ∀ᶠ v in 𝓝[≠] z, ¬p v) : ∃ R > 0, ∀ v, p v → (v : ℂ) ∈ ball (z : ℂ) R → v = z := by
  rw [eventually_nhdsWithin_iff, isEmbedding_coe.isInducing.nhds_eq_comap,
    Filter.eventually_comap] at h
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨R, hR, fun v hv hvb ↦ by_contra fun hne ↦ hball (mem_ball.1 hvb) v rfl hne hv⟩

/-- **Isolating radii.** Around the points of a finite set `s₀ ⊆ 𝔻` there are round discs
`B(z, r z) ⊆ 𝔻`, pairwise disjoint and isolating each point of `s₀` even at twice the radius, on
which a function continuous at the points of `s₀` varies by less than a given `δ > 0`. -/
theorem exists_isolating_radius {F : Type*} [PseudoMetricSpace F] (s₀ : Finset 𝔻)
    {g : 𝔻 → F} (hg : ∀ z ∈ s₀, ContinuousAt g z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : 𝔻 → ℝ, (∀ z, 0 < r z) ∧ (∀ z : 𝔻, ‖(z : ℂ)‖ + r z ≤ 1) ∧
      (∀ z w : 𝔻, w ∈ s₀ → (w : ℂ) ∈ ball (z : ℂ) (2 * r z) → w = z) ∧
      (∀ z ∈ s₀, ∀ x : 𝔻, (x : ℂ) ∈ ball (z : ℂ) (r z) → dist (g x) (g z) < δ) ∧
      ∀ x : 𝔻, ∀ z ∈ s₀, ∀ z' ∈ s₀, (x : ℂ) ∈ ball (z : ℂ) (r z) →
        (x : ℂ) ∈ ball (z' : ℂ) (r z') → z = z' := by
  have hrad : ∀ z : 𝔻, ∃ r > 0, ‖(z : ℂ)‖ + r ≤ 1 ∧
      (∀ w ∈ s₀, (w : ℂ) ∈ ball (z : ℂ) (2 * r) → w = z) ∧
      (z ∈ s₀ → ∀ x : 𝔻, (x : ℂ) ∈ ball (z : ℂ) r → dist (g x) (g z) < δ) := by
    intro z
    obtain ⟨R, hR, hisoR⟩ := z.exists_pos_forall_mem_ball_eq s₀
    obtain ⟨ρ, hρ, hgρ⟩ : ∃ ρ > 0, z ∈ s₀ →
        ∀ x : 𝔻, (x : ℂ) ∈ ball (z : ℂ) ρ → dist (g x) (g z) < δ := by
      by_cases hz : z ∈ s₀
      · obtain ⟨ρ, hρ, h⟩ := exists_pos_forall_dist_lt (hg z hz) hδ
        exact ⟨ρ, hρ, fun _ ↦ h⟩
      · exact ⟨1, one_pos, fun h ↦ (hz h).elim⟩
    obtain ⟨r, hr, hrlt, hc⟩ := exists_pos_lt_and_norm_add_le_one z (lt_min (half_pos hR) hρ)
    refine ⟨r, hr, hc, fun w hw hwb ↦ hisoR w hw (ball_subset_ball ?_ hwb), fun hz x hx ↦
      hgρ hz x (ball_subset_ball ?_ hx)⟩
    · linarith [min_le_left (R / 2) ρ]
    · linarith [min_le_right (R / 2) ρ]
  choose r hr hc hiso hgr using hrad
  refine ⟨r, hr, hc, fun z ↦ hiso z, hgr, fun x z hz z' hz' hxz hxz' ↦ ?_⟩
  -- Two points of `s₀` are at least twice either radius apart, so their discs are disjoint.
  by_contra hne
  have h1 : 2 * r z ≤ dist (z' : ℂ) z := not_lt.1 fun h ↦ hne (hiso z z' hz' h).symm
  have h2 : 2 * r z' ≤ dist (z : ℂ) z' := not_lt.1 fun h ↦ hne (hiso z' z hz h)
  have := dist_triangle (z : ℂ) x z'
  rw [mem_ball] at hxz hxz'
  rw [dist_comm] at hxz
  linarith [dist_comm (z : ℂ) z']

end Complex.UnitDisc

open Complex.UnitDisc

namespace TauCeti.Complex.UnitDisc

/-- The **round subdisc map** `z ↦ c + r z`, parametrizing the disc `B(c, r)` of `ℂ` by the open
unit disc. It is defined when `B(c, r)` lies in the unit disc, that is when `‖c‖ + r ≤ 1`, and
`r > 0`. -/
def subdisc (c : ℂ) (r : ℝ) (hc : ‖c‖ + r ≤ 1) (hr : 0 < r) : C(𝔻, 𝔻) where
  toFun z := mk (c + r * z) (norm_add_mul_lt_one hc hr z)
  continuous_toFun := by
    refine (isEmbedding_coe.continuous_iff).2 ?_
    exact continuous_const.add (continuous_const.mul continuous_coe)

variable {c c' : ℂ} {r r' : ℝ} {hc : ‖c‖ + r ≤ 1} {hr : 0 < r}

@[simp]
theorem coe_subdisc_apply (z : 𝔻) : (subdisc c r hc hr z : ℂ) = c + r * z :=
  (rfl)

/-- The round subdisc map of the disc `B(z, r)` about a point `z` of `𝔻` sends the centre `0` to
`z`. -/
@[simp]
theorem subdisc_zero {z : 𝔻} {hc : ‖(z : ℂ)‖ + r ≤ 1} : subdisc (z : ℂ) r hc hr 0 = z :=
  coe_injective (by simp)

/-- The round subdisc map `subdisc c r`, read in `ℂ`, is the restriction to `𝔻` of the affine
homeomorphism `w ↦ r w + c` of `ℂ` (`affineHomeomorph`). -/
theorem coe_comp_subdisc :
    ((↑) : 𝔻 → ℂ) ∘ subdisc c r hc hr =
      affineHomeomorph (r : ℂ) c (Complex.ofReal_ne_zero.2 hr.ne') ∘ (↑) := by
  ext z
  simp [add_comm]

/-- The round subdisc map `subdisc c r`, read in `ℂ`, is an open embedding: it is the restriction
to `𝔻` of the affine homeomorphism `w ↦ c + r w` of `ℂ`. -/
theorem isOpenEmbedding_coe_comp_subdisc :
    IsOpenEmbedding (((↑) : 𝔻 → ℂ) ∘ subdisc c r hc hr) := by
  rw [coe_comp_subdisc]
  exact (affineHomeomorph _ _ _).isOpenEmbedding.comp isOpenEmbedding_coe

/-- The round subdisc map `subdisc c r` is an open embedding of the unit disc into itself. -/
theorem isOpenEmbedding_subdisc : IsOpenEmbedding (subdisc c r hc hr) :=
  (IsOpenEmbedding.of_comp_iff _ isOpenEmbedding_coe).1 isOpenEmbedding_coe_comp_subdisc

/-- A point of the unit disc lies in the image of `subdisc c r` exactly when it lies in the disc
`B(c, r)`. -/
theorem mem_range_subdisc {w : 𝔻} : w ∈ range (subdisc c r hc hr) ↔ (w : ℂ) ∈ ball c r := by
  constructor
  · rintro ⟨z, rfl⟩
    simpa [dist_eq_norm, abs_of_pos hr] using mul_lt_mul_of_pos_left z.norm_lt_one hr
  · intro hw
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have hz : ‖((w : ℂ) - c) / r‖ < 1 := by
      simpa [abs_of_pos hr, div_lt_one hr, ← dist_eq_norm] using hw
    refine ⟨mk _ hz, coe_injective ?_⟩
    simp [mul_div_cancel₀ _ hr0]

/-- The images of the round subdisc maps of two disjoint discs are disjoint. -/
theorem disjoint_range_subdisc {hc' : ‖c'‖ + r' ≤ 1} {hr' : 0 < r'}
    (h : Disjoint (ball c r) (ball c' r')) :
    Disjoint (range (subdisc c r hc hr)) (range (subdisc c' r' hc' hr')) :=
  Set.disjoint_left.2 fun _ hz hz' ↦
    Set.disjoint_left.1 h (mem_range_subdisc.1 hz) (mem_range_subdisc.1 hz')

/-- The round subdisc map `subdisc c r` is inverted by `w ↦ (w - c) / r`. -/
theorem coe_subdisc_sub_div (z : 𝔻) : ((subdisc c r hc hr z : ℂ) - c) / r = z := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  simp [mul_div_cancel_left₀ _ hr0]

/-- **Factorization through a round subdisc.** A continuous map into `𝔻` with values in the disc
`B(c, r)` factors through the round subdisc map `z ↦ c + r z`, by `x ↦ (f x - c) / r`. -/
theorem exists_subdisc_comp_eq {X : Type*} [TopologicalSpace X] (f : C(X, 𝔻))
    (hf : ∀ x, (f x : ℂ) ∈ ball c r) : ∃ φ : C(X, 𝔻), (subdisc c r hc hr).comp φ = f := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hnorm (x : X) : ‖((f x : ℂ) - c) / r‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr, ← dist_eq_norm]
    exact hf x
  refine ⟨⟨fun x ↦ mk (((f x : ℂ) - c) / r) (hnorm x), (isEmbedding_coe.continuous_iff).2 ?_⟩,
    ContinuousMap.ext fun x ↦ coe_injective ?_⟩
  · simp only [Function.comp_def, coe_mk]
    fun_prop
  · simp only [ContinuousMap.comp_apply, coe_subdisc_apply, ContinuousMap.coe_mk, coe_mk]
    field_simp
    ring

/-- The round subdisc map `subdisc c r` is injective. -/
theorem subdisc_injective : Function.Injective (subdisc c r hc hr) :=
  isOpenEmbedding_coe_comp_subdisc.injective.of_comp

/-- Round subdisc maps compose like the affine maps they are:
`subdisc c r ∘ subdisc c' r' = subdisc (c + r c') (r r')`. -/
theorem subdisc_comp_subdisc {hc' : ‖c'‖ + r' ≤ 1} {hr' : 0 < r'}
    (h : ‖c + r * c'‖ + r * r' ≤ 1) :
    (subdisc c r hc hr).comp (subdisc c' r' hc' hr') =
      subdisc (c + r * c') (r * r') h (mul_pos hr hr') := by
  ext z
  simp only [ContinuousMap.comp_apply, coe_subdisc_apply, Complex.ofReal_mul]
  ring

/-- The image in `ℂ` of the points of `𝔻` sent by `subdisc c r` into a set `K ⊆ 𝔻` is the rescaled
part of `K` inside `B(c, r)`. -/
theorem image_coe_subdisc_preimage (K : Set 𝔻) :
    (↑) '' (subdisc c r hc hr ⁻¹' K) =
      (fun w : ℂ ↦ (w - c) / r) '' ((↑) '' K ∩ ball c r) := by
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨subdisc c r hc hr z, ⟨⟨_, hz, rfl⟩, mem_range_subdisc.1 ⟨z, rfl⟩⟩,
      coe_subdisc_sub_div z⟩
  · rintro ⟨w, ⟨⟨w, hw, rfl⟩, hwb⟩, rfl⟩
    obtain ⟨z, rfl⟩ := (mem_range_subdisc (hc := hc) (hr := hr)).2 hwb
    exact ⟨z, hw, (coe_subdisc_sub_div z).symm⟩

/-- If a compact set `K` of the unit disc has no point on the circle `‖z - c‖ = r`, then the
points of `𝔻` that `subdisc c r` sends into `K` form a compact set. -/
theorem isCompact_subdisc_preimage {K : Set 𝔻} (hK : IsCompact K)
    (hKs : ∀ z ∈ K, ‖(z : ℂ) - c‖ ≠ r) : IsCompact (subdisc c r hc hr ⁻¹' K) := by
  rw [isEmbedding_coe.isCompact_iff, image_coe_subdisc_preimage]
  have hKb : (↑) '' K ∩ ball c r = (↑) '' K ∩ closedBall c r := by
    refine Subset.antisymm (inter_subset_inter_right _ ball_subset_closedBall) ?_
    rintro _ ⟨⟨z, hz, rfl⟩, hzb⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hzb
    exact mem_ball_iff_norm.2 (lt_of_le_of_ne hzb (hKs z hz))
  rw [hKb]
  exact ((hK.image continuous_coe).inter_right isClosed_closedBall).image
    ((continuous_id.sub continuous_const).div_const _)

/-- The round subdisc map `subdisc c r` sends `w` into the concentric disc of radius `r t` exactly
when `‖w‖ < t`. -/
theorem coe_subdisc_mem_ball_mul_iff (w : 𝔻) (t : ℝ) :
    (subdisc c r hc hr w : ℂ) ∈ ball c (r * t) ↔ ‖(w : ℂ)‖ < t := by
  rw [coe_subdisc_apply]
  simp [dist_eq_norm, abs_of_pos hr, mul_lt_mul_iff_right₀ hr]

/-- If finitely many pairwise disjoint round discs `B(cⱼ, rⱼ) ⊆ 𝔻` contain a compact set `K ⊆ 𝔻`,
then the points of `𝔻` that each `subdisc cⱼ rⱼ` sends into `K` form a compact set: they are the
preimage of the part of `K` in `B(cᵢ, rᵢ)`, which is compact
(`IsCompact.preimage_of_subset_iUnion_range`). -/
theorem isCompact_subdisc_preimage_of_subset_iUnion {ι : Type*} {c : ι → ℂ} {r : ι → ℝ}
    (hc : ∀ i, ‖c i‖ + r i ≤ 1) (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j))) {K : Set 𝔻}
    (hK : IsCompact K) (hKc : ∀ z ∈ K, ∃ j, (z : ℂ) ∈ ball (c j) (r j)) (i : ι) :
    IsCompact (subdisc (c i) (r i) (hc i) (hr i) ⁻¹' K) :=
  hK.preimage_of_subset_iUnion_range (fun _ ↦ isOpenEmbedding_subdisc)
    (fun _ _ hij ↦ (disjoint_range_subdisc (hdisj hij)).mono inter_subset_right inter_subset_right)
    (fun z hz ↦ mem_iUnion.2 ((hKc z hz).imp fun _ ↦ mem_range_subdisc.2)) i

/-- If `f` maps points of the closed disc of radius `R` into the closed set `Z` only when they have
norm at most `ρ < R`, then the rescaled disc `z ↦ f (R z)` has compact preimage of `Z`. -/
theorem isCompact_preimage_of_forall_norm_le {Y : Type*} [TopologicalSpace Y] {Z : Set Y}
    (hZ : IsClosed Z) {f : ℂ → Y} {R ρ : ℝ} (hR : 0 < R) (hρ : ρ < R)
    (h : ∀ z ∈ closedBall (0 : ℂ) R, f z ∈ Z → ‖z‖ ≤ ρ) {σ : C(𝔻, Y)}
    (hσ : ∀ z : 𝔻, σ z = f (R * z)) : IsCompact (σ ⁻¹' Z) := by
  refine (isCompact_setOf_norm_le ((div_lt_one hR).2 hρ)).of_isClosed_subset
    (hZ.preimage σ.continuous) fun z hz ↦ (le_div_iff₀' hR).2 ?_
  have hz' := h _ (mul_coe_mem_closedBall (Complex.norm_of_nonneg hR.le).le z) (hσ z ▸ hz)
  rwa [norm_mul, Complex.norm_of_nonneg hR.le] at hz'

end TauCeti.Complex.UnitDisc
