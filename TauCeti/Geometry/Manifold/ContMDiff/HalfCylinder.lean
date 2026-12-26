/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation

/-!
# Extending maps on a half-cylinder or a band to the whole cylinder

The ends of punctured domains, read in end coordinates, are maps `u : ℝ × ℝ → M` into a manifold
that are only `C^n` on a half-cylinder `s > a`, while many results about cylinders ask for maps that
are `C^n` on the whole cylinder. Reparametrizing `s` by the smooth lower truncation
(`TauCeti.smoothLowerTruncation`), which takes values in `(a, ∞)` and is the identity beyond a level
`m`, gives a map `u(θ(s), t)` that is `C^n` on the whole cylinder and agrees with `u` for `s > m`.
Two maps which agree beyond `m` have the same germ there, so the extension sees every local
quantity of `u` beyond `m`.

The necks of punctured domains, read in neck coordinates, are maps that are only `C^n` on a band
`a < s < b`. Truncating `s` smoothly from below at `a` and then from above at `b`, by two smooth
lower truncations, gives a reparametrization with values in `(a, b)` which is the identity on any
band `[m, m']` with `a < m` and `m' < b`, and so an extension to the whole cylinder which agrees
with `u` there.

## Main results

* `TauCeti.exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod`: a `C^n` map on the half-cylinder
  `s > a`, of period one in `t`, agrees beyond any level `m > a` with a `C^n` map on the whole
  cylinder of period one in `t`.
* `TauCeti.exists_contMDiff_periodic_eq_of_contMDiffOn_Ioo_prod`: a `C^n` map on the band
  `a < s < b`, of period one in `t` there, agrees on every band `[m, m']` with `a < m` and `m' < b`
  with a `C^n` map on the whole cylinder of period one in `t`.
* `TauCeti.eventuallyEq_nhds_of_forall_lt_fst`, `TauCeti.eventuallyEq_nhds_of_forall_mem_Ioo_fst`:
  two maps which agree beyond the level `m`, or on the band `m < s < m'`, have the same germ at
  every point there.
* `TauCeti.eventually_eventuallyEq_comp_add_of_forall_mem_Ioo`: if two sequences of maps agree on
  bands `a < s < bₖ`, their translates by heights moving away from both ends of the bands
  eventually have the same germ near every point, and
  `TauCeti.eventually_forall_mem_eventuallyEq_comp_add_of_forall_mem_Ioo`: at all the points of a
  compact set at once.
-/

public section

open Filter Set Topology
open scoped Manifold

namespace TauCeti

/-- A `C^n` map on the half-cylinder `s > a`, of period one in `t`, agrees beyond any level `m > a`
with a `C^n` map on the whole cylinder of period one in `t`: reparametrize `s` by the smooth lower
truncation, which takes values in `(a, ∞)` and is the identity beyond `m`. -/
theorem exists_contMDiff_periodic_eq_of_contMDiffOn_Ioi_prod {E G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
    [TopologicalSpace M] [ChartedSpace G M]
    {n : ℕ∞} {u : ℝ × ℝ → M} {a m : ℝ} (ham : a < m)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u (Ioi a ×ˢ univ))
    (hper : ∀ s t, u (s, t + 1) = u (s, t)) :
    ∃ u' : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u' ∧
      (∀ s t, u' (s, t + 1) = u' (s, t)) ∧ ∀ z : ℝ × ℝ, m < z.1 → u' z = u z := by
  obtain ⟨m₁, ham₁, hm⟩ := exists_between ham
  refine ⟨fun z ↦ u (smoothLowerTruncation m₁ m z.1, z.2),
    hu.comp_contMDiff
      (((contDiff_smoothLowerTruncation m₁ m).comp contDiff_fst).prodMk contDiff_snd).contMDiff
      fun z ↦ ⟨ham₁.trans_le (le_smoothLowerTruncation hm.le _), mem_univ _⟩,
    fun s t ↦ hper _ t, fun z hz ↦ ?_⟩
  simp only [smoothLowerTruncation_of_right_le hm hz.le]

/-- Two maps which agree beyond the level `m` have the same germ at every point beyond `m`. -/
theorem eventuallyEq_nhds_of_forall_lt_fst {X : Type*} {u u' : ℝ × ℝ → X} {m : ℝ}
    (h : ∀ z : ℝ × ℝ, m < z.1 → u' z = u z) {z : ℝ × ℝ} (hz : m < z.1) : u' =ᶠ[𝓝 z] u :=
  eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hz) h

/-- A `C^n` map on the band `a < s < b`, of period one in `t` there, agrees on the band
`m ≤ s ≤ m'`, for any levels `a < m` and `m' < b`, with a `C^n` map on the whole cylinder of period
one in `t`: reparametrize `s` by a smooth map with values in `(a, b)` which is the identity on
`[m, m']`. -/
theorem exists_contMDiff_periodic_eq_of_contMDiffOn_Ioo_prod {E G M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
    [TopologicalSpace M] [ChartedSpace G M]
    {n : ℕ∞} {u : ℝ × ℝ → M} {a b m m' : ℝ} (ham : a < m) (hmb : m' < b)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u (Ioo a b ×ˢ univ))
    (hper : ∀ s ∈ Ioo a b, ∀ t, u (s, t + 1) = u (s, t)) :
    ∃ u' : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u' ∧
      (∀ s t, u' (s, t + 1) = u' (s, t)) ∧ ∀ z : ℝ × ℝ, z.1 ∈ Icc m m' → u' z = u z := by
  rcases le_or_gt b a with hba | hab
  · -- The band `[m, m']` is empty: any constant map will do.
    refine ⟨fun _ ↦ u 0, contMDiff_const, fun _ _ ↦ rfl, fun z hz ↦ absurd hz.1 ?_⟩
    exact not_le.2 (hz.2.trans_lt (hmb.trans_le (hba.trans ham.le)))
  -- `θ(s) = -T_{-b₁, -m'}(-T_{a₁, m}(s))`, for the smooth lower truncations `T` at `a₁ ∈ (a, m)`
  -- and at `-b₁`, `b₁ ∈ (max m' a, b)`: the second truncates from above.
  obtain ⟨a₁, ha₁, ha₁m⟩ := exists_between ham
  obtain ⟨b₁, hb₁, hb₁b⟩ := exists_between (max_lt hmb hab)
  have hm'b₁ : m' < b₁ := (le_max_left _ _).trans_lt hb₁
  set θ : ℝ → ℝ := fun s ↦ -smoothLowerTruncation (-b₁) (-m') (-smoothLowerTruncation a₁ m s)
  have hθ : ContDiff ℝ n θ :=
    ((contDiff_smoothLowerTruncation _ _).comp (contDiff_smoothLowerTruncation a₁ m).neg).neg
  have hθmem (s : ℝ) : θ s ∈ Ioo a b := by
    -- The inner truncation is at least `a₁`, and the outer one lies between `-b₁` and its
    -- argument.
    have h₁ := le_smoothLowerTruncation ha₁m.le s
    have h₂ := le_smoothLowerTruncation (neg_le_neg hm'b₁.le) (-smoothLowerTruncation a₁ m s)
    have h₃ := smoothLowerTruncation_mem_uIcc (-b₁) (-m') (-smoothLowerTruncation a₁ m s)
    rw [mem_uIcc] at h₃
    refine ⟨?_, by linarith⟩
    rcases h₃ with h₃ | h₃ <;> linarith [h₃.1, h₃.2, le_max_right m' a]
  refine ⟨fun z ↦ u (θ z.1, z.2),
    hu.comp_contMDiff ((hθ.comp contDiff_fst).prodMk contDiff_snd).contMDiff
      fun z ↦ ⟨hθmem z.1, mem_univ _⟩,
    fun s t ↦ hper _ (hθmem s) t, fun z hz ↦ ?_⟩
  simp only [θ, smoothLowerTruncation_of_right_le ha₁m hz.1,
    smoothLowerTruncation_of_right_le (neg_lt_neg hm'b₁) (neg_le_neg hz.2), neg_neg]

/-- Two maps which agree on the band `m < s < m'` have the same germ at every point of it. -/
theorem eventuallyEq_nhds_of_forall_mem_Ioo_fst {X : Type*} {u u' : ℝ × ℝ → X} {m m' : ℝ}
    (h : ∀ z : ℝ × ℝ, z.1 ∈ Ioo m m' → u' z = u z) {z : ℝ × ℝ} (hz : z.1 ∈ Ioo m m') :
    u' =ᶠ[𝓝 z] u :=
  eventuallyEq_of_mem ((isOpen_Ioo.preimage continuous_fst).mem_nhds hz) h

/-- If `u'ₖ` agrees with `uₖ` on the bands `a < s < bₖ`, and the heights `Rₖ` move away from both
ends of the bands, `Rₖ → ∞` and `bₖ - Rₖ → ∞`, then near every point the translates of `u'ₖ` and of
`uₖ` by `(Rₖ, 0)` eventually have the same germ. -/
theorem eventually_eventuallyEq_comp_add_of_forall_mem_Ioo {X : Type*} {u u' : ℕ → ℝ × ℝ → X}
    {a : ℝ} {b R : ℕ → ℝ} (h : ∀ k (z : ℝ × ℝ), z.1 ∈ Ioo a (b k) → u' k z = u k z)
    (hR : Tendsto R atTop atTop) (hbR : Tendsto (fun k ↦ b k - R k) atTop atTop)
    (x : ℝ × ℝ) :
    ∀ᶠ p : ℕ × (ℝ × ℝ) in atTop ×ˢ 𝓝 x,
      (fun w ↦ u' p.1 (w + (R p.1, 0))) =ᶠ[𝓝 p.2] fun w ↦ u p.1 (w + (R p.1, 0)) := by
  have hx : ∀ᶠ y : ℝ × ℝ in 𝓝 x, y.1 ∈ Ioo (x.1 - 1) (x.1 + 1) :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨sub_one_lt _, lt_add_one _⟩
  filter_upwards [((hR.eventually (eventually_gt_atTop (a - x.1 + 1))).and
    (hbR.eventually (eventually_gt_atTop (x.1 + 1)))).prod_mk hx] with p hp
  -- Near `p.2` the translated points stay in the band.
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hp.2] with w hw
  refine h _ _ ⟨?_, ?_⟩ <;> simp only [Prod.fst_add] <;> linarith [hw.1, hw.2, hp.1.1, hp.1.2]

/-- If `u'ₖ` agrees with `uₖ` on the bands `a < s < bₖ`, and the heights `Rₖ` move away from both
ends of the bands, `Rₖ → ∞` and `bₖ - Rₖ → ∞`, then for every compact set `K` the translates of
`u'ₖ` and of `uₖ` by `(Rₖ, 0)` eventually have the same germ at every point of `K`. -/
theorem eventually_forall_mem_eventuallyEq_comp_add_of_forall_mem_Ioo {X : Type*}
    {u u' : ℕ → ℝ × ℝ → X} {a : ℝ} {b R : ℕ → ℝ}
    (h : ∀ k (z : ℝ × ℝ), z.1 ∈ Ioo a (b k) → u' k z = u k z)
    (hR : Tendsto R atTop atTop) (hbR : Tendsto (fun k ↦ b k - R k) atTop atTop)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∀ᶠ k in atTop, ∀ y ∈ K,
      (fun w ↦ u' k (w + (R k, 0))) =ᶠ[𝓝 y] fun w ↦ u k (w + (R k, 0)) := by
  -- Near the compact set `K`, uniformly, by the germs near each of its points.
  have hK' : ∀ᶠ p : ℕ × (ℝ × ℝ) in atTop ×ˢ 𝓝ˢ K,
      (fun w ↦ u' p.1 (w + (R p.1, 0))) =ᶠ[𝓝 p.2] fun w ↦ u p.1 (w + (R p.1, 0)) :=
    hK.mem_prod_nhdsSet_of_forall fun y _ ↦
      eventually_eventuallyEq_comp_add_of_forall_mem_Ioo h hR hbR y
  exact hK'.curry.mono fun _ h ↦ h.self_of_nhdsSet

end TauCeti
