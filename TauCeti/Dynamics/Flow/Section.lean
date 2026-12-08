/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local sections of real flows: the Whitney–Bebutov theorem

Let `φ` be a continuous flow of `ℝ` on a topological space `X`. A set `S ⊆ X` is a *section of
length `ε`* for `φ` (`Flow.IsSection φ S ε`) when `ε > 0` and the *flow box map*
`(t, s) ↦ φ t s` from `Ioo (-ε) ε × S` to `X` is an open embedding. Its image, the *flow box*
`image2 φ (Ioo (-ε) ε) S`, is then an open set in which every point reaches `S` at exactly one
time of absolute value less than `ε`, and that time depends continuously on the point. Local
sections are the basic tool of the topological theory of flows: they straighten the flow near
a point that is not fixed, and on a surface they lead to the transversal arcs of the
Poincaré–Bendixson theory.

The Whitney–Bebutov theorem (`Flow.exists_isSection`) produces a section through every point `p`
that some continuous real function `u` distinguishes from another point of its orbit, on any
topological space. In a completely regular `T₀` space this is every point that is not fixed
(`Flow.exists_isSection_of_not_fixed`); this includes every locally compact Hausdorff space
(`TauCeti.completelyRegularSpace_of_locallyCompact`).

The construction is Hájek's. If `u (φ T p) > u p`, the average
`θ y = ∫ s in 0..T, u (φ s y)` changes along an orbit by
`θ (φ b y) - θ (φ a y) = ∫ s in a..b, (u (φ T (φ s y)) - u (φ s y))`, so it is strictly
increasing along the orbits of the points near `p` for small times. The section is a small piece
of the level set `θ ⁻¹' {θ p}` through `p`: strict monotonicity makes the flow box map injective,
and the intermediate value theorem, applied to `θ` along the orbits of nearby points, makes it
open.

## Main definitions

* `Flow.IsSection φ S ε`: `S` is a section of length `ε` for the real flow `φ`.

## Main results

* `Flow.exists_isSection`: **the Whitney–Bebutov theorem.** If `u (φ t p) ≠ u p` for a continuous
  `u : X → ℝ`, then `p` lies on a section.
* `Flow.exists_isSection_of_not_fixed`: in a completely regular `T₀` space every point that is not
  fixed lies on a section.
* `Flow.IsSection.exists_continuousOn_hittingTime`: the time at which a point of the flow box
  reaches the section is unique and continuous on the flow box.
* `Flow.IsSection.isClosed_preimage_val`: a section is closed in its flow box.
* `Flow.IsSection.mono`: an open piece of a section is a section of every smaller length.
* `Flow.IsSection.reverse`: a section of a flow is a section of the reversed flow.
* `Flow.IsSection.apply_ne_self`: no point of a section returns to itself within the length of the
  section; in particular a fixed point lies on no section.

## References

* O. Hájek, *Sections of dynamical systems in E²*, Czechoslovak Math. J. 15 (1965), 205–211,
  Lemma 7 and its proof, pp. 208–209.
* H. Whitney, *Regular families of curves*, Ann. of Math. 34 (1933), 244–270.
* M. Bebutoff, *Sur la représentation des trajectoires d'un système dynamique sur un système de
  droites parallèles*, Bull. Math. Univ. Moscou 2 (1939), 1–22.
* K. Ciesielski, *The Poincaré–Bendixson theorem: from Poincaré to the XXIst century*, Cent. Eur.
  J. Math. 10 (2012), 2110–2128, p. 2116.
-/

public section

open Set Filter Topology

namespace Flow

variable {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X)

/-- A set `S` is a *section of length `ε`* for a real flow `φ` when `ε > 0` and the flow box map
`(t, s) ↦ φ t s` from `Ioo (-ε) ε × S` to `X` is an open embedding. -/
structure IsSection (S : Set X) (ε : ℝ) : Prop where
  /-- The length of a section is positive. -/
  pos : 0 < ε
  /-- The flow box map of a section is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding fun p : Ioo (-ε) ε × S ↦ φ (p.1 : ℝ) (p.2 : X)

variable {φ} {S : Set X} {ε : ℝ}

/-- The image of the flow box map of `S` is the flow box `image2 φ (Ioo (-ε) ε) S`. -/
private theorem range_flowBoxMap :
    range (fun p : Ioo (-ε) ε × S ↦ φ (p.1 : ℝ) (p.2 : X)) = image2 φ (Ioo (-ε) ε) S := by
  ext y
  constructor
  · rintro ⟨⟨t, s⟩, rfl⟩
    exact ⟨t, t.property, s, s.property, rfl⟩
  · rintro ⟨t, ht, s, hs, rfl⟩
    exact ⟨(⟨t, ht⟩, ⟨s, hs⟩), rfl⟩

namespace IsSection

/-- The flow box of a section is open. -/
theorem isOpen_image2 (h : φ.IsSection S ε) : IsOpen (image2 φ (Ioo (-ε) ε) S) :=
  range_flowBoxMap (φ := φ) ▸ h.isOpenEmbedding.isOpen_range

/-- A point of a section of length `ε` does not return to itself at any nonzero time of absolute
value less than `ε`. In particular a fixed point lies on no section. -/
theorem apply_ne_self (h : φ.IsSection S ε) {s : X} (hs : s ∈ S) {t : ℝ}
    (ht : t ∈ Ioo (-ε) ε) (ht₀ : t ≠ 0) : φ t s ≠ s := by
  intro hts
  have h₀ : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos h.pos, h.pos⟩
  have := h.isOpenEmbedding.injective (a₁ := (⟨t, ht⟩, ⟨s, hs⟩)) (a₂ := (⟨0, h₀⟩, ⟨s, hs⟩))
    (by simpa [map_zero_apply] using hts)
  exact ht₀ (congrArg (fun p : Ioo (-ε) ε × S ↦ (p.1 : ℝ)) this)

/-- **Hitting time.** Every point `y` of the flow box of a section `S` of length `ε` reaches `S`
at exactly one time `τ y` of absolute value less than `ε`, and `τ` is continuous on the flow box.
The inverse of the flow box map is `y ↦ (-τ y, φ (τ y) y)`. -/
theorem exists_continuousOn_hittingTime (h : φ.IsSection S ε) :
    ∃ τ : X → ℝ, ContinuousOn τ (image2 φ (Ioo (-ε) ε) S) ∧
      ∀ y ∈ image2 φ (Ioo (-ε) ε) S, τ y ∈ Ioo (-ε) ε ∧
        ∀ t ∈ Ioo (-ε) ε, φ t y ∈ S ↔ t = τ y := by
  classical
  set f := fun p : Ioo (-ε) ε × S ↦ φ (p.1 : ℝ) (p.2 : X)
  let e := h.isOpenEmbedding.isEmbedding.toHomeomorph
  let τ : X → ℝ := fun y ↦ if hy : y ∈ range f then -((e.symm ⟨y, hy⟩).1 : ℝ) else 0
  have hτ : ∀ y (hy : y ∈ range f), τ y = -((e.symm ⟨y, hy⟩).1 : ℝ) := fun y hy ↦ by
    simp only [τ, hy, ↓reduceDIte]
  have hfe : ∀ y (hy : y ∈ range f), f (e.symm ⟨y, hy⟩) = y := fun y hy ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  rw [← range_flowBoxMap]
  refine ⟨τ, ?_, fun y hy ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.congr (by fun_prop : Continuous fun y : range f ↦ -((e.symm y).1 : ℝ))
      fun y ↦ (hτ y y.property).symm
  · set q := e.symm ⟨y, hy⟩ with hq
    have hy' : φ (q.1 : ℝ) (q.2 : X) = y := hfe y hy
    refine ⟨by rw [hτ y hy]; exact ⟨by linarith [q.1.property.2], by linarith [q.1.property.1]⟩,
      fun t ht ↦ ⟨fun hS ↦ ?_, fun htτ ↦ ?_⟩⟩
    · have hmt : -t ∈ Ioo (-ε) ε := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have := h.isOpenEmbedding.injective (a₁ := (⟨-t, hmt⟩, ⟨φ t y, hS⟩)) (a₂ := q)
        (by simp [hy', ← map_add])
      rw [hτ y hy, ← hq, ← this]
      simp
    · rw [htτ, hτ y hy, ← hq, ← hy', ← map_add, neg_add_cancel, map_zero_apply]
      exact q.2.property

/-- A section is closed in its flow box. -/
theorem isClosed_preimage_val (h : φ.IsSection S ε) :
    IsClosed (((↑) : image2 φ (Ioo (-ε) ε) S → X) ⁻¹' S) := by
  obtain ⟨τ, hτc, hτ⟩ := h.exists_continuousOn_hittingTime
  have h₀ : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos h.pos, h.pos⟩
  have : ((↑) : image2 φ (Ioo (-ε) ε) S → X) ⁻¹' S = {y : image2 φ (Ioo (-ε) ε) S | τ y = 0} := by
    ext y
    simpa [map_zero_apply, eq_comm] using (hτ y y.property).2 0 h₀
  rw [this]
  exact isClosed_eq (continuousOn_iff_continuous_domRestrict.1 hτc) continuous_const

/-- **Restriction.** A piece `S'` of a section `S` of length `ε` that is open in `S` is a section
of every length `ε' ∈ (0, ε]`. So sections have arbitrarily small flow boxes. -/
theorem mono (h : φ.IsSection S ε) {S' : Set X} {ε' : ℝ} (hS' : S' ⊆ S)
    (hS'S : IsOpen (((↑) : S → X) ⁻¹' S')) (hε' : 0 < ε') (hε'ε : ε' ≤ ε) :
    φ.IsSection S' ε' := by
  have hI : Ioo (-ε') ε' ⊆ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hε'ε) hε'ε
  exact ⟨hε', h.isOpenEmbedding.comp <|
    (IsOpenEmbedding.inclusion hI (isOpen_Ioo.preimage continuous_subtypeVal)).prodMap
      (IsOpenEmbedding.inclusion hS' hS'S)⟩

/-- A section of a flow is a section, of the same length, of the reversed flow. -/
theorem reverse (h : φ.IsSection S ε) : φ.reverse.IsSection S ε := by
  have hneg : ∀ t : Ioo (-ε) ε, -(t : ℝ) ∈ Ioo (-ε) ε := fun t ↦
    ⟨by linarith [t.property.2], by linarith [t.property.1]⟩
  have hc : Continuous fun q : Ioo (-ε) ε × S ↦ ((⟨-(q.1 : ℝ), hneg q.1⟩ : Ioo (-ε) ε), q.2) := by
    fun_prop
  let n : Ioo (-ε) ε × S ≃ₜ Ioo (-ε) ε × S :=
    { toFun q := (⟨-(q.1 : ℝ), hneg q.1⟩, q.2)
      invFun q := (⟨-(q.1 : ℝ), hneg q.1⟩, q.2)
      left_inv q := by simp
      right_inv q := by simp
      continuous_toFun := hc
      continuous_invFun := hc }
  exact ⟨h.pos, by simpa [Function.comp_def, n] using h.isOpenEmbedding.comp n.isOpenEmbedding⟩

end IsSection

/-! ### Existence of sections -/

/-- Along an orbit, the change of the average `θ y = ∫ s in 0..T, u (φ s y)` from time `a` to time
`b` is the integral of `u ∘ φ T - u` along the orbit from `a` to `b`. -/
private theorem integral_sub_integral_eq {u : X → ℝ} (hu : Continuous u) (T a b : ℝ) (y : X) :
    (∫ s in 0..T, u (φ s (φ b y))) - ∫ s in 0..T, u (φ s (φ a y)) =
      ∫ s in a..b, (u (φ T (φ s y)) - u (φ s y)) := by
  have hc : Continuous fun s ↦ u (φ s y) := hu.comp (φ.continuous continuous_id continuous_const)
  -- Both averages are integrals of `u` along the orbit of `y` over intervals of length `T`.
  have hshift : ∀ c, ∫ s in 0..T, u (φ s (φ c y)) = ∫ s in c..c + T, u (φ s y) := by
    intro c
    simp_rw [← map_add]
    rw [intervalIntegral.integral_comp_add_right (fun s ↦ u (φ s y)) c, zero_add, add_comm]
  have hT : ∫ s in a..b, u (φ T (φ s y)) = ∫ s in a + T..b + T, u (φ s y) := by
    simp_rw [← map_add, add_comm T]
    exact intervalIntegral.integral_comp_add_right (fun s ↦ u (φ s y)) T
  rw [hshift b, hshift a, intervalIntegral.integral_interval_sub_interval_comm'
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := fun s ↦ u (φ T (φ s y)))
      ((hu.comp (φ.continuous continuous_const
        (φ.continuous continuous_id continuous_const))).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), hT]

/-- The average `θ y = ∫ s in 0..T, u (φ s y)` strictly increases along an orbit on every time
interval on which `u ∘ φ T > u` along the orbit. -/
private theorem integral_lt_integral {u : X → ℝ} (hu : Continuous u) (T : ℝ) {a b : ℝ} (y : X)
    (hab : a < b) (hpos : ∀ s ∈ Icc a b, u (φ s y) < u (φ T (φ s y))) :
    ∫ s in 0..T, u (φ s (φ a y)) < ∫ s in 0..T, u (φ s (φ b y)) := by
  rw [← sub_pos, integral_sub_integral_eq hu]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable ?_ _ _)
    (fun s hs ↦ sub_pos.2 (hpos s (Ioo_subset_Icc_self hs))) hab
  exact (hu.comp (φ.continuous continuous_const (φ.continuous continuous_id continuous_const))).sub
    (hu.comp (φ.continuous continuous_id continuous_const))

/-- **Local surjectivity of the flow box map.** Let `θ` be continuous and strictly increasing on
the time interval `(-δ, δ)` along the orbit of every point of `W₀`, let `s₀ ∈ W₀`, `B` a
neighbourhood of `s₀` and `t₀ ∈ (l, r)`. Every point `y` near `φ t₀ s₀` is `φ t z` for a time
`t ∈ (l, r)` and a point `z = φ (-t) y ∈ B` of the level set of `θ` through `s₀`. -/
private theorem eventually_exists_apply_neg_mem {θ : X → ℝ} (hθ : Continuous θ) {W₀ : Set X}
    {δ : ℝ} (hδ : 0 < δ)
    (hmono : ∀ z ∈ W₀, ∀ a ∈ Ioo (-δ) δ, ∀ b ∈ Ioo (-δ) δ, a < b → θ (φ a z) < θ (φ b z))
    {s₀ : X} (hs₀ : s₀ ∈ W₀) {B : Set X} (hB : B ∈ 𝓝 s₀) {l r t₀ : ℝ} (ht₀ : t₀ ∈ Ioo l r) :
    ∀ᶠ y in 𝓝 (φ t₀ s₀), ∃ t ∈ Ioo l r, φ (-t) y ∈ B ∧ θ (φ (-t) y) = θ s₀ := by
  -- Near time `-t₀`, the flow carries the points near `φ t₀ s₀` into `B`.
  have h₁ : (fun q : ℝ × X ↦ φ q.1 q.2) ⁻¹' B ∈ 𝓝 (-t₀, φ t₀ s₀) :=
    (φ.continuous continuous_fst continuous_snd).continuousAt.preimage_mem_nhds
      (by simpa [← map_add] using hB)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.1 h₁
  obtain ⟨κ, hκ, hκP⟩ := Metric.mem_nhds_iff.1 hP
  -- A small time `η` such that `θ` crosses the level `θ s₀` along the orbit of `φ t₀ s₀` within
  -- `(-t₀ - η, -t₀ + η)`, an interval of times near `-t₀` whose negatives lie in `(l, r)`.
  set m := min (min δ κ) (min (t₀ - l) (r - t₀))
  have hm : 0 < m := lt_min (lt_min hδ hκ) (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2]))
  have hmδ : m ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hmκ : m ≤ κ := (min_le_left _ _).trans (min_le_right _ _)
  have hml : m ≤ t₀ - l := (min_le_right _ _).trans (min_le_left _ _)
  have hmr : m ≤ r - t₀ := (min_le_right _ _).trans (min_le_right _ _)
  set η := m / 2
  have hη : 0 < η := half_pos hm
  have hηm : η < m := half_lt_self hm
  have hc : ∀ c, Continuous fun y ↦ θ (φ c y) := fun c ↦
    hθ.comp (φ.continuous continuous_const continuous_id)
  have hφ : ∀ c, φ (-t₀ + c) (φ t₀ s₀) = φ c s₀ := fun c ↦ by
    rw [← map_add]
    congr 1
    ring
  have hlo : θ (φ (-t₀ + -η) (φ t₀ s₀)) < θ s₀ := by
    have := hmono s₀ hs₀ (-η) ⟨by linarith, by linarith⟩ 0 ⟨by linarith, by linarith⟩
      (by linarith)
    rwa [map_zero_apply, ← hφ] at this
  have hhi : θ s₀ < θ (φ (-t₀ + η) (φ t₀ s₀)) := by
    have := hmono s₀ hs₀ 0 ⟨by linarith, by linarith⟩ η ⟨by linarith, by linarith⟩ hη
    rwa [map_zero_apply, ← hφ] at this
  filter_upwards [hQ, (hc _).continuousAt.eventually_lt continuousAt_const hlo,
    continuousAt_const.eventually_lt (hc _).continuousAt hhi] with y hyQ hylo hyhi
  -- The intermediate value theorem gives the time at which the orbit of `y` crosses the level.
  obtain ⟨s, hs, hsθ⟩ := intermediate_value_Ioo (by linarith : -t₀ + -η ≤ -t₀ + η)
    (hθ.comp (φ.continuous continuous_id continuous_const)).continuousOn ⟨hylo, hyhi⟩
  refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_, by rwa [neg_neg]⟩
  rw [neg_neg]
  refine hPQ (mk_mem_prod (hκP ?_) hyQ)
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- **Injectivity of the flow box map.** If `θ` strictly increases along the orbit of every point
of `W₀` on the time interval `(-δ, δ)`, two points of a level set of `θ` in `W₀` that lie on one
orbit within time `δ` coincide; so the flow box map of the level set is injective on
`Ioo (-(δ / 2)) (δ / 2)`. -/
private theorem injective_flowBoxMap {θ : X → ℝ} {W₀ : Set X} {δ : ℝ} (hδ : 0 < δ)
    (hmono : ∀ z ∈ W₀, ∀ a ∈ Ioo (-δ) δ, ∀ b ∈ Ioo (-δ) δ, a < b → θ (φ a z) < θ (φ b z))
    (c : ℝ) :
    Function.Injective
      fun p : Ioo (-(δ / 2)) (δ / 2) × ↥(W₀ ∩ θ ⁻¹' {c}) ↦ φ (p.1 : ℝ) (p.2 : X) := by
  rintro ⟨⟨t, ht⟩, ⟨s, hsW, hsθ⟩⟩ ⟨⟨t', ht'⟩, ⟨s', hs'W, hs'θ⟩⟩ h
  have hs' : φ (t - t') s = s' := by
    have := congrArg (φ (-t')) h
    simp only [← map_add, neg_add_cancel, map_zero_apply] at this
    rwa [neg_add_eq_sub] at this
  have htt : t = t' := by
    by_contra hne
    have hθeq : θ (φ (t - t') s) = θ (φ 0 s) := by
      rw [hs', map_zero_apply]
      exact (mem_singleton_iff.1 hs'θ).trans (mem_singleton_iff.1 hsθ).symm
    have h₀ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
    have hd : t - t' ∈ Ioo (-δ) δ := ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hne) with hlt | hlt
    · exact (hmono s hsW _ hd 0 h₀ hlt).ne hθeq
    · exact (hmono s hsW 0 h₀ _ hd hlt).ne' hθeq
  subst htt
  rw [sub_self, map_zero_apply] at hs'
  subst hs'
  rfl

/-- **Openness of the flow box map.** If `θ` is continuous and strictly increases along the orbit
of every point of an open set `W₀` on the time interval `(-δ, δ)`, the flow box map of a level set
of `θ` in `W₀` is open: by `eventually_exists_apply_neg_mem`, the image of a neighbourhood of a
point of its domain is a neighbourhood of the image of the point. -/
private theorem isOpenMap_flowBoxMap {θ : X → ℝ} (hθ : Continuous θ) {W₀ : Set X}
    (hW₀ : IsOpen W₀) {δ : ℝ} (hδ : 0 < δ)
    (hmono : ∀ z ∈ W₀, ∀ a ∈ Ioo (-δ) δ, ∀ b ∈ Ioo (-δ) δ, a < b → θ (φ a z) < θ (φ b z))
    (c ε : ℝ) :
    IsOpenMap fun p : Ioo (-ε) ε × ↥(W₀ ∩ θ ⁻¹' {c}) ↦ φ (p.1 : ℝ) (p.2 : X) := by
  rw [isOpenMap_iff_nhds_le]
  rintro ⟨⟨t₀, ht₀⟩, ⟨s₀, hs₀W, hs₀θ⟩⟩
  rw [le_map_iff]
  intro N hN
  rw [nhds_prod_eq] at hN
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hN
  obtain ⟨A', hA', hA'A⟩ := (mem_nhds_subtype _ _ _).1 hA
  obtain ⟨B', hB', hB'B⟩ := (mem_nhds_subtype _ _ _).1 hB
  obtain ⟨l, r, hlr, hlrA⟩ :=
    mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hA' (Ioo_mem_nhds ht₀.1 ht₀.2))
  filter_upwards [eventually_exists_apply_neg_mem hθ hδ hmono hs₀W
    (inter_mem hB' (hW₀.mem_nhds hs₀W)) hlr] with y ⟨t, ht, hyB, hyθ⟩
  refine ⟨(⟨t, (hlrA ht).2⟩, ⟨φ (-t) y, hyB.2, hyθ.trans hs₀θ⟩),
    hAB ⟨hA'A (hlrA ht).1, hB'B hyB.1⟩, ?_⟩
  simp [← map_add]

/-- The Whitney–Bebutov theorem when `u (φ T p) > u p`: the section is a piece of the level set
through `p` of the average `θ y = ∫ s in 0..T, u (φ s y)`. -/
private theorem exists_isSection_of_lt {u : X → ℝ} (hu : Continuous u) {T : ℝ} {p : X}
    (hp : u p < u (φ T p)) : ∃ S ε, p ∈ S ∧ φ.IsSection S ε := by
  set θ : X → ℝ := fun y ↦ ∫ s in 0..T, u (φ s y)
  have hθ : Continuous θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y s ↦ u (φ s y)) (hu.comp (φ.continuous continuous_snd continuous_fst)) 0 T
  -- `u ∘ φ T > u` along the orbits of the points of a neighbourhood `Q` of `p` for times in
  -- `(-δ, δ)`, so `θ` is strictly increasing there.
  have hO : {q : ℝ × X | u (φ q.1 q.2) < u (φ T (φ q.1 q.2))} ∈ 𝓝 ((0 : ℝ), p) := by
    refine (isOpen_lt ?_ ?_).mem_nhds (by simpa [map_zero_apply] using hp)
    · exact hu.comp (φ.continuous continuous_fst continuous_snd)
    · exact hu.comp (φ.continuous continuous_const (φ.continuous continuous_fst continuous_snd))
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.1 hO
  obtain ⟨δ, hδ, hδP⟩ := Metric.mem_nhds_iff.1 hP
  have hmono : ∀ z ∈ interior Q, ∀ a ∈ Ioo (-δ) δ, ∀ b ∈ Ioo (-δ) δ, a < b →
      θ (φ a z) < θ (φ b z) := by
    intro z hz a ha b hb hab
    refine integral_lt_integral hu T z hab fun s hs ↦
      hPQ (mk_mem_prod (hδP ?_) (interior_subset hz))
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hs.1, ha.1], by linarith [hs.2, hb.2]⟩
  -- The section is the piece of the level set of `θ` through `p` in the interior of `Q`, of length
  -- `δ / 2`.
  exact ⟨interior Q ∩ θ ⁻¹' {θ p}, δ / 2, ⟨mem_interior_iff_mem_nhds.2 hQ, rfl⟩, half_pos hδ,
    .of_continuous_injective_isOpenMap (φ.continuous (continuous_subtypeVal.comp continuous_fst)
      (continuous_subtypeVal.comp continuous_snd)) (injective_flowBoxMap hδ hmono _)
      (isOpenMap_flowBoxMap hθ isOpen_interior hδ hmono _ _)⟩

/-- **The Whitney–Bebutov theorem.** Let `φ` be a real flow on a topological space. Through every
point `p` that some continuous real function `u` distinguishes from another point `φ t p` of its
orbit there is a section. See Hájek, *Sections of dynamical systems in E²*, Lemma 7. -/
theorem exists_isSection {p : X} (hp : ∃ (t : ℝ) (u : C(X, ℝ)), u (φ t p) ≠ u p) :
    ∃ S ε, p ∈ S ∧ φ.IsSection S ε := by
  obtain ⟨T, u, hu⟩ := hp
  rcases hu.lt_or_gt with h | h
  · exact exists_isSection_of_lt (u := fun x ↦ -u x) (by fun_prop) (T := T) (neg_lt_neg h)
  · exact exists_isSection_of_lt u.continuous h

/-- In a completely regular `T₀` space, every point that is not fixed by a real flow lies on a
section. This applies to every locally compact Hausdorff space, by
`TauCeti.completelyRegularSpace_of_locallyCompact`. -/
theorem exists_isSection_of_not_fixed [T0Space X] [CompletelyRegularSpace X] {p : X}
    (hp : ∃ t, φ t p ≠ p) : ∃ S ε, p ∈ S ∧ φ.IsSection S ε := by
  have : T35Space X := ⟨⟩
  obtain ⟨t, ht⟩ := hp
  obtain ⟨u, hu, hne⟩ := separatesPoints_continuous_of_t35Space ht
  exact φ.exists_isSection ⟨t, ⟨u, hu⟩, hne⟩

end Flow
