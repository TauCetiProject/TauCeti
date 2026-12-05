/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.Monge

/-!
# A disconnected `c`-superdifferential forbids continuous optimal maps

Let `c : X × Y → ℝ` be a continuous cost on metric spaces, the target `Y` being compact, and let
`φ : X → EReal` be a potential whose `c`-superdifferential section
`∂ᶜφ(x₀) = {y | (x₀, y) ∈ TauCeti.cSuperdifferential c φ}` at some `x₀` is not preconnected.
This file proves Villani's topological obstruction to the continuity of optimal transport maps:
for probability measures that put enough mass near `x₀` and near two points `y₁`, `y₂` lying in
different pieces of `∂ᶜφ(x₀)`, no optimal transport map is continuous.

The proof follows Villani. Split `∂ᶜφ(x₀)` by two disjoint open sets `N₁ ∋ y₁` and `N₂ ∋ y₂`.
A continuous map sends a preconnected set near `x₀` that reaches both `N₁` and `N₂` to a
preconnected set, which must cross the compact set `C = (N₁ ∪ N₂)ᶜ`, away from `∂ᶜφ(x₀)`. Every
`y ∈ C` is beaten by some source point `z`: `c (z, y) + c (x₀, yᵢ) < c (x₀, y) + c (z, yᵢ)`. By
continuity and compactness of `C`, finitely many such `z` and one radius `ρ` serve all of `C`.
Then a pair `(x', T x')` with `x'` near `x₀` and `T x' ∈ C`, together with any pair `(x'', y'')`
with `x''` near one of the `z` and `y''` near `y₁` or `y₂`, violates `c`-cyclical monotonicity.
The support of an optimal plan is `c`-cyclically monotone, and contains the graph of a
continuous optimal map when the source measure charges every open set; the mass conditions
provide both pairs.

The potential need not be `c`-concave, and the cost needs no differentiability. The smooth
densities of the De Philippis--Figalli survey, Theorem 4.5, are built from this result in
`TauCeti.MeasureTheory.OptimalTransport.DisconnectedCSuperdifferential.Smooth`.

## Main statements

* `TauCeti.isClosed_setOf_mk_mem_cSuperdifferential` — the sections of a `c`-superdifferential
  are closed when the cost is continuous in the target variable;
* `TauCeti.exists_add_lt_add_of_notMem_cSuperdifferential` — a target point outside `∂ᶜφ(x)` is
  strictly beaten, against all of `∂ᶜφ(x)`, by a single source point;
* `TauCeti.mk_mem_support_graphPlan` — the graph of a map continuous at a point of the support
  of `μ` lies in the support of its graph plan;
* `TauCeti.exists_notMem_of_not_isPreconnected` — the deterministic obstruction: a
  `c`-cyclically monotone set containing the graph of a continuous map on a preconnected set
  near `x₀` that reaches near `y₁` and near `y₂` avoids a fixed neighbourhood of a product
  `{z} × {y₁, y₂}`;
* `TauCeti.exists_forall_not_continuous_of_not_isPreconnected` — the measure-theoretic
  obstruction: under explicit mass conditions, no Kantorovich-optimal transport map is
  continuous.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Lemma 12.2 and
  Theorem 12.7, pp. 297 and 302--305.
* G. Loeper, *On the regularity of solutions of optimal transportation problems*, Acta Math. 202
  (2009), 241--283, §4.2.
* G. De Philippis and A. Figalli, *The Monge--Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527--580, Theorem 4.5, p. 38.
-/

public section

open MeasureTheory Metric Set Filter Topology

namespace TauCeti

variable {X Y : Type*} {c : X × Y → ℝ} {φ : X → EReal} {x : X}

/-! ### Sections of the `c`-superdifferential -/

/-- Where the potential is real, a target point is in the `c`-superdifferential section at `x`
exactly when `x` minimises `z ↦ c (z, y) - φ z`. -/
theorem mk_mem_cSuperdifferential_iff_forall_sub_le {b : ℝ} (hb : φ x = b) {y : Y} :
    (x, y) ∈ cSuperdifferential c φ ↔
      ∀ z, (c (x, y) : EReal) - φ x ≤ (c (z, y) : EReal) - φ z := by
  refine ⟨fun h z ↦ cTransform_eq_of_mem_cSuperdifferential h ▸ cTransform_le c φ z y,
    fun h ↦ ?_⟩
  exact mem_cSuperdifferential_of_cTransform_eq hb
    (le_antisymm (cTransform_le c φ x y) (le_cTransform h))

/-- A function `y ↦ c y - a` into `EReal`, with `c` real and continuous and `a` a constant, is
continuous: it is constant when `a` is infinite. -/
private theorem continuous_coe_sub_const [TopologicalSpace Y] {f : Y → ℝ} (hf : Continuous f)
    (a : EReal) : Continuous fun y ↦ (f y : EReal) - a := by
  induction a using EReal.rec with
  | bot => simpa using continuous_const
  | top => simpa using continuous_const
  | coe a =>
    simp_rw [← EReal.coe_sub]
    exact continuous_coe_real_ereal.comp (hf.sub continuous_const)

/-- **The sections of a `c`-superdifferential are closed** when the cost is continuous in the
target variable: the section at `x` is cut out by the closed conditions
`c (x, y) - φ x ≤ c (z, y) - φ z`, one for each source point `z`. -/
theorem isClosed_setOf_mk_mem_cSuperdifferential [TopologicalSpace Y]
    (hc : ∀ z, Continuous fun y ↦ c (z, y)) (φ : X → EReal) (x : X) :
    IsClosed {y | (x, y) ∈ cSuperdifferential c φ} := by
  by_cases hx : ∃ b : ℝ, φ x = b
  · obtain ⟨b, hb⟩ := hx
    simp_rw [mk_mem_cSuperdifferential_iff_forall_sub_le hb, ofPred_forall]
    exact isClosed_iInter fun z ↦
      isClosed_le (continuous_coe_sub_const (hc x) _) (continuous_coe_sub_const (hc z) _)
  · suffices h : {y | (x, y) ∈ cSuperdifferential c φ} = ∅ from h ▸ isClosed_empty
    refine eq_empty_iff_forall_notMem.2 fun y hy ↦ hx ?_
    obtain ⟨b, -, hb, -⟩ := exists_coe_of_mem_contactSet (cSuperdifferential_def c φ ▸ hy)
    exact ⟨b, hb⟩

/-- **A point off the `c`-superdifferential section is strictly beaten** (Villani, (12.7)). If
`(x, y₀)` lies in the `c`-superdifferential of `φ` and `(x, y)` does not, then a single source
point `z` satisfies `c (z, y) + c (x, y') < c (x, y) + c (z, y')` for every `y'` with
`(x, y') ∈ cSuperdifferential c φ`: swapping the targets of `(x, y)` and `(z, y')` strictly
lowers the cost. -/
theorem exists_add_lt_add_of_notMem_cSuperdifferential {y₀ y : Y}
    (h₀ : (x, y₀) ∈ cSuperdifferential c φ) (h : (x, y) ∉ cSuperdifferential c φ) :
    ∃ z, ∀ y', (x, y') ∈ cSuperdifferential c φ → c (z, y) + c (x, y') < c (x, y) + c (z, y') := by
  obtain ⟨b, -, hb, -⟩ := exists_coe_of_mem_contactSet (cSuperdifferential_def c φ ▸ h₀)
  obtain ⟨z, hz⟩ : ∃ z, (c (z, y) : EReal) - φ z < (c (x, y) : EReal) - φ x := by
    simpa [mk_mem_cSuperdifferential_iff_forall_sub_le hb] using h
  have hle (y' : Y) (hy' : (x, y') ∈ cSuperdifferential c φ) :
      (c (x, y') : EReal) - φ x ≤ (c (z, y') : EReal) - φ z :=
    (mk_mem_cSuperdifferential_iff_forall_sub_le hb).1 hy' z
  refine ⟨z, fun y' hy' ↦ ?_⟩
  have h₁ := hle y' hy'
  induction hφz : φ z using EReal.rec with
  | bot => simp [hφz] at hz
  | top =>
    have h₀' := hle y₀ h₀
    rw [hφz, EReal.sub_top, le_bot_iff, hb, ← EReal.coe_sub] at h₀'
    exact absurd h₀' (EReal.coe_ne_bot _)
  | coe b' =>
    rw [hφz, hb, ← EReal.coe_sub, ← EReal.coe_sub] at hz h₁
    rw [EReal.coe_lt_coe_iff] at hz
    rw [EReal.coe_le_coe_iff] at h₁
    linarith

/-! ### The graph of a continuous map and the support of its graph plan -/

/-- **The graph lies in the support of the graph plan** (Villani, Lemma 12.2). If `T` is
continuous at a point `x` of the support of `μ`, then `(x, T x)` is in the support of
`graphPlan T μ`: every neighbourhood of `(x, T x)` contains the graph over a neighbourhood
of `x`. -/
theorem mk_mem_support_graphPlan [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] {T : X → Y} {μ : Measure X} (hT : AEMeasurable T μ) (hx : x ∈ μ.support)
    (hTx : ContinuousAt T x) : (x, T x) ∈ (graphPlan T μ).support := by
  rw [Measure.mem_support_iff_forall] at hx ⊢
  intro U hU
  rw [graphPlan_def]
  exact (hx _ ((continuousAt_id.prodMk hTx).preimage_mem_nhds hU)).trans_le
    (Measure.le_map_apply (aemeasurable_id.prodMk hT) U)

/-- If `T` pushes a probability measure `μ` forward to `ν` and `μ A + ν B > 1`, then `T` maps some
point of `A` into `B`. -/
private theorem exists_mem_of_one_lt_add [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    [IsProbabilityMeasure μ] {ν : Measure Y} {T : X → Y} (hT : ProbabilityTheory.HasLaw T ν μ)
    {A : Set X} {B : Set Y} (hB : MeasurableSet B) (h : 1 < μ A + ν B) : ∃ x ∈ A, T x ∈ B := by
  by_contra! hAB
  have hunion := measure_union_add_inter₀ A (hT.aemeasurable.nullMeasurable hB)
  rw [show A ∩ T ⁻¹' B = ∅ from eq_empty_iff_forall_notMem.2 fun x hx ↦ hAB x hx.1 hx.2,
    measure_empty, add_zero,
    ← Measure.map_apply_of_aemeasurable hT.aemeasurable hB, hT.map_eq] at hunion
  exact (hunion ▸ h).not_ge prob_le_one

/-! ### The deterministic obstruction -/

/-- A closed set that is not preconnected in a normal space is covered by two disjoint open sets
that both meet it. -/
private theorem exists_isOpen_disjoint_of_not_isPreconnected [TopologicalSpace Y] [NormalSpace Y]
    {S : Set Y} (hS : IsClosed S) (h : ¬IsPreconnected S) :
    ∃ N₁ N₂ : Set Y, IsOpen N₁ ∧ IsOpen N₂ ∧ Disjoint N₁ N₂ ∧ S ⊆ N₁ ∪ N₂ ∧
      (S ∩ N₁).Nonempty ∧ (S ∩ N₂).Nonempty := by
  simp only [isPreconnected_iff_subset_of_fully_disjoint_closed hS, not_forall, not_or,
    exists_prop] at h
  obtain ⟨u, v, hu, hv, hSuv, huv, hSu, hSv⟩ := h
  obtain ⟨N₁, N₂, hN₁, hN₂, huN, hvN, hN⟩ := normal_separation hu hv huv
  obtain ⟨y₁, hy₁S, hy₁u⟩ := not_subset.1 hSv
  obtain ⟨y₂, hy₂S, hy₂v⟩ := not_subset.1 hSu
  refine ⟨N₁, N₂, hN₁, hN₂, hN, hSuv.trans (union_subset_union huN hvN),
    ⟨y₁, hy₁S, huN ((hSuv hy₁S).resolve_right hy₁u)⟩,
    ⟨y₂, hy₂S, hvN ((hSuv hy₂S).resolve_left hy₂v)⟩⟩

/-- A strict violation of the two-point swap inequality persists on balls around the four
points. -/
private theorem exists_pos_forall_add_lt_add [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hc : Continuous c) {x z : X} {y y' : Y}
    (h : c (z, y) + c (x, y') < c (x, y) + c (z, y')) :
    ∃ ε > 0, ∀ a ∈ ball x ε, ∀ b ∈ ball y ε, ∀ a' ∈ ball z ε, ∀ b' ∈ ball y' ε,
      c (a', b) + c (a, b') < c (a, b) + c (a', b') := by
  have hcont : Continuous fun p : X × Y × X × Y ↦
      c (p.2.2.1, p.2.1) + c (p.1, p.2.2.2) - (c (p.1, p.2.1) + c (p.2.2.1, p.2.2.2)) := by
    fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hcont continuous_const)
    (x, y, z, y') (show _ < (0 : ℝ) by simpa using h)
  refine ⟨ε, hε, fun a ha b hb a' ha' b' hb' ↦ ?_⟩
  have := hball (show (a, b, a', b') ∈ ball (x, y, z, y') ε by
    simp only [← ball_prod_same]; exact ⟨ha, hb, ha', hb'⟩)
  simpa using this

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] [CompactSpace Y] {x₀ : X}

omit [CompactSpace Y] in
/-- The uniform form of Villani's (12.10)-(12.11): for every `y` in a compact set `C` disjoint
from `∂ᶜφ(x₀)` there is one of finitely many source points `z` such that the swap inequality is
violated strictly on balls of a common radius around `x₀`, `y`, `z` and `y₁` or `y₂`. -/
private theorem exists_finset_forall_add_lt_add (hc : Continuous c) {C : Set Y} (hC : IsCompact C)
    {y₁ y₂ : Y} (hy₁ : (x₀, y₁) ∈ cSuperdifferential c φ)
    (hy₂ : (x₀, y₂) ∈ cSuperdifferential c φ) (hCS : ∀ y ∈ C, (x₀, y) ∉ cSuperdifferential c φ)
    {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ρ ≤ r ∧ ∃ Z : Finset X, ∀ y ∈ C, ∃ z ∈ Z, ∀ a ∈ ball x₀ ρ, ∀ a' ∈ ball z ρ,
      ∀ b' ∈ ball y₁ ρ ∪ ball y₂ ρ, c (a', y) + c (a, b') < c (a, y) + c (a', b') := by
  classical
  have key (y : C) : ∃ z : X, ∃ ε > 0, ∀ a ∈ ball x₀ ε, ∀ b ∈ ball (y : Y) ε, ∀ a' ∈ ball z ε,
      ∀ b' ∈ ball y₁ ε ∪ ball y₂ ε, c (a', b) + c (a, b') < c (a, b) + c (a', b') := by
    obtain ⟨z, hz⟩ := exists_add_lt_add_of_notMem_cSuperdifferential hy₁ (hCS y y.property)
    obtain ⟨ε₁, hε₁, h₁⟩ := exists_pos_forall_add_lt_add hc (hz y₁ hy₁)
    obtain ⟨ε₂, hε₂, h₂⟩ := exists_pos_forall_add_lt_add hc (hz y₂ hy₂)
    refine ⟨z, min ε₁ ε₂, lt_min hε₁ hε₂, fun a ha b hb a' ha' b' hb' ↦ ?_⟩
    have m₁ : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
    have m₂ : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
    rcases hb' with hb' | hb'
    · exact h₁ a (ball_subset_ball m₁ ha) b (ball_subset_ball m₁ hb) a' (ball_subset_ball m₁ ha')
        b' (ball_subset_ball m₁ hb')
    · exact h₂ a (ball_subset_ball m₂ ha) b (ball_subset_ball m₂ hb) a' (ball_subset_ball m₂ ha')
        b' (ball_subset_ball m₂ hb')
  choose z ε hε hz using key
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun y : C ↦ ball (y : Y) (ε y))
    (fun _ ↦ isOpen_ball) fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hε _)⟩
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ r ∧ ∀ y ∈ t, ρ ≤ ε y :=
    ((eventually_le_nhds hr).and ((eventually_all_finset t).2 fun y _ ↦
      eventually_le_nhds (hε y))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, ⟨hρr, hρε⟩, hρ⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ, hρr, t.image z, fun y hy ↦ ?_⟩
  obtain ⟨y', hy't, hyy'⟩ := mem_iUnion₂.1 (ht hy)
  have hm := hρε y' hy't
  exact ⟨z y', Finset.mem_image_of_mem z hy't, fun a ha a' ha' b' hb' ↦
    hz y' a (ball_subset_ball hm ha) y hyy' a' (ball_subset_ball hm ha') b'
      (union_subset_union (ball_subset_ball hm) (ball_subset_ball hm) hb')⟩

/-- **Villani's obstruction, deterministic form.** Let `c` be continuous, the target compact, and
let the `c`-superdifferential section `∂ᶜφ(x₀)` fail to be preconnected. Then there are two
points `y₁`, `y₂`, a radius `ρ > 0` and finitely many source points `Z` with the following
property. Let `Γ` be `c`-cyclically monotone, `P ⊆ ball x₀ ρ` preconnected and `T` continuous on
`P` with its graph over `P` in `Γ`, and let `T` take values in `ball y₁ ρ` and in `ball y₂ ρ` on
`P`. Then for some `z ∈ Z`, `Γ` has no point in `ball z ρ ×ˢ (ball y₁ ρ ∪ ball y₂ ρ)`. -/
theorem exists_notMem_of_not_isPreconnected (hc : Continuous c)
    (h : ¬IsPreconnected {y | (x₀, y) ∈ cSuperdifferential c φ}) :
    ∃ y₁ y₂ : Y, ∃ ρ > 0, ∃ Z : Finset X, ∀ Γ : Set (X × Y), IsCyclicallyMonotone c Γ →
      ∀ (P : Set X) (T : X → Y), IsPreconnected P → P ⊆ ball x₀ ρ → ContinuousOn T P →
        (∀ x ∈ P, (x, T x) ∈ Γ) → (∃ x ∈ P, T x ∈ ball y₁ ρ) → (∃ x ∈ P, T x ∈ ball y₂ ρ) →
        ∃ z ∈ Z, ∀ x ∈ ball z ρ, ∀ y ∈ ball y₁ ρ ∪ ball y₂ ρ, (x, y) ∉ Γ := by
  have hS : IsClosed {y | (x₀, y) ∈ cSuperdifferential c φ} :=
    isClosed_setOf_mk_mem_cSuperdifferential
      (fun z ↦ hc.comp (continuous_const.prodMk continuous_id)) φ x₀
  obtain ⟨N₁, N₂, hN₁, hN₂, hN, hSN, ⟨y₁, hy₁S, hy₁N⟩, ⟨y₂, hy₂S, hy₂N⟩⟩ :=
    exists_isOpen_disjoint_of_not_isPreconnected hS h
  obtain ⟨r₁, hr₁, hr₁N⟩ := Metric.isOpen_iff.1 hN₁ y₁ hy₁N
  obtain ⟨r₂, hr₂, hr₂N⟩ := Metric.isOpen_iff.1 hN₂ y₂ hy₂N
  obtain ⟨ρ, hρ, hρr, Z, hZ⟩ := exists_finset_forall_add_lt_add hc
    (hN₁.union hN₂).isClosed_compl.isCompact hy₁S hy₂S (fun y hy hyS ↦ hy (hSN hyS))
    (lt_min hr₁ hr₂)
  refine ⟨y₁, y₂, ρ, hρ, Z, fun Γ hΓ P T hP hPρ hT hPΓ ⟨x₁, hx₁P, hx₁⟩ ⟨x₂, hx₂P, hx₂⟩ ↦ ?_⟩
  -- The preconnected image `T '' P` meets `N₁` and `N₂`, so it leaves `N₁ ∪ N₂`.
  obtain ⟨x', hx'P, hx'C⟩ : ∃ x' ∈ P, T x' ∉ N₁ ∪ N₂ := by
    by_contra! hsub
    obtain ⟨_, -, h₁, h₂⟩ := (hP.image T hT) N₁ N₂ hN₁ hN₂ (image_subset_iff.2 hsub)
      ⟨T x₁, mem_image_of_mem T hx₁P, hr₁N (ball_subset_ball (hρr.trans (min_le_left _ _)) hx₁)⟩
      ⟨T x₂, mem_image_of_mem T hx₂P, hr₂N (ball_subset_ball (hρr.trans (min_le_right _ _)) hx₂)⟩
    exact disjoint_left.1 hN h₁ h₂
  obtain ⟨z, hzZ, hz⟩ := hZ (T x') hx'C
  refine ⟨z, hzZ, fun x hx y hy hxy ↦ ?_⟩
  have h₁ := hΓ.add_le_add_swap (hPΓ x' hx'P) hxy
  have h₂ := hz x' (hPρ hx'P) x hx y hy
  linarith

/-! ### The measure-theoretic obstruction -/

variable [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [OpensMeasurableSpace (X × Y)]

/-- **Villani's obstruction to continuous optimal maps** (Villani, Theorem 12.7). Let `c ≥ 0` be
continuous and bounded, the target compact, and let `∂ᶜφ(x₀)` fail to be preconnected. Then there
are two points `y₁`, `y₂`, a radius `ρ > 0` and finitely many source points `Z` such that, for every
probability measure `μ` charging every nonempty open set and every measure `ν` with
* `μ P + ν (ball yᵢ ρ) > 1` for some preconnected `P ⊆ ball x₀ ρ` and `i = 1, 2`, and
* `μ (ball z ρ) + ν (ball y₁ ρ ∪ ball y₂ ρ) > 1` for every `z ∈ Z`,

no Kantorovich-optimal transport map from `μ` to `ν` for the cost `ENNReal.ofReal ∘ c` is
continuous. -/
theorem exists_forall_not_continuous_of_not_isPreconnected (hc : Continuous c)
    (hc₀ : ∀ z, 0 ≤ c z) (hcb : BddAbove (range c))
    (h : ¬IsPreconnected {y | (x₀, y) ∈ cSuperdifferential c φ}) :
    ∃ y₁ y₂ : Y, ∃ ρ > 0, ∃ Z : Finset X, ∀ (μ : Measure X) (ν : Measure Y),
      IsProbabilityMeasure μ → μ.IsOpenPosMeasure → ∀ P : Set X, IsPreconnected P →
      P ⊆ ball x₀ ρ → 1 < μ P + ν (ball y₁ ρ) → 1 < μ P + ν (ball y₂ ρ) →
      (∀ z ∈ Z, 1 < μ (ball z ρ) + ν (ball y₁ ρ ∪ ball y₂ ρ)) →
      ∀ T : X → Y, IsKantorovichOptimalTransportMap (fun p ↦ ENNReal.ofReal (c p)) μ ν T →
        ¬Continuous T := by
  obtain ⟨y₁, y₂, ρ, hρ, Z, hA⟩ := exists_notMem_of_not_isPreconnected hc h
  refine ⟨y₁, y₂, ρ, hρ, Z, fun μ ν hμ hμo P hP hPρ h₁ h₂ hZ T hT hTc ↦ ?_⟩
  have hc' : Continuous fun p ↦ ENNReal.ofReal (c p) := ENNReal.continuous_ofReal.comp hc
  obtain ⟨M, hM⟩ := hcb
  have hfin : transportCost (fun p ↦ ENNReal.ofReal (c p)) μ ν ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ ((transportCost_le_lintegral_of_hasLaw hT.toHasLaw _).trans
      (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hM (mem_range_self (x, T x)))))
    simp
  have hopt := (isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT.toHasLaw
    hc'.measurable.aemeasurable).1 hT
  have hΓ : IsCyclicallyMonotone c (graphPlan T μ).support :=
    (isCyclicallyMonotone_ofReal_iff hc₀).1 (hopt.isCyclicallyMonotone_support hc' hfin)
  have hgraph (x : X) : (x, T x) ∈ (graphPlan T μ).support :=
    mk_mem_support_graphPlan hT.toHasLaw.aemeasurable (by simp [Measure.support_eq_univ])
      hTc.continuousAt
  obtain ⟨z, hzZ, hz⟩ := hA _ hΓ P T hP hPρ hTc.continuousOn (fun x _ ↦ hgraph x)
    (exists_mem_of_one_lt_add hT.toHasLaw measurableSet_ball h₁)
    (exists_mem_of_one_lt_add hT.toHasLaw measurableSet_ball h₂)
  obtain ⟨x, hx, hTx⟩ := exists_mem_of_one_lt_add hT.toHasLaw
    (measurableSet_ball.union measurableSet_ball) (hZ z hzZ)
  exact hz x hx (T x) hTx (hgraph x)

end TauCeti
