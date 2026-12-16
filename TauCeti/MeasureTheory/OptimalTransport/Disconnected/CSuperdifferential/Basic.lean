/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.Monge

import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Support
import TauCeti.Topology.Connected.Basic

/-!
# A disconnected `c`-superdifferential obstructs continuous optimal maps

Let `c : X × Y → ℝ` be continuous on pseudometric spaces with compact target `Y`. Suppose
`S = {y | (x₀, y) ∈ TauCeti.cSuperdifferential c φ}` is not preconnected for some potential
`φ : X → EReal`. We follow Villani's proof of Theorem 12.7 in two steps.

* `TauCeti.exists_notMem_of_not_isPreconnected` gives a deterministic obstruction. Separate
  `S` by disjoint open sets `N₁`, `N₂` and choose `yᵢ ∈ S ∩ Nᵢ`. If `T` is continuous on a
  preconnected set `P` and its image meets both opens, the image must cross `C = (N₁ ∪ N₂)ᶜ`.
  Each crossing value `T x' ∈ C` selects a source point `z` for which swapping targets with
  `(x', T x')` strictly lowers the cost of any pair near `(z, y₁)` or `(z, y₂)`, provided
  `x'` is near `x₀`. Compactness of `C` gives a common radius `ρ > 0` and a finite set `Z`
  of possible witnesses. A cyclically monotone set containing the graph over `P ⊆ ball x₀ ρ`
  must therefore miss one of the corresponding product neighbourhoods.
* `TauCeti.exists_forall_not_continuous_of_not_isPreconnected` applies this to a nonnegative
  cost of finite transport value, in particular a bounded nonnegative cost between
  probabilities. The source probability `μ` charges every nonempty open set, so the support
  of the graph plan of a continuous transport map contains its graph. For a common
  preconnected `P ⊆ ball x₀ ρ`, require `μ P + ν (ball yᵢ ρ) > 1` for each `i`. This forces
  the image of `P` to meet both balls. Requiring in addition
  `μ (ball z ρ) + ν (ball y₁ ρ ∪ ball y₂ ρ) > 1` for every `z ∈ Z` forces the graph to meet
  every candidate product neighbourhood, contradicting cyclical monotonicity for an optimal
  map.

The potential need not be `c`-concave and the cost need not be differentiable. The companion
module `TauCeti.MeasureTheory.OptimalTransport.Disconnected.CSuperdifferential.Smooth` constructs
smooth positive densities satisfying these conditions.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Lemma 12.2 and
  Theorem 12.7.
* G. Loeper, *On the regularity of solutions of optimal transportation problems*, Acta Math. 202
  (2009), 241--283, §4.2.
* G. De Philippis and A. Figalli, *The Monge--Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527--580, Theorem 4.5, p. 38.
-/

public section

open MeasureTheory Metric Set Filter Topology

namespace TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {c : X × Y → ℝ} {φ : X → EReal} {x₀ : X}

/-! ### The deterministic obstruction -/

/-- Uniform strict comparison (Villani, (12.10)–(12.11)). A compact set of targets off the
section admits finitely many source witnesses. For all sufficiently small radii, each target
selects a witness that works for both target balls. -/
private theorem exists_finset_forall_add_lt_add (hc : Continuous c) {C : Set Y} (hC : IsCompact C)
    {y₁ y₂ : Y} (hy₁ : (x₀, y₁) ∈ cSuperdifferential c φ)
    (hy₂ : (x₀, y₂) ∈ cSuperdifferential c φ) (hCS : ∀ y ∈ C, (x₀, y) ∉ cSuperdifferential c φ) :
    ∃ Z : Finset X, ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ y ∈ C, ∃ z ∈ Z, ∀ a ∈ ball x₀ ρ, ∀ a' ∈ ball z ρ,
      ∀ b' ∈ ball y₁ ρ ∪ ball y₂ ρ, c (a', y) + c (a, b') < c (a, y) + c (a', b') := by
  classical
  -- In this open set of pairs of graph points, swapping targets strictly lowers the cost.
  let U := {p : (X × Y) × (X × Y) |
    c (p.2.1, p.1.2) + c (p.1.1, p.2.2) < c p.1 + c p.2}
  have hU : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have key (y : C) : ∃ z : X, ∃ ε > 0,
      (ball x₀ ε ×ˢ ball (y : Y) ε) ×ˢ (ball z ε ×ˢ (ball y₁ ε ∪ ball y₂ ε)) ⊆ U := by
    obtain ⟨z, hz⟩ := exists_add_lt_add_of_notMem_cSuperdifferential (hCS y y.property)
    have hball (y' : Y) (hy' : (x₀, y') ∈ cSuperdifferential c φ) :
        ∀ᶠ ε in 𝓝 (0 : ℝ), ball ((x₀, (y : Y)), (z, y')) ε ⊆ U :=
      eventually_ball_subset (hU.mem_nhds (hz _ hy'))
    refine ⟨z, ?_⟩
    simpa only [prod_union, ball_prod_same, union_subset_iff] using
      ((hball y₁ hy₁).and (hball y₂ hy₂)).exists_gt
  choose z ε hε hz using key
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun y : C ↦ ball (y : Y) (ε y))
    (fun _ ↦ isOpen_ball) fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hε _)⟩
  refine ⟨t.image z, ?_⟩
  filter_upwards [(eventually_all_finset t).2 fun y _ ↦ eventually_le_nhds (hε y)] with ρ hρε
  intro y hy
  obtain ⟨y', hy't, hyy'⟩ := mem_iUnion₂.1 (ht hy)
  have hm := hρε y' hy't
  refine ⟨z y', Finset.mem_image_of_mem z hy't, fun a ha a' ha' b' hb' ↦ ?_⟩
  have hp : ((a, y), (a', b')) ∈ (ball x₀ (ε y') ×ˢ ball (y' : Y) (ε y')) ×ˢ
      (ball (z y') (ε y') ×ˢ (ball y₁ (ε y') ∪ ball y₂ (ε y'))) :=
    ⟨⟨ball_subset_ball hm ha, hyy'⟩, ball_subset_ball hm ha',
      union_subset_union (ball_subset_ball hm) (ball_subset_ball hm) hb'⟩
  exact hz y' hp

variable [CompactSpace Y]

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
    hS.exists_isOpen_disjoint_of_not_isPreconnected h
  obtain ⟨Z, hZ⟩ := exists_finset_forall_add_lt_add hc (hN₁.union hN₂).isClosed_compl.isCompact
    hy₁S hy₂S (fun y hy hyS ↦ hy (hSN hyS))
  have hballs := (eventually_ball_subset (hN₁.mem_nhds hy₁N)).and
    (eventually_ball_subset (hN₂.mem_nhds hy₂N))
  obtain ⟨ρ, hρ, ⟨h₁, h₂⟩, hρZ⟩ := (hballs.and hZ).exists_gt
  refine ⟨y₁, y₂, ρ, hρ, Z, fun Γ hΓ P T hP hPρ hT hPΓ ⟨x₁, hx₁P, hx₁⟩ ⟨x₂, hx₂P, hx₂⟩ ↦ ?_⟩
  -- A preconnected image meeting both disjoint opens must leave their union.
  obtain ⟨x', hx'P, hx'C⟩ : ∃ x' ∈ P, T x' ∉ N₁ ∪ N₂ := by
    by_contra! hsub
    have him := (hP.image T hT).subset_left_of_subset_union hN₁ hN₂ hN (image_subset_iff.2 hsub)
      ⟨T x₁, mem_image_of_mem T hx₁P, h₁ hx₁⟩
    exact disjoint_left.1 hN (him (mem_image_of_mem T hx₂P)) (h₂ hx₂)
  obtain ⟨z, hzZ, hz⟩ := hρZ (T x') hx'C
  refine ⟨z, hzZ, fun x hx y hy hxy ↦ ?_⟩
  exact (hz x' (hPρ hx'P) x hx y hy).not_ge
    ((hΓ.add_le_add_swap (hPΓ x' hx'P) hxy).trans_eq (add_comm _ _))

/-! ### The measure-theoretic obstruction -/

variable [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace (X × Y)]

/-- **Villani's obstruction to continuous optimal maps** (Villani, Theorem 12.7). Let `c ≥ 0` be
continuous, the target compact, and let `∂ᶜφ(x₀)` fail to be preconnected. Then there are
two points `y₁`, `y₂`, a radius `ρ > 0` and finitely many source points `Z` with the following
property. Let `μ` be a probability measure charging every nonempty open set and `ν` a measure
such that the transport cost from `μ` to `ν` is finite. If a preconnected set `P ⊆ ball x₀ ρ`
satisfies
* `μ P + ν (ball yᵢ ρ) > 1` for both `i = 1, 2`, and
* `μ (ball z ρ) + ν (ball y₁ ρ ∪ ball y₂ ρ) > 1` for every `z ∈ Z`,

then no Kantorovich-optimal transport map from `μ` to `ν` for the cost `ENNReal.ofReal ∘ c` is
continuous. -/
theorem exists_forall_not_continuous_of_not_isPreconnected (hc : Continuous c)
    (hc₀ : ∀ z, 0 ≤ c z)
    (h : ¬IsPreconnected {y | (x₀, y) ∈ cSuperdifferential c φ}) :
    ∃ y₁ y₂ : Y, ∃ ρ > 0, ∃ Z : Finset X, ∀ (μ : Measure X) (ν : Measure Y),
      IsProbabilityMeasure μ → μ.IsOpenPosMeasure →
      transportCost (fun p ↦ ENNReal.ofReal (c p)) μ ν ≠ ⊤ → ∀ P : Set X, IsPreconnected P →
      P ⊆ ball x₀ ρ → 1 < μ P + ν (ball y₁ ρ) → 1 < μ P + ν (ball y₂ ρ) →
      (∀ z ∈ Z, 1 < μ (ball z ρ) + ν (ball y₁ ρ ∪ ball y₂ ρ)) →
      ∀ T : X → Y, IsKantorovichOptimalTransportMap (fun p ↦ ENNReal.ofReal (c p)) μ ν T →
        ¬Continuous T := by
  obtain ⟨y₁, y₂, ρ, hρ, Z, hA⟩ := exists_notMem_of_not_isPreconnected hc h
  refine ⟨y₁, y₂, ρ, hρ, Z, fun μ ν hμ hμo hfin P hP hPρ h₁ h₂ hZ T hT hTc ↦ ?_⟩
  -- Slice the measurable open cylinder over each open set at the source point x₀.
  have : OpensMeasurableSpace Y := by
    refine opensMeasurableSpace_iff_forall_measurableSet.2 fun U hU ↦ ?_
    have hC : MeasurableSet ((Prod.snd : X × Y → Y) ⁻¹' U) :=
      (hU.preimage continuous_snd).measurableSet
    exact hC.preimage (measurable_prodMk_left (x := x₀))
  have hc' : Continuous fun p ↦ ENNReal.ofReal (c p) := ENNReal.continuous_ofReal.comp hc
  have hopt := (isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT.toHasLaw
    hc'.measurable.aemeasurable).1 hT
  have hΓ : IsCyclicallyMonotone c (graphPlan T μ).support :=
    (isCyclicallyMonotone_ofReal_iff hc₀).1 (hopt.isCyclicallyMonotone_support hc' hfin)
  have hgraph (x : X) : (x, T x) ∈ (graphPlan T μ).support :=
    mk_mem_support_graphPlan hT.toHasLaw.aemeasurable (by simp [Measure.support_eq_univ])
      hTc.continuousAt
  obtain ⟨z, hzZ, hz⟩ := hA _ hΓ P T hP hPρ hTc.continuousOn (fun x _ ↦ hgraph x)
    (hT.toHasLaw.exists_mem_of_one_lt_add measurableSet_ball h₁)
    (hT.toHasLaw.exists_mem_of_one_lt_add measurableSet_ball h₂)
  obtain ⟨x, hx, hTx⟩ := hT.toHasLaw.exists_mem_of_one_lt_add
    (measurableSet_ball.union measurableSet_ball) (hZ z hzZ)
  exact hz x hx (T x) hTx (hgraph x)

end TauCeti
