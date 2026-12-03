/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SingularSet.CMinusC
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.Analysis.InnerProductSpace.OrthogonalLine.HausdorffDimension
import TauCeti.MeasureTheory.Measure.Haar.Hausdorff

/-!
# Regular sources for quadratic optimal transport

A measure `μ` on a finite-dimensional real inner product space is *regular*
(`TauCeti.IsTransportRegular`) when it gives mass `0` to every `c - c` hypersurface
(`TauCeti.IsCMinusCHypersurface`), the graph over a hyperplane of a difference of two convex
functions (Ambrosio–Gigli, Definition 1.25). By their Theorem 1.26, `μ` with finite second moment
is regular exactly when, for every target `ν` with finite second moment, the optimal plan from `μ`
to `ν` for the cost `‖x - y‖ ^ 2 / 2` is unique and induced by a map.

This file proves that regularity is necessary. If `μ` charges a `c - c` hypersurface `S`, then
`S = {φ = ψ}` for convex `φ` and `ψ` whose subgradients have components `1` and `0` along a unit
vector `v` (`TauCeti.IsCMinusCHypersurface.exists_convexOn_eq`). On a compact piece of `S` of
positive mass, the convex function `φ ⊔ ψ` has two measurably chosen subgradients, one of `φ` and
one of `ψ`. Replacing `φ ⊔ ψ` by a globally Lipschitz convex minorant that agrees with it on that
piece (`ConvexOn.exists_convexOn_lipschitzWith_le`) keeps them subgradients and bounds all
subgradients. The average of the two graph plans of these selections is concentrated on a
subdifferential graph, hence optimal by Knott and Smith's criterion, while its target is bounded.
Since the two selections differ on a set of positive mass, the plan is induced by no map
(`TauCeti.exists_isOptimalCoupling_ne_graphPlan_of_not_isTransportRegular`).

Sufficiency, that every convex function is differentiable almost everywhere for a regular
measure, needs Zajíček's covering of the singular set of a convex function by `c - c`
hypersurfaces and is not proved here. The file records the sources known to be regular: measures
vanishing on globally Lipschitz graphs over hyperplanes, and measures absolutely continuous with
respect to an additive Haar measure.

## Main definitions

* `TauCeti.IsTransportRegular μ`: `μ` gives mass `0` to every `c - c` hypersurface.

## Main statements

* `TauCeti.isTransportRegular_of_null_lipschitz_graphs` and
  `TauCeti.isTransportRegular_of_absolutelyContinuous`: measures vanishing on Lipschitz
  hypersurface graphs, and absolutely continuous measures, are regular;
* `TauCeti.exists_isOptimalCoupling_ne_graphPlan_of_not_isTransportRegular`: from a non-regular
  source with finite second moment, some target with finite second moment admits an optimal
  quadratic plan induced by no map;
* `TauCeti.isTransportRegular_of_forall_exists_eq_graphPlan`: a source with finite second moment
  all of whose optimal quadratic plans to targets with finite second moment are induced by maps is
  regular.

## References

* L. Ambrosio and N. Gigli, *A user's guide to optimal transport*, in *Modelling and Optimisation
  of Flows on Networks*, Lecture Notes in Mathematics 2062, Springer, 2013, Definition 1.25 and
  Theorem 1.26.
* M. Knott and C. S. Smith, *On the optimal mapping of distributions*, J. Optim. Theory Appl. 43
  (1984), 39--49.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ ν : Measure E}

/-- A measure is **regular** for quadratic optimal transport (Ambrosio–Gigli, Definition 1.25) when
it gives mass `0` to every `c - c` hypersurface. -/
def IsTransportRegular (μ : Measure E) : Prop :=
  ∀ S : Set E, IsCMinusCHypersurface S → μ S = 0

/-- Unfolding `TauCeti.IsTransportRegular`. -/
theorem isTransportRegular_iff :
    IsTransportRegular μ ↔ ∀ S : Set E, IsCMinusCHypersurface S → μ S = 0 :=
  Iff.rfl

/-- A regular measure gives mass `0` to every `c - c` hypersurface. -/
theorem IsTransportRegular.measure_eq_zero (hμ : IsTransportRegular μ) {S : Set E}
    (hS : IsCMinusCHypersurface S) : μ S = 0 :=
  hμ S hS

/-- A measure absolutely continuous with respect to a regular measure is regular. -/
theorem IsTransportRegular.of_absolutelyContinuous (hμ : IsTransportRegular μ) (hνμ : ν ≪ μ) :
    IsTransportRegular ν :=
  fun S hS => hνμ (hμ S hS)

variable [FiniteDimensional ℝ E]

/-- **Measures vanishing on Lipschitz hypersurfaces are regular.** A measure giving mass `0` to
every globally Lipschitz graph over the orthogonal complement of a unit vector is regular. -/
theorem isTransportRegular_of_null_lipschitz_graphs
    (hμ : ∀ v : E, ‖v‖ = 1 → ∀ (K : ℝ≥0) (g : (ℝ ∙ v)ᗮ → ℝ), LipschitzWith K g →
      μ (range fun w : (ℝ ∙ v)ᗮ => (w : E) + g w • v) = 0) :
    IsTransportRegular μ :=
  fun _ hS => hS.measure_eq_zero_of_null_lipschitz_graphs hμ

/-- **Absolutely continuous measures are regular.** A measure absolutely continuous with respect to
an additive Haar measure is regular. -/
theorem isTransportRegular_of_absolutelyContinuous [BorelSpace E] {ρ : Measure E}
    [ρ.IsAddHaarMeasure] (hμ : μ ≪ ρ) : IsTransportRegular μ :=
  isTransportRegular_of_null_lipschitz_graphs fun _ hv _ _ hg =>
    hμ (measure_range_add_smul_eq_zero_of_dimH_add_one_le
      (fun _ _ hdim => ρ.addHaar_eq_zero_of_dimH_add_one_le_finrank hdim) hv hg)

/-- Two measurable selections of subgradients of a single Lipschitz function, differing on a
compact set `A ⊆ {φ = ψ}`. Here `φ` and `ψ` are convex with subgradient components `1` and `0`
along `v`, as for a `c - c` hypersurface. On `A` the selections are subgradients of `φ` and of
`ψ`; both are subgradients of a Lipschitz convex minorant of `φ ⊔ ψ` agreeing with it on `A`. -/
private theorem exists_measurable_forall_add_inner_le_ne [BorelSpace E] {v : E} {φ ψ : E → ℝ}
    (hφ : ConvexOn ℝ univ φ) (hψ : ConvexOn ℝ univ ψ)
    (hφv : ∀ x p, (∀ y, φ x + ⟪y - x, p⟫ ≤ φ y) → ⟪p, v⟫ = 1)
    (hψv : ∀ x p, (∀ y, ψ x + ⟪y - x, p⟫ ≤ ψ y) → ⟪p, v⟫ = 0)
    {A : Set E} (hA : IsCompact A) (hAS : ∀ x ∈ A, φ x = ψ x) :
    ∃ (w : E → ℝ) (L : ℝ≥0) (T₁ T₂ : E → E), LipschitzWith L w ∧ Measurable T₁ ∧
      Measurable T₂ ∧ (∀ x y, w x + ⟪y - x, T₁ x⟫ ≤ w y) ∧ (∀ x y, w x + ⟪y - x, T₂ x⟫ ≤ w y) ∧
      ∀ x ∈ A, T₁ x ≠ T₂ x := by
  classical
  obtain ⟨w, L, hw, hwL, -, -, hwsub⟩ := (hφ.sup hψ).exists_convexOn_lipschitzWith_le hA
  obtain ⟨Tφ, hTφ, hTφs⟩ := hφ.exists_measurable_forall_add_inner_le
  obtain ⟨Tψ, hTψ, hTψs⟩ := hψ.exists_measurable_forall_add_inner_le
  obtain ⟨Tw, hTw, hTws⟩ := hw.exists_measurable_forall_add_inner_le
  -- On `A`, a subgradient of a minorant of `φ ⊔ ψ` touching it is a subgradient of `w`.
  have hsup {x : E} (hx : x ∈ A) {p : E} {χ : E → ℝ} (hχ : χ ≤ φ ⊔ ψ) (hχx : χ x = (φ ⊔ ψ) x)
      (hp : ∀ y, χ x + ⟪y - x, p⟫ ≤ χ y) (y : E) : w x + ⟪y - x, p⟫ ≤ w y :=
    hwsub x hx p (fun y' => hχx ▸ (hp y').trans (hχ y')) y
  have hA' : MeasurableSet A := hA.isClosed.measurableSet
  refine ⟨w, L, A.piecewise Tφ Tw, A.piecewise Tψ Tw, hwL, hTφ.piecewise hA' hTw,
    hTψ.piecewise hA' hTw, fun x y => ?_, fun x y => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact hsup hx le_sup_left (by simp [hAS x hx]) (hTφs x) y
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      exact hTws x y
  · by_cases hx : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact hsup hx le_sup_right (by simp [hAS x hx]) (hTψs x) y
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      exact hTws x y
  · rw [piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ hx]
    intro h
    have h₁ := hφv x _ (hTφs x)
    rw [h, hψv x _ (hTψs x)] at h₁
    exact zero_ne_one h₁

section AveragePlan

variable [BorelSpace E] {T₁ T₂ : E → E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A property holds almost everywhere for the average of two graph plans exactly when it holds
almost everywhere for each of them. -/
private theorem ae_smul_graphPlan_add_graphPlan_iff {P : E × E → Prop} :
    (∀ᵐ z ∂(2⁻¹ : ℝ≥0∞) • (graphPlan T₁ μ + graphPlan T₂ μ), P z) ↔
      (∀ᵐ z ∂graphPlan T₁ μ, P z) ∧ ∀ᵐ z ∂graphPlan T₂ μ, P z := by
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top),
    ae_add_measure_iff]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The average of two graph plans over `μ` has first marginal `μ`. -/
private theorem fst_smul_graphPlan_add_graphPlan (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) :
    ((2⁻¹ : ℝ≥0∞) • (graphPlan T₁ μ + graphPlan T₂ μ)).fst = μ := by
  have h : ((2⁻¹ : ℝ≥0∞) • (graphPlan T₁ μ + graphPlan T₂ μ)).fst =
      (2⁻¹ : ℝ≥0∞) • ((graphPlan T₁ μ).fst + (graphPlan T₂ μ).fst) := by
    rw [← Measure.fst_add]
    exact Measure.map_smul _ measurable_fst.aemeasurable
  rw [h, fst_graphPlan hT₁.aemeasurable, fst_graphPlan hT₂.aemeasurable, ← two_smul ℝ≥0∞ μ,
    smul_smul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]

/-- If two measurable maps differ on a set of positive `μ`-measure, the average of their graph
plans is the graph plan of no map. -/
private theorem smul_graphPlan_add_graphPlan_ne_graphPlan (hT₁ : Measurable T₁)
    (hT₂ : Measurable T₂) {A : Set E} (hA : μ A ≠ 0) (hne : ∀ x ∈ A, T₁ x ≠ T₂ x) (T : E → E) :
    (2⁻¹ : ℝ≥0∞) • (graphPlan T₁ μ + graphPlan T₂ μ) ≠ graphPlan T μ := by
  intro hT
  have hfst := fst_smul_graphPlan_add_graphPlan (μ := μ) hT₁ hT₂
  have hTm : AEMeasurable T μ := by
    -- Otherwise the graph plan, hence `μ`, is a Dirac mass, for which every map is almost
    -- everywhere measurable.
    by_contra h
    have hμ0 : μ ≠ 0 := fun h0 => hA (by simp [h0])
    have hπd := hT.trans (graphPlan_def T μ)
    rw [Measure.map_of_not_aemeasurable_of_ne_zero
      (fun h' : AEMeasurable (fun x => (x, T x)) μ => h (measurable_snd.comp_aemeasurable h'))
      hμ0] at hπd
    rw [← hfst, hπd, Measure.fst, Measure.map_dirac' measurable_fst] at h
    exact h aemeasurable_dirac
  -- Both graph plans are carried by the graph of `T`, so `T₁ = T = T₂` almost everywhere.
  obtain ⟨h₁, h₂⟩ := ae_smul_graphPlan_add_graphPlan_iff.1 (hT ▸ ae_snd_eq_graphPlan hTm)
  have h₁₂ : T₁ =ᵐ[μ] T₂ :=
    ((ae_snd_eq_graphPlan_iff hT₁.aemeasurable).1 h₁).trans
      ((ae_snd_eq_graphPlan_iff hT₂.aemeasurable).1 h₂).symm
  exact hA (measure_mono_null (fun x hx => hne x hx) (ae_iff.1 h₁₂))

/-- If `T₁` and `T₂` are measurable selections of subgradients of an `L`-Lipschitz function `w`,
the average of their graph plans over a finite measure `μ` with finite second moment is an optimal
plan for the cost `‖x - y‖ ^ 2 / 2` to its second marginal, which is bounded by `L` and so has
finite second moment. -/
private theorem isOptimalCoupling_smul_graphPlan_add_graphPlan [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) {w : E → ℝ} {L : ℝ≥0}
    (hwL : LipschitzWith L w) (hT₁w : ∀ x y, w x + ⟪y - x, T₁ x⟫ ≤ w y)
    (hT₂w : ∀ x y, w x + ⟪y - x, T₂ x⟫ ≤ w y) :
    MemLp id 2 ((2⁻¹ : ℝ≥0∞) • (graphPlan T₁ μ + graphPlan T₂ μ)).snd ∧
      IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((2⁻¹ : ℝ≥0∞) • (graphPlan T₁ μ + graphPlan T₂ μ)) μ
        ((2⁻¹ : ℝ≥0∞) • (graphPlan T₁ μ + graphPlan T₂ μ)).snd := by
  set π := (2⁻¹ : ℝ≥0∞) • (graphPlan T₁ μ + graphPlan T₂ μ)
  have : IsFiniteMeasure π := ⟨by
    rw [smul_apply, add_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 two_pos)
      (ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, measure_lt_top _ _⟩)⟩
  -- `π` is carried by the closed set of pairs `(x, y)` with `y ∈ ∂w(x)`, where `‖y‖ ≤ L`.
  set C : Set (E × E) :=
    (⋂ y, {z : E × E | w z.1 + ⟪y - z.1, z.2⟫ ≤ w y}) ∩ {z | ‖z.2‖ ≤ L}
  have hC : MeasurableSet C := by
    refine (IsClosed.inter (isClosed_iInter fun y => isClosed_le ?_ continuous_const)
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)).measurableSet
    exact (hwL.continuous.comp continuous_fst).add
      ((continuous_const.sub continuous_fst).inner continuous_snd)
  have hπC : ∀ᵐ z ∂π, z ∈ C := by
    refine ae_smul_graphPlan_add_graphPlan_iff.2
      ⟨(ae_graphPlan_iff hT₁.aemeasurable hC).2 (ae_of_all _ fun x => ?_),
        (ae_graphPlan_iff hT₂.aemeasurable hC).2 (ae_of_all _ fun x => ?_)⟩
    · exact ⟨mem_iInter.2 fun y => hT₁w x y, hwL.norm_le_of_forall_add_inner_le (hT₁w x)⟩
    · exact ⟨mem_iInter.2 fun y => hT₂w x y, hwL.norm_le_of_forall_add_inner_le (hT₂w x)⟩
  have hν : MemLp id 2 π.snd := by
    refine MemLp.of_bound aestronglyMeasurable_id L ?_
    have hb : ∀ᵐ y ∂π.snd, ‖y‖ ≤ L := by
      rw [Measure.snd, ae_map_iff measurable_snd.aemeasurable
        (isClosed_le continuous_norm continuous_const).measurableSet]
      filter_upwards [hπC] with z hz using hz.2
    exact hb
  have hπ : IsCoupling π μ π.snd := ⟨fst_smul_graphPlan_add_graphPlan hT₁ hT₂, rfl⟩
  refine ⟨hν, hπ.isOptimalCoupling_of_ae_mem_subdifferential hμ hν
    (u := fun x => (w x : EReal)) (hπC.mono fun z hz => ?_)⟩
  rw [mem_subdifferential_coe_iff]
  simpa only [innerₗ_apply_apply, mem_ofPred_eq] using mem_iInter.1 hz.1

end AveragePlan

/-- **Regularity is necessary for transport maps** (the necessity half of Ambrosio–Gigli,
Theorem 1.26). Let `μ` be a finite measure with finite second moment on a finite-dimensional real
inner product space. If `μ` is not regular, there are a target `ν` with finite second moment and an
optimal plan `π` from `μ` to `ν` for the cost `‖x - y‖ ^ 2 / 2` that is induced by no map. -/
theorem exists_isOptimalCoupling_ne_graphPlan_of_not_isTransportRegular [BorelSpace E]
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) (hreg : ¬ IsTransportRegular μ) :
    ∃ (ν : Measure E) (π : Measure (E × E)), MemLp id 2 ν ∧
      IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν ∧
      ∀ T : E → E, π ≠ graphPlan T μ := by
  simp only [isTransportRegular_iff, not_forall] at hreg
  obtain ⟨S, hS, hμS⟩ := hreg
  obtain ⟨v, φ, ψ, hφ, hψ, hSeq, hφv, hψv⟩ := hS.exists_convexOn_eq
  -- Some compact piece `A = S ∩ closedBall 0 n` of `S` has positive mass.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ (S ∩ Metric.closedBall 0 n) ≠ 0 := by
    by_contra! h
    refine hμS (measure_mono_null (fun x hx => ?_) (measure_iUnion_null h))
    exact mem_iUnion.2 ⟨⌈‖x‖⌉₊, hx, mem_closedBall_zero_iff.2 (Nat.le_ceil _)⟩
  have hAc : IsCompact (S ∩ Metric.closedBall (0 : E) n) :=
    (isCompact_closedBall 0 _).inter_left hS.isClosed
  obtain ⟨w, L, T₁, T₂, hwL, hT₁, hT₂, hT₁w, hT₂w, hne⟩ :=
    exists_measurable_forall_add_inner_le_ne hφ hψ hφv hψv hAc fun x hx => by
      have hx' : x ∈ {x | φ x = ψ x} := hSeq ▸ hx.1
      exact hx'
  -- The average of the two graph plans is optimal and induced by no map.
  obtain ⟨hν, hπ⟩ := isOptimalCoupling_smul_graphPlan_add_graphPlan hμ hT₁ hT₂ hwL hT₁w hT₂w
  exact ⟨_, _, hν, hπ, smul_graphPlan_add_graphPlan_ne_graphPlan hT₁ hT₂ hn hne⟩

/-- **Sources with optimal transport maps are regular.** Let `μ` be a finite measure with finite
second moment on a finite-dimensional real inner product space. If, for every target `ν` with
finite second moment, every optimal plan from `μ` to `ν` for the cost `‖x - y‖ ^ 2 / 2` is the
graph plan of a map, then `μ` is regular. -/
theorem isTransportRegular_of_forall_exists_eq_graphPlan [BorelSpace E] [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ)
    (h : ∀ (ν : Measure E) (π : Measure (E × E)), MemLp id 2 ν →
      IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν →
      ∃ T : E → E, π = graphPlan T μ) :
    IsTransportRegular μ := by
  by_contra hreg
  obtain ⟨ν, π, hν, hπ, hne⟩ :=
    exists_isOptimalCoupling_ne_graphPlan_of_not_isTransportRegular hμ hreg
  obtain ⟨T, hT⟩ := h ν π hν hπ
  exact hne T hT

end TauCeti
