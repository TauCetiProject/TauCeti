/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SingularSet.CMinusC
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.Analysis.Convex.Subgradient.Measurable
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.Analysis.Convex.Subgradient.Lipschitz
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

This file proves both directions. Regularity is sufficient by Zajíček's covering of the
non-differentiability points of a convex function by countably many `c - c` hypersurfaces
(`TauCeti.exists_countable_isCMinusCHypersurface_cover_not_subsingleton_subdifferential`), which
also covers the frontier of a convex set. So under a regular `μ` every extended-real convex
function never taking the value `⊥` is finite near, and differentiable at, almost every point of
its effective domain
(`TauCeti.IsTransportRegular.ae_eventually_ne_top_and_differentiableAt_toReal`), and Brenier's
theorem applies: the optimal plan from `μ` is unique and is the graph plan of the gradient of a
convex function (`TauCeti.exists_isKantorovichOptimalTransportMap_gradient_of_isTransportRegular`).

Regularity is also necessary. If `μ` charges a `c - c` hypersurface `S`, then
`S = {φ = ψ}` for convex `φ` and `ψ` whose subgradients have components `1` and `0` along a unit
vector `v` (`TauCeti.IsCMinusCHypersurface.exists_convexOn_eq`). On a compact piece of `S` of
positive mass, the convex function `φ ⊔ ψ` has two measurably chosen subgradients, one of `φ` and
one of `ψ`. Replacing `φ ⊔ ψ` by a globally Lipschitz convex minorant that agrees with it on that
piece (`ConvexOn.exists_convexOn_lipschitzWith_le`) keeps them subgradients and bounds all
subgradients. The average of the two graph plans of these selections is concentrated on a
subdifferential graph, hence optimal by Knott and Smith's criterion, while its target is bounded.
Since the two selections differ on a set of positive mass, the plan is induced by no map
(`TauCeti.exists_isOptimalCoupling_ne_graphPlan_of_not_isTransportRegular`).

Together these give Ambrosio–Gigli's Theorem 1.26
(`TauCeti.isTransportRegular_iff_forall_exists_isOptimalCoupling_iff_eq_graphPlan`). The file also
records the sources known to be regular: measures vanishing on globally Lipschitz graphs over
hyperplanes, and measures absolutely continuous with respect to an additive Haar measure.

## Main definitions

* `TauCeti.IsTransportRegular μ`: `μ` gives mass `0` to every `c - c` hypersurface.

## Main statements

* `TauCeti.IsTransportRegular.ae_differentiableAt` and
  `TauCeti.IsTransportRegular.ae_eventually_ne_top_and_differentiableAt_toReal`: under a regular
  measure, convex functions never taking the value `⊥` are differentiable almost everywhere on
  their effective domain;
* `TauCeti.exists_isKantorovichOptimalTransportMap_gradient_of_isTransportRegular`: Brenier's
  theorem for a regular source;
* `TauCeti.isTransportRegular_iff_forall_exists_isOptimalCoupling_iff_eq_graphPlan`: a probability
  measure with finite second moment is regular exactly when, for every target with finite second
  moment, the optimal quadratic plan is unique and induced by a map;
* `TauCeti.isTransportRegular_of_null_lipschitz_graphs` and
  `TauCeti.isTransportRegular_of_absolutelyContinuous_addHaar`: measures vanishing on Lipschitz
  hypersurface graphs, and measures absolutely continuous with respect to an additive Haar
  measure, are regular;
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
* L. Zajíček, *On the differentiation of convex functions in finite and infinite dimensional
  spaces*, Czechoslovak Mathematical Journal 29 (1979), 340–348.
* M. Knott and C. S. Smith, *On the optimal mapping of distributions*, J. Optim. Theory Appl. 43
  (1984), 39--49.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Gradient RealInnerProductSpace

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

/-- **Regular measures see no multivalued subdifferential.** On a separable real inner product
space, under a regular measure, a convex `f : E → EReal` has at most one subgradient at almost every
point. -/
theorem IsTransportRegular.ae_subsingleton_subdifferential [TopologicalSpace.SeparableSpace E]
    (hμ : IsTransportRegular μ) {f : E → EReal} (hf : Convex ℝ {r : E × ℝ | f r.1 ≤ r.2}) :
    ∀ᵐ x ∂μ, (subdifferential (innerₗ E) f x).Subsingleton := by
  obtain ⟨𝒮, h𝒮, hS, hcover⟩ :=
    exists_countable_isCMinusCHypersurface_cover_not_subsingleton_subdifferential hf
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    ((measure_sUnion_null_iff h𝒮).2 fun S hS' => hμ S (hS S hS'))] with x hx
  by_contra hnot
  exact hx (hcover hnot)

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
theorem isTransportRegular_of_absolutelyContinuous_addHaar [BorelSpace E] {ρ : Measure E}
    [ρ.IsAddHaarMeasure] (hμ : μ ≪ ρ) : IsTransportRegular μ :=
  isTransportRegular_of_null_lipschitz_graphs fun _ hv _ _ hg =>
    hμ (measure_range_add_smul_eq_zero_of_dimH_add_one_le
      (fun _ _ hdim => ρ.addHaar_eq_zero_of_dimH_add_one_le_finrank hdim) hv hg)

section Sufficiency

/-- A regular measure gives mass `0` to the frontier of every convex set. -/
theorem IsTransportRegular.measure_frontier_eq_zero (hμ : IsTransportRegular μ) {C : Set E}
    (hC : Convex ℝ C) : μ (frontier C) = 0 := by
  obtain ⟨𝒮, h𝒮, hS, hcover⟩ := hC.exists_countable_isCMinusCHypersurface_cover_frontier
  exact measure_mono_null hcover ((measure_sUnion_null_iff h𝒮).2 fun S hS' => hμ S (hS S hS'))

/-- **Convex functions are differentiable almost everywhere under a regular measure.** Let
`f : E → EReal` have convex real epigraph and never take the value `⊥`. Under a regular measure,
at almost every point `x` of `{x | f x ≠ ⊤}`, `f` is finite on a neighbourhood of `x` and its real
representative is differentiable at `x`. -/
theorem IsTransportRegular.ae_eventually_ne_top_and_differentiableAt_toReal
    (hμ : IsTransportRegular μ) {f : E → EReal} (hf : Convex ℝ {r : E × ℝ | f r.1 ≤ r.2})
    (hbot : ∀ x, f x ≠ ⊥) :
    ∀ᵐ x ∂μ, f x ≠ ⊤ →
      (∀ᶠ x' in 𝓝 x, f x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' => (f x').toReal) x := by
  have hint : ∀ᵐ x ∂μ, x ∈ {x | f x ≠ ⊤} → x ∈ interior {x | f x ≠ ⊤} :=
    (interior_ae_eq_of_null_frontier
      (hμ.measure_frontier_eq_zero (convex_setOf_ne_top hf))).symm.subset
  filter_upwards [hint, hμ.ae_subsingleton_subdifferential hf] with x hint hsub hfx
  exact ⟨mem_interior_iff_mem_nhds.1 (hint hfx),
    (differentiableAt_toReal_iff_subsingleton_subdifferential hf hbot (hint hfx)).2 hsub⟩

/-- **Real convex functions are differentiable almost everywhere under a regular measure.** -/
theorem IsTransportRegular.ae_differentiableAt (hμ : IsTransportRegular μ) {u : E → ℝ}
    (hu : ConvexOn ℝ univ u) : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x := by
  filter_upwards [hμ.ae_eventually_ne_top_and_differentiableAt_toReal (f := fun x => (u x : EReal))
    (by simpa only [mem_univ, ite_true] using convexOn_iff_convex_epigraph_ite.1 hu)
    fun _ => EReal.coe_ne_bot _] with x hx
  simpa only [EReal.toReal_coe] using (hx (EReal.coe_ne_top _)).2

/-- **Brenier's theorem for regular sources** (the sufficiency half of Ambrosio–Gigli,
Theorem 1.26). Let `μ` be a regular probability measure and `ν` a measure on a finite-dimensional
real inner product space `E` whose optimal cost for `‖x - y‖ ^ 2 / 2` is finite. Then there is a
convex, lower semicontinuous `u : E → EReal` that never takes the value `⊥`, finite near and
differentiable at `μ`-almost every point, such that the gradient `∇ u` is an optimal transport map
from `μ` to `ν`, its graph plan is the only optimal plan, and every optimal transport map agrees
with it `μ`-almost everywhere. -/
theorem exists_isKantorovichOptimalTransportMap_gradient_of_isTransportRegular [BorelSpace E]
    [IsProbabilityMeasure μ] (hμ : IsTransportRegular μ)
    (hfin : transportCost (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞) :
    ∃ u : E → EReal, Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' => (u x').toReal) x) ∧
      IsKantorovichOptimalTransportMap (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        μ ν (∇ fun x => (u x).toReal) ∧
      (∀ π, IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν ↔
        π = graphPlan (∇ fun x => (u x).toReal) μ) ∧
      ∀ S : E → E,
        IsKantorovichOptimalTransportMap (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          μ ν S → S =ᵐ[μ] ∇ fun x => (u x).toReal :=
  exists_isKantorovichOptimalTransportMap_gradient_of_forall_convex_ae_differentiableAt
    (fun _ hu hbot => hμ.ae_eventually_ne_top_and_differentiableAt_toReal hu hbot) hfin

end Sufficiency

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
  -- On `A`, a subgradient selection of a minorant of `φ ⊔ ψ` touching it there is a subgradient
  -- selection of `w`; off `A` the selection `Tw` is used.
  have hpiece {T : E → E} {χ : E → ℝ} (hχ : χ ≤ φ ⊔ ψ) (hχA : ∀ x ∈ A, χ x = (φ ⊔ ψ) x)
      (hT : ∀ x y, χ x + ⟪y - x, T x⟫ ≤ χ y) (x y : E) :
      w x + ⟪y - x, A.piecewise T Tw x⟫ ≤ w y := by
    by_cases hx : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact hwsub x hx (T x) (fun y' => hχA x hx ▸ (hT x y').trans (hχ y')) y
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      exact hTws x y
  have hA' : MeasurableSet A := hA.isClosed.measurableSet
  refine ⟨w, L, A.piecewise Tφ Tw, A.piecewise Tψ Tw, hwL, hTφ.piecewise hA' hTw,
    hTψ.piecewise hA' hTw, hpiece le_sup_left (fun x hx => by simp [hAS x hx]) hTφs,
    hpiece le_sup_right (fun x hx => by simp [hAS x hx]) hTψs, fun x hx => ?_⟩
  rw [piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ hx]
  intro h
  have h₁ := hφv x _ (hTφs x)
  rw [h, hψv x _ (hTψs x)] at h₁
  exact zero_ne_one h₁

section AveragePlan

variable [BorelSpace E] {T₁ T₂ : E → E}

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
  set C : Set (E × E) := {z : E × E | ∀ y, w z.1 + ⟪y - z.1, z.2⟫ ≤ w y} ∩ {z | ‖z.2‖ ≤ L}
  have hC : MeasurableSet C :=
    (hwL.continuous.isClosed_setOf_forall_add_inner_le.inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)).measurableSet
  have hπC : ∀ᵐ z ∂π, z ∈ C := by
    refine ((Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)).trans ae_add_measure_iff).2
      ⟨(ae_graphPlan_iff hT₁.aemeasurable hC).2 (ae_of_all _ fun x => ?_),
        (ae_graphPlan_iff hT₂.aemeasurable hC).2 (ae_of_all _ fun x => ?_)⟩
    · exact ⟨hT₁w x, hwL.norm_le_of_forall_add_inner_le (hT₁w x)⟩
    · exact ⟨hT₂w x, hwL.norm_le_of_forall_add_inner_le (hT₂w x)⟩
  have hν : MemLp id 2 π.snd := by
    refine MemLp.of_bound aestronglyMeasurable_id L ?_
    have hb : ∀ᵐ y ∂π.snd, ‖y‖ ≤ L := by
      rw [Measure.snd, ae_map_iff measurable_snd.aemeasurable
        (isClosed_le continuous_norm continuous_const).measurableSet]
      filter_upwards [hπC] with z hz using hz.2
    exact hb
  have hπ : IsCoupling π μ π.snd :=
    ⟨(isCoupling_smul_graphPlan_add_graphPlan hT₁.aemeasurable hT₂.aemeasurable).fst_eq, rfl⟩
  refine ⟨hν, hπ.isOptimalCoupling_of_ae_mem_subdifferential hμ hν
    (u := fun x => (w x : EReal)) (hπC.mono fun z hz => ?_)⟩
  rw [mem_subdifferential_coe_iff]
  simpa only [innerₗ_apply_apply, mem_ofPred_eq] using hz.1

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
  obtain ⟨v, φ, ψ, -, hφ, hψ, hSeq, hφv, hψv⟩ := hS.exists_convexOn_eq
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
  exact ⟨_, _, hν, hπ, smul_graphPlan_add_graphPlan_ne_graphPlan hT₁.aemeasurable
    hT₂.aemeasurable hn hne⟩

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

/-- **Regular sources are exactly those with unique optimal transport maps** (Ambrosio–Gigli,
Theorem 1.26). A probability measure `μ` with finite second moment on a finite-dimensional real
inner product space is regular if and only if, for every probability measure `ν` with finite
second moment, there is a map `T` whose graph plan is the only optimal plan from `μ` to `ν` for
the cost `‖x - y‖ ^ 2 / 2`. -/
theorem isTransportRegular_iff_forall_exists_isOptimalCoupling_iff_eq_graphPlan [BorelSpace E]
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    IsTransportRegular μ ↔ ∀ ν : Measure E, IsProbabilityMeasure ν → MemLp id 2 ν →
      ∃ T : E → E, ∀ π,
        IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) π μ ν ↔
          π = graphPlan T μ := by
  refine ⟨fun hreg ν _ hν => ?_, fun h => isTransportRegular_of_forall_exists_eq_graphPlan hμ
    fun ν π hν hπ => ?_⟩
  · -- Finite second moments make the product plan, hence the optimal cost, finite.
    have hfin : transportCost (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((transportCost_le_lintegral
        (isCoupling_prod μ ν) _).trans_eq ((isCoupling_prod μ ν).lintegral_norm_sub_sq_div_two
          hμ hν))
    obtain ⟨u, -, -, -, -, -, hu, -⟩ :=
      exists_isKantorovichOptimalTransportMap_gradient_of_isTransportRegular hreg hfin
    exact ⟨_, hu⟩
  · have := hπ.toIsCoupling.isProbabilityMeasure_right
    obtain ⟨T, hT⟩ := h ν this hν
    exact ⟨T, (hT π).1 hπ⟩

end TauCeti
