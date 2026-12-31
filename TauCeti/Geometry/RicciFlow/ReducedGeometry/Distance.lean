/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Coercivity
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
public import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.Curve
import TauCeti.Geometry.Manifold.Riemannian.Distance.Energy
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Connected.EMetricSpace
import TauCeti.Topology.Order.Interval.Basic

/-!
# Reduced distance as an endpoint action infimum

Perelman's reduced distance is the infimum of the regularized backward action
with prescribed endpoints, divided by twice the square root of backward time.
Admissible curves have nonnegative square time, are continuous at the time endpoints
and differentiable in the interior, and have integrable action density. A positive
backward slab must belong to the time set of the metric family. The extended-real infimum allows
infinite values. A lower bound on scalar curvature and comparison with a
reference metric bound the infimum from below.

Endpoints in different finite-distance components give value `⊤`. On valid slabs an empty
action set gives `⊤`, an unbounded-below action set gives `⊥`, and a nonempty, bounded-below
action set gives its normalized real infimum.

## Main results

* `reducedDistance`: the normalized infimum of the admissible action values.
* `le_reducedDistance_iff`: characterization of lower bounds by admissible paths.
* `IsReducedActionPath.le_regularizedReducedAction_of_weighted_kinetic_comparison`: a lower
  bound on action from almost-everywhere weighted kinetic and scalar-potential comparisons.
* `le_reducedDistance_of_kinetic_comparison` and `reducedDistance_le_of_kinetic_comparison`:
  estimates from comparison with a reference metric.
* `reducedDistance_eq_edist_toReal_sq_div_of_static`: the static comparison equals `d² / (4τ)`.
* `tendsto_four_mul_reducedDistance_of_kinetic_comparison`: the rescaled short-time limit.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold TauCeti Topology

namespace TauCeti.Manifold

section Action

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T b : ℝ} {p q : M} {α : ℝ → M}
variable (I g) in
/-- An admissible square-time curve for the reduced action has prescribed endpoints and
integrable action density. The differentiability requirement is interior to the interval. -/
structure IsReducedActionPath (T b : ℝ) (p q : M) (α : ℝ → M) : Prop where
  /-- The square-time interval has its endpoints in increasing order. -/
  nonneg : 0 ≤ b
  source : α 0 = p
  target : α b = q
  continuousOn : ContinuousOn α (Icc 0 b)
  contMDiffOn : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo 0 b)
  intervalIntegrable : IntervalIntegrable (regularizedReducedActionDensity g T α) volume 0 b

variable (I g) in
/-- The action values of admissible curves between the two endpoints at square time `b`. -/
def reducedActionValues (T b : ℝ) (p q : M) : Set ℝ :=
  (fun α ↦ regularizedReducedAction I g T α 0 b) '' {α | IsReducedActionPath I g T b p q α}

/-- An admissible action value is realized by a square-time path with the given endpoints. -/
@[simp]
theorem mem_reducedActionValues_iff {a : ℝ} :
    a ∈ reducedActionValues I g T b p q ↔
      ∃ α, IsReducedActionPath I g T b p q α ∧ regularizedReducedAction I g T α 0 b = a :=
  Iff.rfl

variable (I g) in
open Classical in
/-- Within the flow's time domain, the reduced distance is the extended-real infimum of
normalized square-time path actions. It is `⊤` outside the permitted positive backward slabs. -/
def reducedDistance (S : Set ℝ) (T : ℝ) (p q : M) (τ : ℝ) : EReal :=
  if 0 < τ ∧ Icc (T - τ) T ⊆ S then
    ⨅ a : reducedActionValues I g T (Real.sqrt τ) p q, ((a.val / (2 * Real.sqrt τ) : ℝ) : EReal)
  else ⊤

/-- On a positive backward slab in the time domain, reduced distance is the normalized infimum. -/
theorem reducedDistance_eq_iInf_of_pos_of_subset {τ : ℝ} (hτ : 0 < τ) (hslab : Icc (T - τ) T ⊆ S) :
    reducedDistance I g S T p q τ =
      ⨅ a : reducedActionValues I g T (Real.sqrt τ) p q,
        ((a.val / (2 * Real.sqrt τ) : ℝ) : EReal) :=
  ite_eq_left ⟨hτ, hslab⟩

/-- On a positive backward slab in the time domain, a value is below the reduced distance
exactly when it bounds every normalized admissible action from below. -/
theorem le_reducedDistance_iff {τ : ℝ} {L : EReal} (hτ : 0 < τ)
    (hslab : Icc (T - τ) T ⊆ S) :
    L ≤ reducedDistance I g S T p q τ ↔ ∀ α : ℝ → M,
      IsReducedActionPath I g T (Real.sqrt τ) p q α →
        L ≤ ((regularizedReducedAction I g T α 0 (Real.sqrt τ) /
          (2 * Real.sqrt τ) : ℝ) : EReal) := by
  rw [reducedDistance_eq_iInf_of_pos_of_subset hτ hslab, le_iInf_iff]
  constructor
  · intro h α hα
    exact h ⟨_, ⟨α, hα, rfl⟩⟩
  · rintro h ⟨_, α, hα, rfl⟩
    exact h α hα

/-- Negative square time admits no action values. -/
@[simp]
theorem reducedActionValues_eq_empty_of_neg (hb : b < 0) :
    reducedActionValues I g T b p q = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨_, α, hα, rfl⟩
  exact (not_le_of_gt hb) hα.nonneg

/-- Reduced distance is infinite unless the backward slab is positive and inside the time domain. -/
theorem reducedDistance_eq_top_of_invalid_slab {τ : ℝ} (h : ¬ (0 < τ ∧ Icc (T - τ) T ⊆ S)) :
    reducedDistance I g S T p q τ = ⊤ := by
  simp only [reducedDistance, ite_eq_right h]

/-- A slab outside the flow's time domain is assigned infinite reduced distance. -/
@[simp]
theorem reducedDistance_eq_top_of_not_subset {τ : ℝ} (h : ¬ Icc (T - τ) T ⊆ S) :
    reducedDistance I g S T p q τ = ⊤ := by
  simp [reducedDistance, h]

/-- Nonpositive backward time is assigned infinite reduced distance. -/
@[simp]
theorem reducedDistance_eq_top_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) :
    reducedDistance I g S T p q τ = ⊤ := by
  simp [reducedDistance, not_lt.mpr hτ]

/-- The admissible action values depend only on the metric values on the square-time slab. -/
theorem reducedActionValues_congr
    {h : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hgh : EqOn g h (Icc (T - b ^ 2) T)) :
    reducedActionValues I g T b p q = reducedActionValues I h T b p q := by
  have transfer {g₁ g₂ : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
      (heq : EqOn g₁ g₂ (Icc (T - b ^ 2) T)) :
      reducedActionValues I g₁ T b p q ⊆ reducedActionValues I g₂ T b p q := by
    intro a ha
    obtain ⟨α, hα, rfl⟩ := mem_reducedActionValues_iff.mp ha
    have ht (s : ℝ) (hs : s ∈ Ioo 0 b) : g₁ (T - s ^ 2) = g₂ (T - s ^ 2) :=
      heq (Real.mapsTo_sub_sq_Icc hα.nonneg (Ioo_subset_Icc_self hs))
    have ha : IsReducedActionPath I g₂ T b p q α :=
      ⟨hα.nonneg, hα.source, hα.target, hα.continuousOn, hα.contMDiffOn, by
        apply hα.intervalIntegrable.congr_uIoo
        rw [uIoo_of_le hα.nonneg]
        intro s hs
        simp only [regularizedReducedActionDensity_def, ht s hs]⟩
    refine ⟨α, ha, ?_⟩
    simp only [regularizedReducedAction_def]
    apply intervalIntegral.integral_congr_Ioo_of_le hα.nonneg
    intro s hs
    simp only [regularizedReducedActionDensity_def, ht s hs]
  exact (transfer hgh).antisymm (transfer hgh.symm)

/-- Reduced distance is independent of how either metric family is extended off the slab. -/
theorem reducedDistance_congr
    {h : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {τ : ℝ}
    (hgh : EqOn g h (Icc (T - τ) T)) :
    reducedDistance I g S T p q τ = reducedDistance I h S T p q τ := by
  by_cases ht : 0 < τ ∧ Icc (T - τ) T ⊆ S
  · have heq : reducedActionValues I g T (Real.sqrt τ) p q =
        reducedActionValues I h T (Real.sqrt τ) p q :=
      reducedActionValues_congr (by rwa [Real.sq_sqrt ht.1.le])
    rw [reducedDistance_eq_iInf_of_pos_of_subset ht.1 ht.2,
      reducedDistance_eq_iInf_of_pos_of_subset ht.1 ht.2]
    exact congrArg (fun A : Set ℝ ↦ ⨅ a : A, ((a.val / (2 * Real.sqrt τ) : ℝ) : EReal)) heq
  · simp only [reducedDistance, ite_eq_right ht]

/-- An admissible path supplies an action value. -/
theorem IsReducedActionPath.action_mem (hα : IsReducedActionPath I g T b p q α) :
    regularizedReducedAction I g T α 0 b ∈ reducedActionValues I g T b p q :=
  ⟨α, hα, rfl⟩

/-- Every admissible action value is bounded below by the integrated scalar lower bound. -/
theorem IsReducedActionPath.le_regularizedReducedAction (hα : IsReducedActionPath I g T b p q α)
    {R : ℝ}
    (hR : ∀ᵐ s ∂(volume.restrict (Ioo 0 b)), R ≤ (g (T - s ^ 2)).scalarCurvature (α s)) :
    2 * R * b ^ 3 / 3 ≤ regularizedReducedAction I g T α 0 b := by
  have hpoly : IntervalIntegrable (fun s : ℝ ↦ (2 * R) * s ^ 2) volume 0 b :=
    (intervalIntegral.intervalIntegrable_pow 2).const_mul _
  have hpoint : ∀ᵐ s ∂(volume.restrict (Ioo 0 b)),
      2 * R * s ^ 2 ≤ regularizedReducedActionDensity g T α s := by
    filter_upwards [hR] with s hs
    have hscalar := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * s ^ 2 by positivity)
    have hkin : 0 ≤ (g (T - s ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) :=
      (g (T - s ^ 2)).toRiemannianMetric.inner_self_nonneg (α s) (curveVelocity I α s)
    rw [regularizedReducedActionDensity_def]
    nlinarith only [hscalar, hkin]
  rw [regularizedReducedAction_def]
  have h := intervalIntegral.integral_mono_ae_restrict hα.nonneg hpoly hα.intervalIntegrable
    (by rwa [← restrict_Ioo_eq_restrict_Icc])
  norm_num only [intervalIntegral.integral_const_mul, integral_pow, zero_pow, sub_zero,
    ← mul_div_assoc] at h
  exact h

/-- A spatially uniform lower scalar bound makes the endpoint action values bounded below. -/
theorem bddBelow_reducedActionValues_of_scalar_lower_bound {R : ℝ}
    (hR : ∀ s ∈ Ioo 0 b, ∀ x : M, R ≤ (g (T - s ^ 2)).scalarCurvature x) :
    BddBelow (reducedActionValues I g T b p q) := by
  refine ⟨2 * R * b ^ 3 / 3, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  apply hα.le_regularizedReducedAction
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hR s hs (α s)

/-- An admissible competitor bounds reduced distance from above at positive backward time. -/
theorem IsReducedActionPath.reducedDistance_le {τ : ℝ} (hτ : 0 < τ)
    (hslab : Icc (T - τ) T ⊆ S)
    (hα : IsReducedActionPath I g T (Real.sqrt τ) p q α) :
    reducedDistance I g S T p q τ ≤
      ((regularizedReducedAction I g T α 0 (Real.sqrt τ) / (2 * Real.sqrt τ) : ℝ) : EReal) :=
  (le_reducedDistance_iff hτ hslab).mp le_rfl α hα

/-- At positive square time, an admissible path bounds reduced distance by its normalized action. -/
theorem IsReducedActionPath.reducedDistance_sq_le (hα : IsReducedActionPath I g T b p q α)
    (hb : 0 < b) (hslab : Icc (T - b ^ 2) T ⊆ S) :
    reducedDistance I g S T p q (b ^ 2) ≤
      ((regularizedReducedAction I g T α 0 b / (2 * b) : ℝ) : EReal) := by
  have hpath : IsReducedActionPath I g T (Real.sqrt (b ^ 2)) p q α :=
    (Real.sqrt_sq hb.le).symm ▸ hα
  simpa only [Real.sqrt_sq hb.le] using hpath.reducedDistance_le (pow_pos hb 2) hslab

/-- A `C¹` curve is admissible if its square-time interval stays in the slab and its metric
and scalar curvature are continuous there. -/
theorem isReducedActionPath_of_contMDiffAt {c : ℝ} {α : ℝ → M}
    (hc : 0 ≤ c) (hslab : Icc (T - c ^ 2) T ⊆ S)
    (hα : ∀ t ∈ Icc 0 c, ContMDiffAt 𝓘(ℝ) I 1 α t)
    (hg : IsContinuousMetricFamilyOn g S)
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (S ×ˢ univ)) :
    IsReducedActionPath I g T c (α 0) (α c) α := by
  refine ⟨hc, rfl, rfl, fun t ht ↦ (hα t ht).continuousAt.continuousWithinAt,
    fun t ht ↦ (hα t ⟨ht.1.le, ht.2.le⟩).contMDiffWithinAt, ?_⟩
  have hden := continuousOn_regularizedReducedActionDensity hg
    (T := T) (fun t ht ↦ hslab (Real.mapsTo_sub_sq_Icc hc ht)) hα hR
  exact (uIcc_of_le hc ▸ hden).intervalIntegrable

/-- A nearby family of regular competitors with moving endpoints and positive elapsed
time bounds the reduced distance by its normalized action. The metric and scalar curvature
need only be continuous on a subset of the time domain that contains the nearby slabs. -/
theorem eventually_reducedDistance_le_regularizedReducedAction_div
    {ι : Type*} {l : Filter ι} {F : ι → ℝ → M}
    {σ : ι → M} {c : ι → ℝ} {U : Set ℝ} (hb : 0 < b) (hleftTime : U ∈ 𝓝 (T - b ^ 2))
    (hslab : Icc (T - b ^ 2) T ⊆ U) (hUS : U ⊆ S) (hc : Tendsto c l (𝓝 b))
    (hg : IsContinuousMetricFamilyOn g U)
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (U ×ˢ univ))
    (hleft : ∀ᶠ u in l, F u 0 = p) (hright : ∀ᶠ u in l, F u (c u) = σ u)
    (hslices : ∀ᶠ u in l, ∀ t ∈ Icc 0 (c u), ContMDiffAt 𝓘(ℝ) I 1 (F u) t) :
    ∀ᶠ u in l, reducedDistance I g S T p (σ u) (c u ^ 2) ≤
      ((regularizedReducedAction I g T (F u) 0 (c u) / (2 * c u) : ℝ) : EReal) := by
  have hcpos : ∀ᶠ u in l, 0 < c u := hc.eventually (lt_mem_nhds hb)
  have ht : Tendsto (fun u ↦ T - c u ^ 2) l (𝓝 (T - b ^ 2)) :=
    tendsto_const_nhds.sub (hc.pow 2)
  filter_upwards [hslices, hleft, hright, hcpos,
    ht.eventually_Icc_subset_of_mem_nhds_left hleftTime hslab] with u hsu hlu hru hcu hslu
  have hp : IsReducedActionPath I g T (c u) p (σ u) (F u) := by
    rw [← hru, ← hlu]
    exact isReducedActionPath_of_contMDiffAt hcu.le hslu hsu hg hR
  exact hp.reducedDistance_sq_le hcu (hslu.trans hUS)

/-- Reduced distance other than `⊤` forces positive backward time and a valid physical slab. -/
theorem pos_and_slab_subset_of_reducedDistance_ne_top {τ : ℝ}
    (h : reducedDistance I g S T p q τ ≠ ⊤) : 0 < τ ∧ Icc (T - τ) T ⊆ S :=
  not_not.mp (h ∘ reducedDistance_eq_top_of_invalid_slab)

/-- Attainment of reduced distance bounds the minimizing action by every admissible competitor. -/
theorem regularizedReducedAction_le_of_reducedDistance_eq {γ : ℝ → M}
    (hmin : reducedDistance I g S T p q (b ^ 2) =
      ((regularizedReducedAction I g T γ 0 b / (2 * b) : ℝ) : EReal))
    (hα : IsReducedActionPath I g T b p q α) :
    regularizedReducedAction I g T γ 0 b ≤ regularizedReducedAction I g T α 0 b := by
  obtain ⟨hb₂, hslab⟩ := pos_and_slab_subset_of_reducedDistance_ne_top
    (fun h ↦ EReal.coe_ne_top _ (hmin.symm.trans h))
  have hb : 0 < b := Real.sqrt_sq hα.nonneg ▸ Real.sqrt_pos.2 hb₂
  have hle := hα.reducedDistance_sq_le hb hslab
  rw [hmin, EReal.coe_le_coe_iff] at hle
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * b)).mp hle

/-- At positive backward time, reduced distance is `⊤` for an invalid slab or an empty
admissible action set. -/
theorem reducedDistance_eq_top_iff {τ : ℝ} (hτ : 0 < τ) :
    reducedDistance I g S T p q τ = ⊤ ↔
      ¬ Icc (T - τ) T ⊆ S ∨ reducedActionValues I g T (Real.sqrt τ) p q = ∅ := by
  by_cases hslab : Icc (T - τ) T ⊆ S
  · rw [or_iff_right (fun h ↦ h hslab)]
    constructor
    · intro h
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨_, α, hα, rfl⟩
      exact (EReal.coe_lt_top _).not_ge (h ▸ hα.reducedDistance_le hτ hslab)
    · intro h
      rw [reducedDistance_eq_iInf_of_pos_of_subset hτ hslab, h]
      exact top_unique (le_iInf fun a ↦ a.property.elim)
  · simp [reducedDistance, hslab]

/-- At positive backward time, reduced distance is `⊥` exactly when the actions are
unbounded below. -/
theorem reducedDistance_eq_bot_iff {τ : ℝ} (hτ : 0 < τ) (hslab : Icc (T - τ) T ⊆ S) :
    reducedDistance I g S T p q τ = ⊥ ↔
      ¬ BddBelow (reducedActionValues I g T (Real.sqrt τ) p q) := by
  rw [reducedDistance_eq_iInf_of_pos_of_subset hτ hslab]
  have hb : 0 < 2 * Real.sqrt τ := by positivity
  constructor
  · rintro h ⟨a, ha⟩
    have hlo : ((a / (2 * Real.sqrt τ) : ℝ) : EReal) ≤
        ⨅ v : reducedActionValues I g T (Real.sqrt τ) p q,
          ((v.val / (2 * Real.sqrt τ) : ℝ) : EReal) :=
      le_iInf fun v ↦ EReal.coe_le_coe (div_le_div_of_nonneg_right (ha v.property) hb.le)
    exact (EReal.bot_lt_coe _).not_ge (h ▸ hlo)
  · intro h
    by_contra hne
    let L := ⨅ v : reducedActionValues I g T (Real.sqrt τ) p q,
      ((v.val / (2 * Real.sqrt τ) : ℝ) : EReal)
    apply h
    refine ⟨L.toReal * (2 * Real.sqrt τ), fun a ha ↦ ?_⟩
    apply (le_div_iff₀ hb).mp
    have hle : L ≤ ((a / (2 * Real.sqrt τ) : ℝ) : EReal) :=
      iInf_le (fun v : reducedActionValues I g T (Real.sqrt τ) p q ↦
        ((v.val / (2 * Real.sqrt τ) : ℝ) : EReal)) ⟨a, ha⟩
    exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal_le hne).trans hle)

/-- A uniform scalar lower bound on the backward slab excludes negative infinite reduced
distance, including when there is no competitor or the slab is invalid. -/
theorem reducedDistance_ne_bot_of_scalar_lower_bound {τ R : ℝ}
    (hR : ∀ t ∈ Icc (T - τ) T, ∀ z, R ≤ (g t).scalarCurvature z) :
    reducedDistance I g S T p q τ ≠ ⊥ := by
  by_cases hs : 0 < τ ∧ Icc (T - τ) T ⊆ S
  swap
  · rw [reducedDistance_eq_top_of_invalid_slab hs]
    exact top_ne_bot
  intro hbot
  exact (reducedDistance_eq_bot_iff hs.1 hs.2).mp hbot
    (bddBelow_reducedActionValues_of_scalar_lower_bound (Real.forall_Ioo_sub_sq_of_forall_Icc hR))

/-- A nonempty action set with a real lower bound recovers the real normalized infimum. -/
theorem reducedDistance_eq_coe_csInf_div {τ : ℝ} (hτ : 0 < τ)
    (hslab : Icc (T - τ) T ⊆ S)
    (hne : (reducedActionValues I g T (Real.sqrt τ) p q).Nonempty)
    (hbdd : BddBelow (reducedActionValues I g T (Real.sqrt τ) p q)) :
    reducedDistance I g S T p q τ =
      ((sInf (reducedActionValues I g T (Real.sqrt τ) p q) / (2 * Real.sqrt τ) : ℝ) : EReal) := by
  set a := sInf (reducedActionValues I g T (Real.sqrt τ) p q)
  have hb : 0 < 2 * Real.sqrt τ := by positivity
  apply le_antisymm
  · have hbot : reducedDistance I g S T p q τ ≠ ⊥ :=
      fun h ↦ (reducedDistance_eq_bot_iff hτ hslab).mp h hbdd
    have htop : reducedDistance I g S T p q τ ≠ ⊤ :=
      fun h ↦ ((reducedDistance_eq_top_iff hτ).mp h).elim (fun hs ↦ hs hslab) hne.ne_empty
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    apply (le_div_iff₀ hb).mpr
    apply le_csInf hne
    rintro _ ⟨α, hα, rfl⟩
    exact (le_div_iff₀ hb).mp
      (EReal.toReal_le_toReal (hα.reducedDistance_le hτ hslab) hbot (EReal.coe_ne_top _))
  · rw [reducedDistance_eq_iInf_of_pos_of_subset hτ hslab]
    exact le_iInf fun v ↦ EReal.coe_le_coe
      (div_le_div_of_nonneg_right (csInf_le hbdd v.property) hb.le)

end Action

section Component

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T : ℝ} {p q : M}

/-- Endpoints separated by infinite reference distance have infinite reduced distance
at every backward time. -/
theorem reducedDistance_eq_top_of_edist_eq_top {τ : ℝ} (hpq : edist p q = ⊤) :
    reducedDistance I g S T p q τ = ⊤ := by
  by_cases hτ : 0 < τ
  · apply (reducedDistance_eq_top_iff hτ).mpr
    right
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨_, α, hα, rfl⟩
    have hb := Real.sqrt_nonneg τ
    have hconn := isPreconnected_Icc.image α hα.continuousOn
    have hp : p ∈ α '' Icc 0 (Real.sqrt τ) := ⟨0, ⟨le_rfl, hb⟩, hα.source⟩
    have hq : q ∈ α '' Icc 0 (Real.sqrt τ) := ⟨_, ⟨hb, le_rfl⟩, hα.target⟩
    exact hconn.edist_ne_top' hp hq hpq
  · exact reducedDistance_eq_top_of_nonpos (not_lt.mp hτ)

end Component

section ReferenceMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {S : Set ℝ} {T b : ℝ} {p q : M} {α : ℝ → M}

/-- An almost-everywhere positive weight with interval integrable reciprocal gives an action lower
bound. The kinetic and scalar comparisons need only hold almost everywhere on the path. -/
theorem IsReducedActionPath.le_regularizedReducedAction_of_weighted_kinetic_comparison
    (hα : IsReducedActionPath I g T b p q α) (hb : 0 < b) {w R : ℝ → ℝ}
    (hpos : ∀ᵐ s ∂(volume.restrict (Ioo 0 b)), 0 < w s)
    (hinv : IntervalIntegrable (fun s ↦ (w s)⁻¹) volume 0 b)
    (hpot : IntervalIntegrable (fun s ↦ 2 * s ^ 2 * R s) volume 0 b)
    (hscalar : ∀ᵐ s ∂(volume.restrict (Ioo 0 b)), R s ≤ (g (T - s ^ 2)).scalarCurvature (α s))
    (hmetric : ∀ᵐ s ∂(volume.restrict (Ioo 0 b)), w s * ‖curveVelocity I α s‖ ^ 2 ≤
      (g (T - s ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s)) :
    (edist p q).toReal ^ 2 / (2 * ∫ s in 0..b, (w s)⁻¹) + (∫ s in 0..b, 2 * s ^ 2 * R s) ≤
      regularizedReducedAction I g T α 0 b := by
  let V (s : ℝ) := w s * ‖curveVelocity I α s‖ ^ 2
  let P (s : ℝ) := 2 * s ^ 2 * R s
  have hL := hα.intervalIntegrable
  have hpoint : ∀ᵐ s ∂(volume.restrict (Ioo 0 b)),
      V s / 2 + P s ≤ regularizedReducedActionDensity g T α s := by
    filter_upwards [hscalar, hmetric] with s hs hm
    have hp := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * s ^ 2)
    rw [regularizedReducedActionDensity_def]
    exact add_le_add (div_le_div_of_nonneg_right hm two_pos.le) hp
  have hV : IntervalIntegrable V volume 0 b := by
    have hmeas : AEStronglyMeasurable V (volume.restrict (uIoc 0 b)) := by
      rw [uIoc_of_le hb.le, ← restrict_Ioo_eq_restrict_Ioc]
      have hw : AEMeasurable w (volume.restrict (Ioo 0 b)) :=
        aemeasurable_inv_iff.mp (hinv.1.mono_set Ioo_subset_Ioc_self).aemeasurable
      have hspeed := (hα.contMDiffOn.continuousOn_norm_curveVelocity isOpen_Ioo).fun_pow 2
      exact hw.aestronglyMeasurable.mul (hspeed.aestronglyMeasurable measurableSet_Ioo)
    apply ((hL.sub hpot).const_mul 2).mono_fun' hmeas
    rw [uIoc_of_le hb.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hpoint, hpos] with s hs hws
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hws.le
      (sq_nonneg ‖curveVelocity I α s‖))]
    linarith only [hs]
  have hhalf := hV.div_const 2
  have hcmp := intervalIntegral.integral_mono_ae_restrict hb.le (hhalf.add hpot) hL
    (by rwa [← restrict_Ioo_eq_restrict_Icc])
  rw [intervalIntegral.integral_add hhalf hpot, intervalIntegral.integral_div] at hcmp
  have hW := TauCeti.intervalIntegral.integral_pos_of_ae_pos
    ((Measure.measure_Ioo_pos volume).2 hb).ne' hinv (hpos.mono fun _ hs ↦ inv_pos.2 hs)
  have hbound :=
    IsRiemannianManifold.edist_toReal_sq_le_integral_mul_sq_norm_curveVelocity_mul_integral_inv
    hb.le hα.continuousOn hα.contMDiffOn hpos hinv hV
  rw [hα.source, hα.target] at hbound
  have hcost : (edist p q).toReal ^ 2 / (2 * ∫ s in 0..b, (w s)⁻¹) ≤
      (∫ s in 0..b, V s) / 2 := by
    apply (div_le_iff₀ (mul_pos two_pos hW)).2
    calc
      _ ≤ (∫ s in 0..b, V s) * (∫ s in 0..b, (w s)⁻¹) := hbound
      _ = _ := by ring
  rw [regularizedReducedAction_def]
  exact (add_le_add hcost (le_refl (∫ s in 0..b, P s))).trans hcmp

/-- The reference distance bounds an admissible action from below under a lower scalar
curvature bound and an upper comparison of reference kinetic energy to evolving energy. -/
theorem IsReducedActionPath.sub_le_regularizedReducedAction (hα : IsReducedActionPath I g T b p q α)
    (hb : 0 < b) {K Q : ℝ} (hQ : 0 < Q)
    (hR : ∀ᵐ s ∂(volume.restrict (Ioo 0 b)), -K ≤ (g (T - s ^ 2)).scalarCurvature (α s))
    (hkin : ∀ᵐ s ∂(volume.restrict (Ioo 0 b)), ‖curveVelocity I α s‖ ^ 2 ≤
      Q * (g (T - s ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s)) :
    (edist p q).toReal ^ 2 / (2 * b * Q) - 2 * K * b ^ 3 / 3 ≤
      regularizedReducedAction I g T α 0 b := by
  have hpoly : (fun s : ℝ ↦ 2 * s ^ 2 * (-K)) = fun s ↦ (-(2 * K)) * s ^ 2 := by
    funext s
    ring
  have hpot : IntervalIntegrable (fun s : ℝ ↦ 2 * s ^ 2 * (-K)) volume 0 b := by
    rw [hpoly]
    exact (intervalIntegral.intervalIntegrable_pow 2).const_mul _
  have h := hα.le_regularizedReducedAction_of_weighted_kinetic_comparison hb
    (w := fun _ ↦ Q⁻¹) (R := fun _ ↦ -K) (Filter.Eventually.of_forall fun _ ↦ inv_pos.2 hQ)
    intervalIntegrable_const hpot hR
    (hkin.mono fun s hs ↦ by
      rw [← div_eq_inv_mul, div_le_iff₀ hQ, mul_comm]
      exact hs)
  simp only [inv_inv, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hpoly,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num : (3 : ℕ) ≠ 0),
    sub_zero] at h
  convert h using 1
  ring

/-- The reduced distance is bounded below by reference distance and scalar curvature
comparisons that hold throughout the backward slab. -/
theorem le_reducedDistance_of_kinetic_comparison {τ K Q : ℝ} (hτ : 0 < τ) (hQ : 0 < Q)
    (hslab : Icc (T - τ) T ⊆ S)
    (hR : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, -K ≤ (g (T - s ^ 2)).scalarCurvature x)
    (hkin : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, ∀ v : TangentSpace I x,
      ‖v‖ ^ 2 ≤ Q * (g (T - s ^ 2)).inner x v v) :
    (((edist p q).toReal ^ 2 / (4 * τ * Q) - K * τ / 3 : ℝ) : EReal) ≤
      reducedDistance I g S T p q τ := by
  have hb := Real.sqrt_pos.2 hτ
  have hsq := Real.sq_sqrt hτ.le
  refine (le_reducedDistance_iff hτ hslab).mpr fun α hα ↦ ?_
  apply EReal.coe_le_coe
  have hbound : (edist p q).toReal ^ 2 / (2 * Real.sqrt τ * Q) -
      2 * K * Real.sqrt τ ^ 3 / 3 ≤
      regularizedReducedAction I g T α 0 (Real.sqrt τ) := by
    apply hα.sub_le_regularizedReducedAction hb hQ
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hR s hs (α s)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hkin s hs (α s) (curveVelocity I α s)
  calc
    (edist p q).toReal ^ 2 / (4 * τ * Q) - K * τ / 3 =
      ((edist p q).toReal ^ 2 / (2 * Real.sqrt τ * Q) - 2 * K * Real.sqrt τ ^ 3 / 3) /
        (2 * Real.sqrt τ) := by
        conv_lhs => rw [← hsq]
        field_simp [ne_of_gt hb, ne_of_gt hQ]
        ring
    _ ≤ _ := div_le_div_of_nonneg_right hbound (by positivity)

end ReferenceMetric

section GeodesicComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {T b : ℝ} {p q : M}

local instance isContinuousRiemannianBundle_reducedGeometryDistance :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- A complete reference extended metric yields an admissible curve with constant reference
speed between endpoints at finite distance. -/
theorem exists_isReducedActionPath_norm_curveVelocity_eq
    (hb : 0 < b) (hpq : edist p q < ⊤) {S : Set ℝ} (hg : IsSmoothMetricFamilyOn g S)
    (hslab : Icc (T - b ^ 2) T ⊆ S) :
    ∃ α : ℝ → M, IsReducedActionPath I g T b p q α ∧
      ∀ s : ℝ, ‖curveVelocity I α s‖ = (edist p q).toReal / b := by
  obtain ⟨α, hα0, hαb, hα, hn⟩ :=
    exists_contMDiff_norm_curveVelocity_eq_edist_toReal_div (I := I) (a := 0) hb hpq
  refine ⟨α, ?_, by simpa only [sub_zero] using hn⟩
  simpa only [hα0, hαb] using isReducedActionPath_of_contMDiffAt (S := Icc (T - b ^ 2) T)
    hb.le subset_rfl
    (fun s _ ↦ (hα.of_le one_le_two).contMDiffAt (x := s))
    (hg.mono hslab).isContinuousMetricFamilyOn (continuousOn_scalarCurvature_Icc g (hg.mono hslab))

/-- Finite-distance endpoints admit a `C²` curve on `[a, b]` with integrable density and an
upper action bound from the kinetic and scalar curvature comparisons on its interior. -/
theorem exists_contMDiff_regularizedReducedAction_le_of_kinetic_comparison {a K A : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hpq : edist p q < ⊤)
    {S : Set ℝ} (hg : IsContinuousMetricFamilyOn g S)
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (S ×ˢ univ))
    (hslab : Icc (T - b ^ 2) T ⊆ S)
    (hR : ∀ s ∈ Ioo a b, ∀ x : M, (g (T - s ^ 2)).scalarCurvature x ≤ K)
    (hkin : ∀ s ∈ Ioo a b, ∀ x : M, ∀ v : TangentSpace I x,
      (g (T - s ^ 2)).inner x v v ≤ A * ‖v‖ ^ 2) :
    ∃ α : ℝ → M, α a = p ∧ α b = q ∧ ContMDiff 𝓘(ℝ) I 2 α ∧
      IntervalIntegrable (regularizedReducedActionDensity g T α) volume a b ∧
      regularizedReducedAction I g T α a b ≤
        A * (edist p q).toReal ^ 2 / (2 * (b - a)) + 2 * K * (b ^ 3 - a ^ 3) / 3 := by
  obtain ⟨α, hαa, hαb, hα, hnorm⟩ := exists_contMDiff_norm_curveVelocity_eq_edist_toReal_div
    (I := I) hab hpq
  have ht := (Real.mapsTo_sub_sq_Icc (T := T) (ha.trans hab.le)).mono
    (Icc_subset_Icc_left ha) hslab
  have hαi : IntervalIntegrable (regularizedReducedActionDensity g T α) volume a b :=
    (continuousOn_regularizedReducedActionDensity hg ht
      (fun s _ ↦ (hα.of_le one_le_two).contMDiffAt (x := s)) hc).intervalIntegrable_of_Icc hab.le
  let L : ℝ := A * ((edist p q).toReal / (b - a)) ^ 2 / 2
  have hpoly : IntervalIntegrable (fun s : ℝ ↦ (2 * K) * s ^ 2) volume a b :=
    (intervalIntegral.intervalIntegrable_pow 2).const_mul _
  have hint : IntervalIntegrable (fun s : ℝ ↦ L + (2 * K) * s ^ 2) volume a b :=
    intervalIntegrable_const.add hpoly
  have hpoint : ∀ᵐ s ∂(volume.restrict (Ioo a b)),
      regularizedReducedActionDensity g T α s ≤ L + (2 * K) * s ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs₁ := mul_le_mul_of_nonneg_left (hR s hs (α s)) (show 0 ≤ 2 * s ^ 2 by positivity)
    have hs₂ := hkin s hs (α s) (curveVelocity I α s)
    rw [hnorm] at hs₂
    rw [regularizedReducedActionDensity_def]
    dsimp only [L]
    nlinarith only [hs₁, hs₂]
  have hact := intervalIntegral.integral_mono_ae_restrict hab.le hαi hint
    (by rwa [← restrict_Ioo_eq_restrict_Icc])
  rw [← regularizedReducedAction_def, intervalIntegral.integral_add intervalIntegrable_const hpoly,
    intervalIntegral.integral_const] at hact
  norm_num only [intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul] at hact
  refine ⟨α, hαa, hαb, hα, hαi, hact.trans_eq ?_⟩
  dsimp only [L]
  field_simp [sub_ne_zero.mpr hab.ne']

/-- For endpoints at finite reference distance `d`, scalar curvature at most `K` and kinetic
metric at most `A` times the reference metric on the backward slab give the upper bound
`A d² / (4τ) + Kτ / 3` for reduced distance. -/
theorem reducedDistance_le_of_kinetic_comparison {τ K A : ℝ} (hτ : 0 < τ) (hpq : edist p q < ⊤)
    {S : Set ℝ} (hg : IsSmoothMetricFamilyOn g S)
    (hslab : Icc (T - τ) T ⊆ S)
    (hR : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, (g (T - s ^ 2)).scalarCurvature x ≤ K)
    (hkin : ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M, ∀ v : TangentSpace I x,
      (g (T - s ^ 2)).inner x v v ≤ A * ‖v‖ ^ 2) :
    reducedDistance I g S T p q τ ≤
      ((A * (edist p q).toReal ^ 2 / (4 * τ) + K * τ / 3 : ℝ) : EReal) := by
  set b := Real.sqrt τ
  have hb : 0 < b := Real.sqrt_pos.mpr hτ
  have hsq : b ^ 2 = τ := Real.sq_sqrt hτ.le
  have hg' := hg.mono hslab
  obtain ⟨α, hα₀, hαb, hα, hαi, hact⟩ :=
    exists_contMDiff_regularizedReducedAction_le_of_kinetic_comparison le_rfl hb hpq
      hg'.isContinuousMetricFamilyOn (continuousOn_scalarCurvature_Icc g hg')
      (by rw [hsq]) hR hkin
  have hpath : IsReducedActionPath I g T b p q α :=
    ⟨hb.le, hα₀, hαb, hα.continuous.continuousOn, (hα.of_le one_le_two).contMDiffOn, hαi⟩
  have ht : 0 ≤ 2 * b := by positivity
  refine (hpath.reducedDistance_le hτ hslab).trans (EReal.coe_le_coe
    ((div_le_div_of_nonneg_right hact ht).trans_eq ?_))
  rw [← hsq]
  norm_num only [zero_pow, sub_zero]
  field_simp [ne_of_gt hb]
  ring

/-- For endpoints at finite reference distance, if the kinetic metric is the reference metric
throughout the slab and scalar curvature vanishes, the reduced distance is the reference
distance squared divided by four times backward time. -/
theorem reducedDistance_eq_edist_toReal_sq_div_of_static {τ : ℝ} (hτ : 0 < τ) (hpq : edist p q < ⊤)
    {S : Set ℝ} (hg : IsSmoothMetricFamilyOn g S)
    (hslab : Icc (T - τ) T ⊆ S)
    (hR : ∀ t ∈ Icc (T - τ) T, ∀ x : M, (g t).scalarCurvature x = 0)
    (hkin : ∀ t ∈ Icc (T - τ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (g t).inner x v v = ‖v‖ ^ 2) :
    reducedDistance I g S T p q τ = (((edist p q).toReal ^ 2 / (4 * τ) : ℝ) : EReal) := by
  have hRs := Real.forall_Ioo_sub_sq_of_forall_Icc hR
  have hkin' := Real.forall_Ioo_sub_sq_of_forall_Icc hkin
  apply le_antisymm
  · have hu := reducedDistance_le_of_kinetic_comparison hτ hpq hg hslab
      (fun s hs x ↦ (hRs s hs x).le)
      (fun s hs x v ↦ ((hkin' s hs x v).trans (one_mul _).symm).le)
    simpa only [one_mul, zero_mul, zero_div, add_zero] using hu
  · have hl := le_reducedDistance_of_kinetic_comparison (p := p) (q := q)
      (K := 0) hτ zero_lt_one hslab
      (fun s hs x ↦ by simpa only [neg_zero] using (hRs s hs x).ge)
      (fun s hs x v ↦ by rw [hkin' s hs x v, one_mul])
    simpa only [mul_one, zero_mul, zero_div, sub_zero] using hl

/-- For endpoints at finite reference distance, the rescaled reduced distance converges to the
squared reference distance when the kinetic comparison factors tend to one on shrinking
backward slabs and scalar curvature remains bounded. -/
theorem tendsto_four_mul_reducedDistance_of_kinetic_comparison {K : ℝ}
    (hpq : edist p q < ⊤)
    {S : Set ℝ} (hg : IsSmoothMetricFamilyOn g S)
    {Q A : ℝ → ℝ} (hQ : Tendsto Q (𝓝[>] 0) (𝓝 1)) (hA : Tendsto A (𝓝[>] 0) (𝓝 1))
    (hslab : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Icc (T - τ) T ⊆ S)
    (hR : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (T - τ) T, ∀ x : M,
      |(g t).scalarCurvature x| ≤ K)
    (hkin : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ s ∈ Ioo 0 (Real.sqrt τ), ∀ x : M,
      ∀ v : TangentSpace I x,
        ‖v‖ ^ 2 ≤ Q τ * (g (T - s ^ 2)).inner x v v ∧
          (g (T - s ^ 2)).inner x v v ≤ A τ * ‖v‖ ^ 2) :
    Tendsto (fun τ ↦ 4 * τ * (reducedDistance I g S T p q τ).toReal)
      (𝓝[>] 0) (𝓝 ((edist p q).toReal ^ 2)) := by
  have hτ : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
  have hQpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < Q τ := hQ.eventually (lt_mem_nhds zero_lt_one)
  let d := (edist p q).toReal
  have hbounds : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      d ^ 2 / Q τ - 4 * K * τ ^ 2 / 3 ≤ 4 * τ * (reducedDistance I g S T p q τ).toReal ∧
        4 * τ * (reducedDistance I g S T p q τ).toReal ≤ A τ * d ^ 2 + 4 * K * τ ^ 2 / 3 := by
    filter_upwards [hτ, hQpos, hslab, hkin, hR] with τ hτ hQτ hslabτ hkinτ hRτ
    have hRs := Real.forall_Ioo_sub_sq_of_forall_Icc hRτ
    have hl := le_reducedDistance_of_kinetic_comparison (p := p) (q := q) hτ hQτ hslabτ
      (fun s hs x ↦ (abs_le.mp (hRs s hs x)).1) (fun s hs x v ↦ (hkinτ s hs x v).1)
    have hu := reducedDistance_le_of_kinetic_comparison hτ hpq hg hslabτ
      (fun s hs x ↦ (abs_le.mp (hRs s hs x)).2) (fun s hs x v ↦ (hkinτ s hs x v).2)
    have hmul : 0 < 4 * τ := mul_pos (by norm_num) hτ
    have hl' := EReal.toReal_le_toReal hl (EReal.coe_ne_bot _)
      ((hu.trans_lt (EReal.coe_lt_top _)).ne)
    have hu' := EReal.toReal_le_toReal hu ((EReal.bot_lt_coe _).trans_le hl).ne'
      (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hl' hu'
    constructor
    · convert mul_le_mul_of_nonneg_left hl' hmul.le using 1
      dsimp only [d]
      field_simp [ne_of_gt hτ, ne_of_gt hQτ]
    · convert mul_le_mul_of_nonneg_left hu' hmul.le using 1
      dsimp only [d]
      field_simp [ne_of_gt hτ]
  have ht : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpow := (tendsto_const_nhds (x := 4 * K)).mul (ht.pow 2)
  have hl := (tendsto_const_nhds (x := d ^ 2)).div hQ one_ne_zero |>.sub (hpow.div_const 3)
  have hu := (hA.mul (tendsto_const_nhds (x := d ^ 2))).add (hpow.div_const 3)
  have hl' : Tendsto (fun τ ↦ d ^ 2 / Q τ - 4 * K * τ ^ 2 / 3) (𝓝[>] 0) (𝓝 (d ^ 2)) := by
    simpa only [Pi.div_apply, div_one, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero] using hl
  have hu' : Tendsto (fun τ ↦ A τ * d ^ 2 + 4 * K * τ ^ 2 / 3) (𝓝[>] 0) (𝓝 (d ^ 2)) := by
    simpa only [one_mul, zero_pow two_ne_zero, mul_zero,
        zero_div, add_zero] using hu
  exact hl'.squeeze' hu' (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

end GeodesicComparison

section Joined

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {S : Set ℝ} {T : ℝ} {p q : M}

/-- For a continuous metric family with continuous, bounded-below scalar curvature on the slab,
joined endpoints have finite reduced distance: the real infimum of their admissible actions
divided by `2 * √τ`. -/
theorem reducedDistance_eq_coe_csInf_div_of_joined {τ R : ℝ}
    (hg : IsContinuousMetricFamilyOn g (Icc (T - τ) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc (T - τ) T ×ˢ univ))
    (hS : Icc (T - τ) T ⊆ S)
    (hτ : 0 < τ) (hpq : Joined p q)
    (hR : ∀ t ∈ Icc (T - τ) T, ∀ x : M, R ≤ (g t).scalarCurvature x) :
    reducedDistance I g S T p q τ =
      ((sInf (reducedActionValues I g T (Real.sqrt τ) p q) / (2 * Real.sqrt τ) : ℝ) : EReal) := by
  rcases hpq with ⟨γ⟩
  obtain ⟨η, hη, hη₀, hη₁⟩ := (isPreconnected_range γ.continuous).exists_contMDiff_curve
    (I := I) (n := 1) ⟨0, γ.source⟩ ⟨1, γ.target⟩
  have hb := Real.sqrt_pos.mpr hτ
  have hα : ContMDiff 𝓘(ℝ) I 1 (fun s ↦ η (s / Real.sqrt τ)) :=
    hη.comp (contDiff_id.div_const (Real.sqrt τ)).contMDiff
  have hpath := isReducedActionPath_of_contMDiffAt (S := Icc (T - τ) T) (T := T) hb.le
    (by rw [Real.sq_sqrt hτ.le]) (fun s _ ↦ hα.contMDiffAt (x := s))
    hg hc
  rw [zero_div, div_self hb.ne', hη₀ 0 le_rfl, hη₁ 1 le_rfl] at hpath
  exact reducedDistance_eq_coe_csInf_div hτ hS ⟨_, hpath.action_mem⟩
    (bddBelow_reducedActionValues_of_scalar_lower_bound (Real.forall_Ioo_sub_sq_of_forall_Icc hR))

variable [CompactSpace M]

/-- For a continuous metric family with continuous scalar curvature on the positive backward slab
`[T - τ, T] ⊆ S` on a compact manifold, joined endpoints have finite reduced distance: the real
infimum of the admissible actions divided by `2 * √τ`. -/
theorem reducedDistance_eq_coe_csInf_div_of_compact {τ : ℝ}
    (hg : IsContinuousMetricFamilyOn g (Icc (T - τ) T))
    (hc : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (Icc (T - τ) T ×ˢ univ))
    (hS : Icc (T - τ) T ⊆ S)
    (hτ : 0 < τ) (hpq : Joined p q) : reducedDistance I g S T p q τ =
      ((sInf (reducedActionValues I g T (Real.sqrt τ) p q) / (2 * Real.sqrt τ) : ℝ) : EReal) := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine reducedDistance_eq_coe_csInf_div_of_joined (R := -K) hg hc hS hτ hpq (fun t ht x ↦ ?_)
  exact (abs_le.mp (Real.norm_eq_abs _ ▸ hK (t, x) ⟨ht, mem_univ x⟩)).1

end Joined

end TauCeti.Manifold
