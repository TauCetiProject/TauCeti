/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Coercivity
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
public import Mathlib.Data.EReal.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance.Energy
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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

private theorem integral_mul_sq_zero (c b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ c * s ^ 2) volume 0 b ∧
      (∫ s in 0..b, c * s ^ 2) = c * b ^ 3 / 3 := by
  refine ⟨(continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 b, ?_⟩
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring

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
  intervalIntegrable : IntervalIntegrable (fun s ↦ (g (T - s ^ 2)).inner (α s)
    (curveVelocity I α s) (curveVelocity I α s) / 2 +
      2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s)) volume 0 b

variable (I g) in
/-- The action values of admissible curves between the two endpoints at square time `b`. -/
def reducedActionValues (T b : ℝ) (p q : M) : Set ℝ :=
  (fun α ↦ regularizedReducedAction I g T α 0 b) '' {α | IsReducedActionPath I g T b p q α}

/-- An admissible action value is realized by a square-time path with the given endpoints. -/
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

/-- Negative square time admits no action values. -/
@[simp]
theorem reducedActionValues_eq_empty_of_neg (hb : b < 0) :
    reducedActionValues I g T b p q = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨_, α, hα, rfl⟩
  exact (not_le_of_gt hb) hα.nonneg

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

/-- Square time maps the nonnegative parameter interval into the backward slab. -/
theorem mapsTo_sub_sq_Icc_sqrt {τ : ℝ} (hτ : 0 ≤ τ) :
    MapsTo (fun s ↦ T - s ^ 2) (Icc 0 (Real.sqrt τ)) (Icc (T - τ) T) := by
  intro s hs
  have hss := (pow_le_pow_left₀ hs.1 hs.2 2).trans_eq (Real.sq_sqrt hτ)
  exact ⟨sub_le_sub_left hss _, sub_le_self _ (sq_nonneg s)⟩

private theorem forall_Ioo_sub_sq_of_forall_Icc {τ : ℝ} {P : ℝ → Prop} (hτ : 0 ≤ τ)
    (h : ∀ t ∈ Icc (T - τ) T, P t) : ∀ s ∈ Ioo 0 (Real.sqrt τ), P (T - s ^ 2) :=
  fun s hs ↦ h (T - s ^ 2) (mapsTo_sub_sq_Icc_sqrt hτ (Ioo_subset_Icc_self hs))

/-- The square-time map takes the interval from zero to `b` into the backward slab of length
`b²`. -/
private theorem mapsTo_sub_sq_Icc_sq {b : ℝ} (hb : 0 ≤ b) :
    MapsTo (fun s ↦ T - s ^ 2) (Icc 0 b) (Icc (T - b ^ 2) T) := by
  simpa only [Real.sqrt_sq hb] using
    (mapsTo_sub_sq_Icc_sqrt (T := T) (sq_nonneg b))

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
      heq (mapsTo_sub_sq_Icc_sq hα.nonneg (Ioo_subset_Icc_self hs))
    have ha : IsReducedActionPath I g₂ T b p q α :=
      ⟨hα.nonneg, hα.source, hα.target, hα.continuousOn, hα.contMDiffOn, by
        apply hα.intervalIntegrable.congr_uIoo
        rw [uIoo_of_le hα.nonneg]
        intro s hs
        simp only [ht s hs]⟩
    refine ⟨α, ha, ?_⟩
    simp only [regularizedReducedAction_def]
    apply intervalIntegral.integral_congr_Ioo_of_le hα.nonneg
    intro s hs
    simp only [ht s hs]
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
  obtain ⟨hpoly, heval⟩ := integral_mul_sq_zero (2 * R) b
  have hpoint : ∀ᵐ s ∂(volume.restrict (Ioo 0 b)),
      2 * R * s ^ 2 ≤ (g (T - s ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) / 2 +
        2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s) := by
    filter_upwards [hR] with s hs
    have hscalar := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * s ^ 2 by positivity)
    have hkin : 0 ≤ (g (T - s ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) :=
      (g (T - s ^ 2)).toRiemannianMetric.inner_self_nonneg (α s) (curveVelocity I α s)
    nlinarith only [hscalar, hkin]
  rw [regularizedReducedAction_def]
  have h := intervalIntegral.integral_mono_ae_restrict hα.nonneg hpoly hα.intervalIntegrable
    (by rwa [← restrict_Ioo_eq_restrict_Icc])
  rwa [heval] at h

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
      ((regularizedReducedAction I g T α 0 (Real.sqrt τ) / (2 * Real.sqrt τ) : ℝ) : EReal) := by
  rw [reducedDistance_eq_iInf_of_pos_of_subset hτ hslab]
  exact iInf_le (fun a : reducedActionValues I g T (Real.sqrt τ) p q ↦
    ((a.val / (2 * Real.sqrt τ) : ℝ) : EReal)) ⟨_, hα.action_mem⟩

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

/-- At positive backward time, endpoints separated by infinite reference distance have
infinite reduced distance. -/
theorem reducedDistance_eq_top_of_edist_eq_top {τ : ℝ} (hτ : 0 < τ) (hpq : edist p q = ⊤) :
    reducedDistance I g S T p q τ = ⊤ := by
  apply (reducedDistance_eq_top_iff hτ).mpr
  right
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨_, α, hα, rfl⟩
  have hb := Real.sqrt_nonneg τ
  have hconn := isPreconnected_Icc.image α hα.continuousOn
  have hp : p ∈ α '' Icc 0 (Real.sqrt τ) := ⟨0, ⟨le_rfl, hb⟩, hα.source⟩
  have hq : q ∈ α '' Icc 0 (Real.sqrt τ) := ⟨_, ⟨hb, le_rfl⟩, hα.target⟩
  have hfin := hconn.subset_isClopen Metric.isClopen_eball_top
    ⟨p, hp, Metric.mem_eball_self ENNReal.zero_lt_top⟩ hq
  exact lt_irrefl _ (hpq ▸ Metric.mem_eball'.1 hfin)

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


/-- The reference distance bounds an admissible action from below under a lower scalar
curvature bound and an upper comparison of reference kinetic energy to evolving energy. -/
theorem IsReducedActionPath.sub_le_regularizedReducedAction (hα : IsReducedActionPath I g T b p q α)
    (hb : 0 < b) {K Q : ℝ} (hQ : 0 < Q)
    (hR : ∀ᵐ s ∂(volume.restrict (Ioo 0 b)), -K ≤ (g (T - s ^ 2)).scalarCurvature (α s))
    (hkin : ∀ᵐ s ∂(volume.restrict (Ioo 0 b)), ‖curveVelocity I α s‖ ^ 2 ≤
      Q * (g (T - s ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s)) :
    (edist p q).toReal ^ 2 / (2 * b * Q) - 2 * K * b ^ 3 / 3 ≤
      regularizedReducedAction I g T α 0 b := by
  have hmeas : AEStronglyMeasurable (fun s ↦ ‖curveVelocity I α s‖ ^ 2)
      (volume.restrict (uIoc 0 b)) := by
    rw [uIoc_of_le hb.le, ← restrict_Ioo_eq_restrict_Ioc]
    have hcont : ContinuousOn (fun s ↦ ‖curveVelocity I α s‖ ^ 2) (Ioo 0 b) :=
      (hα.contMDiffOn.continuousOn_norm_curveVelocity isOpen_Ioo).fun_pow 2
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  obtain ⟨hE, hbound⟩ :=
    intervalIntegrable_sq_norm_curveVelocity_and_energy_le_of_kinetic_comparison
      hb.le hQ.le hα.intervalIntegrable hR hkin hmeas
  simp only [zero_pow (by norm_num : (3 : ℕ) ≠ 0), sub_zero] at hbound
  have henergy : 0 ≤ energy I α 0 b := by
    rw [energy_def]
    exact div_nonneg (intervalIntegral.integral_nonneg hb.le (fun _ _ ↦ sq_nonneg _)) (by norm_num)
  have h := TauCeti.IsRiemannianManifold.holderOnWith_of_two_mul_energy_le
    hα.continuousOn hα.contMDiffOn hE (le_refl (2 * energy I α 0 b))
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have h1 : b ∈ Icc 0 b := ⟨hb.le, le_rfl⟩
  have hreal := h.edist_toReal_le h0 h1
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ← Real.sqrt_eq_rpow,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.dist_eq] at hreal
  simp only [hα.source, hα.target, zero_sub, abs_neg, abs_of_pos hb] at hreal
  have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * energy I α 0 b),
    Real.sq_sqrt hb.le] at hs
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ (by positivity : 0 < 2 * b * Q)).mpr
  nlinarith only [hs, mul_le_mul_of_nonneg_right hbound (show 0 ≤ 2 * b by positivity)]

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
  rw [reducedDistance_eq_iInf_of_pos_of_subset hτ hslab]
  refine le_iInf ?_
  rintro ⟨_, α, hα, rfl⟩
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
    (htime : MapsTo (fun s ↦ T - s ^ 2) (Icc 0 b) S) :
    ∃ α : ℝ → M, IsReducedActionPath I g T b p q α ∧
      ∀ s : ℝ, ‖curveVelocity I α s‖ = (edist p q).toReal / b := by
  obtain ⟨α, hα0, hαb, hα, hn⟩ :=
    exists_contMDiff_norm_curveVelocity_eq_edist_toReal_div (I := I) (a := 0) hb hpq
  have hV : ContMDiff 𝓘(ℝ) I.tangent 0
      (fun s ↦ TotalSpace.mk' E (α s) (curveVelocity I α s)) := by
    have hLift : curveVelocityLift I α = fun s ↦ TotalSpace.mk' E (α s) (curveVelocity I α s) :=
      funext (curveVelocityLift_apply α)
    rw [← hLift]
    exact hα.contMDiff_curveVelocityLift (show (0 : ℕ∞ω) + 1 ≤ 2 by norm_num)
  have ht : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 0 (fun s : ℝ ↦ T - s ^ 2) :=
    contMDiff_const.sub (contMDiff_id.pow 2)
  have hkin : ContinuousOn (fun s ↦ (g (T - s ^ 2)).inner (α s)
      (curveVelocity I α s) (curveVelocity I α s)) (Icc 0 b) := by
    exact (hg.contMDiffOn_inner_comp (by simp) ht.contMDiffOn htime hV.contMDiffOn
      hV.contMDiffOn).continuousOn
  have hslab : Icc (T - b ^ 2) T ⊆ S := by
    intro t ht'
    have hle : T - t ≤ b ^ 2 := by linarith only [ht'.1]
    have hs := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hb.le)
    have hmem : Real.sqrt (T - t) ∈ Icc 0 b := ⟨Real.sqrt_nonneg _, hs⟩
    have hback : T - (Real.sqrt (T - t)) ^ 2 ∈ S := htime hmem
    rwa [Real.sq_sqrt (sub_nonneg.mpr ht'.2), sub_sub_cancel] at hback
  have hpot : ContinuousOn (fun s ↦ (g (T - s ^ 2)).scalarCurvature (α s)) (Icc 0 b) :=
    (continuousOn_scalarCurvature_Icc g (hg.mono hslab)).comp
      (ht.continuous.continuousOn.prodMk hα.continuous.continuousOn)
      (fun _ hs ↦ ⟨mapsTo_sub_sq_Icc_sq hb.le hs, mem_univ _⟩)
  refine ⟨α, ⟨hb.le, hα0, hαb, hα.continuous.continuousOn,
    (hα.of_le (by norm_num)).contMDiffOn, ?_⟩, by simpa only [sub_zero] using hn⟩
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hb.le]
  exact (hkin.div_const 2).add
    (((continuous_const.mul (continuous_id.pow 2)).continuousOn).mul hpot)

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
  obtain ⟨α, hα, hnorm⟩ := exists_isReducedActionPath_norm_curveVelocity_eq
    hb hpq hg ((mapsTo_sub_sq_Icc_sqrt hτ.le).mono_right hslab)
  let B : ℝ := A * ((edist p q).toReal / b) ^ 2 / 2
  obtain ⟨hpoly, hpoly_eval⟩ := integral_mul_sq_zero (2 * K) b
  have hint : IntervalIntegrable (fun s : ℝ ↦ B + (2 * K) * s ^ 2) volume 0 b :=
    intervalIntegrable_const.add hpoly
  have hpoint : ∀ᵐ s ∂(volume.restrict (Ioo 0 b)),
      (g (T - s ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) / 2 +
        2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s) ≤ B + (2 * K) * s ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs₁ := mul_le_mul_of_nonneg_left (hR s hs (α s)) (show 0 ≤ 2 * s ^ 2 by positivity)
    have hs₂ := hkin s hs (α s) (curveVelocity I α s)
    rw [hnorm] at hs₂
    dsimp only [B]
    nlinarith only [hs₁, hs₂]
  have ha := intervalIntegral.integral_mono_ae_restrict hb.le hα.intervalIntegrable hint
    (by rwa [← restrict_Ioo_eq_restrict_Icc])
  have heval : (∫ s in 0..b, B + (2 * K) * s ^ 2) = B * b + 2 * K * b ^ 3 / 3 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hpoly,
      intervalIntegral.integral_const, hpoly_eval, smul_eq_mul]
    ring
  rw [heval, ← regularizedReducedAction_def] at ha
  have ht : 0 ≤ 2 * b := by positivity
  refine (hα.reducedDistance_le hτ hslab).trans (EReal.coe_le_coe
    ((div_le_div_of_nonneg_right ha ht).trans_eq ?_))
  rw [← hsq]
  dsimp only [B]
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
  have hRs := forall_Ioo_sub_sq_of_forall_Icc hτ.le hR
  have hkin' := forall_Ioo_sub_sq_of_forall_Icc hτ.le hkin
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
    have hRs := forall_Ioo_sub_sq_of_forall_Icc hτ.le hRτ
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

end TauCeti.Manifold
