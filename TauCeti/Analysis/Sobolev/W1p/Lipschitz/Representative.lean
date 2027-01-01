/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.LipschitzDomain
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Convex
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder

/-!
# Lipschitz representatives of `W^{1,∞}` functions

Let `Ω` be a convex open subset of a finite-dimensional real inner product space. A function
`u ∈ W^{1,∞}(Ω)` has a representative that is Lipschitz on `Ω` with constant `‖∇u‖_∞`
(`TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex`). Being uniformly continuous, it
extends to `closure Ω`, with the same Lipschitz constant and the same supremum bound `‖u‖_∞`.
This defines a bounded linear map

`W^{1,∞}(Ω) → C^{0,1}(closure Ω)` (`TauCeti.W1p.lipschitzRepresentativeL`),

characterised by agreeing almost everywhere on `Ω` with `u`
(`TauCeti.W1p.lipschitzRepresentativeL_eq_iff`). Neither boundedness nor boundary regularity of
`Ω` is needed; convexity is what makes the local Lipschitz bound global. The higher-order
consequence `W^{k,∞} ⊆ C^{k-1,1}` is in `TauCeti.Analysis.Sobolev.Wkp.LipschitzRepresentative`.

Near a boundary point the same local bound gives Lipschitz representatives of zero-trace functions
that vanish at the point. If `u ∈ W^{1,p}_0(Ω)` has essentially bounded gradient near `x`, and `x`
is a limit of points outside a closed set containing `Ω`, then the precise representative of the
extension of `u` by zero is Lipschitz near `x` and vanishes at `x`
(`TauCeti.W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le`). A representative that is
`C¹` near `x` with bounded derivative is then itself Lipschitz near `x` and tends to `0` at `x`
(`TauCeti.W1p0.lipschitzOnWith_and_tendsto_of_contDiffOn`). On a bounded `Ω`, taking `x` outside
`closure Ω` with `Ω` inside the ball, a function of `W^{1,p}_0(Ω)` whose gradient agrees almost
everywhere with a continuous bounded field `g` has a representative that is `C¹` on `Ω` with
gradient `g` and Lipschitz on `Ω`
(`TauCeti.W1p0.exists_value_ae_eq_and_contDiffOn_and_lipschitzOnWith`).

On a bounded Lipschitz domain `Ω`, a function `u ∈ W^{1,p}(Ω)` with a continuous representative
`v` and a gradient that agrees almost everywhere with a field `g` continuous on `Ω` is
differentiable on `Ω` with derivative `g`, and Lipschitz there with constant `C (sup ‖g‖ + sup |v|)`
for a constant `C` depending only on `Ω`
(`TauCeti.W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq`). In particular a Hölder
representative whose gradient is Hölder on `Ω` is `C¹` and Lipschitz on `Ω`
(`TauCeti.W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq`). If `u` is
represented by an element `φ` of `C^{k+1,α}(Ω)`, then `∇u` agrees almost everywhere with a field
bounded by `‖φ‖` and `α`-Hölder on `closure Ω` with constant `C ‖φ‖`
(`TauCeti.W1p.exists_forall_gradient_ae_eq_and_holderOnWith_closure_of_ae_eq_extend`); this is how
boundary values in `C^{k+1,α}(Ω)` enter global gradient estimates with constants.

## Main declarations

* `TauCeti.W1p.lipschitzRepresentativeL`: the Lipschitz representative on `closure Ω` as a
  continuous linear map `W^{1,∞}(Ω) → C^{0,1}(closure Ω)`, with
  `TauCeti.W1p.lipschitzRepresentativeL_apply` (it is the precise representative on `Ω`),
  `TauCeti.W1p.ae_lipschitzRepresentativeL_eq`, `TauCeti.W1p.lipschitzRepresentativeL_eq_iff`,
  `TauCeti.W1p.lipschitzWith_lipschitzRepresentativeL` (the sharp constant `‖∇u‖_∞`),
  `TauCeti.W1p.norm_lipschitzRepresentativeL_apply_le` and
  `TauCeti.W1p.norm_lipschitzRepresentativeL_le` (operator norm at most `2`).
* `TauCeti.W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le`: a function of
  `W^{1,p}_0(Ω)` with essentially bounded gradient near a point `x` that is a limit of points
  outside a closed set `F ⊇ Ω` has a representative that is Lipschitz near `x` and vanishes at
  `x`.
* `TauCeti.W1p0.lipschitzOnWith_and_tendsto_of_contDiffOn`: near such a point, a `C¹`
  representative with bounded derivative is Lipschitz and tends to `0`.
* `TauCeti.W1p0.exists_value_ae_eq_and_contDiffOn_and_lipschitzOnWith`: on a bounded `Ω`, a
  function of `W^{1,p}_0(Ω)` whose gradient is continuous and bounded by `K` on `Ω` has a
  representative that is `C¹` and `K`-Lipschitz on `Ω`.
* `TauCeti.W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq`: on a bounded Lipschitz
  domain, a continuous representative of `u ∈ W^{1,p}(Ω)` bounded by `M` on `Ω`, whose gradient
  is continuous and bounded by `L` on `Ω`, is `C (L + M)`-Lipschitz on `Ω` for a constant `C`
  depending only on `Ω`.
* `TauCeti.W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq`: on a bounded
  Lipschitz domain, a Hölder representative of `u ∈ W^{1,p}(Ω)` whose gradient is Hölder on `Ω`
  is `C¹` and Lipschitz on `Ω`.
* `TauCeti.W1p.exists_forall_gradient_ae_eq_and_holderOnWith_closure_of_ae_eq_extend`: on a
  bounded Lipschitz domain, the gradient of `u ∈ W^{1,p}(Ω)` represented by `φ ∈ C^{k+1,α}(Ω)` is
  bounded by `‖φ‖` and `α`-Hölder on `closure Ω` with constant `C ‖φ‖`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.8.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal Gradient NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} (hΩ : Convex ℝ (Ω : Set E))
include hΩ

/-- **The Lipschitz representative on the closure.** On a convex domain, the precise
representative of `u ∈ W^{1,∞}(Ω)` extends to a function on `closure Ω` bounded by `‖u‖_∞` and
Lipschitz with constant `‖∇u‖_∞`. -/
private theorem W1p.exists_lipschitzRepresentative (u : W1p μ Ω ∞) :
    ∃ G : HolderSpace 1 (closure (Ω : Set E)) ℝ,
      (∀ x (hx : x ∈ Ω), G ⟨x, subset_closure hx⟩ = preciseRepresentative μ (W1p.value u) x) ∧
        LipschitzWith ‖W1p.gradient u‖₊ G ∧ ∀ x, ‖G x‖ ≤ ‖W1p.value u‖ := by
  set f := preciseRepresentative μ (W1p.value u)
  set s : Set (closure (Ω : Set E)) := {x | (x : E) ∈ Ω}
  -- The points of `Ω` are dense in `closure Ω`.
  have hd : Dense s := by
    rw [show s = range (inclusion subset_closure) from (range_inclusion _).symm]
    exact (denseRange_inclusion_iff _).2 subset_rfl
  -- On the points of `Ω`, the representative is Lipschitz with constant `‖∇u‖_∞`.
  have hL : HolderOnWith ‖W1p.gradient u‖₊ 1 (fun x : closure (Ω : Set E) ↦ f x) s := by
    rw [holderOnWith_one]
    have h := (W1p.lipschitzOnWith_preciseRepresentative_of_convex u hΩ subset_rfl).comp
      (LipschitzWith.subtypeVal (closure (Ω : Set E))).lipschitzOnWith
      (fun _ hx ↦ hx : MapsTo Subtype.val s (Ω : Set E))
    rw [mul_one] at h
    exact h
  obtain ⟨g, hg, hgf⟩ := hL.extend_of_dense hd
  have hgc : Continuous g := (holderWith_one.1 hg).continuous
  -- The bound by `‖u‖_∞` holds on the dense set `s`, hence everywhere.
  have hbd : ∀ x, ‖g x‖ ≤ ‖W1p.value u‖ := by
    have hcl : IsClosed {x | ‖g x‖ ≤ ‖W1p.value u‖} := isClosed_le hgc.norm continuous_const
    have hsub : s ⊆ {x | ‖g x‖ ≤ ‖W1p.value u‖} := fun x (hx : (x : E) ∈ Ω) ↦ by
      simpa [← hgf hx] using W1p.norm_preciseRepresentative_le u hx
    intro x
    exact hcl.closure_subset_iff.2 hsub (hd.closure_eq ▸ mem_univ x)
  let G : HolderSpace 1 (closure (Ω : Set E)) ℝ :=
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup g hgc _ hbd) ⟨_, hg⟩
  have hG : ⇑G = g := funext fun x ↦ HolderSpace.ofBoundedContinuousFunction_apply _ _ x
  refine ⟨G, fun x hx ↦ ?_, hG ▸ holderWith_one.1 hg, hG ▸ hbd⟩
  rw [hG]
  exact (hgf (x := ⟨x, subset_closure hx⟩) hx).symm

/-- The Lipschitz representative of `u` on `closure Ω`, chosen by
`W1p.exists_lipschitzRepresentative`. -/
private def W1p.lipschitzRepresentative (u : W1p μ Ω ∞) : HolderSpace 1 (closure (Ω : Set E)) ℝ :=
  (W1p.exists_lipschitzRepresentative hΩ u).choose

private theorem W1p.lipschitzRepresentative_spec (u : W1p μ Ω ∞) :
    (∀ x (hx : x ∈ Ω), W1p.lipschitzRepresentative hΩ u ⟨x, subset_closure hx⟩ =
        preciseRepresentative μ (W1p.value u) x) ∧
      LipschitzWith ‖W1p.gradient u‖₊ (W1p.lipschitzRepresentative hΩ u) ∧
        ∀ x, ‖W1p.lipschitzRepresentative hΩ u x‖ ≤ ‖W1p.value u‖ :=
  (W1p.exists_lipschitzRepresentative hΩ u).choose_spec

/-- The Lipschitz representative agrees almost everywhere on `Ω` with `u`. -/
private theorem W1p.ae_lipschitzRepresentative_eq (u : W1p μ Ω ∞) :
    ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, W1p.lipschitzRepresentative hΩ u ⟨x, subset_closure hx⟩ =
      W1p.value u x := by
  have h := W1p.ae_eq_preciseRepresentative u
  rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet] at h
  filter_upwards [h] with x hx hxΩ
  rw [(W1p.lipschitzRepresentative_spec hΩ u).1 x hxΩ, hx hxΩ]

/-- The Lipschitz representative is the only element of `C^{0,1}(closure Ω)` that agrees almost
everywhere on `Ω` with `u`. -/
private theorem W1p.lipschitzRepresentative_eq_of_ae_eq (u : W1p μ Ω ∞)
    {G : HolderSpace 1 (closure (Ω : Set E)) ℝ}
    (h : ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, G ⟨x, subset_closure hx⟩ = W1p.value u x) :
    W1p.lipschitzRepresentative hΩ u = G :=
  HolderSpace.ext <| congrFun <| Ω.isOpen.ext_closure_of_ae_eq (μ := μ)
    (HolderSpace.continuous _) (HolderSpace.continuous _) <| by
    filter_upwards [W1p.ae_lipschitzRepresentative_eq hΩ u, h] with x h₁ h₂ hx
    rw [h₁ hx, h₂ hx]

/-- **The Lipschitz representative** of `W^{1,∞}` functions on a convex domain `Ω`, as a bounded
linear map `W^{1,∞}(Ω) → C^{0,1}(closure Ω)`. On `Ω` it is the precise representative
(`TauCeti.W1p.lipschitzRepresentativeL_apply`); it is the only element of `C^{0,1}(closure Ω)`
agreeing almost everywhere on `Ω` with `u` (`TauCeti.W1p.lipschitzRepresentativeL_eq_iff`). -/
def W1p.lipschitzRepresentativeL : W1p μ Ω ∞ →L[ℝ] HolderSpace 1 (closure (Ω : Set E)) ℝ :=
  LinearMap.mkContinuous
    { toFun := W1p.lipschitzRepresentative hΩ
      map_add' u v := W1p.lipschitzRepresentative_eq_of_ae_eq hΩ (u + v) <| by
        filter_upwards [W1p.ae_lipschitzRepresentative_eq hΩ u,
          W1p.ae_lipschitzRepresentative_eq hΩ v,
          (ae_restrict_iff' Ω.isOpen.measurableSet).1 (W1p.value_add_ae u v)]
          with x h₁ h₂ h₃ hx
        rw [HolderSpace.add_apply, h₁ hx, h₂ hx, h₃ hx, Pi.add_apply]
      map_smul' c u := W1p.lipschitzRepresentative_eq_of_ae_eq hΩ (c • u) <| by
        filter_upwards [W1p.ae_lipschitzRepresentative_eq hΩ u,
          (ae_restrict_iff' Ω.isOpen.measurableSet).1 (W1p.value_smul_ae c u)]
          with x h₁ h₂ hx
        rw [RingHom.id_apply, HolderSpace.smul_apply, h₁ hx, h₂ hx, Pi.smul_apply] }
    2 fun u ↦ by
      obtain ⟨-, hL, hbd⟩ := W1p.lipschitzRepresentative_spec hΩ u
      refine (HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg _) hbd
        (holderWith_one.2 hL)).trans ?_
      rw [coe_nnNorm, two_mul]
      exact add_le_add (W1p.norm_value_le u) (W1p.norm_gradient_le u)

/-- On `Ω`, the Lipschitz representative is the precise representative. -/
theorem W1p.lipschitzRepresentativeL_apply (u : W1p μ Ω ∞) {x : E} (hx : x ∈ Ω) :
    W1p.lipschitzRepresentativeL hΩ u ⟨x, subset_closure hx⟩ =
      preciseRepresentative μ (W1p.value u) x :=
  (W1p.lipschitzRepresentative_spec hΩ u).1 x hx

/-- The Lipschitz representative agrees almost everywhere on `Ω` with `u`. -/
theorem W1p.ae_lipschitzRepresentativeL_eq (u : W1p μ Ω ∞) :
    ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, W1p.lipschitzRepresentativeL hΩ u ⟨x, subset_closure hx⟩ =
      W1p.value u x :=
  W1p.ae_lipschitzRepresentative_eq hΩ u

/-- The Lipschitz representative is the only element of `C^{0,1}(closure Ω)` that agrees almost
everywhere on `Ω` with `u`. -/
theorem W1p.lipschitzRepresentativeL_eq_iff (u : W1p μ Ω ∞)
    {G : HolderSpace 1 (closure (Ω : Set E)) ℝ} :
    W1p.lipschitzRepresentativeL hΩ u = G ↔
      ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, G ⟨x, subset_closure hx⟩ = W1p.value u x :=
  ⟨fun h ↦ h ▸ W1p.ae_lipschitzRepresentativeL_eq hΩ u,
    W1p.lipschitzRepresentative_eq_of_ae_eq hΩ u⟩

/-- **The sharp Lipschitz constant.** The Lipschitz representative of `u` is Lipschitz on
`closure Ω` with constant the essential supremum `‖∇u‖_∞` of the weak gradient. -/
theorem W1p.lipschitzWith_lipschitzRepresentativeL (u : W1p μ Ω ∞) :
    LipschitzWith ‖W1p.gradient u‖₊ (W1p.lipschitzRepresentativeL hΩ u) :=
  (W1p.lipschitzRepresentative_spec hΩ u).2.1

/-- The Lipschitz representative of `u` is bounded by `‖u‖_∞`. -/
theorem W1p.norm_lipschitzRepresentativeL_apply_le (u : W1p μ Ω ∞)
    (x : closure (Ω : Set E)) : ‖W1p.lipschitzRepresentativeL hΩ u x‖ ≤ ‖W1p.value u‖ :=
  (W1p.lipschitzRepresentative_spec hΩ u).2.2 x

/-- The Lipschitz representative on a convex domain, as an operator
`W^{1,∞}(Ω) → C^{0,1}(closure Ω)`, has norm at most `2`, whatever the domain. -/
theorem W1p.norm_lipschitzRepresentativeL_le :
    ‖W1p.lipschitzRepresentativeL (μ := μ) hΩ‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two _

omit hΩ in
/-- **A representative vanishing at a boundary point.** Let `Ω` lie in a closed set `F` and let
`x` be a limit of points outside `F`. If the weak gradient of `u ∈ W^{1,p}_0(Ω)` is essentially
bounded by `M` on `Ω ∩ B(x, ρ)`, then `u` has a representative that is `M`-Lipschitz on `B(x, ρ)`
and vanishes at `x`: the precise representative of the extension of `u` by zero, which vanishes
outside `F`. -/
theorem W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Set E} (hF : IsClosed F) (hΩF : (Ω : Set E) ⊆ F) (u : W1p0 μ Ω p) {x : E}
    (hx : x ∈ closure Fᶜ) {ρ : ℝ} (hρ : 0 < ρ) {M : ℝ≥0}
    (hM : ∀ᵐ z ∂μ, z ∈ (Ω : Set E) ∩ Metric.ball x ρ → ‖W1p.gradient (u : W1p μ Ω p) z‖ ≤ M) :
    ∃ u' : E → ℝ, W1p.value (u : W1p μ Ω p) =ᵐ[μ.restrict Ω] u' ∧
      LipschitzOnWith M u' (Metric.ball x ρ) ∧ u' x = 0 := by
  set u₀ : W1p μ (⊤ : Opens E) p := (W1p0.extendByZeroL (Omega' := ⊤) le_top u).val
  have hval : W1p.value u₀ =ᵐ[μ] (Ω : Set E).indicator (W1p.value (u : W1p μ Ω p)) :=
    W1p0.value_extendByZeroL_top_ae u
  have hprec : W1p.value u₀ =ᵐ[μ] preciseRepresentative μ (W1p.value u₀) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using W1p.ae_eq_preciseRepresentative u₀
  -- Near `x` the gradient of the extension is bounded by `M`: it vanishes off `Ω`.
  have hgrad : ∀ᵐ z ∂μ.restrict (Metric.ball x ρ), ‖W1p.gradient u₀ z‖ ≤ M := by
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 ?_
    filter_upwards [W1p0.gradient_extendByZeroL_top_ae u, hM] with z h1 h2 hz
    rw [h1]
    by_cases hzΩ : z ∈ (Ω : Set E)
    · rw [indicator_of_mem hzΩ]
      exact h2 ⟨hzΩ, hz⟩
    · rw [indicator_of_notMem hzΩ, norm_zero]
      exact M.coe_nonneg
  set u' := preciseRepresentative μ (W1p.value u₀)
  have hL : LipschitzOnWith M u' (Metric.ball x ρ) :=
    W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le u₀
      (V := ⟨Metric.ball x ρ, Metric.isOpen_ball⟩) le_top (convex_ball x ρ) subset_rfl hgrad
  refine ⟨u', ?_, hL, ?_⟩
  · refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
    filter_upwards [hval, hprec] with z h1 h2 hz
    rw [← h2, h1, indicator_of_mem hz]
  · -- Outside `F` the representative vanishes, and `x` is a limit of such points near `x`.
    set O : Set E := Metric.ball x ρ ∩ Fᶜ
    have hO : IsOpen O := Metric.isOpen_ball.inter hF.isOpen_compl
    have hzero : EqOn u' 0 O := by
      refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hO (hL.continuousOn.mono inter_subset_left)
        continuousOn_const
      refine (ae_restrict_iff' hO.measurableSet).2 ?_
      filter_upwards [hval, hprec] with z h1 h2 hz
      rw [← h2, h1, indicator_of_notMem fun hzΩ => hz.2 (hΩF hzΩ), Pi.zero_apply]
    have hxO : x ∈ closure O := Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self hρ, hx⟩
    exact hzero.of_subset_closure
      (hL.continuousOn.mono (insert_subset (Metric.mem_ball_self hρ) inter_subset_left))
      continuousOn_const (subset_insert _ _) (insert_subset hxO subset_closure) (mem_insert _ _)

omit hΩ in
/-- **A `C¹` representative tends to zero at a boundary point.** Let `Ω` lie in a closed set `F`
and let `x` be a limit of points outside `F`. If `u ∈ W^{1,p}_0(Ω)` agrees almost everywhere on
`Ω ∩ B(x, ρ)` with a function `g` that is `C¹` there with `‖Dg‖ ≤ M`, then `g` is `M`-Lipschitz on
`Ω ∩ B(x, ρ)`, satisfies `‖g y‖ ≤ M ‖y - x‖` there, and tends to `0` at `x` within `Ω`: on
`Ω ∩ B(x, ρ)` it agrees with the Lipschitz representative vanishing at `x` of
`TauCeti.W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le`. -/
theorem W1p0.lipschitzOnWith_and_tendsto_of_contDiffOn {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Set E} (hF : IsClosed F) (hΩF : (Ω : Set E) ⊆ F) (u : W1p0 μ Ω p) {x : E}
    (hx : x ∈ closure Fᶜ) {ρ : ℝ} (hρ : 0 < ρ) {g : E → ℝ}
    (hg : ContDiffOn ℝ 1 g ((Ω : Set E) ∩ Metric.ball x ρ))
    (hug : W1p.value (u : W1p μ Ω p) =ᵐ[μ.restrict ((Ω : Set E) ∩ Metric.ball x ρ)] g)
    {M : ℝ≥0} (hM : ∀ y ∈ (Ω : Set E) ∩ Metric.ball x ρ, ‖fderiv ℝ g y‖ ≤ M) :
    LipschitzOnWith M g ((Ω : Set E) ∩ Metric.ball x ρ) ∧
      (∀ y ∈ (Ω : Set E) ∩ Metric.ball x ρ, ‖g y‖ ≤ M * dist y x) ∧
      Tendsto g (𝓝[Ω] x) (𝓝 0) := by
  set T : Opens E := Ω ⊓ ⟨Metric.ball x ρ, Metric.isOpen_ball⟩
  have hTΩ : T ≤ Ω := inf_le_left
  -- On `T` the weak gradient is the classical one, so it is bounded by `M`.
  have hgrad : ∀ᵐ y ∂μ, y ∈ T → W1p.gradient (u : W1p μ Ω p) y = ∇ g y :=
    (ae_restrict_iff' T.isOpen.measurableSet).1 ((W1p.gradient_restrictL_ae hTΩ _).symm.trans
      (W1p.gradient_ae_eq_of_contDiffOn _ hg ((W1p.value_restrictL_ae hTΩ _).trans hug)))
  obtain ⟨u', hu', hL, hu'x⟩ := W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le hF hΩF u
    hx hρ (M := M) (by
      filter_upwards [hgrad] with y hy hyT
      rw [hy hyT, norm_gradient_eq_norm_fderiv]
      exact hM y hyT)
  -- The Lipschitz representative `u'` is `g` on `T`.
  have heq : EqOn g u' T :=
    Measure.eqOn_open_of_ae_eq (μ := μ)
      (hug.symm.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hu')) T.isOpen
      hg.continuousOn (hL.continuousOn.mono inter_subset_right)
  have hb (y : E) (hy : y ∈ T) : ‖g y‖ ≤ M * dist y x := by
    rw [heq hy, ← dist_zero_right, ← hu'x]
    exact hL.dist_le_mul y hy.2 x (Metric.mem_ball_self hρ)
  refine ⟨LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_, hb, ?_⟩
  · rw [heq hy, heq hz]
    exact hL.dist_le_mul y hy.2 z hz.2
  · -- Near `x`, `Ω` and `T` agree, and `‖g‖ ≤ M dist · x` on `T`.
    rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hρ))]
    have hc : Continuous fun y : E => (M : ℝ) * dist y x := by fun_prop
    exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall hb)
      (by simpa using (hc.tendsto x).mono_left nhdsWithin_le_nhds)

omit hΩ in
/-- **A `C¹` Lipschitz representative.** Let `Ω` be bounded and `u ∈ W^{1,p}_0(Ω)`. If `∇u` agrees
almost everywhere on `Ω` with a field `g` that is continuous on `Ω` and bounded there by `K`, then
`u` agrees almost everywhere on `Ω` with a function `v` that is `C¹` on `Ω` with `∇v = g` and
`K`-Lipschitz on `Ω`. It is the representative of the extension of `u` by zero of
`TauCeti.W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le`, on a ball containing `Ω`
centred outside `closure Ω`; no regularity of the boundary is needed. -/
theorem W1p0.exists_value_ae_eq_and_contDiffOn_and_lipschitzOnWith [Nontrivial E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hb : Bornology.IsBounded (Ω : Set E)) (u : W1p0 μ Ω p) {g : E → E}
    (hgu : ⇑(W1p.gradient (u : W1p μ Ω p)) =ᵐ[μ.restrict Ω] g) (hg : ContinuousOn g Ω) {K : ℝ≥0}
    (hgK : ∀ x ∈ (Ω : Set E), ‖g x‖ ≤ K) :
    ∃ v : E → ℝ, W1p.value (u : W1p μ Ω p) =ᵐ[μ.restrict Ω] v ∧ ContDiffOn ℝ 1 v Ω ∧
      (∀ x ∈ (Ω : Set E), HasFDerivAt v (innerSL ℝ (g x)) x) ∧ LipschitzOnWith K v Ω := by
  -- A point outside `closure Ω`, and a ball around it containing `Ω`.
  obtain ⟨x₀, hx₀⟩ : (closure (Ω : Set E))ᶜ.Nonempty := by
    rw [nonempty_compl]
    exact fun h => NormedSpace.unbounded_univ ℝ E (h ▸ hb.closure)
  obtain ⟨ρ, hρ, hΩρ⟩ := hb.subset_ball_lt 0 x₀
  obtain ⟨v, huv, hvL, -⟩ := W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le
    isClosed_closure subset_closure u (subset_closure hx₀) hρ (M := K) (by
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hgu] with x hx hxΩ
      rw [hx hxΩ.1]
      exact hgK x hxΩ.1)
  -- `v` is continuous on `Ω` with the continuous weak derivative `⟪g, ·⟫`, so it is `C¹` there.
  have hvc : ContinuousOn v Ω := hvL.continuousOn.mono hΩρ
  have hW := ((W1p.hasWeakFDerivOn (u : W1p μ Ω p)).congr_ae huv).congr_ae_deriv
    (hgu.fun_comp (innerSL ℝ))
  have hgc := (innerSL ℝ).continuous.comp_continuousOn hg
  exact ⟨v, huv, by simpa using hW.contDiffOn_succ hvc (n := 0) (contDiffOn_zero.2 hgc),
    fun x hx => hW.hasFDerivAt_of_continuousOn hvc hgc hx, hvL.mono hΩρ⟩

end TauCeti

/-! ### Lipschitz representatives on Lipschitz domains -/

namespace TauCeti

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **Lipschitz representatives, with constants.** On a bounded Lipschitz domain `Ω` in a
finite-dimensional real inner product space there is a constant `C`, depending only on `Ω`, with the
following property. Let `u ∈ W^{1,p}(Ω)` agree almost everywhere on `Ω` with a function `v`
continuous on `Ω` and bounded there by `M`, and let `∇u` agree almost everywhere on `Ω` with a field
`g` continuous on `Ω` and bounded there by `L`. Then `v` has derivative `g` at every point of `Ω`
(`TauCeti.HasWeakFDerivOn.hasFDerivAt_of_continuousOn`), and it is Lipschitz on `Ω` with constant
`C (L + M)` (`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`). -/
theorem W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hLip : (Ω : Set E).IsLipschitzDomain E')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ≥0, ∀ {u : W1p μ Ω p} {v : E → ℝ} {g : E → E} {M L : ℝ≥0},
      W1p.value u =ᵐ[μ.restrict Ω] v → ContinuousOn v Ω → (∀ x ∈ (Ω : Set E), |v x| ≤ M) →
      ⇑(W1p.gradient u) =ᵐ[μ.restrict Ω] g → ContinuousOn g Ω →
      (∀ x ∈ (Ω : Set E), ‖g x‖ ≤ L) →
      (∀ x ∈ (Ω : Set E), HasFDerivAt v (innerSL ℝ (g x)) x) ∧
        LipschitzOnWith (C * (L + M)) v Ω := by
  obtain ⟨C, hC⟩ := hLip.exists_holderOnWith_of_norm_fderiv_le hΩ (α := 1) le_rfl
  refine ⟨C, fun {u v g M L} huv hv hvM hgu hg hgL => ?_⟩
  have hW := ((W1p.hasWeakFDerivOn u).congr_ae huv).congr_ae_deriv (hgu.fun_comp (innerSL ℝ))
  have hder : ∀ x ∈ (Ω : Set E), HasFDerivAt v (innerSL ℝ (g x)) x := fun x hx =>
    hW.hasFDerivAt_of_continuousOn hv ((innerSL ℝ).continuous.comp_continuousOn hg) hx
  exact ⟨hder, holderOnWith_one.1 (hC (fun x hx => (hder x hx).differentiableAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hvM x hx)
    (fun x hx => by rw [(hder x hx).fderiv, innerSL_apply_norm]; exact hgL x hx))⟩

/-- **Lipschitz representatives.** Let `Ω` be a bounded Lipschitz domain in a finite-dimensional
real inner product space and `u ∈ W^{1,p}(Ω)`. If `u` agrees almost everywhere on `Ω` with a
function `v` that is `γ`-Hölder on `Ω`, and `∇u` with a field `g` that is `β`-Hölder on `Ω`,
for some `γ, β > 0`, then `v` is `C¹` on `Ω` with `∇v = g`
(`TauCeti.HasWeakFDerivOn.hasFDerivAt_of_continuousOn`). Its derivative is bounded, so `v` is
Lipschitz on `Ω` (`TauCeti.W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq`). -/
theorem W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq
    (hΩ : Bornology.IsBounded (Ω : Set E))
    (hLip : (Ω : Set E).IsLipschitzDomain E')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : W1p μ Ω p} {v : E → ℝ} {g : E → E} {γ β Cv Cg : ℝ≥0}
    (hγ : 0 < γ) (hβ : 0 < β) (huv : W1p.value u =ᵐ[μ.restrict Ω] v)
    (hv : HolderOnWith Cv γ v Ω) (hgu : ⇑(W1p.gradient u) =ᵐ[μ.restrict Ω] g)
    (hg : HolderOnWith Cg β g Ω) :
    ContDiffOn ℝ 1 v Ω ∧
      (∀ x ∈ (Ω : Set E), HasFDerivAt v (innerSL ℝ (g x)) x) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K v Ω := by
  have hW := ((W1p.hasWeakFDerivOn u).congr_ae huv).congr_ae_deriv (hgu.fun_comp (innerSL ℝ))
  have hgc := (innerSL ℝ).continuous.comp_continuousOn (hg.continuousOn hβ)
  obtain ⟨M₀, hM₀⟩ := (hv.isBounded_image hΩ).exists_norm_le
  obtain ⟨M₁, hM₁⟩ := (hg.isBounded_image hΩ).exists_norm_le
  obtain ⟨C, hC⟩ := W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq (μ := μ) hΩ hLip
    (p := p)
  obtain ⟨hder, hL⟩ := hC (M := M₀.toNNReal) (L := M₁.toNNReal) huv (hv.continuousOn hγ)
    (fun x hx => (hM₀ _ (mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal _)) hgu
    (hg.continuousOn hβ)
    (fun x hx => (hM₁ _ (mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal _))
  exact ⟨by simpa using hW.contDiffOn_succ (hv.continuousOn hγ) (n := 0) (contDiffOn_zero.2 hgc),
    hder, _, hL⟩


/-- **The gradient of a `C^{k+1,α}` representative, with constants.** On a bounded Lipschitz domain
`Ω` in a finite-dimensional real inner product space and for `α ≤ 1`, there is a constant `C`,
depending only on `Ω` and `α`, with the following property. If `u ∈ W^{1,p}(Ω)` agrees almost
everywhere on `Ω` with an element `φ` of `C^{k+1,α}(Ω)`, then `∇u` agrees almost everywhere on `Ω`
with a field that is bounded by `‖φ‖` and `α`-Hölder with constant `C ‖φ‖` on `closure Ω`. The field
is `∇φ` on `Ω` (`TauCeti.W1p.gradient_ae_eq_of_contDiffOn`), whose Hölder bound is
`TauCeti.CkHolderSpaceOn.exists_holderOnWith_fderiv_of_isLipschitzDomain`, extended to
`closure Ω` with values in the closed ball of radius `‖φ‖`
(`HolderOnWith.exists_eqOn_holderOnWith_closure_mapsTo`). -/
theorem W1p.exists_forall_gradient_ae_eq_and_holderOnWith_closure_of_ae_eq_extend
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hLip : (Ω : Set E).IsLipschitzDomain E')
    {α : ℝ≥0} (hα1 : α ≤ 1) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ≥0, ∀ {k : ℕ} (φ : CkHolderSpaceOn (k + 1) α Ω ℝ) {u : W1p μ Ω p},
      W1p.value u =ᵐ[μ.restrict Ω] φ.extend →
      ∃ g : E → E, ⇑(W1p.gradient u) =ᵐ[μ.restrict Ω] g ∧
        HolderOnWith (C * ‖φ‖₊) α g (closure (Ω : Set E)) ∧
        ∀ y ∈ closure (Ω : Set E), ‖g y‖ ≤ ‖φ‖ := by
  obtain ⟨C, hC⟩ := CkHolderSpaceOn.exists_holderOnWith_fderiv_of_isLipschitzDomain hLip hΩ hα1
  refine ⟨C, fun {k} φ u hu => ?_⟩
  -- The gradient is the derivative read through the Riesz isometry, extended to `closure Ω`.
  obtain ⟨g, hg, hgK, hgM⟩ := ((InnerProductSpace.toDual ℝ E).symm.lipschitzWith.comp_holderOnWith
    (hC φ φ.extend_apply)).exists_eqOn_holderOnWith_closure_mapsTo
      (Metric.isClosed_closedBall (x := (0 : E)) (ε := ‖φ‖)).isComplete fun y hy => by
    have h1 := φ.norm_iteratedFDeriv_apply_le_norm_iteratedFDeriv φ.extend_apply 1 ⟨y, hy⟩
    simp only [Fin.val_one] at h1
    rw [mem_closedBall_zero_iff, Function.comp_apply, LinearIsometryEquiv.norm_map,
      ← norm_iteratedFDeriv_one]
    exact h1.trans (φ.norm_iteratedFDeriv_le 1)
  rw [one_mul] at hgK
  exact ⟨g, (W1p.gradient_ae_eq_of_contDiffOn u
      (φ.contDiffOn_extend.of_le (by exact_mod_cast Nat.le_add_left 1 k)) hu).trans
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => (hg hx).symm), hgK,
    fun y hy => mem_closedBall_zero_iff.1 (hgM hy)⟩

end TauCeti
