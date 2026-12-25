/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Joint differentiability and continuity from a scalar partial derivative

Let `U : 𝕜 → E → G` be a map of a scalar variable `τ` (for instance time) and a state `x`. If
`U` has a derivative `g τ x` in `τ` and a Fréchet derivative `DU τ x` in `x` near a point `p`,
and both are jointly continuous at `p`, then `↿U` is strictly differentiable at `p`, with
derivative `(toSpanSingleton 𝕜 (g p.1 p.2)).coprod (DU p.1 p.2)`. This is Mathlib's
`hasStrictFDerivAt_uncurry_coprod` with the scalar partial derivative given as a vector, whose
continuity as a map into `𝕜 →L[𝕜] G` is discharged here.

Joint continuity alone needs much less: if `U τ` is continuous in `x` for each `τ` and its
derivative in the scalar variable `τ` is jointly continuous, then `↿U` is jointly continuous, for
`x` in any topological space. Near each point the derivative is bounded, so `U` is Lipschitz in
`τ` uniformly in `x` there.

## Main results

* `TauCeti.hasStrictFDerivAt_uncurry_of_hasDerivAt_of_hasFDerivAt`: the strict derivative of `↿U`.
* `TauCeti.continuous_uncurry_of_hasDerivAt_of_hasFDerivAt`: `↿U` is jointly continuous.
* `TauCeti.continuousOn_uncurry_of_hasDerivAt`: `↿U` is jointly continuous on `S ×ˢ V` for open
  `S`, assuming only continuity in `x` and joint continuity of the derivative in `τ`.
-/

public section

open Filter Topology

namespace TauCeti

section Differentiable

variable {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {U g : 𝕜 → E → G} {DU : 𝕜 → E → E →L[𝕜] G}

/-- If a map `U τ x` has derivative `g τ x` in the scalar variable `τ` and Fréchet derivative
`DU τ x` in `x` near `p`, and `g` and `DU` are jointly continuous at `p`, then it is strictly
differentiable at `p` as a function of `(τ, x)`, with derivative
`(toSpanSingleton 𝕜 (g p.1 p.2)).coprod (DU p.1 p.2)`. -/
theorem hasStrictFDerivAt_uncurry_of_hasDerivAt_of_hasFDerivAt {p : 𝕜 × E}
    (hUt : ∀ᶠ q in 𝓝 p, HasDerivAt (U · q.2) (g q.1 q.2) q.1)
    (hUx : ∀ᶠ q in 𝓝 p, HasFDerivAt (U q.1) (DU q.1 q.2) q.2) (hg : ContinuousAt ↿g p)
    (hDU : ContinuousAt ↿DU p) :
    HasStrictFDerivAt ↿U
      ((ContinuousLinearMap.toSpanSingleton 𝕜 (g p.1 p.2)).coprod (DU p.1 p.2)) p :=
  hasStrictFDerivAt_uncurry_coprod (f₁ := fun τ x ↦ ContinuousLinearMap.toSpanSingleton 𝕜 (g τ x))
    (hUt.mono fun _ h ↦ h.hasFDerivAt) hUx
    ((ContinuousLinearMap.toSpanSingletonLIE 𝕜 G).continuous.continuousAt.comp hg) hDU

/-- A map `U τ x` with jointly continuous derivative in the scalar variable `τ` and jointly
continuous Fréchet derivative in `x` is jointly continuous in `(τ, x)`. -/
theorem continuous_uncurry_of_hasDerivAt_of_hasFDerivAt (hg : Continuous ↿g)
    (hDU : Continuous ↿DU) (hUt : ∀ τ x, HasDerivAt (U · x) (g τ x) τ)
    (hUx : ∀ τ x, HasFDerivAt (U τ) (DU τ x) x) : Continuous ↿U :=
  continuous_iff_continuousAt.2 fun _ ↦
    (hasStrictFDerivAt_uncurry_of_hasDerivAt_of_hasFDerivAt (.of_forall fun q ↦ hUt q.1 q.2)
      (.of_forall fun q ↦ hUx q.1 q.2) hg.continuousAt hDU.continuousAt).continuousAt

end Differentiable

section Continuous

variable {𝕜 X G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [TopologicalSpace X]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {U g : 𝕜 → X → G} {S : Set 𝕜} {V : Set X}

/-- A map `U τ x` which is continuous in `x ∈ V` for each `τ ∈ S`, and has a derivative `g τ x`
in the scalar variable `τ` that is jointly continuous on `S ×ˢ V`, is jointly continuous on
`S ×ˢ V` when `S` is open: near each point `g` is bounded, so `U` is Lipschitz in `τ` uniformly
in `x` there. -/
theorem continuousOn_uncurry_of_hasDerivAt (hS : IsOpen S) (hU : ∀ τ ∈ S, ContinuousOn (U τ) V)
    (hUt : ∀ τ ∈ S, ∀ x ∈ V, HasDerivAt (U · x) (g τ x) τ) (hg : ContinuousOn ↿g (S ×ˢ V)) :
    ContinuousOn ↿U (S ×ˢ V) := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  rintro ⟨τ₀, x₀⟩ ⟨hτ₀, hx₀⟩
  obtain ⟨r, hr, hrS⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hS.mem_nhds hτ₀)
  have hK := isCompact_closedBall τ₀ r
  -- `g` is bounded by `B` on `closedBall τ₀ r × {x₀}`, hence by `B + 1` on the part of
  -- `closedBall τ₀ r × W` in `S ×ˢ V`, for a neighbourhood `W` of `x₀` (tube lemma).
  obtain ⟨B, hB⟩ := (hK.prod isCompact_singleton).exists_bound_of_continuousOn
    (hg.mono (Set.prod_mono hrS (Set.singleton_subset_iff.2 hx₀)))
  obtain ⟨W, hW, hWB⟩ : ∃ W ∈ 𝓝 x₀, ∀ x ∈ W, ∀ τ ∈ Metric.closedBall τ₀ r,
      (τ, x) ∈ S ×ˢ V → ‖g τ x‖ ≤ B + 1 := by
    refine Eventually.exists_mem (hK.eventually_forall_of_forall_eventually fun τ hτ ↦ ?_)
    have h := eventually_nhdsWithin_iff.1 ((hg (τ, x₀) ⟨hrS hτ, hx₀⟩).norm.eventually
      (gt_mem_nhds ((hB (τ, x₀) ⟨hτ, Set.mem_singleton x₀⟩).trans_lt (lt_add_one B))))
    exact ((continuous_swap.tendsto (x₀, τ)).eventually h).mono fun _ hz hzSV ↦ (hz hzSV).le
  have hlip (x : X) (hx : x ∈ W ∩ V) :
      LipschitzOnWith (B + 1).toNNReal (fun τ ↦ ↿U (τ, x)) (Metric.closedBall τ₀ r) :=
    (convex_closedBall τ₀ r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun τ hτ ↦ (hUt τ (hrS hτ) x hx.2).hasDerivWithinAt) fun τ hτ ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
        exact le_max_of_le_left (hWB x hx.1 τ hτ ⟨hrS hτ, hx.2⟩)
  refine ((continuousOn_prod_of_continuousOn_lipschitzOnWith _ _
    (fun τ hτ ↦ (hU τ (hrS hτ)).mono Set.inter_subset_right) hlip).continuousWithinAt
    ⟨Metric.mem_closedBall_self hr.le, mem_of_mem_nhds hW, hx₀⟩).mono_of_mem_nhdsWithin ?_
  exact mem_of_superset (inter_mem (nhdsWithin_le_nhds
    (prod_mem_nhds (Metric.closedBall_mem_nhds τ₀ hr) hW)) self_mem_nhdsWithin)
    fun _ hz ↦ ⟨hz.1.1, hz.1.2, hz.2.2⟩

end Continuous

end TauCeti
