/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ImmersionDiff
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.VectorField.HyperbolicZero
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Slice

/-!
# Global stable and unstable manifolds at a hyperbolic zero of a vector field

Let `V` be a complete `C^n` vector field, `n ≥ 1`, on a Hausdorff `C^n` manifold `M` with a
boundaryless model on a finite-dimensional real space `E`, and let `x` be a hyperbolic zero of `V`:
the chart derivative `A` of `V` at `x` admits an exponential dichotomy with projection `P`. Write
`Φ` for the flow of `V` (`TauCeti.globalFlow`) and `φ` for the extended chart at `x`. The local
stable manifold at `x` is the image of a graph slice `ψ z = φ.symm (φ x + (z + g z))` over a ball
in the stable subspace `range P` of `A`
(`ContinuousLinearMap.exists_localStableGraph_of_contMDiffAt`). This file passes from it to the
global stable set `Flow.stableSet Φ x`, the points whose trajectories tend to `x`.

**Local to global.** Every point of the local stable manifold has a forward integral curve
staying near `x`, which by uniqueness of integral curves is its trajectory, so it lies in the
stable set. Conversely, a trajectory tending to `x` eventually stays in any given neighbourhood
of `x`, and a point whose forward trajectory stays in a small enough chart ball around `x` lies on
the local stable manifold. So the stable set is the union, over all times `t`, of the images
`Φ t (ψ (ball 0 ρ))` of the open ball of radius `ρ` in `range P`
(`Flow.stableSet_eq_iUnion_image_of_subset`).

**The pieces.** Each piece `z ↦ Φ t (ψ z)` is a `C^n` immersion at every point of the closed ball
of radius `ρ` in `range P`: the slice `ψ` is an immersion there
(`TauCeti.isDiffImmersionAt_extChartAt_symm_add_add`), and the time map `Φ t` is a
diffeomorphism. Restricted to the closed ball, which is compact, each piece is a closed
embedding, since it is injective and `M` is Hausdorff. At `0`, the piece `ψ` passes through `x`
with derivative the inclusion of `range P`, so the stable set is tangent at `x` to the stable
subspace. The unstable statements are the same, for backward time and `range (1 - P)`.

So the global stable set is covered by injectively immersed open balls of dimension
`dim (range P)`, the images of one of them under the time maps, each with compact embedded closure
pieces. No Lyapunov function is assumed, so the global stable set is not claimed to be embedded.

## Main results

* `ContinuousLinearMap.exists_stableSet_globalFlow_eq_iUnion_image`: the global stable set at a
  hyperbolic zero is the union of the images under the time maps of the flow of one injectively
  immersed `C^n` ball in the stable subspace, tangent at `x` to that subspace.
* `ContinuousLinearMap.exists_unstableSet_globalFlow_eq_iUnion_image`: the same for the global
  unstable set and the unstable subspace.

## References

* C. Chicone, *Ordinary Differential Equations with Applications*, second edition, Springer,
  2006, §4.3 (the stable-manifold theorem at a hyperbolic rest point and its globalization along
  the flow).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  §2.1 (stable and unstable manifolds of a critical point on a manifold).
-/

public section

open Filter Function Metric Set Topology
open scoped Manifold NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace TauCeti

section Chart

variable {x : M}

/-- The image under the inverse extended chart at `x` of a closed ball of positive radius about
`φ x` is a neighbourhood of `x`. -/
private theorem extChartAt_symm_image_closedBall_mem_nhds {r : ℝ} (hr : 0 < r) :
    (extChartAt I x).symm '' closedBall (extChartAt I x x) r ∈ 𝓝 x :=
  mem_of_superset (inter_mem (extChartAt_source_mem_nhds x)
    ((continuousAt_extChartAt x).preimage_mem_nhds (closedBall_mem_nhds _ hr)))
    fun _ hp ↦ ⟨_, hp.2, (extChartAt I x).left_inv hp.1⟩

/-- Where the graph slice `z ↦ φ.symm (φ x + (z + g z))` over the range of a projection `Q`, with
`g` valued in the kernel of `Q`, lands in the chart target, `Q` reads its parameter back from the
chart. -/
private theorem apply_extChartAt_extChartAt_symm_add_add_sub {Q : E →L[ℝ] E}
    (hQ : IsIdempotentElem Q) {g : E → E} (hQg : ∀ z, Q (g z) = 0) {z : E} (hz : z ∈ range Q)
    (ht : extChartAt I x x + (z + g z) ∈ (extChartAt I x).target) :
    Q (extChartAt I x ((extChartAt I x).symm (extChartAt I x x + (z + g z))) -
      extChartAt I x x) = z := by
  obtain ⟨w, rfl⟩ := hz
  rw [(extChartAt I x).right_inv ht, add_sub_cancel_left, map_add, hQg, add_zero]
  exact congrArg (fun f : E →L[ℝ] E ↦ f w) hQ.eq

/-- If the closed ball of radius `r` about `φ x` lies in the chart target, then every point of the
image under `φ.symm` of the closed ball of radius `min r (ρ / (2 (‖Q‖ + 1)))` about `φ x` has
`Q`-coordinate `Q (φ p - φ x)` of norm less than `ρ`. -/
private theorem norm_apply_extChartAt_sub_lt {Q : E →L[ℝ] E} {r ρ : ℝ} (hρ : 0 < ρ)
    (hrt : closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target) {p : M}
    (hp : p ∈ (extChartAt I x).symm ''
      closedBall (extChartAt I x x) (min r (ρ / (2 * (‖Q‖ + 1))))) :
    ‖Q (extChartAt I x p - extChartAt I x x)‖ < ρ := by
  obtain ⟨y, hy, rfl⟩ := hp
  rw [(extChartAt I x).right_inv (hrt (closedBall_subset_closedBall (min_le_left _ _) hy))]
  have hy' : ‖y - extChartAt I x x‖ ≤ ρ / (2 * (‖Q‖ + 1)) :=
    (mem_closedBall_iff_norm.1 hy).trans (min_le_right _ _)
  calc ‖Q (y - extChartAt I x x)‖ ≤ ‖Q‖ * (ρ / (2 * (‖Q‖ + 1))) :=
        Q.le_of_opNorm_le_of_le le_rfl hy'
    _ < ρ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg Q]

end Chart

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] [CompleteSpace E]
  {V : (x : M) → TangentSpace I x}
  {hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, V y⟩ : TangentBundle I M))}
  {hc : IsCompleteVectorField V} {x : M} {B : Set M}

/-- A point with a forward integral curve staying in `B` lies in the stable set of `x` when every
such curve tends to `x`. -/
private theorem mem_stableSet_globalFlow_of_isMIntegralCurveOn
    (htend : ∀ γ : ℝ → M, IsMIntegralCurveOn γ V (Ici 0) → MapsTo γ (Ici 0) B →
      Tendsto γ atTop (𝓝 x))
    {γ : ℝ → M} (hγ : IsMIntegralCurveOn γ V (Ici 0)) (hγB : MapsTo γ (Ici 0) B) :
    γ 0 ∈ Flow.stableSet (globalFlow V hv hc) x := by
  have heq : EqOn γ (fun s ↦ globalFlow V hv hc s (γ 0)) (Ici 0) :=
    hγ.eqOn_of_isPreconnected ((isMIntegralCurve_globalFlow hv hc (γ 0)).isMIntegralCurveOn _)
      isPreconnected_Ici self_mem_Ici (fun t _ ↦ hv (γ t))
      (Flow.map_zero_apply _ _).symm
  exact (Flow.tendsto_atTop_iff_mem_stableSet_of_eqOn (b := 0) fun s hs ↦ by
    simpa only [sub_zero] using heq hs).1 (htend γ hγ hγB)

/-- A point with a backward integral curve staying in `B` lies in the unstable set of `x` when
every such curve tends to `x` in backward time. -/
private theorem mem_unstableSet_globalFlow_of_isMIntegralCurveOn
    (htend : ∀ γ : ℝ → M, IsMIntegralCurveOn γ V (Iic 0) → MapsTo γ (Iic 0) B →
      Tendsto γ atBot (𝓝 x))
    {γ : ℝ → M} (hγ : IsMIntegralCurveOn γ V (Iic 0)) (hγB : MapsTo γ (Iic 0) B) :
    γ 0 ∈ Flow.unstableSet (globalFlow V hv hc) x := by
  have heq : EqOn γ (fun s ↦ globalFlow V hv hc s (γ 0)) (Iic 0) :=
    hγ.eqOn_of_isPreconnected ((isMIntegralCurve_globalFlow hv hc (γ 0)).isMIntegralCurveOn _)
      isPreconnected_Iic self_mem_Iic (fun t _ ↦ hv (γ t))
      (Flow.map_zero_apply _ _).symm
  exact (Flow.tendsto_atBot_iff_mem_unstableSet_of_eqOn (a := 0) fun s hs ↦ by
    simpa only [sub_zero] using heq hs).1 (htend γ hγ hγB)

section Pieces

variable [FiniteDimensional ℝ E] [I.Boundaryless] {n : ℕ} [IsManifold I n M]

/-- **The flowed graph pieces.** Let `g` be a map valued in the kernel of a projection `Q`, `C^n`
on the closed ball of radius `ρ`, vanishing with derivative zero at `0`, such that the graph slice
`ψ z = φ.symm (φ x + (z + g z))` over `range Q ∩ closedBall 0 ρ` lands in the chart target and is
injective there. Then, for every time `t`, the map `z ↦ Φ t (ψ z)` on the closed ball of radius `ρ`
in the range of `Q` is a closed embedding and, at every point of that ball, a `C^n` immersion, and
`ψ` has at `0` the derivative of the inclusion of the range of `Q`. -/
private theorem graphPieces (hn : 1 ≤ n)
    (hV : ContMDiff I I.tangent n (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField V) {Q : E →L[ℝ] E} (hQ : IsIdempotentElem Q) {ρ : ℝ}
    {g : E → E} (hg0 : g 0 = 0) (hgd : HasFDerivAt g (0 : E →L[ℝ] E) 0)
    (hgn : ∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n g z) (hQg : ∀ z, Q (g z) = 0)
    (htgt : ∀ z ∈ range Q ∩ closedBall 0 ρ,
      extChartAt I x x + (z + g z) ∈ (extChartAt I x).target)
    (hinj : InjOn (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z)))
      (range Q ∩ closedBall 0 ρ)) :
    (∀ t : ℝ, IsClosedEmbedding ((closedBall (0 : Q.range) ρ).domRestrict fun z ↦
      globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
        ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z))))) ∧
    (∀ t : ℝ, ∀ z ∈ closedBall (0 : Q.range) ρ,
      ContMDiffAt 𝓘(ℝ, Q.range) I n (fun z : Q.range ↦
        globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
          ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z)))) z ∧
      IsDiffImmersionAt 𝓘(ℝ, Q.range) I (fun z : Q.range ↦
        globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
          ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z)))) z) ∧
    HasMFDerivAt 𝓘(ℝ, Q.range) I
      (fun z : Q.range ↦ (extChartAt I x).symm (extChartAt I x x + ((z : E) + g z))) 0
      Q.range.subtypeL := by
  have hn' : (1 : ℕ∞) ≤ n := by exact_mod_cast hn
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn
  have hball {z : Q.range} (hz : z ∈ closedBall 0 ρ) : (z : E) ∈ range Q ∩ closedBall 0 ρ :=
    ⟨LinearMap.mem_range.1 z.property, mem_closedBall_zero_iff.2 (mem_closedBall_zero_iff.1 hz)⟩
  -- The slice is a `C^n` immersion at every point of the closed ball.
  have hψ {z : Q.range} (hz : z ∈ closedBall 0 ρ) :
      ContMDiffAt 𝓘(ℝ, Q.range) I n
        (fun z : Q.range ↦ (extChartAt I x).symm (extChartAt I x x + ((z : E) + g z))) z ∧
      IsDiffImmersionAt 𝓘(ℝ, Q.range) I
        (fun z : Q.range ↦ (extChartAt I x).symm (extChartAt I x x + ((z : E) + g z))) z := by
    have hgz := hgn _ (hball hz).2
    have ht := htgt _ (hball hz)
    exact ⟨((contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds ht)).comp z
        (contDiffAt_const.add (Q.range.subtypeL.contDiff.contDiffAt.add
          (hgz.comp z Q.range.subtypeL.contDiff.contDiffAt))).contMDiffAt,
      isDiffImmersionAt_extChartAt_symm_add_add hQ hQg (hgz.differentiableAt hn0) ht⟩
  have hpiece (t : ℝ) {z : Q.range} (hz : z ∈ closedBall 0 ρ) :
      ContMDiffAt 𝓘(ℝ, Q.range) I n (fun z : Q.range ↦
        globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
          ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z)))) z ∧
      IsDiffImmersionAt 𝓘(ℝ, Q.range) I (fun z : Q.range ↦
        globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
          ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z)))) z := by
    have himm := (hψ hz).2.comp_isLocalDiffeomorphAt_right
      ((globalFlowDiffeomorph hc hn' hV t).isLocalDiffeomorph _) hn0
    rw [coe_globalFlowDiffeomorph] at himm
    exact ⟨((contMDiff_globalFlow_apply hc hn' hV t) _).comp z (hψ hz).1, himm⟩
  refine ⟨fun t ↦ ?_, fun t z hz ↦ hpiece t hz, ?_⟩
  · have : CompactSpace (closedBall (0 : Q.range) ρ) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 ρ)
    refine Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1
      fun z hz ↦ (hpiece t hz).1.continuousAt.continuousWithinAt) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hΦ := congrArg (globalFlow V (hV.of_le (by exact_mod_cast hn)) hc (-t)) hab
    simp only [domRestrict_apply, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at hΦ
    exact Subtype.ext (Subtype.ext (hinj (hball ha) (hball hb) hΦ))
  · refine hasMFDerivAt_extChartAt_symm_add_of_hasFDerivAt x (by simp [hg0]) ?_
    have h := Q.range.subtypeL.hasFDerivAt.add
      (hgd.comp (0 : Q.range) Q.range.subtypeL.hasFDerivAt)
    rwa [ContinuousLinearMap.zero_comp, add_zero] at h

end Pieces

end TauCeti

namespace ContinuousLinearMap

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I 1 M]
  (A P : E →L[ℝ] E) {V : (x : M) → TangentSpace I x} {x : M} {n : ℕ} [IsManifold I n M]
  {K α : ℝ≥0}
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ z : E,
    ‖NormedSpace.exp (t • A) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ z : E,
    ‖NormedSpace.exp (t • A) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖)
  (hα : 0 < α) (hP : IsIdempotentElem P) (hAP : Commute A P) (hn : 1 ≤ n)
  (hV : ContMDiff I I.tangent n (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))
  (hc : TauCeti.IsCompleteVectorField V)
  (hx : V x = 0) (hA : (A : E →ₗ[ℝ] E) = TauCeti.vectorFieldChartDerivative I V x)

include hs hu hα hP hAP hx hA

/-- **Global stable manifold at a hyperbolic zero of a vector field on a manifold.** Let `V` be a
complete `C^n` vector field, `n ≥ 1`, on a Hausdorff `C^n` manifold with a boundaryless
finite-dimensional model, vanishing at `x`, and let its chart derivative `A` at `x` have an
exponential dichotomy with commuting stable projection `P`. Write `Φ` for the flow of `V` and `φ`
for the extended chart at `x`. There are `ρ > 0` and a map `g` with values in `ker P` and
`g 0 = 0` such that, for the graph slice `ψ z = φ.symm (φ x + (z + g z))` on the stable subspace
`range P`:

* the stable set of `x` is the union over all times `t` of the images of the open ball of radius
  `ρ` in `range P` under `z ↦ Φ t (ψ z)`;
* for every `t`, the map `z ↦ Φ t (ψ z)` restricted to the closed ball of radius `ρ` is a closed
  embedding, and it is a `C^n` immersion at every point of that ball;
* `ψ` has at `0` the derivative of the inclusion of `range P`, so the stable set is tangent at
  `x = ψ 0` to the stable subspace. -/
theorem exists_stableSet_globalFlow_eq_iUnion_image :
    ∃ ρ > 0, ∃ g : E → E, g 0 = 0 ∧ (∀ z, P (g z) = 0) ∧
      Flow.stableSet (TauCeti.globalFlow V (hV.of_le (by exact_mod_cast hn)) hc) x =
        ⋃ t : ℝ, (fun z : P.range ↦ TauCeti.globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
          ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z)))) '' ball 0 ρ ∧
      (∀ t : ℝ, IsClosedEmbedding ((closedBall (0 : P.range) ρ).domRestrict fun z ↦
        TauCeti.globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
          ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z))))) ∧
      (∀ t : ℝ, ∀ z ∈ closedBall (0 : P.range) ρ,
        ContMDiffAt 𝓘(ℝ, P.range) I n (fun z : P.range ↦
          TauCeti.globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
            ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z)))) z ∧
        IsDiffImmersionAt 𝓘(ℝ, P.range) I (fun z : P.range ↦
          TauCeti.globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
            ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z)))) z) ∧
      HasMFDerivAt 𝓘(ℝ, P.range) I
        (fun z : P.range ↦ (extChartAt I x).symm (extChartAt I x x + ((z : E) + g z))) 0
        P.range.subtypeL := by
  obtain ⟨r, hr, ρ, hρ, g, -, -, hg0, hgd, hgn, hPg, -, hrt, hbound, hset, hinj, -, htend⟩ :=
    exists_localStableGraph_of_contMDiffAt A P hs hu hα hP hAP hn (hV x) hx hA
  have htgt (z : E) (hz : z ∈ range P ∩ closedBall 0 ρ) :
      extChartAt I x x + (z + g z) ∈ (extChartAt I x).target :=
    hrt (add_mem_closedBall_iff_norm.2 (hbound z hz))
  obtain ⟨hemb, hpiece, hderiv⟩ :=
    TauCeti.graphPieces hn hV hc hP hg0 hgd hgn hPg htgt hinj
  refine ⟨ρ, hρ, g, hg0, hPg, ?_, hemb, hpiece, hderiv⟩
  rw [Flow.stableSet_eq_iUnion_image_of_subset (W := (fun z : P.range ↦
      (extChartAt I x).symm (extChartAt I x x + ((z : E) + g z))) '' ball 0 ρ)
    (N := (extChartAt I x).symm ''
      closedBall (extChartAt I x x) (min r (ρ / (2 * (‖P‖ + 1)))))
    ?_ (TauCeti.extChartAt_symm_image_closedBall_mem_nhds (lt_min hr (by positivity))) ?_]
  · simp only [image_image]
  · -- The points of the local stable manifold lie in the stable set.
    rintro _ ⟨z, hz, rfl⟩
    have h : (extChartAt I x).symm (extChartAt I x x + ((z : E) + g z)) ∈
        (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) ''
          (range P ∩ closedBall 0 ρ) :=
      mem_image_of_mem _ ⟨LinearMap.mem_range.1 z.property,
        mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz).le⟩
    rw [← hset] at h
    obtain ⟨⟨γ, hγ, hγ0, hγB⟩, -⟩ := h
    have hst := TauCeti.mem_stableSet_globalFlow_of_isMIntegralCurveOn
      (hv := hV.of_le (by exact_mod_cast hn)) (hc := hc) htend hγ hγB
    rwa [hγ0] at hst
  · -- A point whose forward trajectory stays near `x` lies on the local stable manifold.
    intro p hp
    have hp0 : p ∈ (extChartAt I x).symm ''
        closedBall (extChartAt I x x) (min r (ρ / (2 * (‖P‖ + 1)))) := by
      simpa only [Flow.map_zero_apply] using hp 0 le_rfl
    have hlt := TauCeti.norm_apply_extChartAt_sub_lt hρ hrt hp0
    have h : p ∈ {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ V (Ici 0) ∧ γ 0 = p ∧
        MapsTo γ (Ici 0) ((extChartAt I x).symm '' closedBall (extChartAt I x x) r)) ∧
        ‖P (extChartAt I x p - extChartAt I x x)‖ ≤ ρ} :=
      ⟨⟨_, (TauCeti.isMIntegralCurve_globalFlow _ hc p).isMIntegralCurveOn _,
        Flow.map_zero_apply _ _, fun t ht ↦
          image_mono (closedBall_subset_closedBall (min_le_left _ _)) (hp t ht)⟩, hlt.le⟩
    rw [hset] at h
    obtain ⟨z, hz, rfl⟩ := h
    rw [TauCeti.apply_extChartAt_extChartAt_symm_add_add_sub hP hPg hz.1 (htgt z hz)] at hlt
    exact ⟨⟨z, LinearMap.mem_range.2 hz.1⟩, mem_ball_zero_iff.2 hlt, rfl⟩

/-- **Global unstable manifold at a hyperbolic zero of a vector field on a manifold.** Under the
hypotheses of `ContinuousLinearMap.exists_stableSet_globalFlow_eq_iUnion_image`, there are `ρ > 0`
and a map `g` with values in `range P` and `g 0 = 0` such that, for the graph slice
`ψ z = φ.symm (φ x + (z + g z))` on the unstable subspace `range (1 - P)`:

* the unstable set of `x` is the union over all times `t` of the images of the open ball of radius
  `ρ` in `range (1 - P)` under `z ↦ Φ t (ψ z)`;
* for every `t`, the map `z ↦ Φ t (ψ z)` restricted to the closed ball of radius `ρ` is a closed
  embedding, and it is a `C^n` immersion at every point of that ball;
* `ψ` has at `0` the derivative of the inclusion of `range (1 - P)`, so the unstable set is
  tangent at `x = ψ 0` to the unstable subspace. -/
theorem exists_unstableSet_globalFlow_eq_iUnion_image :
    ∃ ρ > 0, ∃ g : E → E, g 0 = 0 ∧ (∀ z, (ContinuousLinearMap.id ℝ E - P) (g z) = 0) ∧
      Flow.unstableSet (TauCeti.globalFlow V (hV.of_le (by exact_mod_cast hn)) hc) x =
        ⋃ t : ℝ, (fun z : (ContinuousLinearMap.id ℝ E - P).range ↦
          TauCeti.globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
            ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z)))) '' ball 0 ρ ∧
      (∀ t : ℝ, IsClosedEmbedding
        ((closedBall (0 : (ContinuousLinearMap.id ℝ E - P).range) ρ).domRestrict fun z ↦
          TauCeti.globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
            ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z))))) ∧
      (∀ t : ℝ, ∀ z ∈ closedBall (0 : (ContinuousLinearMap.id ℝ E - P).range) ρ,
        ContMDiffAt 𝓘(ℝ, (ContinuousLinearMap.id ℝ E - P).range) I n
          (fun z : (ContinuousLinearMap.id ℝ E - P).range ↦
            TauCeti.globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
              ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z)))) z ∧
        IsDiffImmersionAt 𝓘(ℝ, (ContinuousLinearMap.id ℝ E - P).range) I
          (fun z : (ContinuousLinearMap.id ℝ E - P).range ↦
            TauCeti.globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t
              ((extChartAt I x).symm (extChartAt I x x + ((z : E) + g z)))) z) ∧
      HasMFDerivAt 𝓘(ℝ, (ContinuousLinearMap.id ℝ E - P).range) I
        (fun z : (ContinuousLinearMap.id ℝ E - P).range ↦
          (extChartAt I x).symm (extChartAt I x x + ((z : E) + g z))) 0
        (ContinuousLinearMap.id ℝ E - P).range.subtypeL := by
  obtain ⟨r, hr, ρ, hρ, g, -, -, hg0, hgd, hgn, hPg, -, hrt, hbound, hset, hinj, -, htend⟩ :=
    exists_localUnstableGraph_of_contMDiffAt A P hs hu hα hP hAP hn (hV x) hx hA
  have htgt (z : E) (hz : z ∈ range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) :
      extChartAt I x x + (z + g z) ∈ (extChartAt I x).target :=
    hrt (add_mem_closedBall_iff_norm.2 (hbound z hz))
  obtain ⟨hemb, hpiece, hderiv⟩ :=
    TauCeti.graphPieces hn hV hc hP.one_sub hg0 hgd hgn hPg htgt hinj
  refine ⟨ρ, hρ, g, hg0, hPg, ?_, hemb, hpiece, hderiv⟩
  rw [Flow.unstableSet_eq_iUnion_image_of_subset
    (W := (fun z : (ContinuousLinearMap.id ℝ E - P).range ↦
      (extChartAt I x).symm (extChartAt I x x + ((z : E) + g z))) '' ball 0 ρ)
    (N := (extChartAt I x).symm '' closedBall (extChartAt I x x)
      (min r (ρ / (2 * (‖ContinuousLinearMap.id ℝ E - P‖ + 1)))))
    ?_ (TauCeti.extChartAt_symm_image_closedBall_mem_nhds (lt_min hr (by positivity))) ?_]
  · simp only [image_image]
  · -- The points of the local unstable manifold lie in the unstable set.
    rintro _ ⟨z, hz, rfl⟩
    have h : (extChartAt I x).symm (extChartAt I x x + ((z : E) + g z)) ∈
        (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) ''
          (range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) :=
      mem_image_of_mem _ ⟨LinearMap.mem_range.1 z.property,
        mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz).le⟩
    rw [← hset] at h
    obtain ⟨⟨γ, hγ, hγ0, hγB⟩, -⟩ := h
    have hst := TauCeti.mem_unstableSet_globalFlow_of_isMIntegralCurveOn
      (hv := hV.of_le (by exact_mod_cast hn)) (hc := hc) htend hγ hγB
    rwa [hγ0] at hst
  · -- A point whose backward trajectory stays near `x` lies on the local unstable manifold.
    intro p hp
    have hp0 : p ∈ (extChartAt I x).symm '' closedBall (extChartAt I x x)
        (min r (ρ / (2 * (‖ContinuousLinearMap.id ℝ E - P‖ + 1)))) := by
      simpa only [Flow.map_zero_apply] using hp 0 le_rfl
    have hlt := TauCeti.norm_apply_extChartAt_sub_lt hρ hrt hp0
    have h : p ∈ {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ V (Iic 0) ∧ γ 0 = p ∧
        MapsTo γ (Iic 0) ((extChartAt I x).symm '' closedBall (extChartAt I x x) r)) ∧
        ‖(ContinuousLinearMap.id ℝ E - P) (extChartAt I x p - extChartAt I x x)‖ ≤ ρ} :=
      ⟨⟨_, (TauCeti.isMIntegralCurve_globalFlow _ hc p).isMIntegralCurveOn _,
        Flow.map_zero_apply _ _, fun t ht ↦
          image_mono (closedBall_subset_closedBall (min_le_left _ _)) (hp t ht)⟩, hlt.le⟩
    rw [hset] at h
    obtain ⟨z, hz, rfl⟩ := h
    beta_reduce at hlt
    rw [TauCeti.apply_extChartAt_extChartAt_symm_add_add_sub
      (Q := ContinuousLinearMap.id ℝ E - P) hP.one_sub hPg hz.1 (htgt z hz)] at hlt
    exact ⟨⟨z, LinearMap.mem_range.2 hz.1⟩, mem_ball_zero_iff.2 hlt, rfl⟩

end ContinuousLinearMap
