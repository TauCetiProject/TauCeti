/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Analysis.ODE.LyapunovPerron.VectorField
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import TauCeti.Geometry.Manifold.VectorField.Chart.IntegralCurve
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Local stable and unstable manifolds at a hyperbolic zero of a vector field

Let `V` be a `C^n` vector field, `n ≥ 1`, on a `C¹` manifold `M` with a boundaryless model
on a finite-dimensional real space `E`, and let `x` be a zero of `V`. Read in the extended chart
`φ` at `x`, the field becomes the coordinate field `U = mpullback 𝓘(ℝ, E) I φ.symm V`, which is
`C^n` near `φ x` and vanishes there; its derivative at `φ x` is the chart derivative
`TauCeti.vectorFieldChartDerivative I V x`. The zero is *hyperbolic* when this derivative `A`
admits an exponential dichotomy: a projection `P` commuting with `A` such that `exp (t A)` decays
exponentially on `range P` in forward time and on `ker P` in backward time.

At such a zero the local stable and unstable graphs of the coordinate field
(`ContinuousLinearMap.exists_localStableGraph_of_contDiffAt`,
`ContinuousLinearMap.exists_localUnstableGraph_of_contDiffAt`) are carried to the manifold by the
inverse chart. Choose the confinement radius `r` so small that the closed ball of radius `r`
around `φ x` lies in the chart target, and let `B = φ.symm '' closedBall (φ x) r`, a compact
neighbourhood of `x`. Then the points `p` whose forward integral curve of `V` stays in `B`,
truncated by `‖P (φ p - φ x)‖ ≤ ρ`, are exactly the points `φ.symm (φ x + z + g z)` with
`z ∈ range P` and `‖z‖ ≤ ρ`, for a Lipschitz map `g` with values in `ker P` which is `C^n` on the
closed ball of radius `ρ` and has derivative zero at `0`. This parametrization of the local stable
manifold is injective, and at `0` its derivative is that of the inverse chart, so the local stable
manifold is tangent at `x` to the image of the stable spectral subspace `range P` of the chart
derivative. Every forward integral curve staying in `B` tends to `x`. The unstable statement is
the same for backward integral curves, with `range (1 - P)` in place of `range P`.

The correspondence between integral curves of `V` in the chart domain and solutions of the
coordinate equation is `TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn_extChartAt_comp`. The
condition on `A` refers to the chart at `x`, but it does not depend on the chart: at a zero, the
derivatives of the coordinate fields in two charts are conjugate
(`TauCeti.fderiv_mpullback_extChartAt_symm_of_eq_zero`).

## Main results

* `ContinuousLinearMap.exists_localStableGraph_of_contMDiffAt`: the local stable manifold at a
  hyperbolic zero of a `C^n` vector field on a manifold is the image under the inverse chart of a
  `C^n` graph over the stable subspace of the chart derivative.
* `ContinuousLinearMap.exists_localUnstableGraph_of_contMDiffAt`: the same for the local unstable
  manifold.

## References

* C. Chicone, *Ordinary Differential Equations with Applications*, second edition, Springer,
  2006, §4.3 (the stable-manifold theorem at a hyperbolic rest point).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  §2.1 (stable and unstable manifolds of a critical point on a manifold).
-/

public section

open Filter Function Metric Set VectorField
open scoped Manifold NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace TauCeti

/-- If a graph `z ↦ z + g z` over `D` describes the starting points of the solutions of an ordinary
differential equation that stay in `closedBall 0 r` on a set of times containing `0`, then the
points of the graph lie in `closedBall 0 r`. -/
private theorem add_mem_closedBall_of_setOf_eq_image {F : ℝ → E → E} {s : Set ℝ} {r : ℝ}
    {Q : E → Prop} {g : E → E} {D : Set E} (h0 : (0 : ℝ) ∈ s)
    (hset : {z : E | (∃ y : ℝ → E, IsIntegralCurveOn y F s ∧ y 0 = z ∧
      MapsTo y s (closedBall 0 r)) ∧ Q z} = (fun z ↦ z + g z) '' D) {z : E} (hz : z ∈ D) :
    z + g z ∈ closedBall 0 r := by
  have hmem : z + g z ∈ (fun z ↦ z + g z) '' D := mem_image_of_mem _ hz
  rw [← hset] at hmem
  obtain ⟨⟨y, -, hy0, hyr⟩, -⟩ := hmem
  exact hy0 ▸ hyr h0

section Chart

variable [I.Boundaryless] [IsManifold I 1 M] {V : (x : M) → TangentSpace I x} {x : M} {r : ℝ}
  {s : Set ℝ}

/-- Read in the extended chart at `x`, with displacement coordinates around `φ x`, the integral
curves of `V` on a set of times containing `0` that stay in the image under the inverse chart of a
closed ball `closedBall (φ x) r` inside the chart target are exactly the solutions of the
coordinate equation that stay in `closedBall 0 r`. -/
private theorem exists_isMIntegralCurveOn_mapsTo_iff
    (hr : closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target) (h0 : (0 : ℝ) ∈ s)
    (p : M) :
    (∃ γ : ℝ → M, IsMIntegralCurveOn γ V s ∧ γ 0 = p ∧
        MapsTo γ s ((extChartAt I x).symm '' closedBall (extChartAt I x x) r)) ↔
      ∃ z : E, (∃ y : ℝ → E, IsIntegralCurveOn y
          (fun _ w ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V (extChartAt I x x + w)) s ∧
          y 0 = z ∧ MapsTo y s (closedBall 0 r)) ∧
        (extChartAt I x).symm (extChartAt I x x + z) = p := by
  set φ := extChartAt I x
  set c := φ x
  constructor
  · rintro ⟨γ, hγ, rfl, hγB⟩
    -- The curve stays in the chart domain, and its chart image stays in the ball.
    have hsrc : MapsTo γ s φ.source := fun t ht ↦ by
      obtain ⟨w, hw, hwt⟩ := hγB ht
      exact hwt ▸ φ.map_target (hr hw)
    have hball (t : ℝ) (ht : t ∈ s) : φ (γ t) ∈ closedBall c r := by
      obtain ⟨w, hw, hwt⟩ := hγB ht
      rwa [← hwt, φ.right_inv (hr hw)]
    have hy := hγ.isIntegralCurveOn_extChartAt_comp hsrc
    refine ⟨φ (γ 0) - c, ⟨fun t ↦ φ (γ t) - c, fun t ht ↦ ?_, rfl, fun t ht ↦ ?_⟩, ?_⟩
    · beta_reduce
      rw [add_sub_cancel]
      exact (hy t ht).sub_const c
    · simpa only [mem_closedBall, dist_zero_right, ← dist_eq_norm] using hball t ht
    · rw [add_sub_cancel, φ.left_inv (hsrc h0)]
  · rintro ⟨z, ⟨y, hy, rfl, hyr⟩, rfl⟩
    have hball : MapsTo (fun t ↦ c + y t) s (closedBall c r) := fun t ht ↦ by
      simpa only [mem_closedBall, dist_self_add_left, ← dist_zero_right] using hyr ht
    refine ⟨φ.symm ∘ fun t ↦ c + y t, ?_, rfl, fun t ht ↦ ⟨c + y t, hball ht, rfl⟩⟩
    exact IsIntegralCurveOn.isMIntegralCurveOn_extChartAt_symm_comp
      (fun t ht ↦ (hy t ht).const_add c) (hball.mono_right hr)

/-- The truncated set of starting points of confined integral curves is the image under
`z ↦ φ.symm (φ x + z)` of the corresponding set of displacements for the coordinate equation. -/
private theorem setOf_exists_isMIntegralCurveOn_mapsTo_eq_image
    (hr : closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target) (h0 : (0 : ℝ) ∈ s)
    (Q : E → Prop) :
    {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ V s ∧ γ 0 = p ∧
        MapsTo γ s ((extChartAt I x).symm '' closedBall (extChartAt I x x) r)) ∧
        Q (extChartAt I x p - extChartAt I x x)} =
      (fun z ↦ (extChartAt I x).symm (extChartAt I x x + z)) '' {z : E | (∃ y : ℝ → E,
          IsIntegralCurveOn y
            (fun _ w ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V (extChartAt I x x + w)) s ∧
          y 0 = z ∧ MapsTo y s (closedBall 0 r)) ∧ Q z} := by
  -- A displacement `z` with a confined solution starting at it has `‖z‖ ≤ r`, so `φ x + z` lies
  -- in the chart target and the chart recovers it from `φ.symm (φ x + z)`.
  have hchart {z : E} (hz : ∃ y : ℝ → E, IsIntegralCurveOn y
      (fun _ w ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V (extChartAt I x x + w)) s ∧
        y 0 = z ∧ MapsTo y s (closedBall 0 r)) :
      extChartAt I x ((extChartAt I x).symm (extChartAt I x x + z)) - extChartAt I x x = z := by
    obtain ⟨y, -, rfl, hyr⟩ := hz
    have hmem : extChartAt I x x + y 0 ∈ closedBall (extChartAt I x x) r := by
      simpa only [mem_closedBall, dist_self_add_left, ← dist_zero_right] using hyr h0
    rw [(extChartAt I x).right_inv (hr hmem), add_sub_cancel_left]
  ext p
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨hγ, hQ⟩
    obtain ⟨z, hz, rfl⟩ := (exists_isMIntegralCurveOn_mapsTo_iff hr h0 p).1 hγ
    exact ⟨z, ⟨hz, hchart hz ▸ hQ⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hQ⟩, rfl⟩
    exact ⟨(exists_isMIntegralCurveOn_mapsTo_iff hr h0 _).2 ⟨z, hz, rfl⟩, (hchart hz).symm ▸ hQ⟩

/-- If the confined solutions of the coordinate equation tend to `0` along a filter, the confined
integral curves of `V` tend to `x` along it. -/
private theorem tendsto_of_isMIntegralCurveOn_mapsTo
    (hr : closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target)
    {l : Filter ℝ} (hs : s ∈ l)
    (htend : ∀ y : ℝ → E, IsIntegralCurveOn y
      (fun _ w ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V (extChartAt I x x + w)) s →
        MapsTo y s (closedBall 0 r) → Tendsto y l (𝓝 0))
    {γ : ℝ → M} (hγ : IsMIntegralCurveOn γ V s)
    (hγB : MapsTo γ s ((extChartAt I x).symm '' closedBall (extChartAt I x x) r)) :
    Tendsto γ l (𝓝 x) := by
  set φ := extChartAt I x
  have hsrc : MapsTo γ s φ.source := fun t ht ↦ by
    obtain ⟨w, hw, hwt⟩ := hγB ht
    exact hwt ▸ φ.map_target (hr hw)
  -- The displacement of the chart image is a confined solution, so it tends to `0`.
  have hy' : IsIntegralCurveOn (fun t ↦ φ (γ t) - φ x)
      (fun _ w ↦ mpullback 𝓘(ℝ, E) I φ.symm V (φ x + w)) s := fun t ht ↦ by
    beta_reduce
    rw [add_sub_cancel]
    exact ((hγ.isIntegralCurveOn_extChartAt_comp hsrc) t ht).sub_const _
  have hyB : MapsTo (fun t ↦ φ (γ t) - φ x) s (closedBall 0 r) := fun t ht ↦ by
    obtain ⟨w, hw, hwt⟩ := hγB ht
    simpa only [← hwt, φ.right_inv (hr hw), mem_closedBall, dist_zero_right,
      ← dist_eq_norm] using hw
  have hlim : Tendsto (fun t ↦ φ (γ t)) l (𝓝 (φ x)) := by
    simpa only [sub_add_cancel, zero_add] using (htend _ hy' hyB).add_const (φ x)
  -- The inverse chart is continuous at `φ x` and recovers `γ` on `s`.
  have h := (continuousAt_extChartAt_symm x).tendsto.comp hlim
  rw [extChartAt_to_inv] at h
  exact h.congr' (mem_of_superset hs fun t ht ↦ φ.left_inv (hsrc ht))

/-- The coordinate field of a `C^n` vector field in the extended chart at a zero `x` is `C^n` at
`φ x`, vanishes there, and has the chart derivative as derivative. -/
private theorem coordinateField_data {n : ℕ} {A : E →L[ℝ] E}
    (hn : 1 ≤ n) (hV : ContMDiffAt I I.tangent n (fun y ↦ (V y : TangentBundle I M)) x)
    (hx : V x = 0) (hA : (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative I V x) :
    ContDiffAt ℝ n (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V) (extChartAt I x x) ∧
      mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V (extChartAt I x x) = 0 ∧
      HasFDerivAt (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V) A (extChartAt I x x) := by
  -- Read in the chart at `x` itself, the section is `C^n` exactly when its fibre coordinate is.
  have hcd : ContDiffAt ℝ n (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V)
      (extChartAt I x x) := by
    have h := (hV.contMDiffWithinAt (s := univ)).contDiffWithinAt_mpullbackWithin_extChartAt_symm
    rw [I.range_eq_univ, mpullbackWithin_univ, preimage_univ, inter_univ] at h
    exact h.contDiffAt univ_mem
  refine ⟨hcd, ?_, ?_⟩
  · rw [mpullback_extChartAt_symm_apply_eq_mfderiv V (mem_extChartAt_source x)
      (by simp only [I.range_eq_univ, univ_mem]), hx, map_zero]
  · have hd := (hcd.differentiableAt (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hn)).hasFDerivAt
    rwa [show A = fderiv ℝ (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V) (extChartAt I x x) from
      ContinuousLinearMap.coe_injective (hA.trans (vectorFieldChartDerivative_def V x))]

omit [I.Boundaryless] [IsManifold I 1 M] in
/-- A map `z ↦ φ.symm (φ x + (z + g z))` with `g` valued in the kernel of a projection `Q` is
injective on a set of points `z` of `range Q` with `z + g z ∈ closedBall 0 r`, when the closed ball
of radius `r` around `φ x` lies in the chart target. -/
private theorem injOn_extChartAt_symm_add_add
    (hr : closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target) {Q : E →L[ℝ] E}
    (hQ : IsIdempotentElem Q) {g : E → E} (hQg : ∀ z, Q (g z) = 0) {D : Set E}
    (hD : D ⊆ range Q) (hDr : ∀ z ∈ D, z + g z ∈ closedBall 0 r) :
    InjOn (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) D := by
  have hDt (z : E) (hz : z ∈ D) : extChartAt I x x + (z + g z) ∈ (extChartAt I x).target :=
    hr (by simpa only [mem_closedBall, dist_self_add_left, ← dist_zero_right] using hDr z hz)
  intro z hz w hw hzw
  have h := congrArg Q (add_left_cancel ((extChartAt I x).symm.injOn (hDt z hz) (hDt w hw) hzw))
  obtain ⟨z', rfl⟩ := hD hz
  obtain ⟨w', rfl⟩ := hD hw
  have hQQ (z : E) : Q (Q z) = Q z := by rw [← mul_apply_eq_comp, hQ.eq]
  simpa only [map_add, hQg, add_zero, hQQ] using h

/-- At `0`, a map `z ↦ φ.symm (φ x + (z + g z))` with `g 0 = 0` and `g` of derivative zero at `0`
has the derivative of the inverse chart at `φ x`. -/
private theorem hasMFDerivAt_extChartAt_symm_add_add {g : E → E} (hg0 : g 0 = 0)
    (hg : HasFDerivAt g (0 : E →L[ℝ] E) 0) :
    HasMFDerivAt 𝓘(ℝ, E) I (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) 0
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x)) := by
  have hin : HasFDerivAt (fun z ↦ extChartAt I x x + (z + g z)) (ContinuousLinearMap.id ℝ E) 0 :=
    by
    simpa only [Pi.add_apply, id_eq, add_zero] using
      ((hasFDerivAt_id (0 : E)).add hg).const_add (extChartAt I x x)
  have hout : HasMFDerivAt 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x + (0 + g 0))
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x)) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) (mem_extChartAt_target x)
    rw [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
    rw [hg0, add_zero, add_zero]
    exact h.hasMFDerivAt
  exact (hout.comp 0 (hasMFDerivAt_iff_hasFDerivAt.2 hin)).congr_mfderiv
    (ContinuousLinearMap.comp_id _)

end Chart

end TauCeti

namespace ContinuousLinearMap

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M] (A P : E →L[ℝ] E)
  {V : (x : M) → TangentSpace I x} {x : M} {n : ℕ}
  {K α : ℝ≥0}
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ z : E,
    ‖NormedSpace.exp (t • A) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ z : E,
    ‖NormedSpace.exp (t • A) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖)
  (hα : 0 < α) (hP : IsIdempotentElem P) (hAP : Commute A P) (hn : 1 ≤ n)
  (hV : ContMDiffAt I I.tangent n (fun y ↦ (V y : TangentBundle I M)) x)
  (hx : V x = 0) (hA : (A : E →ₗ[ℝ] E) = TauCeti.vectorFieldChartDerivative I V x)

include hs hu hα hP hAP hn hV hx hA

/-- **Local stable manifold at a hyperbolic zero of a vector field on a manifold.** Let `V` be a
`C^n` vector field, `n ≥ 1`, on a `C¹` manifold with a boundaryless finite-dimensional model,
vanishing at `x`, and let its chart derivative `A` at `x` have an exponential dichotomy with
commuting stable projection `P`. Write `φ` for the extended chart at `x`. There are radii
`r, ρ > 0`, with the closed ball of radius `r` around `φ x` inside the chart target, and a
Lipschitz map `g`, `C^n` on the closed ball of radius `ρ`, with values in `ker P`, vanishing with
derivative zero at `0`, such that the points `p` with a forward integral curve of `V` staying in
`φ.symm '' closedBall (φ x) r`, truncated by `‖P (φ p - φ x)‖ ≤ ρ`, are exactly the points
`φ.symm (φ x + (z + g z))` with `z ∈ range P` and `‖z‖ ≤ ρ`. This parametrization is injective
and has at `0` the derivative of `φ.symm` at `φ x`, so its image is tangent at `x` to the image of
`range P`. Every forward integral curve staying in `φ.symm '' closedBall (φ x) r` tends to `x`. -/
theorem exists_localStableGraph_of_contMDiffAt :
    ∃ r > 0, ∃ ρ > 0, ∃ g : E → E, ∃ C : ℝ≥0,
      LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : E →L[ℝ] E) 0 ∧
      (∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n g z) ∧
      (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
      closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target ∧
      {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ V (Ici 0) ∧ γ 0 = p ∧
          MapsTo γ (Ici 0) ((extChartAt I x).symm '' closedBall (extChartAt I x x) r)) ∧
          ‖P (extChartAt I x p - extChartAt I x x)‖ ≤ ρ} =
        (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) ''
          (range P ∩ closedBall 0 ρ) ∧
      InjOn (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z)))
        (range P ∩ closedBall 0 ρ) ∧
      HasMFDerivAt 𝓘(ℝ, E) I (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) 0
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x)) ∧
      (∀ γ : ℝ → M, IsMIntegralCurveOn γ V (Ici 0) →
        MapsTo γ (Ici 0) ((extChartAt I x).symm '' closedBall (extChartAt I x x) r) →
        Tendsto γ atTop (𝓝 x)) := by
  obtain ⟨hUn, hU0, hUA⟩ := TauCeti.coordinateField_data hn hV hx hA
  obtain ⟨R, hR, hRt⟩ := nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds (I := I) x)
  obtain ⟨r, hr, hrR, ρ, hρ, g, C, hgL, hg0, hgd, hgn, hPg, hgP, hset, htend⟩ :=
    exists_localStableGraph_of_contDiffAt A P hs hu hα hP hAP hn hUn hU0 hUA hR
  have hrt := (closedBall_subset_closedBall hrR).trans hRt
  have hset' := TauCeti.setOf_exists_isMIntegralCurveOn_mapsTo_eq_image (V := V) hrt
    self_mem_Ici fun z ↦ ‖P z‖ ≤ ρ
  rw [hset, image_image] at hset'
  exact ⟨r, hr, ρ, hρ, g, C, hgL, hg0, hgd, hgn, hPg, hgP, hrt, hset',
    TauCeti.injOn_extChartAt_symm_add_add hrt hP hPg inter_subset_left
      fun z hz ↦ TauCeti.add_mem_closedBall_of_setOf_eq_image self_mem_Ici hset hz,
    TauCeti.hasMFDerivAt_extChartAt_symm_add_add hg0 hgd,
    fun γ hγ hγB ↦ TauCeti.tendsto_of_isMIntegralCurveOn_mapsTo hrt
      (Ici_mem_atTop 0) htend hγ hγB⟩

/-- **Local unstable manifold at a hyperbolic zero of a vector field on a manifold.** Under the
hypotheses of `ContinuousLinearMap.exists_localStableGraph_of_contMDiffAt`, there are radii
`r, ρ > 0`, with the closed ball of radius `r` around `φ x` inside the chart target, and a
Lipschitz map `g`, `C^n` on the closed ball of radius `ρ`, with values in `range P`, vanishing with
derivative zero at `0`, such that the points `p` with a backward integral curve of `V` staying in
`φ.symm '' closedBall (φ x) r`, truncated by `‖(1 - P) (φ p - φ x)‖ ≤ ρ`, are exactly the points
`φ.symm (φ x + (z + g z))` with `z ∈ range (1 - P)` and `‖z‖ ≤ ρ`. This parametrization is
injective and has at `0` the derivative of `φ.symm` at `φ x`, so its image is tangent at `x` to the
image of `range (1 - P)`. Every backward integral curve staying in `φ.symm '' closedBall (φ x) r`
tends to `x` as time tends to `-∞`. -/
theorem exists_localUnstableGraph_of_contMDiffAt :
    ∃ r > 0, ∃ ρ > 0, ∃ g : E → E, ∃ C : ℝ≥0,
      LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : E →L[ℝ] E) 0 ∧
      (∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n g z) ∧
      (∀ z, (ContinuousLinearMap.id ℝ E - P) (g z) = 0) ∧
      (∀ z, g ((ContinuousLinearMap.id ℝ E - P) z) = g z) ∧
      closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target ∧
      {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ V (Iic 0) ∧ γ 0 = p ∧
          MapsTo γ (Iic 0) ((extChartAt I x).symm '' closedBall (extChartAt I x x) r)) ∧
          ‖(ContinuousLinearMap.id ℝ E - P) (extChartAt I x p - extChartAt I x x)‖ ≤ ρ} =
        (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) ''
          (range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) ∧
      InjOn (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z)))
        (range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) ∧
      HasMFDerivAt 𝓘(ℝ, E) I (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) 0
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x)) ∧
      (∀ γ : ℝ → M, IsMIntegralCurveOn γ V (Iic 0) →
        MapsTo γ (Iic 0) ((extChartAt I x).symm '' closedBall (extChartAt I x x) r) →
        Tendsto γ atBot (𝓝 x)) := by
  obtain ⟨hUn, hU0, hUA⟩ := TauCeti.coordinateField_data hn hV hx hA
  obtain ⟨R, hR, hRt⟩ := nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds (I := I) x)
  obtain ⟨r, hr, hrR, ρ, hρ, g, C, hgL, hg0, hgd, hgn, hPg, hgP, hset, htend⟩ :=
    exists_localUnstableGraph_of_contDiffAt A P hs hu hα hP hAP hn hUn hU0 hUA hR
  have hrt := (closedBall_subset_closedBall hrR).trans hRt
  -- `‖z - P z‖` is the norm of `(1 - P) z`, the truncation of the normed theorem.
  have hsub (z : E) : ‖(ContinuousLinearMap.id ℝ E - P) z‖ = ‖z - P z‖ := by
    rw [sub_apply, id_apply]
  have hset' := TauCeti.setOf_exists_isMIntegralCurveOn_mapsTo_eq_image (V := V) hrt
    self_mem_Iic fun z ↦ ‖(ContinuousLinearMap.id ℝ E - P) z‖ ≤ ρ
  simp only [hsub] at hset' ⊢
  rw [hset, image_image] at hset'
  exact ⟨r, hr, ρ, hρ, g, C, hgL, hg0, hgd, hgn, hPg, hgP, hrt, hset',
    TauCeti.injOn_extChartAt_symm_add_add hrt hP.one_sub hPg inter_subset_left
      fun z hz ↦ TauCeti.add_mem_closedBall_of_setOf_eq_image self_mem_Iic hset hz,
    TauCeti.hasMFDerivAt_extChartAt_symm_add_add hg0 hgd,
    fun γ hγ hγB ↦ TauCeti.tendsto_of_isMIntegralCurveOn_mapsTo hrt
      (Iic_mem_atBot 0) htend hγ hγB⟩

end ContinuousLinearMap
