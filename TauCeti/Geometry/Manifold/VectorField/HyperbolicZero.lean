/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Analysis.ODE.LyapunovPerron.VectorField
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Slice
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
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
coordinate equation is `TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn_extChartAt_comp`, and
`TauCeti.exists_isMIntegralCurveOn_mapsTo_iff` is its form for curves confined to a chart ball. The
condition on `A` refers to the chart at `x`, but it does not depend on the chart: at a zero, the
derivatives of the coordinate fields in two charts are conjugate
(`TauCeti.fderiv_mpullback_extChartAt_symm_of_eq_zero`).

**Dependence on the vector field.** The compact pieces of these local manifolds depend
continuously in `C¹` on the field. Let `Vs i` be vector fields vanishing at points `xs i → x`
whose coordinate fields in the fixed chart `φ` at `x` are `C¹` near `φ x` with derivatives
converging uniformly to that of the coordinate field of `V`. The zero `φ (xs i)` may move and the
linearization there need not be `A`; reading every coordinate field against the dichotomy of `A`
(`ContinuousLinearMap.exists_localStableGraph_tendstoUniformlyOn_fderiv`), one confinement radius
`r` and one parameter radius `ρ` serve `V` at `x` and, eventually, `Vs i` at `xs i`. The local
stable manifold of `Vs i`, confined to `φ.symm '' closedBall (φ (xs i)) r`, is then the image of
`z ↦ φ.symm (φ (xs i) + (z + G i z))` over the stable parameters of norm at most `ρ`, and the maps
`G i` converge in `C¹` on that closed ball to the map `g` of `V`. The radius `r` is chosen so small
that the balls around `φ x` and around the nearby `φ (xs i)` stay in the chart target, so these
are honest descriptions on the manifold. The same holds for the local unstable manifolds.
Transversality arguments for families of fields use this continuity of compact graph pieces under
`C¹`-small perturbations.

**Smooth families of vector fields.** Let `V c` be vector fields depending on a parameter `c` in a
finite-dimensional space, jointly `C^n` in `(c, p)` as a map into the tangent bundle, with a
hyperbolic zero `x₀` of `V c₀`. In the extended chart `φ` at `x₀` the coordinate fields of the
`V c` form a jointly `C^n` family on the model space
(`ContMDiffAt.contDiffAt_uncurry_mpullback_extChartAt_symm`), to which the smooth parameter theorem
in the model space applies (`ContinuousLinearMap.exists_localStableGraph_contDiffAt_prod`). So the
zero moves to zeros `x c` of `V c` whose chart images depend `C^n` on `c`, and the local stable
manifold of `V c` at `x c`, confined to `φ.symm '' closedBall (φ (x c)) r`, is the image of
`z ↦ φ.symm (φ (x c) + (z + g c z))` over the stable parameters of norm at most `ρ`, with one pair
of radii for all `c` near `c₀` and `(z, c) ↦ g c z` jointly `C^n`. The graphs are over the fixed
stable subspace of the chart derivative at `(c₀, x₀)`, since the linearization of `V c` at `x c`
changes with `c`. The same holds for the local unstable manifolds.

## Main results

* `ContinuousLinearMap.exists_localStableGraph_of_contMDiffAt`: the local stable manifold at a
  hyperbolic zero of a `C^n` vector field on a manifold is the image under the inverse chart of a
  `C^n` graph over the stable subspace of the chart derivative.
* `ContinuousLinearMap.exists_localUnstableGraph_of_contMDiffAt`: the same for the local unstable
  manifold.
* `ContinuousLinearMap.exists_localStableGraph_tendstoUniformlyOn_fderiv_of_contMDiffAt` and
  `ContinuousLinearMap.exists_localUnstableGraph_tendstoUniformlyOn_fderiv_of_contMDiffAt`: these
  graphs depend continuously in `C¹` on the vector field, read in the chart at `x`.
* `ContinuousLinearMap.exists_localStableGraph_contDiffAt_prod_of_contMDiffAt` and
  `ContinuousLinearMap.exists_localUnstableGraph_contDiffAt_prod_of_contMDiffAt`: for a smooth
  finite-dimensional family of vector fields, the hyperbolic zero moves smoothly with the parameter
  and the local stable and unstable graphs at the moving zero are jointly `C^n` in the point and
  the parameter.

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
points of the graph have norm at most `r`. -/
private theorem norm_add_le_of_setOf_eq_image {F : ℝ → E → E} {s : Set ℝ} {r : ℝ}
    {Q : E → Prop} {g : E → E} {D : Set E} (h0 : (0 : ℝ) ∈ s)
    (hset : {z : E | (∃ y : ℝ → E, IsIntegralCurveOn y F s ∧ y 0 = z ∧
      MapsTo y s (closedBall 0 r)) ∧ Q z} = (fun z ↦ z + g z) '' D) {z : E} (hz : z ∈ D) :
    ‖z + g z‖ ≤ r := by
  have hmem : z + g z ∈ (fun z ↦ z + g z) '' D := mem_image_of_mem _ hz
  rw [← hset] at hmem
  obtain ⟨⟨y, -, hy0, hyr⟩, -⟩ := hmem
  exact mem_closedBall_zero_iff.1 (hy0 ▸ hyr h0)

section Chart

variable [I.Boundaryless] [IsManifold I 1 M] {V : (x : M) → TangentSpace I x} {x : M} {r : ℝ}
  {s : Set ℝ}

/-- The truncated set of starting points of confined integral curves is the image under
`z ↦ φ.symm (c + z)` of the corresponding set of displacements around `c` for the coordinate
equation. -/
private theorem setOf_exists_isMIntegralCurveOn_mapsTo_eq_image {c : E}
    (hr : closedBall c r ⊆ (extChartAt I x).target) (h0 : (0 : ℝ) ∈ s) (Q : E → Prop) :
    {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ V s ∧ γ 0 = p ∧
        MapsTo γ s ((extChartAt I x).symm '' closedBall c r)) ∧ Q (extChartAt I x p - c)} =
      (fun z ↦ (extChartAt I x).symm (c + z)) '' {z : E | (∃ y : ℝ → E,
          IsIntegralCurveOn y (fun _ w ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V (c + w)) s ∧
          y 0 = z ∧ MapsTo y s (closedBall 0 r)) ∧ Q z} := by
  -- A displacement `z` with a confined solution starting at it has `‖z‖ ≤ r`, so `c + z` lies
  -- in the chart target and the chart recovers it from `φ.symm (c + z)`.
  have hchart {z : E} (hz : ∃ y : ℝ → E, IsIntegralCurveOn y
      (fun _ w ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V (c + w)) s ∧
        y 0 = z ∧ MapsTo y s (closedBall 0 r)) :
      extChartAt I x ((extChartAt I x).symm (c + z)) - c = z := by
    obtain ⟨y, -, rfl, hyr⟩ := hz
    have hmem : c + y 0 ∈ closedBall c r :=
      add_mem_closedBall_iff_norm.2 (mem_closedBall_zero_iff.1 (hyr h0))
    rw [(extChartAt I x).right_inv (hr hmem), add_sub_cancel_left]
  ext p
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨hγ, hQ⟩
    obtain ⟨z, hz, rfl⟩ := (exists_isMIntegralCurveOn_mapsTo_iff hr h0 p).1 hγ
    exact ⟨z, ⟨hz, hchart hz ▸ hQ⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hQ⟩, rfl⟩
    exact ⟨(exists_isMIntegralCurveOn_mapsTo_iff hr h0 _).2 ⟨z, hz, rfl⟩, (hchart hz).symm ▸ hQ⟩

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
`φ.symm (φ x + (z + g z))` with `z ∈ range P` and `‖z‖ ≤ ρ`; for these `z`, `‖z + g z‖ ≤ r`, so
`φ x + (z + g z)` lies in the chart target. This parametrization is injective
and has at `0` the derivative of `φ.symm` at `φ x`, so its image is tangent at `x` to the image of
`range P`. Every forward integral curve staying in `φ.symm '' closedBall (φ x) r` tends to `x`. -/
theorem exists_localStableGraph_of_contMDiffAt :
    ∃ r > 0, ∃ ρ > 0, ∃ g : E → E, ∃ C : ℝ≥0,
      LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : E →L[ℝ] E) 0 ∧
      (∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n g z) ∧
      (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
      closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target ∧
      (∀ z ∈ range P ∩ closedBall 0 ρ, ‖z + g z‖ ≤ r) ∧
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
  exact ⟨r, hr, ρ, hρ, g, C, hgL, hg0, hgd, hgn, hPg, hgP, hrt,
    fun z hz ↦ TauCeti.norm_add_le_of_setOf_eq_image self_mem_Ici hset hz, hset',
    TauCeti.injOn_extChartAt_symm_add_add hP hPg inter_subset_left fun z hz ↦
      hrt <| add_mem_closedBall_iff_norm.2 <|
        TauCeti.norm_add_le_of_setOf_eq_image self_mem_Ici hset hz,
    (TauCeti.hasMFDerivAt_extChartAt_symm_self (I := I) x).mfderiv ▸
      TauCeti.hasMFDerivAt_extChartAt_symm_add_of_hasFDerivAt x (by rw [hg0, add_zero])
        (by simpa only [Pi.add_def, id_eq, add_zero] using (hasFDerivAt_id (0 : E)).add hgd),
    fun γ hγ hγB ↦ extChartAt_to_inv (I := I) x ▸
      TauCeti.tendsto_of_isMIntegralCurveOn_mapsTo hrt (Ici_mem_atTop 0) htend hγ hγB⟩

/-- **Local unstable manifold at a hyperbolic zero of a vector field on a manifold.** Under the
hypotheses of `ContinuousLinearMap.exists_localStableGraph_of_contMDiffAt`, there are radii
`r, ρ > 0`, with the closed ball of radius `r` around `φ x` inside the chart target, and a
Lipschitz map `g`, `C^n` on the closed ball of radius `ρ`, with values in `range P`, vanishing with
derivative zero at `0`, such that the points `p` with a backward integral curve of `V` staying in
`φ.symm '' closedBall (φ x) r`, truncated by `‖(1 - P) (φ p - φ x)‖ ≤ ρ`, are exactly the points
`φ.symm (φ x + (z + g z))` with `z ∈ range (1 - P)` and `‖z‖ ≤ ρ`; for these `z`,
`‖z + g z‖ ≤ r`, so `φ x + (z + g z)` lies in the chart target. This parametrization is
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
      (∀ z ∈ range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ, ‖z + g z‖ ≤ r) ∧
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
  exact ⟨r, hr, ρ, hρ, g, C, hgL, hg0, hgd, hgn, hPg, hgP, hrt,
    fun z hz ↦ TauCeti.norm_add_le_of_setOf_eq_image self_mem_Iic hset hz, hset',
    TauCeti.injOn_extChartAt_symm_add_add hP.one_sub hPg inter_subset_left fun z hz ↦
      hrt <| add_mem_closedBall_iff_norm.2 <|
        TauCeti.norm_add_le_of_setOf_eq_image self_mem_Iic hset hz,
    (TauCeti.hasMFDerivAt_extChartAt_symm_self (I := I) x).mfderiv ▸
      TauCeti.hasMFDerivAt_extChartAt_symm_add_of_hasFDerivAt x (by rw [hg0, add_zero])
        (by simpa only [Pi.add_def, id_eq, add_zero] using (hasFDerivAt_id (0 : E)).add hgd),
    fun γ hγ hγB ↦ extChartAt_to_inv (I := I) x ▸
      TauCeti.tendsto_of_isMIntegralCurveOn_mapsTo hrt (Iic_mem_atBot 0) htend hγ hγB⟩

end ContinuousLinearMap

/-! ### Dependence of the local stable and unstable manifolds on the vector field -/

namespace TauCeti

variable [I.Boundaryless] [IsManifold I 1 M]
  {V : (x : M) → TangentSpace I x} {x : M} {A : E →L[ℝ] E}
  {ι : Type*} {l : Filter ι} {Vs : ι → (x : M) → TangentSpace I x} {xs : ι → M} {U : Set E}

/-- The hypotheses of `ContinuousLinearMap.exists_localStableGraph_tendstoUniformlyOn_fderiv` for
the coordinate fields in the extended chart `φ` at `x` of a `C¹` vector field `V` vanishing at `x`
and of fields `Vs i` vanishing at `xs i → x`, whose coordinate fields are `C¹` on a neighbourhood
`U` of `φ x` with derivatives converging uniformly there: on a smaller neighbourhood `U'` the
coordinate fields are `C¹`, they vanish at `φ x` and, eventually, at `φ (xs i)`, and their
derivatives converge uniformly. -/
private theorem exists_mem_nhds_coordinateField_tendsto (hV : ContMDiffAt I I.tangent 1
      (fun y ↦ (V y : TangentBundle I M)) x)
    (hx : V x = 0) (hA : (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative I V x)
    (hU : U ∈ 𝓝 (extChartAt I x x))
    (hVsU : ∀ᶠ i in l, ContDiffOn ℝ 1 (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (Vs i)) U)
    (hxs : Tendsto xs l (𝓝 x)) (hVsx : ∀ᶠ i in l, Vs i (xs i) = 0)
    (hVs' : TendstoUniformlyOn
      (fun i ↦ fderiv ℝ (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (Vs i)))
      (fderiv ℝ (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V)) l U) :
    ∃ U' ∈ 𝓝 (extChartAt I x x),
      ContDiffOn ℝ 1 (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V) U' ∧
      mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V (extChartAt I x x) = 0 ∧
      HasFDerivAt (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V) A (extChartAt I x x) ∧
      (∀ᶠ i in l, ContDiffOn ℝ 1 (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (Vs i)) U') ∧
      Tendsto (fun i ↦ extChartAt I x (xs i)) l (𝓝 (extChartAt I x x)) ∧
      (∀ᶠ i in l, mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (Vs i) (extChartAt I x (xs i)) = 0) ∧
      TendstoUniformlyOn
        (fun i ↦ fderiv ℝ (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (Vs i)))
        (fderiv ℝ (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V)) l U' := by
  obtain ⟨hWn, hW0, hWA⟩ := coordinateField_data le_rfl (by exact_mod_cast hV) hx hA
  -- The coordinate field of `V` is `C¹` on a neighbourhood of `φ x`; shrink `U` to it.
  have hu : {y | ContDiffAt ℝ 1 (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V) y} ∈
      𝓝 (extChartAt I x x) := hWn.eventually (by simp)
  refine ⟨U ∩ {y | ContDiffAt ℝ 1 (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V) y},
    inter_mem hU hu, fun y hy ↦ hy.2.contDiffWithinAt, hW0, hWA,
    hVsU.mono fun i hi ↦ hi.mono inter_subset_left,
    (continuousAt_extChartAt x).tendsto.comp hxs, ?_, hVs'.mono inter_subset_left⟩
  -- At a zero `xs i` in the chart domain, the coordinate field vanishes at `φ (xs i)`.
  filter_upwards [hVsx, hxs.eventually (extChartAt_source_mem_nhds (I := I) x)] with i hi hsrc
  rw [mpullback_extChartAt_symm_apply_eq_mfderiv (Vs i) hsrc
    (by simp only [I.range_eq_univ, univ_mem]), hi, map_zero]

end TauCeti

namespace ContinuousLinearMap

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M] (A P : E →L[ℝ] E)
  {V : (x : M) → TangentSpace I x} {x : M} {K α : ℝ≥0}
  {ι : Type*} {l : Filter ι} {Vs : ι → (x : M) → TangentSpace I x} {xs : ι → M} {U : Set E}
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ z : E,
    ‖NormedSpace.exp (t • A) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ z : E,
    ‖NormedSpace.exp (t • A) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖)
  (hα : 0 < α) (hP : IsIdempotentElem P) (hAP : Commute A P)
  (hV : ContMDiffAt I I.tangent 1 (fun y ↦ (V y : TangentBundle I M)) x)
  (hx : V x = 0) (hA : (A : E →ₗ[ℝ] E) = TauCeti.vectorFieldChartDerivative I V x)
  (hU : U ∈ 𝓝 (extChartAt I x x))
  (hVsU : ∀ᶠ i in l, ContDiffOn ℝ 1 (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (Vs i)) U)
  (hxs : Tendsto xs l (𝓝 x)) (hVsx : ∀ᶠ i in l, Vs i (xs i) = 0)
  (hVs' : TendstoUniformlyOn
    (fun i ↦ fderiv ℝ (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm (Vs i)))
    (fderiv ℝ (mpullback 𝓘(ℝ, E) I (extChartAt I x).symm V)) l U)

include hs hu hα hP hAP hV hx hA hU hVsU hxs hVsx hVs'

/-- **Local stable manifolds on a manifold depend continuously in `C¹` on the vector field.** Let
`V` be a `C¹` vector field on a `C¹` manifold with a boundaryless finite-dimensional model,
vanishing at `x`, and let its chart derivative `A` at `x` have an exponential dichotomy with
commuting stable projection `P`. Write `φ` for the extended chart at `x`. Let `Vs i` be vector
fields vanishing at points `xs i → x` whose coordinate fields in `φ` are `C¹` on a neighbourhood
`U` of `φ x`, with derivatives converging uniformly on `U` to that of the coordinate field of `V`:
the fields `Vs i` converge to `V` in `C¹` near `x`. Then there are one confinement radius `r` and
one parameter radius `ρ` such that:

* the closed ball of radius `r` around `φ x` and, eventually, the one around `φ (xs i)` lie in the
  chart target;
* the points `p` whose forward integral curve of `V` stays in `φ.symm '' closedBall (φ x) r`,
  truncated by `‖P (φ p - φ x)‖ ≤ ρ`, are the points `φ.symm (φ x + (z + g z))` with
  `z ∈ range P` and `‖z‖ ≤ ρ`, and eventually the points `p` whose forward integral curve of `Vs i`
  stays in `φ.symm '' closedBall (φ (xs i)) r`, truncated by `‖P (φ p - φ (xs i))‖ ≤ ρ`, are the
  points `φ.symm (φ (xs i) + (z + G i z))`, for maps `g` and `G i` that are `C¹` on the closed ball
  of radius `ρ`;
* the maps `G i` converge to `g` uniformly, and their derivatives converge uniformly on the closed
  ball of radius `ρ`.

So the compact pieces `z ↦ φ (xs i) + (z + G i z)` of the local stable manifolds of `Vs i`, read in
the chart, converge in `C¹` to the corresponding piece for `V`. -/
theorem exists_localStableGraph_tendstoUniformlyOn_fderiv_of_contMDiffAt :
    ∃ r > 0, ∃ ρ > 0, ∃ g : E → E, ∃ G : ι → E → E,
      closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target ∧
      {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ V (Ici 0) ∧ γ 0 = p ∧
          MapsTo γ (Ici 0) ((extChartAt I x).symm '' closedBall (extChartAt I x x) r)) ∧
          ‖P (extChartAt I x p - extChartAt I x x)‖ ≤ ρ} =
        (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) ''
          (range P ∩ closedBall 0 ρ) ∧
      (∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ 1 g z) ∧
      (∀ᶠ i in l, closedBall (extChartAt I x (xs i)) r ⊆ (extChartAt I x).target ∧
        {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ (Vs i) (Ici 0) ∧ γ 0 = p ∧
            MapsTo γ (Ici 0) ((extChartAt I x).symm '' closedBall (extChartAt I x (xs i)) r)) ∧
            ‖P (extChartAt I x p - extChartAt I x (xs i))‖ ≤ ρ} =
          (fun z ↦ (extChartAt I x).symm (extChartAt I x (xs i) + (z + G i z))) ''
            (range P ∩ closedBall 0 ρ) ∧
        ∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ 1 (G i) z) ∧
      TendstoUniformly G g l ∧
      TendstoUniformlyOn (fun i ↦ fderiv ℝ (G i)) (fderiv ℝ g) l (closedBall 0 ρ) := by
  obtain ⟨U', hU', hWU, hW0, hWA, hWsU, hφxs, hWs0, hWs'⟩ :=
    TauCeti.exists_mem_nhds_coordinateField_tendsto hV hx hA hU hVsU hxs hVsx hVs'
  obtain ⟨R, hR, hRt⟩ := nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds (I := I) x)
  obtain ⟨r, hr, hrR, ρ, hρ, g, G, hset, hg, hG, hGg, hGg'⟩ :=
    exists_localStableGraph_tendstoUniformlyOn_fderiv A P hs hu hα hP hAP hU' hWU hW0 hWA hWsU
      hφxs hWs0 hWs' (half_pos hR)
  -- The balls of radius `r` around `φ x` and around the nearby `φ (xs i)` lie in the chart target.
  have hball : ∀ᶠ i in l, closedBall (extChartAt I x (xs i)) r ⊆ (extChartAt I x).target :=
    (Metric.tendsto_nhds.1 hφxs (R / 2) (half_pos hR)).mono fun i hi ↦
      (closedBall_subset_closedBall' (by linarith)).trans hRt
  have hrt : closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target :=
    (closedBall_subset_closedBall (by linarith)).trans hRt
  refine ⟨r, hr, ρ, hρ, g, G, hrt, ?_, hg, ?_, hGg, hGg'⟩
  · rw [TauCeti.setOf_exists_isMIntegralCurveOn_mapsTo_eq_image hrt self_mem_Ici
      fun z ↦ ‖P z‖ ≤ ρ, hset, image_image]
  · filter_upwards [hG, hball] with i hi hit
    refine ⟨hit, ?_, hi.2⟩
    rw [TauCeti.setOf_exists_isMIntegralCurveOn_mapsTo_eq_image hit self_mem_Ici
      fun z ↦ ‖P z‖ ≤ ρ, hi.1, image_image]

/-- **Local unstable manifolds on a manifold depend continuously in `C¹` on the vector field.**
Under the hypotheses of
`ContinuousLinearMap.exists_localStableGraph_tendstoUniformlyOn_fderiv_of_contMDiffAt`, there are
one confinement radius `r` and one parameter radius `ρ` such that the closed balls of radius `r`
around `φ x` and, eventually, around `φ (xs i)` lie in the chart target, the points `p` whose
backward integral curve of `V` stays in `φ.symm '' closedBall (φ x) r`, truncated by
`‖(1 - P) (φ p - φ x)‖ ≤ ρ`, are the points `φ.symm (φ x + (z + g z))` with `z ∈ range (1 - P)` and
`‖z‖ ≤ ρ`, and eventually the same holds for `Vs i` around `φ (xs i)` with maps `G i`. The maps `g`
and `G i` are `C¹` on the closed ball of radius `ρ`, the maps `G i` converge to `g` uniformly, and
their derivatives converge uniformly on that ball. -/
theorem exists_localUnstableGraph_tendstoUniformlyOn_fderiv_of_contMDiffAt :
    ∃ r > 0, ∃ ρ > 0, ∃ g : E → E, ∃ G : ι → E → E,
      closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target ∧
      {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ V (Iic 0) ∧ γ 0 = p ∧
          MapsTo γ (Iic 0) ((extChartAt I x).symm '' closedBall (extChartAt I x x) r)) ∧
          ‖(ContinuousLinearMap.id ℝ E - P) (extChartAt I x p - extChartAt I x x)‖ ≤ ρ} =
        (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) ''
          (range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) ∧
      (∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ 1 g z) ∧
      (∀ᶠ i in l, closedBall (extChartAt I x (xs i)) r ⊆ (extChartAt I x).target ∧
        {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ (Vs i) (Iic 0) ∧ γ 0 = p ∧
            MapsTo γ (Iic 0) ((extChartAt I x).symm '' closedBall (extChartAt I x (xs i)) r)) ∧
            ‖(ContinuousLinearMap.id ℝ E - P) (extChartAt I x p - extChartAt I x (xs i))‖ ≤ ρ} =
          (fun z ↦ (extChartAt I x).symm (extChartAt I x (xs i) + (z + G i z))) ''
            (range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) ∧
        ∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ 1 (G i) z) ∧
      TendstoUniformly G g l ∧
      TendstoUniformlyOn (fun i ↦ fderiv ℝ (G i)) (fderiv ℝ g) l (closedBall 0 ρ) := by
  obtain ⟨U', hU', hWU, hW0, hWA, hWsU, hφxs, hWs0, hWs'⟩ :=
    TauCeti.exists_mem_nhds_coordinateField_tendsto hV hx hA hU hVsU hxs hVsx hVs'
  obtain ⟨R, hR, hRt⟩ := nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds (I := I) x)
  obtain ⟨r, hr, hrR, ρ, hρ, g, G, hset, hg, hG, hGg, hGg'⟩ :=
    exists_localUnstableGraph_tendstoUniformlyOn_fderiv A P hs hu hα hP hAP hU' hWU hW0 hWA hWsU
      hφxs hWs0 hWs' (half_pos hR)
  -- The balls of radius `r` around `φ x` and around the nearby `φ (xs i)` lie in the chart target.
  have hball : ∀ᶠ i in l, closedBall (extChartAt I x (xs i)) r ⊆ (extChartAt I x).target :=
    (Metric.tendsto_nhds.1 hφxs (R / 2) (half_pos hR)).mono fun i hi ↦
      (closedBall_subset_closedBall' (by linarith)).trans hRt
  have hrt : closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target :=
    (closedBall_subset_closedBall (by linarith)).trans hRt
  -- `‖z - P z‖` is the norm of `(1 - P) z`, the truncation of the normed theorem.
  have hsub (z : E) : ‖(ContinuousLinearMap.id ℝ E - P) z‖ = ‖z - P z‖ := by
    rw [sub_apply, id_apply]
  refine ⟨r, hr, ρ, hρ, g, G, hrt, ?_, hg, ?_, hGg, hGg'⟩
  · rw [TauCeti.setOf_exists_isMIntegralCurveOn_mapsTo_eq_image hrt self_mem_Iic
      fun z ↦ ‖(ContinuousLinearMap.id ℝ E - P) z‖ ≤ ρ]
    simp only [hsub]
    rw [hset, image_image]
  · filter_upwards [hG, hball] with i hi hit
    refine ⟨hit, ?_, hi.2⟩
    rw [TauCeti.setOf_exists_isMIntegralCurveOn_mapsTo_eq_image hit self_mem_Iic
      fun z ↦ ‖(ContinuousLinearMap.id ℝ E - P) z‖ ≤ ρ]
    simp only [hsub]
    rw [hi.1, image_image]

end ContinuousLinearMap

/-! ### Smooth families of vector fields -/

namespace TauCeti

variable [I.Boundaryless] [IsManifold I 1 M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {V : Λ → (x : M) → TangentSpace I x} {c₀ : Λ} {x₀ : M} {n : ℕ}

/-- For a family of vector fields, a family `xE` of zeros of their coordinate fields in the
extended chart `φ` at `x₀`, of class `C^n` near `c₀`, unique in a ball around `φ x₀` and starting at
`φ x₀`, gives zeros `φ.symm (xE c)` of the fields themselves on a smaller ball of parameters. They
lie in the chart domain, are unique there near `x₀`, and the closed balls of radius `r` around their
chart images lie in the chart target when `r` is at most half the radius `R` of a closed ball
around `φ x₀` inside the chart target. -/
private theorem exists_zero_data_of_mpullback {xE : Λ → E} {δ R r : ℝ}
    (hxE₀ : xE c₀ = extChartAt I x₀ x₀) (hδ : 0 < δ) (hR : 0 < R)
    (hRt : closedBall (extChartAt I x₀ x₀) R ⊆ (extChartAt I x₀).target) (hrR : r ≤ R / 2)
    (hc : ∀ c ∈ ball c₀ δ, ContDiffAt ℝ n xE c ∧
      mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm (V c) (xE c) = 0 ∧
      ∀ z ∈ ball (extChartAt I x₀ x₀) δ,
        mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm (V c) z = 0 → z = xE c) :
    ∃ δ' > 0, δ' ≤ δ ∧ ∀ c ∈ ball c₀ δ',
      (extChartAt I x₀).symm (xE c) ∈ (extChartAt I x₀).source ∧
      extChartAt I x₀ ((extChartAt I x₀).symm (xE c)) = xE c ∧
      ContDiffAt ℝ n (fun c ↦ extChartAt I x₀ ((extChartAt I x₀).symm (xE c))) c ∧
      V c ((extChartAt I x₀).symm (xE c)) = 0 ∧
      (∀ y ∈ (extChartAt I x₀).source, extChartAt I x₀ y ∈ ball (extChartAt I x₀ x₀) δ' →
        V c y = 0 → y = (extChartAt I x₀).symm (xE c)) ∧
      closedBall (extChartAt I x₀ ((extChartAt I x₀).symm (xE c))) r ⊆
        (extChartAt I x₀).target := by
  set φ := extChartAt I x₀
  -- Near `c₀` the zeros `xE c` stay within `R / 2` of `φ x₀`, hence in the chart target.
  have hcont : ContinuousAt xE c₀ := (hc c₀ (mem_ball_self hδ)).1.continuousAt
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1
    (hcont.preimage_mem_nhds (hxE₀ ▸ ball_mem_nhds (φ x₀) (half_pos hR)))
  have hnear {c : Λ} (hc' : c ∈ ball c₀ (min δ ε)) : xE c ∈ ball (φ x₀) (R / 2) := by
    have h := hεt (ball_subset_ball (min_le_right _ _) hc')
    rwa [mem_preimage, hxE₀] at h
  have htarget {c : Λ} (hc' : c ∈ ball c₀ (min δ ε)) : xE c ∈ φ.target :=
    hRt (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) (hnear hc'))
  refine ⟨min δ ε, lt_min hδ hε, min_le_left _ _, fun c hc' ↦ ?_⟩
  have hcδ : c ∈ ball c₀ δ := ball_subset_ball (min_le_left _ _) hc'
  obtain ⟨hxn, hx0, huniq⟩ := hc c hcδ
  have hφx : φ (φ.symm (xE c)) = xE c := φ.right_inv (htarget hc')
  refine ⟨φ.map_target (htarget hc'), hφx, ?_, ?_, fun y hy hyδ hVy ↦ ?_, ?_⟩
  · -- The chart reading of the zero agrees with `xE` on the open ball of parameters.
    refine hxn.congr_of_eventuallyEq <| eventually_of_mem (isOpen_ball.mem_nhds hc')
      fun c' hc'' ↦ φ.right_inv (htarget hc'')
  · -- A zero of the coordinate field is a zero of the field, since `dφ.symm` is invertible.
    have hinv := isInvertible_mfderiv_extChartAt_symm (I := I) (htarget hc')
    have h := hinv.self_apply_inverse (V c (φ.symm (xE c)))
    rwa [← mpullback_apply, hx0, map_zero, eq_comm] at h
  · -- A zero `y` of the field near `x₀` is read as a zero of the coordinate field.
    have h0 : mpullback 𝓘(ℝ, E) I φ.symm (V c) (φ y) = 0 := by
      rw [mpullback_extChartAt_symm_apply_eq_mfderiv (V c) hy
        (by simp only [I.range_eq_univ, Filter.univ_mem]), hVy, map_zero]
    rw [← huniq (φ y) (ball_subset_ball (min_le_left _ _) hyδ) h0, φ.left_inv hy]
  · rw [hφx]
    exact (closedBall_subset_closedBall' (by linarith [mem_ball.1 (hnear hc')])).trans hRt

/-- The coordinate fields of a jointly `C^n` family of vector fields in the extended chart at a zero
`x₀` of `V c₀` are jointly `C^n` at `(c₀, φ x₀)`, and the coordinate field of `V c₀` vanishes at
`φ x₀` with the chart derivative as derivative. -/
private theorem coordinateFieldFamily_data {A : E →L[ℝ] E} (hn : 1 ≤ n)
    (hV : ContMDiffAt (𝓘(ℝ, Λ).prod I) I.tangent n
      (fun p : Λ × M ↦ (V p.1 p.2 : TangentBundle I M)) (c₀, x₀))
    (hx₀ : V c₀ x₀ = 0) (hA : (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative I (V c₀) x₀) :
    ContDiffAt ℝ n (fun p : Λ × E ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm (V p.1) p.2)
      (c₀, extChartAt I x₀ x₀) ∧
      mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm (V c₀) (extChartAt I x₀ x₀) = 0 ∧
      HasFDerivAt (mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm (V c₀)) A
        (extChartAt I x₀ x₀) :=
  ⟨hV.contDiffAt_uncurry_mpullback_extChartAt_symm,
    (coordinateField_data hn (hV.comp x₀ (contMDiffAt_const.prodMk contMDiffAt_id)) hx₀ hA).2⟩

end TauCeti

namespace ContinuousLinearMap

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M] (A P : E →L[ℝ] E)
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {V : Λ → (x : M) → TangentSpace I x} {c₀ : Λ} {x₀ : M} {n : ℕ} {K α : ℝ≥0}
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ z : E,
    ‖NormedSpace.exp (t • A) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ z : E,
    ‖NormedSpace.exp (t • A) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖)
  (hα : 0 < α) (hP : IsIdempotentElem P) (hAP : Commute A P) (hn : 1 ≤ n)
  (hV : ContMDiffAt (𝓘(ℝ, Λ).prod I) I.tangent n
    (fun p : Λ × M ↦ (V p.1 p.2 : TangentBundle I M)) (c₀, x₀))
  (hx₀ : V c₀ x₀ = 0) (hA : (A : E →ₗ[ℝ] E) = TauCeti.vectorFieldChartDerivative I (V c₀) x₀)

include hs hu hα hP hAP hn hV hx₀ hA

/-- **Local stable manifolds of a smooth family of vector fields on a manifold depend smoothly on
the parameter.** Let `V c` be vector fields on a `C¹` manifold with a boundaryless
finite-dimensional model, depending on a parameter `c` in a finite-dimensional space, jointly
`C^n`, `n ≥ 1`, at `(c₀, x₀)` as a map into the tangent bundle. Suppose that `V c₀` vanishes at
`x₀` and that its chart derivative `A` there has an exponential dichotomy with commuting stable
projection `P`. Write `φ` for the extended chart at `x₀`. Then for `c` in a ball of radius `δ`
around `c₀`:

* `V c` has a zero `x c` in the chart domain, the only one whose chart image lies in the ball of
  radius `δ` around `φ x₀`, with `x c₀ = x₀` and chart image `φ (x c)` of class `C^n` in `c`;
* the closed ball of radius `r` around `φ (x c)` lies in the chart target, and the points `p`
  whose forward integral curve of `V c` stays in `φ.symm '' closedBall (φ (x c)) r`, truncated by
  `‖P (φ p - φ (x c))‖ ≤ ρ`, are exactly the points `φ.symm (φ (x c) + (z + g c z))` with
  `z ∈ range P` and `‖z‖ ≤ ρ`, for a map `g c` with values in `ker P`, vanishing at `0` and
  Lipschitz with a constant independent of `c`; this parametrization is injective;
* every forward integral curve of `V c` staying in `φ.symm '' closedBall (φ (x c)) r` tends to
  `x c`.

The radii `δ`, `r` and `ρ` do not depend on `c`, and `(z, c) ↦ g c z` is jointly `C^n` at every
point with `‖z‖ ≤ ρ` and `c` in the ball of radius `δ`. At `c₀` the graph is tangent to
`range P`, so the local stable manifold of `V c₀` is tangent at `x₀` to the image of the stable
subspace of the chart derivative. -/
theorem exists_localStableGraph_contDiffAt_prod_of_contMDiffAt :
    ∃ x : Λ → M, x c₀ = x₀ ∧ ∃ δ > 0, ∃ r > 0, ∃ ρ > 0, ∃ g : Λ → E → E, ∃ C : ℝ≥0,
      HasFDerivAt (g c₀) (0 : E →L[ℝ] E) 0 ∧
      (∀ c ∈ ball c₀ δ, x c ∈ (extChartAt I x₀).source ∧
        ContDiffAt ℝ n (fun c ↦ extChartAt I x₀ (x c)) c ∧ V c (x c) = 0 ∧
        (∀ y ∈ (extChartAt I x₀).source, extChartAt I x₀ y ∈ ball (extChartAt I x₀ x₀) δ →
          V c y = 0 → y = x c) ∧
        LipschitzWith C (g c) ∧ g c 0 = 0 ∧ (∀ z, P (g c z) = 0) ∧ (∀ z, g c (P z) = g c z) ∧
        closedBall (extChartAt I x₀ (x c)) r ⊆ (extChartAt I x₀).target ∧
        {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ (V c) (Ici 0) ∧ γ 0 = p ∧
            MapsTo γ (Ici 0) ((extChartAt I x₀).symm '' closedBall (extChartAt I x₀ (x c)) r)) ∧
            ‖P (extChartAt I x₀ p - extChartAt I x₀ (x c))‖ ≤ ρ} =
          (fun z ↦ (extChartAt I x₀).symm (extChartAt I x₀ (x c) + (z + g c z))) ''
            (range P ∩ closedBall 0 ρ) ∧
        InjOn (fun z ↦ (extChartAt I x₀).symm (extChartAt I x₀ (x c) + (z + g c z)))
          (range P ∩ closedBall 0 ρ) ∧
        ∀ γ : ℝ → M, IsMIntegralCurveOn γ (V c) (Ici 0) →
          MapsTo γ (Ici 0) ((extChartAt I x₀).symm '' closedBall (extChartAt I x₀ (x c)) r) →
          Tendsto γ atTop (𝓝 (x c))) ∧
      ∀ c ∈ ball c₀ δ, ∀ z ∈ closedBall (0 : E) ρ,
        ContDiffAt ℝ n (fun p : E × Λ ↦ g p.2 p.1) (z, c) := by
  obtain ⟨hUn, hU0, hUA⟩ := TauCeti.coordinateFieldFamily_data hn hV hx₀ hA
  obtain ⟨R, hR, hRt⟩ := nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds (I := I) x₀)
  obtain ⟨xE, hxE₀, δ, hδ, r, hr, hrR, ρ, hρ, g, C, hg₀, hc, hgn⟩ :=
    exists_localStableGraph_contDiffAt_prod (Λ := Λ)
      (V := fun c ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm (V c)) (c₀ := c₀) A P hs hu hα hP
      hAP hn hUn hU0 hUA (half_pos hR)
  obtain ⟨δ', hδ', hδ'δ, hzero⟩ := TauCeti.exists_zero_data_of_mpullback hxE₀ hδ hR hRt hrR
    fun c hc' ↦ ⟨(hc c hc').1, (hc c hc').2.1, (hc c hc').2.2.1⟩
  refine ⟨fun c ↦ (extChartAt I x₀).symm (xE c), by beta_reduce; rw [hxE₀, extChartAt_to_inv], δ',
    hδ', r, hr,
    ρ, hρ, g, C, hg₀, fun c hc' ↦ ?_, fun c hc' ↦ hgn c (ball_subset_ball hδ'δ hc')⟩
  obtain ⟨hsrc, hφx, hxn, hVx, huniq, hrt⟩ := hzero c hc'
  obtain ⟨-, -, -, hgL, hg0, hPg, hgP, hset, htend⟩ := hc c (ball_subset_ball hδ'δ hc')
  refine ⟨hsrc, hxn, hVx, huniq, hgL, hg0, hPg, hgP, hrt, ?_, ?_, fun γ hγ hγB ↦ ?_⟩
  · rw [TauCeti.setOf_exists_isMIntegralCurveOn_mapsTo_eq_image hrt self_mem_Ici
      fun z ↦ ‖P z‖ ≤ ρ, hφx, hset, image_image]
  · -- The graph points stay in the confinement ball, so the inverse chart is injective on them.
    rw [hφx] at hrt ⊢
    exact TauCeti.injOn_extChartAt_symm_add_add hP hPg inter_subset_left fun z hz ↦
      hrt <| add_mem_closedBall_iff_norm.2 <|
        TauCeti.norm_add_le_of_setOf_eq_image self_mem_Ici hset hz
  · beta_reduce at hγB ⊢
    rw [hφx] at hγB hrt
    exact TauCeti.tendsto_of_isMIntegralCurveOn_mapsTo hrt (Ici_mem_atTop 0) htend hγ hγB

/-- **Local unstable manifolds of a smooth family of vector fields on a manifold depend smoothly
on the parameter.** Under the hypotheses of
`ContinuousLinearMap.exists_localStableGraph_contDiffAt_prod_of_contMDiffAt`, write `φ` for the
extended chart at `x₀`. For `c` in a ball of radius `δ` around `c₀`, the field `V c` has a zero
`x c` in the chart domain, the only one whose chart image lies in the ball of radius `δ` around
`φ x₀`, with `x c₀ = x₀` and `φ (x c)` of class `C^n` in `c`. The closed ball of radius `r`
around `φ (x c)` lies in the chart target, and the points `p` whose backward integral curve of
`V c` stays in `φ.symm '' closedBall (φ (x c)) r`, truncated by `‖(1 - P) (φ p - φ (x c))‖ ≤ ρ`,
are exactly the points `φ.symm (φ (x c) + (z + g c z))` with `z ∈ range (1 - P)` and `‖z‖ ≤ ρ`,
for a map `g c` with values in `range P`, vanishing at `0` and Lipschitz with a constant
independent of `c`; this parametrization is injective, and these backward integral curves tend
to `x c` as time tends to `-∞`. The map `(z, c) ↦ g c z` is jointly `C^n` at every point with
`‖z‖ ≤ ρ` and `c` in the ball of radius `δ`, and at `c₀` the graph is tangent to
`range (1 - P)`. -/
theorem exists_localUnstableGraph_contDiffAt_prod_of_contMDiffAt :
    ∃ x : Λ → M, x c₀ = x₀ ∧ ∃ δ > 0, ∃ r > 0, ∃ ρ > 0, ∃ g : Λ → E → E, ∃ C : ℝ≥0,
      HasFDerivAt (g c₀) (0 : E →L[ℝ] E) 0 ∧
      (∀ c ∈ ball c₀ δ, x c ∈ (extChartAt I x₀).source ∧
        ContDiffAt ℝ n (fun c ↦ extChartAt I x₀ (x c)) c ∧ V c (x c) = 0 ∧
        (∀ y ∈ (extChartAt I x₀).source, extChartAt I x₀ y ∈ ball (extChartAt I x₀ x₀) δ →
          V c y = 0 → y = x c) ∧
        LipschitzWith C (g c) ∧ g c 0 = 0 ∧
        (∀ z, (ContinuousLinearMap.id ℝ E - P) (g c z) = 0) ∧
        (∀ z, g c ((ContinuousLinearMap.id ℝ E - P) z) = g c z) ∧
        closedBall (extChartAt I x₀ (x c)) r ⊆ (extChartAt I x₀).target ∧
        {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ (V c) (Iic 0) ∧ γ 0 = p ∧
            MapsTo γ (Iic 0) ((extChartAt I x₀).symm '' closedBall (extChartAt I x₀ (x c)) r)) ∧
            ‖(ContinuousLinearMap.id ℝ E - P) (extChartAt I x₀ p - extChartAt I x₀ (x c))‖ ≤ ρ} =
          (fun z ↦ (extChartAt I x₀).symm (extChartAt I x₀ (x c) + (z + g c z))) ''
            (range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) ∧
        InjOn (fun z ↦ (extChartAt I x₀).symm (extChartAt I x₀ (x c) + (z + g c z)))
          (range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ) ∧
        ∀ γ : ℝ → M, IsMIntegralCurveOn γ (V c) (Iic 0) →
          MapsTo γ (Iic 0) ((extChartAt I x₀).symm '' closedBall (extChartAt I x₀ (x c)) r) →
          Tendsto γ atBot (𝓝 (x c))) ∧
      ∀ c ∈ ball c₀ δ, ∀ z ∈ closedBall (0 : E) ρ,
        ContDiffAt ℝ n (fun p : E × Λ ↦ g p.2 p.1) (z, c) := by
  obtain ⟨hUn, hU0, hUA⟩ := TauCeti.coordinateFieldFamily_data hn hV hx₀ hA
  obtain ⟨R, hR, hRt⟩ := nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds (I := I) x₀)
  obtain ⟨xE, hxE₀, δ, hδ, r, hr, hrR, ρ, hρ, g, C, hg₀, hc, hgn⟩ :=
    exists_localUnstableGraph_contDiffAt_prod (Λ := Λ)
      (V := fun c ↦ mpullback 𝓘(ℝ, E) I (extChartAt I x₀).symm (V c)) (c₀ := c₀) A P hs hu hα hP
      hAP hn hUn hU0 hUA (half_pos hR)
  obtain ⟨δ', hδ', hδ'δ, hzero⟩ := TauCeti.exists_zero_data_of_mpullback hxE₀ hδ hR hRt hrR
    fun c hc' ↦ ⟨(hc c hc').1, (hc c hc').2.1, (hc c hc').2.2.1⟩
  refine ⟨fun c ↦ (extChartAt I x₀).symm (xE c), by beta_reduce; rw [hxE₀, extChartAt_to_inv], δ',
    hδ', r, hr, ρ, hρ, g, C, hg₀, fun c hc' ↦ ?_, fun c hc' ↦ hgn c (ball_subset_ball hδ'δ hc')⟩
  obtain ⟨hsrc, hφx, hxn, hVx, huniq, hrt⟩ := hzero c hc'
  obtain ⟨-, -, -, hgL, hg0, hPg, hgP, hset, htend⟩ := hc c (ball_subset_ball hδ'δ hc')
  -- `‖z - P z‖` is the norm of `(1 - P) z`, the truncation of the normed theorem.
  have hsub (z : E) : ‖(ContinuousLinearMap.id ℝ E - P) z‖ = ‖z - P z‖ := by
    rw [sub_apply, id_apply]
  refine ⟨hsrc, hxn, hVx, huniq, hgL, hg0, hPg, hgP, hrt, ?_, ?_, fun γ hγ hγB ↦ ?_⟩
  · rw [TauCeti.setOf_exists_isMIntegralCurveOn_mapsTo_eq_image hrt self_mem_Iic
      fun z ↦ ‖(ContinuousLinearMap.id ℝ E - P) z‖ ≤ ρ, hφx]
    simp only [hsub]
    rw [hset, image_image]
  · -- The graph points stay in the confinement ball, so the inverse chart is injective on them.
    rw [hφx] at hrt ⊢
    exact TauCeti.injOn_extChartAt_symm_add_add hP.one_sub hPg inter_subset_left fun z hz ↦
      hrt <| add_mem_closedBall_iff_norm.2 <|
        TauCeti.norm_add_le_of_setOf_eq_image self_mem_Iic hset hz
  · beta_reduce at hγB ⊢
    rw [hφx] at hγB hrt
    exact TauCeti.tendsto_of_isMIntegralCurveOn_mapsTo hrt (Iic_mem_atBot 0) htend hγ hγB

end ContinuousLinearMap
