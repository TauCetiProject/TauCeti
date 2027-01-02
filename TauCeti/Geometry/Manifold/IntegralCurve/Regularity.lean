/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Geometry.Manifold.IntegralCurve.Velocity
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# Regularity of integral curves on parameter sets

An integral curve gains one derivative when its vector field is `C^n` at every point of
the curve image. The manifold may have boundary, and the curve may meet it. Regularity is within
any parameter set, including closed intervals: no extension of the curve beyond its endpoints is
assumed.

In coordinates the first derivative is the vector field evaluated along the curve. The coordinate
field is `C^n` within the range of the model, which contains the coordinate curve. The within-set
ODE regularity theorem then gives `C^(n + 1)` regularity. Applied to the geodesic spray, this
removes the separate regularity assumption on the projected curve in the spray characterization of
geodesics.

The manifold need only be `C¹`, which is what the smoothness of a vector field as a map to the
tangent bundle needs to be stated. At each parameter `t` the smoothness of the field and of the
curve is then read in the preferred charts at `γ t`, and may depend on them. On a `C^(n + 1)`
manifold both notions are independent of the choice of charts.

Let `σ` be an integral curve of `X` on a parameter set with unique derivatives, and let `f` be a
map. If `X` is continuous and `df X` is, along `σ`, a tangent field along `f` which is `C¹` at the
points of `σ`, then `f ∘ σ` is `C²`, also where the curve meets the boundary.

## Main results

* `TauCeti.Manifold.contMDiffWithinAt_succ_of_isMIntegralCurveOn`: regularity at one parameter.
* `TauCeti.Manifold.contMDiffOn_succ_of_isMIntegralCurveOn`: regularity on arbitrary parameter sets.
* `TauCeti.Manifold.contMDiffAt_two_of_isMIntegralCurveAt`: local `C²` regularity.
* `TauCeti.Manifold.contMDiff_succ_of_isMIntegralCurve` and
  `TauCeti.Manifold.contMDiff_of_isMIntegralCurve`: all-time finite-order and smooth regularity.
* `TauCeti.Manifold.contMDiffOn_comp_of_isMIntegralCurveOn`: `C²` regularity of the image of an
  integral curve under a map.

## References

* The chart calculation adapts the original Tau Ceti proof of
  `IsMIntegralCurveAt.contMDiffAt_two`, formerly in
  `TauCeti.Geometry.Manifold.IntegralCurve.Basic`, to within-derivatives on arbitrary sets.
  The local and all-time regularity results below now follow from that general calculation.
-/

public section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An integral curve on a parameter set `s` is `C^(n + 1)` within `s` at a parameter `t₀ ∈ s` if
the vector field is `C^n` at `γ t₀`. The point `γ t₀` may lie on the boundary of the manifold.

The manifold need only be `C¹`. Both smoothness statements are then read in the preferred charts
at `γ t₀`; on a `C^(n + 1)` manifold they do not depend on the choice of charts. -/
theorem contMDiffWithinAt_succ_of_isMIntegralCurveOn (n : ℕ) [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ} {t₀ : ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (ht₀ : t₀ ∈ s)
    (hv : ContMDiffAt I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t₀)) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) I (n + 1 : ℕ) γ s t₀ := by
  rw [contMDiffWithinAt_iff_target]
  refine ⟨(hγ t₀ ht₀).continuousWithinAt, ?_⟩
  -- Read the equation in the chart at the current value and restrict to its source.
  let c : ℝ → E := extChartAt I (γ t₀) ∘ γ
  let w : E → E := fun x ↦
    tangentCoordChange I ((extChartAt I (γ t₀)).symm x) (γ t₀)
      ((extChartAt I (γ t₀)).symm x) (v ((extChartAt I (γ t₀)).symm x))
  have hw : ContDiffWithinAt ℝ n w (range I) (extChartAt I (γ t₀) (γ t₀)) :=
    (contMDiffAt_iff.mp hv).2.snd
  obtain ⟨u, hu, -, hwu⟩ := hw.contDiffOn le_rfl (by simp)
  rw [insert_eq_of_mem (extChartAt_target_subset_range _ (mem_extChartAt_target _))] at hu
  have hcsrc : ∀ᶠ t in 𝓝[s] t₀, γ t ∈ (extChartAt I (γ t₀)).source :=
    (hγ t₀ ht₀).continuousWithinAt.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := I) _)
  have hcu : ∀ᶠ t in 𝓝[s] t₀, c t ∈ u :=
    (tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_extChartAt (γ t₀)).comp_continuousWithinAt
      (hγ t₀ ht₀).continuousWithinAt, .of_forall fun t ↦ mem_range_self (chartAt H (γ t₀) (γ t))⟩
      ).eventually hu
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hcsrc.and hcu)
  obtain ⟨V, hVU, hVopen, htV⟩ := mem_nhds_iff.mp hU
  let r := s ∩ V
  have hsrc (t : ℝ) (ht : t ∈ r) : γ t ∈ (extChartAt I (γ t₀)).source :=
    (hUs ⟨hVU ht.2, ht.1⟩).1
  have hmaps : MapsTo c r u := fun t ht ↦ (hUs ⟨hVU ht.2, ht.1⟩).2
  have hd (t : ℝ) (ht : t ∈ r) : HasDerivWithinAt c (w (c t)) r t := by
    have h := hasDerivWithinAt_comp_curve (s := r)
      (mdifferentiableAt_extChartAt (I := I) (extChartAt_source I (γ t₀) ▸ hsrc t ht))
      ((hγ t ht.1).mono inter_subset_left)
    convert h using 1
    simp only [w, c, Function.comp_apply, mvfderiv]
    rw [(extChartAt I (γ t₀)).left_inv (hsrc t ht),
      (hasMFDerivAt_extChartAt (I := I)
        (extChartAt_source I (γ t₀) ▸ hsrc t ht)).mfderiv,
      mfderiv_chartAt_eq_tangentCoordChange (extChartAt_source I (γ t₀) ▸ hsrc t ht)]
    rfl
  have hc : ContDiffOn ℝ (n + 1 : ℕ) c r := mod_cast
    TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (n := n) (mod_cast hwu) hmaps hd
  have hct := hc t₀ ⟨ht₀, htV⟩
  rw [contDiffWithinAt_inter (hVopen.mem_nhds htV)] at hct
  exact hct.contMDiffWithinAt

/-- An integral curve is `C^(n + 1)` within any parameter set if the vector field is `C^n` at every
point of the curve image. The curve may meet the boundary of the manifold, which need only be `C¹`;
see `TauCeti.Manifold.contMDiffWithinAt_succ_of_isMIntegralCurveOn`. -/
theorem contMDiffOn_succ_of_isMIntegralCurveOn (n : ℕ) [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s)
    (hv : ∀ t ∈ s,
      ContMDiffAt I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I (n + 1 : ℕ) γ s :=
  fun t ht ↦ contMDiffWithinAt_succ_of_isMIntegralCurveOn n hγ ht (hv t ht)

/-- An integral curve is `C²` within any parameter set when the vector field is `C¹` at every point
of the curve image. This includes closed interval endpoints and points on the boundary of the
manifold. -/
theorem contMDiffOn_two_of_isMIntegralCurveOn [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s)
    (hv : ∀ t ∈ s,
      ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s :=
  contMDiffOn_succ_of_isMIntegralCurveOn 1 hγ hv

/-- A local integral curve is `C²` at its initial parameter if the vector field is `C¹` at the
corresponding point of the curve. -/
theorem contMDiffAt_two_of_isMIntegralCurveAt [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {t₀ : ℝ}
    (hγ : IsMIntegralCurveAt γ v t₀)
    (hv : ContMDiffAt I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)) (γ t₀)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t₀ := by
  obtain ⟨s, hs, hγs⟩ := isMIntegralCurveAt_iff.mp hγ
  exact (contMDiffWithinAt_succ_of_isMIntegralCurveOn 1 hγs (mem_of_mem_nhds hs) hv).contMDiffAt hs

/-- An integral curve of a `C^n` vector field is `C^(n + 1)`. The manifold need only be `C¹`; see
`TauCeti.Manifold.contMDiffWithinAt_succ_of_isMIntegralCurveOn`. -/
theorem contMDiff_succ_of_isMIntegralCurve (n : ℕ) [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x}
    (hγ : IsMIntegralCurve γ v)
    (hv : CMDiff n (fun x => (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff 𝓘(ℝ, ℝ) I (n + 1 : ℕ) γ :=
  contMDiffOn_univ.mp (contMDiffOn_succ_of_isMIntegralCurveOn n
    (hγ.isMIntegralCurveOn univ) (fun _ _ => hv.contMDiffAt))

/-- An integral curve of an infinitely smooth vector field is infinitely smooth. The manifold need
only be `C¹`; see `TauCeti.Manifold.contMDiffWithinAt_succ_of_isMIntegralCurveOn`. -/
theorem contMDiff_of_isMIntegralCurve [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x}
    (hγ : IsMIntegralCurve γ v)
    (hv : CMDiff ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
  rw [contMDiff_infty]
  intro n
  exact (contMDiff_succ_of_isMIntegralCurve n hγ (hv.of_le (by exact_mod_cast le_top))).of_le
    (by exact_mod_cast Nat.le_succ n)

/-! ### Images of integral curves -/

section Image

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {f : N → M} {X : Π y : N, TangentSpace J y} {σ : ℝ → N} {s : Set ℝ}

/-- Let `σ` be an integral curve, on a set with unique derivatives, of a vector field `X` which is
continuous at the points of `σ`, and let `df X = V` along `σ` for a tangent field `V` along `f`
which is `C¹` at the points of `σ`. Then `f ∘ σ` is `C²`. -/
theorem contMDiffOn_comp_of_isMIntegralCurveOn [IsManifold I 2 M] [IsManifold J 1 N]
    {V : ∀ y, TangentSpace I (f y)}
    (hσ : IsMIntegralCurveOn σ X s) (hs : UniqueDiffOn ℝ s)
    (hX : ∀ t ∈ s, ContinuousAt (T% X) (σ t))
    (hV : ∀ t ∈ s, ContMDiffAt J I.tangent 1
      (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (f y) (V y)) (σ t))
    (hfX : ∀ t ∈ s, mfderiv J I f (σ t) (X (σ t)) = V (σ t)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2 (f ∘ σ) s := by
  have hσd : MDifferentiableOn 𝓘(ℝ, ℝ) J σ s := fun t ht ↦ (hσ t ht).mdifferentiableWithinAt
  have hf (t : ℝ) (ht : t ∈ s) : MDifferentiableAt J I f (σ t) :=
    ((mdifferentiableAt_totalSpace_iff I _).mp ((hV t ht).mdifferentiableAt one_ne_zero)).1
  -- The velocity of `σ` is continuous, so `σ` is `C¹`.
  have hσ1 : ContMDiffOn 𝓘(ℝ, ℝ) J 1 σ s := by
    have h := hσd.contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin (n := 0) <| by
      rw [contMDiffOn_zero_iff]
      refine ContinuousOn.congr (f := fun t ↦ (T% X) (σ t))
        (fun t ht ↦ (hX t ht).comp_continuousWithinAt (hσ t ht).continuousWithinAt) fun t ht ↦ ?_
      rw [curveVelocityLiftWithin_apply,
        curveVelocityWithin_eq_of_hasMFDerivWithinAt (hσ t ht) (hs t ht)]
    simpa using h
  -- The velocity `V ∘ σ` of `f ∘ σ` is then `C¹`.
  have h := MDifferentiableOn.contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin (I := I)
    (n := 1) (fun t ht ↦ (hf t ht).comp_mdifferentiableWithinAt t (hσd t ht)) <| by
      refine ContMDiffOn.congr
        (fun t ht ↦ (hV t ht).comp_contMDiffWithinAt t (hσ1 t ht)) fun t ht ↦ ?_
      rw [curveVelocityLiftWithin_apply,
        curveVelocityWithin_comp_of_isMIntegralCurveOn hσ (hs t ht) ht (hf t ht), hfX t ht]
      rfl
  simpa [one_add_one_eq_two] using h

end Image

end TauCeti.Manifold
