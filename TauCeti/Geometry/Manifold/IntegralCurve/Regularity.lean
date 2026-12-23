/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# Regularity of integral curves on parameter sets

An integral curve gains one derivative when its vector field is `C^n` at every point of
the curve image and those points are interior to the manifold. Regularity is within any
parameter set, including closed intervals: no extension
of the curve beyond its endpoints is assumed.

In coordinates the first derivative is the vector field evaluated along the curve. The
within-set ODE regularity theorem then gives `C^(n + 1)` regularity. Applied to the geodesic
spray, this removes the separate regularity assumption on the projected curve in the spray
characterization of geodesics.

Let `σ` be an integral curve of `X` on a parameter set with unique derivatives. Its image under a
map `f` differentiable at the points of `σ` has velocity `df X`. If moreover `X` is continuous and
`df X` is, along `σ`, a tangent field along `f` which is `C¹` at the points of `σ`, then the image
is `C²`, also where the curve meets the boundary.

## Main results

* `TauCeti.Manifold.contMDiffOn_succ_of_isMIntegralCurveOn`: regularity on arbitrary parameter sets.
* `TauCeti.Manifold.contMDiffAt_two_of_isMIntegralCurveAt`: local `C²` regularity.
* `TauCeti.Manifold.contMDiff_succ_of_isMIntegralCurve` and
  `TauCeti.Manifold.contMDiff_of_isMIntegralCurve`: all-time finite-order and smooth regularity.
* `TauCeti.Manifold.curveVelocityWithin_comp_of_isMIntegralCurveOn` and
  `TauCeti.Manifold.contMDiffOn_comp_of_isMIntegralCurveOn`: the velocity and the `C²` regularity
  of the image of an integral curve under a map.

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

/-- An integral curve is `C^(n + 1)` within any parameter set if the
vector field is `C^n` at every point of the curve image and those points are interior to the
manifold. -/
theorem contMDiffOn_succ_of_isMIntegralCurveOn (n : ℕ) [IsManifold I (n + 1 : ℕ) M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s)
    (hinterior : ∀ t ∈ s, I.IsInteriorPoint (γ t))
    (hv : let _ : IsManifold I 1 M := IsManifold.of_le (n := (n + 1 : ℕ)) (by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n));
      ∀ t ∈ s,
        ContMDiffAt I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I (n + 1 : ℕ) γ s := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := (n + 1 : ℕ)) (by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  -- Unfold the dependent let so the tangent bundle uses the installed low-order instance.
  change ∀ t ∈ s,
    ContMDiffAt I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t) at hv
  intro t₀ ht₀
  rw [contMDiffWithinAt_iff_target]
  refine ⟨(hγ t₀ ht₀).continuousWithinAt, ?_⟩
  -- Read the equation in the chart at the current value and restrict to its source.
  let c : ℝ → E := extChartAt I (γ t₀) ∘ γ
  let w : E → E := fun x ↦
    tangentCoordChange I ((extChartAt I (γ t₀)).symm x) (γ t₀)
      ((extChartAt I (γ t₀)).symm x) (v ((extChartAt I (γ t₀)).symm x))
  have hw : ContDiffAt ℝ n w (extChartAt I (γ t₀) (γ t₀)) := by
    have h := hv t₀ ht₀
    rw [contMDiffAt_iff] at h
    exact (h.2.contDiffAt
      (range_mem_nhds_isInteriorPoint (hinterior t₀ ht₀))).snd
  obtain ⟨u, hu, hwu⟩ := hw.contDiffOn le_rfl (by simp)
  have hcsrc : ∀ᶠ t in 𝓝[s] t₀, γ t ∈ (extChartAt I (γ t₀)).source :=
    (hγ t₀ ht₀).continuousWithinAt.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := I) _)
  have hcu : ∀ᶠ t in 𝓝[s] t₀, c t ∈ u :=
    ((continuousAt_extChartAt (γ t₀)).comp_continuousWithinAt
      (hγ t₀ ht₀).continuousWithinAt).eventually hu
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

/-- An integral curve on a boundaryless manifold is `C²` within any parameter set when the
vector field is `C¹` at every point of the curve image. This includes closed interval endpoints. -/
theorem contMDiffOn_two_of_isMIntegralCurveOn [BoundarylessManifold I M] [IsManifold I 2 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s)
    (hv : ∀ t ∈ s,
      ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s :=
  contMDiffOn_succ_of_isMIntegralCurveOn 1 hγ
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hv

section Boundaryless

variable [BoundarylessManifold I M]

/-- A local integral curve on a boundaryless manifold is `C²` at its initial parameter if the
vector field is `C¹` at the corresponding point of the curve. -/
theorem contMDiffAt_two_of_isMIntegralCurveAt [IsManifold I 2 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {t₀ : ℝ}
    (hγ : IsMIntegralCurveAt γ v t₀)
    (hv : ContMDiffAt I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)) (γ t₀)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t₀ := by
  have hv' : ∀ᶠ t in 𝓝 t₀,
      ContMDiffAt I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)) (γ t) :=
    hγ.continuousAt.tendsto.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hv)
  obtain ⟨s, hs, hγs⟩ := isMIntegralCurveAt_iff.mp hγ
  obtain ⟨u, hus, huopen, ht₀⟩ := mem_nhds_iff.mp (Filter.inter_mem hs hv')
  exact (contMDiffOn_two_of_isMIntegralCurveOn
    (hγs.mono fun _ ht => (hus ht).1) (fun _ ht => (hus ht).2)).contMDiffAt
    (huopen.mem_nhds ht₀)

/-- An integral curve of a `C^n` vector field on a boundaryless smooth manifold is `C^(n + 1)`. -/
theorem contMDiff_succ_of_isMIntegralCurve (n : ℕ) [IsManifold I (n + 1 : ℕ) M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x}
    (hγ : IsMIntegralCurve γ v)
    (hv : let _ : IsManifold I 1 M := IsManifold.of_le (n := (n + 1 : ℕ)) (by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n));
      CMDiff n (fun x => (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff 𝓘(ℝ, ℝ) I (n + 1 : ℕ) γ := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := (n + 1 : ℕ)) (by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  -- Unfold the dependent let so the tangent bundle uses the installed low-order instance.
  change CMDiff n (fun x => (⟨x, v x⟩ : TangentBundle I M)) at hv
  exact contMDiffOn_univ.mp (contMDiffOn_succ_of_isMIntegralCurveOn n
    (hγ.isMIntegralCurveOn univ)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun _ _ => hv.contMDiffAt))

/-- An integral curve of an infinitely smooth vector field on a boundaryless smooth manifold is
infinitely smooth. -/
theorem contMDiff_of_isMIntegralCurve [IsManifold I ∞ M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x}
    (hγ : IsMIntegralCurve γ v)
    (hv : CMDiff ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
  rw [contMDiff_infty]
  intro n
  let _ : IsManifold I (n + 1 : ℕ) M := IsManifold.of_le (n := ∞)
    (by exact_mod_cast le_top)
  exact (contMDiff_succ_of_isMIntegralCurve n hγ (hv.of_le (by exact_mod_cast le_top))).of_le
    (by exact_mod_cast Nat.le_succ n)

end Boundaryless

/-! ### Images of integral curves -/

section Image

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {f : N → M} {X : Π y : N, TangentSpace J y} {σ : ℝ → N} {s : Set ℝ}

/-- Let `σ` be an integral curve of `X` on `s`. If `f` is differentiable at `σ t` and `s` has unique
derivatives at `t ∈ s`, then `f ∘ σ` has velocity `df X` at `t`. -/
theorem curveVelocityWithin_comp_of_isMIntegralCurveOn (hσ : IsMIntegralCurveOn σ X s)
    {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) (hf : MDifferentiableAt J I f (σ t)) :
    curveVelocityWithin I (f ∘ σ) s t = mfderiv J I f (σ t) (X (σ t)) := by
  rw [curveVelocityWithin_map hf hs (hσ t ht).mdifferentiableWithinAt,
    curveVelocityWithin_eq_of_hasMFDerivWithinAt (hσ t ht) hs]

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
    have : IsManifold J ((0 : ℕ) + 1) N := by simpa using ‹IsManifold J 1 N›
    have h := contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin (n := 0) hs hσd <| by
      rw [Nat.cast_zero, contMDiffOn_zero_iff]
      refine ContinuousOn.congr (f := fun t ↦ (T% X) (σ t))
        (fun t ht ↦ (hX t ht).comp_continuousWithinAt (hσ t ht).continuousWithinAt) fun t ht ↦ ?_
      rw [curveVelocityLiftWithin_apply,
        curveVelocityWithin_eq_of_hasMFDerivWithinAt (hσ t ht) (hs t ht)]
    simpa using h
  -- The velocity `V ∘ σ` of `f ∘ σ` is then `C¹`.
  have : IsManifold I ((1 : ℕ) + 1) M := by simpa [one_add_one_eq_two] using ‹IsManifold I 2 M›
  have h := contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin (I := I) (n := 1) hs
    (fun t ht ↦ (hf t ht).comp_mdifferentiableWithinAt t (hσd t ht)) <| by
      rw [Nat.cast_one]
      refine ContMDiffOn.congr
        (fun t ht ↦ (hV t ht).comp_contMDiffWithinAt t (hσ1 t ht)) fun t ht ↦ ?_
      rw [curveVelocityLiftWithin_apply,
        curveVelocityWithin_comp_of_isMIntegralCurveOn hσ (hs t ht) ht (hf t ht), hfX t ht]
      rfl
  simpa [one_add_one_eq_two] using h

end Image

end TauCeti.Manifold
