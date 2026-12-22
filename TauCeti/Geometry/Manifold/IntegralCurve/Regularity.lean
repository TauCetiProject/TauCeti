/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# Regularity of integral curves on parameter sets

On any parameter set, `IsMIntegralCurveOn.contMDiffOn_one` gives C¹ regularity
from continuity of the field along the curve, even on manifolds with boundary.

An integral curve gains one derivative when its vector field is `C^n` at every point of
the curve image. Regularity is within the given parameter set, including closed intervals.
Neither an extension beyond its endpoints nor interior points of the manifold are required.

The field evaluated along the curve gives its velocity lift. At each order, composing the
field with the curve and applying `TauCeti.Manifold.contMDiffOn_succ_of_hasMFDerivWithinAt`
gives the next order of regularity.

## Main results

* `TauCeti.Manifold.contMDiffOn_succ_of_isMIntegralCurveOn`: regularity on arbitrary parameter sets.
* `TauCeti.Manifold.contMDiffAt_two_of_isMIntegralCurveAt`: local `C²` regularity.
* `TauCeti.Manifold.contMDiff_succ_of_isMIntegralCurve` and
  `TauCeti.Manifold.contMDiff_of_isMIntegralCurve`: all-time finite-order and smooth regularity.
-/

public section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An integral curve is C¹ on any parameter set if the field along it is continuous.
The field supplies the prescribed velocity, including at isolated parameters. -/
theorem _root_.IsMIntegralCurveOn.contMDiffOn_one [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s)
    (hv : ContinuousOn (fun t ↦ (⟨γ t, v (γ t)⟩ : TangentBundle I M)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s := by
  let _ : IsManifold I ((0 : ℕ∞) + (1 : ℕ∞ω)) M := by simpa
  exact contMDiffOn_succ_of_hasMFDerivWithinAt (V := fun t ↦ v (γ t)) (n := 0) hγ
    (contMDiffOn_zero_iff.mpr hv)

/-- An integral curve is `C^(n + 1)` within any parameter set if the
vector field is `C^n` at every point of the curve image. -/
theorem contMDiffOn_succ_of_isMIntegralCurveOn (n : ℕ) [IsManifold I (n + 1 : ℕ) M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s)
    (hv : let _ : IsManifold I 1 M := IsManifold.of_le (n := (n + 1 : ℕ)) (by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n));
      ∀ t ∈ s,
        ContMDiffAt I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I (n + 1 : ℕ) γ s := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := (n + 1 : ℕ)) (by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  change ∀ t ∈ s,
    ContMDiffAt I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t) at hv
  suffices ∀ k : ℕ, k ≤ n + 1 → ContMDiffOn 𝓘(ℝ, ℝ) I k γ s from this _ le_rfl
  intro k hk
  induction k with
  | zero => exact contMDiffOn_zero_iff.mpr hγ.continuousOn
  | succ k ih =>
    have hk' := Nat.le_of_succ_le_succ hk
    have : IsManifold I ((k : ℕ∞) + (1 : ℕ∞ω)) M :=
      IsManifold.of_le (n := (n + 1 : ℕ)) (by exact_mod_cast hk)
    have hprev := ih (Nat.le_of_succ_le hk)
    apply contMDiffOn_succ_of_hasMFDerivWithinAt (n := k) (V := fun t ↦ v (γ t)) hγ
    intro t ht
    exact ((hv t ht).of_le (by exact_mod_cast hk')).comp_contMDiffWithinAt t (hprev t ht)

/-- An integral curve is `C²` within any parameter set when the
vector field is `C¹` at every point of the curve image. This includes closed interval endpoints. -/
theorem contMDiffOn_two_of_isMIntegralCurveOn [IsManifold I 2 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ v s)
    (hv : ∀ t ∈ s,
      ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s :=
  contMDiffOn_succ_of_isMIntegralCurveOn 1 hγ hv

/-- A local integral curve is `C²` at its initial parameter if the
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

/-- An integral curve of a `C^n` vector field on a smooth manifold is `C^(n + 1)`. -/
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
    (fun _ _ => hv.contMDiffAt))

/-- An integral curve of an infinitely smooth vector field on a smooth manifold is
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

end TauCeti.Manifold
