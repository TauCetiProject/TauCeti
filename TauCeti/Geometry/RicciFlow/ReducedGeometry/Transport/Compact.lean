/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Transport.Regularity
import TauCeti.Geometry.Manifold.ExtChartAt.Lebesgue
import TauCeti.Topology.Order.Interval.Section

/-!
# Ricci-adapted transport on a compact interval

If the curve is `C¹` at each point of `[a, b]`, stays in the manifold interior, and its clock
stays in the flow domain on `[a, b]`, every tangent vector at `γ a` extends to a Ricci-adapted
field on `[a, b]`. These fields supply the two-time transport maps.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.43.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {T : ℝ} {γ : ℝ → M} {s : Set ℝ}

/-- Every initial vector has a Ricci-adapted extension on a compact interval. At each time in the
interval, the curve is `C¹`, its value lies in the manifold interior, and its clock lies in the
flow domain. -/
theorem IsRicciFlowOn.exists_isRicciAdaptedOn_Icc_left (hg : IsRicciFlowOn g s)
    {a b : ℝ} (hab : a ≤ b) (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ) I 1 γ t)
    (hγ_int : MapsTo γ (Icc a b) (I.interior M))
    (h_time : MapsTo (fun r : ℝ ↦ T - r ^ 2) (Icc a b) s)
    (v : TangentSpace I (γ a)) :
    ∃ V : ∀ r, TangentSpace I (γ r), V a = v ∧ IsRicciAdaptedOn g T γ V (Icc a b) := by
  obtain ⟨δ, hδ, hcover⟩ := isCompact_Icc.exists_forall_dist_lt_mem_extChartAt_source
    (I := I) (fun r hr ↦ (hγ r hr).continuousAt)
  let ρ := δ / 2
  have hρ : 0 < ρ := by positivity
  have hball (r : ℝ) : Icc (r - ρ) (r + ρ) ⊆ Metric.ball r δ := by
    rw [← Real.closedBall_eq_Icc]
    exact Metric.closedBall_subset_ball (half_lt_self hδ)
  have hloc (r : ℝ) (hr : r ∈ Icc a b) (w : TangentSpace I (γ r)) :
      ∃ U : ∀ z, TangentSpace I (γ z), U r = w ∧
        ∀ z ∈ Icc (r - ρ) (r + ρ), z ∈ Icc a b → IsRicciAdaptedOn g T γ U {z} := by
    obtain ⟨x, hx⟩ := hcover r hr
    let l := max a (r - ρ)
    let u := min b (r + ρ)
    have hr' : r ∈ Icc l u := ⟨max_le hr.1 (sub_le_self _ hρ.le),
      le_min hr.2 (le_add_of_nonneg_right hρ.le)⟩
    have hlocal : Icc l u ⊆ Icc (r - ρ) (r + ρ) :=
      Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
    have hglobal : Icc l u ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hsub : MapsTo γ (Icc l u) (extChartAt I x).source := fun z hz ↦
      hx z (Metric.mem_ball.mp (hball r (hlocal hz)))
    have hγ' (z : ℝ) (hz : z ∈ Icc l u) : ContMDiffAt 𝓘(ℝ) I 1 γ z :=
      hγ z (hglobal hz)
    have hA : ContinuousOn (ricciAdaptedChartCoefficient g T γ x) (Icc l u) := by
      rcases (hr'.1.trans hr'.2).eq_or_lt with heq | hlu
      · rw [← heq, Icc_self]
        exact continuousOn_singleton _ _
      · intro z hz
        exact hg.continuousWithinAt_ricciAdaptedChartCoefficient hz (uniqueDiffOn_Icc hlu)
          (fun _ hw ↦ h_time (hglobal hw)) (hγ' z hz) (hγ_int (hglobal hz)) (hsub hz)
    obtain ⟨U, hw, hU⟩ := exists_isRicciAdaptedOn_Icc_of_continuousOn_chartCoefficient
      (x := x) hr' hγ' (fun z hz ↦ by
        have hz' : γ z ∈ (extChartAt I x).source := hsub hz
        simpa using hz') hA w
    exact ⟨U, hw, fun z hz hz' ↦ isRicciAdaptedOn_iff_forall_singleton.mp hU z
      ⟨max_le hz'.1 hz.1, le_min hz'.2 hz.2⟩⟩
  obtain ⟨V, hv, hV⟩ := exists_section_Icc_of_uniform_local
    (Q := fun U r ↦ r ∈ Icc a b → IsRicciAdaptedOn g T γ U {r})
    (fun {_ _ _} heq hU hr ↦ (hU hr).congr_of_eventuallyEq (by rintro _ rfl; exact heq))
    hab hρ (fun {_ _ _ _} hsub _ hU hW heq r hr ↦
      (isRicciAdaptedOn_iff_forall_singleton.mpr fun z hz ↦ hU z hz (hsub hz)).eq_of_eq
        (isRicciAdaptedOn_iff_forall_singleton.mpr fun z hz ↦ hW z hz (hsub hz))
        hg isPreconnected_Icc
        (fun _ hz ↦ h_time (hsub hz)) ⟨hr.1.trans hr.2, le_rfl⟩ hr heq) hloc v
  exact ⟨V, hv, isRicciAdaptedOn_iff_forall_singleton.mpr fun r hr ↦
    hV r ⟨by linarith [hr.1], hr.2⟩ hr⟩

end TauCeti
