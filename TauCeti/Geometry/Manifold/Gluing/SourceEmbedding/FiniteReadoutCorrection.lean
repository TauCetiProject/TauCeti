/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Cutoff
public import TauCeti.Geometry.Manifold.Gluing.SourceEmbedding.InverseChartReadout
import TauCeti.Topology.Compactness.Compact

/-! # Relative correction from retained chart readouts

Compact overlap estimates for the inverse chart maps produce a correction that agrees
with the comparison already defined on the retained region.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

open Set Filter Topology TopologicalSpace TauCeti.SourceEmbedding
open scoped ContDiff Manifold

namespace TauCeti.SourceEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compact overlap readouts from retained chart neighborhoods give one smooth correction
which eventually sends new-chart points to the previously glued map on the compact overlap. -/
public theorem exists_diffeomorph_tendstoUniformlyOn_id_of_inverseChartReadout
    {V : Opens E} {W : Set V} {D : Type*}
    {Y : ℕ → Type*} (i : W → D) (F : ∀ k, D → Y k) (e : ∀ k, V → Y k)
    (he : ∀ᶠ k in atTop, Function.Injective (e k)) {Ω K : Set E} (hΩ : IsOpen Ω)
    (hΩV : Ω ⊆ (V : Set E)) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hlocal : ∀ x ∈ Ω, ∃ O, IsOpen O ∧ x ∈ O ∧
      (∀ᶠ k in atTop, (∀ y : W, ((y : V) : E) ∈ O → F k (i y) ∈ range (e k)) ∧
        ContDiffOn ℝ ∞ (inverseChartReadout i (e k) (F k)) O) ∧
      TendstoUniformlyOn (fun k ↦ inverseChartReadout i (e k) (F k)) id atTop O ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (inverseChartReadout i (e k) (F k)))
        (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop O) :
    ∃ a : ℕ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ᶠ k in atTop, (∀ x : E, x ∈ V ↔ a k x ∈ V) ∧ ∀ y : W, ((y : V) : E) ∈ K →
        ∃ z : V, (z : E) = a k (y : V) ∧ e k z = F k (i y)) ∧
      TendstoUniformlyOn (fun k ↦ (a k : E → E)) id atTop univ ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (a k : E → E))
        (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop univ := by
  let r := fun k ↦ inverseChartReadout i (e k) (F k)
  have hval : TendstoLocallyUniformlyOn r id atTop Ω := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro x hx
    obtain ⟨O, hO, hxO, _, hv, _⟩ := hlocal x hx
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), hv⟩
  have hder : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (r k))
      (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop Ω := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro x hx
    obtain ⟨O, hO, hxO, _, _, hd⟩ := hlocal x hx
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), hd⟩
  obtain ⟨B, S, _, hKB, _, _, hSΩ, a, ha, hav, had⟩ :=
    exists_diffeomorph_tendstoUniformlyOn_id_of_isCompact hΩ hK hKΩ
      (f := r) (fun x hx ↦ by
        obtain ⟨O, hO, hxO, hs, _, _⟩ := hlocal x hx
        exact ⟨O, hO, hxO, hs.mono fun _ hn ↦ hn.2⟩)
      (fun C hC hCΩ ↦ (hval.mono hCΩ).tendstoUniformlyOn hC)
      (fun C hC hCΩ ↦ (hder.mono hCΩ).tendstoUniformlyOn hC)
  have hP := hK.eventually_forall_of_forall_eventually_prod (l := atTop)
    (P := fun k x ↦ ∀ y : W, ((y : V) : E) = x → F k (i y) ∈ range (e k)) fun x hx ↦ by
    obtain ⟨O, hO, hxO, hs, _, _⟩ := hlocal x (hKΩ hx)
    refine mem_prod_iff.mpr ⟨_, hs, O, hO.mem_nhds hxO, ?_⟩
    intro p hp y hy
    exact hp.1.1 y (hy.symm ▸ hp.2)
  refine ⟨a, ?_, hav, had⟩
  filter_upwards [hP, ha, he] with k hk hka hke
  refine ⟨hka.2.2.2 V (hSΩ.trans hΩV), fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hk _ hy y rfl
  have hr := inverseChartReadout_apply i hke y z hz.symm
  exact ⟨z, hr.symm.trans (hka.1 (hKB hy)).symm, hz⟩

end TauCeti.SourceEmbedding
