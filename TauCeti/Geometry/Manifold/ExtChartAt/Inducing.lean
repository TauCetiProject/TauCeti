/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Parametric chart neighbourhoods along an inducing map

For an inducing map `ι : N → M`, a parameter space `P` and a partial homeomorphism `c` on the
parametric chart, `Topology.IsInducing.exists_isOpen_nhds_mapsTo_extChartAt_mem_source` chooses
one parameter neighbourhood and open sets of `M`, cut down along `ι`, on which the extended charts
of `N` and `M` land in the source of `c` and in a given open target set. It is the parametric
version of `Topology.IsInducing.exists_isOpen_extChartAt_zero_mem`.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open Set in
/-- Let `ι : N → M` be inducing, write `χ` and `φ` for the preferred extended charts at `ι x₀`
and `x₀`, and let `c` be a partial homeomorphism with `((s₀, φ x₀), 0) ∈ c.source` and `T` an
open set containing `(s₀, χ (ι x₀))`. Then there are an open `S' ⊆ S` containing `s₀` and open
sets `O ⊆ O₁` of `M` containing `ι x₀`, with `O` in the source of `χ`, such that
`(s, χ x) ∈ T` for `s ∈ S'` and `x ∈ O`, and such that `ι z ∈ O₁` implies `z ∈ φ.source` and
`((s, φ z), 0) ∈ c.source` for every `s ∈ S'`. -/
theorem _root_.Topology.IsInducing.exists_isOpen_nhds_mapsTo_extChartAt_mem_source
    {F H' N P : Type*} [TopologicalSpace P] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 F H'} [TopologicalSpace N] [ChartedSpace H' N]
    {ι : N → M} (hι : Topology.IsInducing ι)
    {x₀ : N} {s₀ : P} {S : Set P} (hS : IsOpen S) (hs₀ : s₀ ∈ S)
    {c : OpenPartialHomeomorph ((P × F) × F) (P × E)}
    (hc : ((s₀, extChartAt I' x₀ x₀), 0) ∈ c.source)
    {T : Set (P × E)} (hT : IsOpen T) (hxT : (s₀, extChartAt I (ι x₀) (ι x₀)) ∈ T) :
    ∃ (S' : Set P) (O O₁ : Set M), IsOpen S' ∧ s₀ ∈ S' ∧ S' ⊆ S ∧
      IsOpen O ∧ ι x₀ ∈ O ∧ O ⊆ (extChartAt I (ι x₀)).source ∧
      IsOpen O₁ ∧ ι x₀ ∈ O₁ ∧ O ⊆ O₁ ∧
      MapsTo (Prod.map id (extChartAt I (ι x₀))) (S' ×ˢ O) T ∧
      ∀ s ∈ S', ∀ x, ι x ∈ O₁ →
        x ∈ (extChartAt I' x₀).source ∧ ((s, extChartAt I' x₀ x), 0) ∈ c.source := by
  let χ := extChartAt I (ι x₀)
  let φ := extChartAt I' x₀
  obtain ⟨S₁, V₁, hS₁, hV₁, hs₁, hV₁x, hSV₁⟩ := isOpen_prod_iff.1
    (c.open_source.preimage (by fun_prop : Continuous
      fun p : P × (F × F) ↦ ((p.1, p.2.1), p.2.2))) s₀ (φ x₀, 0) hc
  obtain ⟨S₂, V₂, hS₂, hV₂, hs₂, hV₂x, hSV₂⟩ := isOpen_prod_iff.1 hT s₀ (χ (ι x₀)) hxT
  obtain ⟨O₁, hO₁, hx₀O₁, hO₁V₁⟩ := hι.exists_isOpen_extChartAt_zero_mem hV₁ hV₁x
  let O := χ.source ∩ χ ⁻¹' V₂ ∩ O₁
  have hO : IsOpen O :=
    ((continuousOn_extChartAt (ι x₀)).isOpen_inter_preimage (isOpen_extChartAt_source _) hV₂).inter
      hO₁
  refine ⟨S ∩ S₁ ∩ S₂, O, O₁, (hS.inter hS₁).inter hS₂, ⟨⟨hs₀, hs₁⟩, hs₂⟩,
    fun _ hs ↦ hs.1.1, hO, ⟨⟨mem_extChartAt_source _, hV₂x⟩, hx₀O₁⟩, fun _ hx ↦ hx.1.1,
    hO₁, hx₀O₁, fun _ hx ↦ hx.2, ?_, ?_⟩
  · intro p hp
    exact hSV₂ (mk_mem_prod hp.1.2 hp.2.1.2)
  · intro s hs x hx
    exact ⟨(hO₁V₁ x hx).1, hSV₁ (mk_mem_prod hs.1.2 (hO₁V₁ x hx).2)⟩

end TauCeti
