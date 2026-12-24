/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.Shrink
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.GenusZero
public import TauCeti.Geometry.Manifold.Complex.DiffeomorphAnalytic
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.ChartedSpace
public import TauCeti.Geometry.Manifold.ContMDiff.Pullback
public import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Betti

/-!
# Compact uniformization: the Riemann sphere

A compact simply connected Riemann surface is biholomorphic to the Riemann sphere. This file
proves the compact branch of the uniformization classification by a genus count, using the
existing compact genus-zero classification
(`analyticGenus_eq_zero_iff_nonempty_diffeomorph_onePoint`) together with:

* `analyticGenus_eq_genus`: the analytic genus equals the topological genus;
* `finrank_deRhamCohomology_one_eq_two_mul_genus`: `dim H¹_dR = 2 · genus` for a closed
  connected oriented surface;
* `complexManifoldOrientation`: the canonical orientation of a complex manifold;
* `subsingleton_deRhamCohomology_one_of_simplyConnectedSpace`: simple connectivity forces
  `H¹_dR = 0`;
* `Diffeomorph.toAnalytic`: a biholomorphism (`C^∞`) between complex manifolds modelled without
  boundary on finite-dimensional complex normed spaces (in particular on `ℂ`) is a
  `C^ω`-diffeomorphism.

## Roadmap context

This is the compact input to the bordered-disc exhaustion/uniformization target of
`ConformalMappingPartII` §1.1. The bordered-disc embedding for a compact bordered surface uses
its Schottky double, which is a compact Riemann surface; the theorem below identifies that double
with the Riemann sphere in the simply connected case, giving the plane domain from which the
noncompact uniformization step of §1.1 proceeds.

## Main results

* `TauCeti.SurfaceUniformization.nonempty_diffeomorph_onePoint_of_compactSpace`: a compact
  simply connected Riemann surface in any universe is `C^ω`-diffeomorphic to `OnePoint ℂ`.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.SurfaceUniformization

/-- **Compact simply connected uniformization (small universe).** A compact simply connected
Riemann surface in the universe of the analytic-genus library is biholomorphic, hence
`C^ω`-diffeomorphic, to the Riemann sphere. -/
private theorem nonempty_diffeomorph_onePoint_of_compactSpace_type {X : Type}
    [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) := by
  -- Upgrade the `C¹` complex structure to an analytic one and pass to the underlying real
  -- `C^∞` structure.
  have : IsManifold 𝓘(ℂ) ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    (inferInstance : IsManifold 𝓘(ℂ) ∞ X).restrictScalars ℝ
  -- Simple connectivity gives connectedness.
  have : ConnectedSpace X := inferInstance
  -- The canonical complex orientation, with the index type rewritten from `Fin (2 * finrank ℂ ℂ)`
  -- to `Fin 2`.
  have h2 : 2 * Module.finrank ℂ ℂ = 2 := by
    rw [Module.finrank_self, mul_one]
  let o : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) X (Fin 2) := by
    rw [← h2]
    exact TauCeti.complexManifoldOrientation ℂ X
  -- `dim H¹_dR(X) = 2 * genus X` and `H¹_dR(X) = 0` from simple connectivity.
  have hdeg : Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, ℂ) X 1) =
      2 * TauCeti.RiemannSurface.genus X :=
    o.finrank_deRhamCohomology_one_eq_two_mul_genus (E := ℂ) (M := X) (by simp)
  have hsub : Subsingleton (deRhamCohomology 𝓘(ℝ, ℂ) X 1) :=
    TauCeti.subsingleton_deRhamCohomology_one_of_simplyConnectedSpace X 𝓘(ℝ, ℂ)
  have hfin0 : Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, ℂ) X 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hgenus : TauCeti.RiemannSurface.genus X = 0 := by omega
  -- The analytic genus equals the topological genus, so it vanishes.
  have hanalytic : TauCeti.RiemannSurface.analyticGenus X = 0 := by
    rw [TauCeti.RiemannSurface.analyticGenus_eq_genus, hgenus]
  -- Genus-zero classification, upgraded from `C^∞` to `C^ω`.
  obtain ⟨φ⟩ :=
    (TauCeti.RiemannSurface.analyticGenus_eq_zero_iff_nonempty_diffeomorph_onePoint).1 hanalytic
  exact ⟨Diffeomorph.toAnalytic φ (by simp)⟩

/-- **Compact simply connected uniformization.** A compact simply connected Riemann surface `X`
in any universe is biholomorphic, hence `C^ω`-diffeomorphic, to the Riemann sphere. -/
theorem nonempty_diffeomorph_onePoint_of_compactSpace {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) := by
  -- Shrink `X` into the universe of the analytic-genus library.
  have : Small.{0} X := ChartedSpace.small_of_lindelof ℂ X
  let e : X ≃ₜ Shrink.{0} X := Shrink.homeomorph X
  -- Pull the complex structure back to `Shrink.{0} X`.
  let : ChartedSpace ℂ (Shrink.{0} X) := e.symm.pullbackChartedSpace
  have : IsManifold 𝓘(ℂ) 1 (Shrink.{0} X) := e.symm.pullback_isManifold 𝓘(ℂ) 1
  have : SimplyConnectedSpace (Shrink.{0} X) :=
    e.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance
  -- Transport the result back along the shrink homeomorphism.
  obtain ⟨φ⟩ := nonempty_diffeomorph_onePoint_of_compactSpace_type (X := Shrink.{0} X)
  exact ⟨(e.symm.pullbackDiffeomorph 𝓘(ℂ) ω).symm.trans φ⟩

end TauCeti.SurfaceUniformization
