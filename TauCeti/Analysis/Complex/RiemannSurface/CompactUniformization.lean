/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Shrink
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.GenusZero
public import TauCeti.Geometry.Manifold.Complex.DiffeomorphAnalytic
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.ChartedSpace
public import TauCeti.Geometry.Manifold.ContMDiff.Pullback
public import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.PullbackGroupoid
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
* `Diffeomorph.ofAnalytic`: a biholomorphism (`C^∞`) between complex manifolds is a
  `C^ω`-diffeomorphism.

## Main results

* `TauCeti.SurfaceUniformization.compact_diffeomorph_onePoint_type`: for `X : Type`, a compact
  simply connected Riemann surface is `C^ω`-diffeomorphic to `OnePoint ℂ`.
* `TauCeti.SurfaceUniformization.compact_diffeomorph_onePoint`: the same in any universe, by
  shrinking `X` to `Shrink.{0} X` and transporting along the shrink homeomorphism.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.SurfaceUniformization

/-- **Compact simply connected uniformization (small universe).** A compact simply connected
Riemann surface in the universe of the analytic-genus library is biholomorphic, hence
`C^ω`-diffeomorphic, to the Riemann sphere.

The proof is a dimension count: simple connectivity kills `H¹_dR`, the Betti number formula
`dim H¹_dR = 2 · genus` gives genus zero, the analytic genus equals the topological genus, and
the genus-zero classification produces a biholomorphism which is upgraded to `C^ω`. -/
theorem compact_diffeomorph_onePoint_type {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) := by
  -- Downgrade the analytic structure to `C¹` and pass to the underlying real `C^∞` structure.
  have h1 : IsManifold 𝓘(ℂ) 1 X :=
    (inferInstance : IsManifold 𝓘(ℂ) ω X).of_ne_zero (n := 1) (by simp)
  have hreal : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars_of_ne_zero (n := ∞) (m := 1) (by simp) h1
  have : IsManifold 𝓘(ℂ) 1 X := h1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := hreal
  -- `OnePoint ℂ` is a complex manifold, hence `C¹`; this is needed for the analytic upgrade.
  have : IsManifold 𝓘(ℂ) 1 (OnePoint ℂ) :=
    (inferInstance : IsManifold 𝓘(ℂ) ω (OnePoint ℂ)).of_ne_zero (n := 1) (by simp)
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
  exact ⟨Diffeomorph.ofAnalytic φ (by simp)⟩

/-- **Compact simply connected uniformization.** A compact simply connected Riemann surface `X`
in any universe is biholomorphic, hence `C^ω`-diffeomorphic, to the Riemann sphere.

The analytic-genus library lives in a small universe, so we shrink `X` to `Shrink.{0} X` (which
is possible because a compact space is Lindelöf), apply
`compact_diffeomorph_onePoint_type` there, and transport the result back along the shrink
homeomorphism, which is an analytic diffeomorphism for the pulled-back complex structure. -/
theorem compact_diffeomorph_onePoint {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] :
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X (OnePoint ℂ) ω) := by
  -- Shrink `X` into the universe of the analytic-genus library.
  have : Small.{0} X := ChartedSpace.small_of_lindelof ℂ X
  let e : X ≃ₜ Shrink.{0} X := Shrink.homeomorph X
  -- Pull the complex structure back to `Shrink.{0} X`.
  let : ChartedSpace ℂ (Shrink.{0} X) := e.symm.pullbackChartedSpace
  have : IsManifold 𝓘(ℂ) ω (Shrink.{0} X) := e.symm.pullback_isManifold 𝓘(ℂ) ω
  -- Transport the topological hypotheses along the shrink homeomorphism.
  have : T2Space (Shrink.{0} X) := e.symm.isEmbedding.t2Space
  have : CompactSpace (Shrink.{0} X) := e.surjective.compactSpace e.continuous
  have : SimplyConnectedSpace (Shrink.{0} X) :=
    e.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance
  -- The shrink homeomorphism is an analytic diffeomorphism for the pulled-back structure.
  have he_to : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (e.symm : Shrink.{0} X → X) :=
    e.symm.contMDiff_pullbackChartedSpace (I := 𝓘(ℂ)) (n := ω)
  have he_inv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (e : X → Shrink.{0} X) := by
    simpa using e.symm.contMDiff_symm_pullbackChartedSpace (I := 𝓘(ℂ)) (n := ω)
  let d : X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Shrink.{0} X :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := he_inv
      contMDiff_invFun := he_to }
  obtain ⟨φ⟩ := compact_diffeomorph_onePoint_type (X := Shrink.{0} X)
  exact ⟨d.trans φ⟩

end TauCeti.SurfaceUniformization

