/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Helmholtz.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WithLp

/-!
# Real analyticity of Helmholtz solutions

Multiplication by an exponential in one extra variable cancels the zeroth order term
of the Helmholtz equation. Restricting this harmonic extension to the original space
gives real analyticity and hence access to the identity principle on connected domains.
-/

public section

open InnerProductSpace Laplacian WithLp Filter Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℝ} {u : V → ℂ} {U : Set V}

/-- A classical Helmholtz solution lifts to a harmonic function on the cylinder over
its open domain, with exponential dependence on the extra coordinate. -/
theorem IsHelmholtzOn.harmonicOnNhd_exp_smul (hu : IsHelmholtzOn k u U) (hU : IsOpen U) :
    HarmonicOnNhd (fun p : WithLp 2 (ℝ × V) ↦ Real.exp (k * p.fst) • u p.snd)
      {p | p.snd ∈ U} := by
  let f := fun p : WithLp 2 (ℝ × V) ↦ Real.exp (k * p.fst) • u p.snd
  have hs : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (k * t)) := by fun_prop
  have hc : ∀ p : WithLp 2 (ℝ × V), p.snd ∈ U → ContDiffAt ℝ 2 f p := fun p hp ↦
    (hs.contDiffAt.comp p (fstL 2 ℝ ℝ V).contDiff.contDiffAt).smul
      ((hu.contDiffAt hU hp).comp p (sndL 2 ℝ ℝ V).contDiff.contDiffAt)
  intro p hp
  refine ⟨hc p hp, ?_⟩
  filter_upwards [(sndL 2 ℝ ℝ V).continuous.continuousAt (hU.mem_nhds hp)] with q hq
  rw [Pi.zero_apply, (hc q hq).laplacian_prodLp]
  have hy : q.snd ∈ U := hq
  -- The projections of toLp recover the pair entries, and scalar action on u is pointwise.
  change Δ (fun t : ℝ ↦ Real.exp (k * t) • u q.snd) q.fst +
    Δ (Real.exp (k * q.fst) • u) q.snd = 0
  rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_smul_const hs.contDiffAt,
    iteratedDeriv_exp_const_mul, laplacian_smul _ (hu.contDiffAt hU hy), hu.laplacian _ hy]
  simp [Complex.real_smul]
  ring

/-- Every classical solution of the Helmholtz equation on an open set is real analytic. -/
theorem IsHelmholtzOn.analyticOnNhd (hu : IsHelmholtzOn k u U) (hU : IsOpen U) :
    AnalyticOnNhd ℝ u U := by
  let i := (prodContinuousLinearEquiv 2 ℝ ℝ V).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ V)
  intro x hx
  have h := (hu.harmonicOnNhd_exp_smul hU (i x) hx).analyticAt.comp (i.analyticAt x)
  simpa [Function.comp_def, i] using h

end TauCeti
