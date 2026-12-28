/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.ContinuousMap.StoneWeierstrass

/-!
# Laplace determinacy on compact sets

Let `K` be a compact set in a real vector space `V` with a topology whose continuous linear
functionals separate points. A regular Borel measure `μ` on `K` is determined by its Laplace
transform `φ ↦ ∫ exp (φ y) dμ(y)`, where `φ` ranges over the continuous linear functionals on `V`:
the functions `exp ∘ φ` form a separating monoid, so their span is dense in `C(K, ℝ)` by the
Stone–Weierstrass theorem. Neither local convexity of `V` nor metrizability of `K` is needed. If `K`
is metrizable, every finite Borel measure on it is regular.

## Main results

* `IsCompact.ext_of_forall_integral_exp_strongDual_eq`: regular Borel measures on a compact set `K`
  are equal if they have the same integral of `exp ∘ φ` for every continuous linear functional `φ`,
  and these functionals separate the points of `V`.
-/

public section

open MeasureTheory Set

/-- Regular Borel measures on a compact set `K` are equal if they give the same integral to
`exp ∘ φ` for every continuous linear functional `φ`, and these functionals separate the points
of `V`. -/
theorem IsCompact.ext_of_forall_integral_exp_strongDual_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [SeparatingDual ℝ V] {K : Set V} [MeasurableSpace K] [BorelSpace K]
    {μ ν : Measure K} [μ.Regular] [ν.Regular] (hK : IsCompact K)
    (h : ∀ φ : StrongDual ℝ V, ∫ y : K, Real.exp (φ y) ∂μ = ∫ y : K, Real.exp (φ y) ∂ν) :
    μ = ν := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : T2Space V := SeparatingDual.t2Space (R := ℝ)
  -- The functions `exp ∘ φ` form a multiplicative submonoid `M` of `C(K, ℝ)`.
  let e : StrongDual ℝ V → C(K, ℝ) := fun φ ↦ ⟨fun y ↦ Real.exp (φ y), by fun_prop⟩
  let M : Submonoid C(K, ℝ) :=
    { carrier := range e
      one_mem' := ⟨0, by ext y; simp [e]⟩
      mul_mem' := by
        rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
        exact ⟨φ + ψ, by ext y; simp [e, Real.exp_add]⟩ }
  -- Its span is dense, so the two integrals agree on all of `C(K, ℝ)`.
  have hdense := M.dense_span_of_separatesPoints (fun f hf ↦ by rwa [star_trivial]) fun x y hxy ↦ by
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) (Subtype.coe_ne_coe.2 hxy)
    exact ⟨e φ, ⟨φ, rfl⟩, fun h ↦ hφ (Real.exp_injective h)⟩
  have hspan : EqOn (ContinuousMap.integralPositiveLinearMap (𝕜 := ℝ) μ).toLinearMap
      (ContinuousMap.integralPositiveLinearMap (𝕜 := ℝ) ν).toLinearMap
      (Submodule.span ℝ (M : Set C(K, ℝ))) :=
    LinearMap.eqOn_span' <| by
      rintro _ ⟨φ, rfl⟩
      simpa [e] using h φ
  have hall : (fun f : C(K, ℝ) ↦ ∫ y, f y ∂μ) = fun f ↦ ∫ y, f y ∂ν :=
    TauCeti.continuous_integral_continuousMap.ext_on hdense
      TauCeti.continuous_integral_continuousMap fun f hf ↦ by simpa using hspan hf
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ congrFun hall f.toContinuousMap
