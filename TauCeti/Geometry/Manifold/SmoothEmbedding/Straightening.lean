/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Straightening an embedded submanifold of a vector space onto its tangent space

Let `ι : N → E` be a topological embedding of a manifold in a finite-dimensional real normed
space, of class `C^k` at `x₀` with injective differential `D` at `x₀`. This file constructs a
local homeomorphism `Φ` of `E`, `C^k` at `0` with inverse `C^k` at `ι x₀`, with `Φ 0 = ι x₀` and
derivative the identity at `0`, which carries the tangent space `D(T N)`, a linear subspace of `E`,
onto `ι(N)` near `ι x₀` (`TauCeti.exists_openPartialHomeomorph_mem_range_iff`). The tangent space
thereby becomes a chart of `N`: near `x₀` one has `ι = Φ ∘ a` for a map `a` from `N` to the
subspace which is `C^k` at `x₀`.

Since the derivative of `Φ` at `0` is the identity, it commutes with every linear structure on `E`,
for instance multiplication by `i`. A nonlinear boundary condition `u(∂D) ⊆ ι(N)` for a differential
equation is thus replaced, near a constant solution, by a linear boundary condition, and the
principal part of the equation at the constant solution is unchanged.

The map is `Φ y = ι (φ⁻¹ (φ x₀ + L y)) + (y - D (L y))`, for a chart `φ` of `N` at `x₀` and a
continuous left inverse `L` of `D`: the local normal form of the immersion `v ↦ ι (φ⁻¹ (φ x₀ + v))`
(`ContDiffAt.exists_openPartialHomeomorph_comp_eq`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd edition (2013), Theorems 4.12 and 5.8.
-/

public section

open Filter Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]

/-- **Straightening a submanifold of a vector space.** Let `ι : N → E` induce the topology of `N`,
be `C^k` at `x₀` for some `k ≠ 0`, and have injective differential `D` at `x₀`. There are a local
homeomorphism `Φ` of `E` and a map `a` from `N` to the range of `D` such that

* `Φ 0 = ι x₀`, both `Φ` and `Φ⁻¹` are `C^k` at these points, and `Φ` has derivative the identity
  at `0`;
* `a x₀ = 0`, `a` is `C^k` at `x₀`, and `Φ (a x) = ι x` for `x` near `x₀`;
* for `y` near `0`, the point `Φ y` lies on `ι(N)` if and only if `y` lies in the range of `D`;
* every point `ι x` close to `ι x₀` is `Φ (a x)` with `a x` in the source of `Φ`. -/
theorem exists_openPartialHomeomorph_mem_range_iff [FiniteDimensional ℝ E] [I.Boundaryless]
    {k : ℕ∞ω} (hk : k ≠ 0) {ι : N → E} {x₀ : N} (hι : Topology.IsInducing ι)
    (hs : ContMDiffAt I 𝓘(ℝ, E) k ι x₀) {D : F →L[ℝ] E} (hD : HasMFDerivAt I 𝓘(ℝ, E) ι x₀ D)
    (hinj : Injective D) :
    ∃ (Φ : OpenPartialHomeomorph E E) (a : N → D.range), 0 ∈ Φ.source ∧ Φ 0 = ι x₀ ∧
      ContDiffAt ℝ k Φ 0 ∧ ContDiffAt ℝ k Φ.symm (ι x₀) ∧ HasFDerivAt Φ (.id ℝ E) 0 ∧
      a x₀ = 0 ∧ ContMDiffAt I 𝓘(ℝ, D.range) k a x₀ ∧ (∀ᶠ x in 𝓝 x₀, Φ (a x) = ι x) ∧
      (∀ᶠ y in 𝓝 0, Φ y ∈ range ι ↔ y ∈ D.range) ∧
      ∀ᶠ y in 𝓝 (ι x₀), ∀ x, ι x = y → Φ (a x) = y ∧ (a x : E) ∈ Φ.source := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : FiniteDimensional ℝ F := FiniteDimensional.of_injective D.toLinearMap hinj
  -- The local parametrization `h v = ι (φ⁻¹ (φ x₀ + v))`, for the chart `φ` at `x₀`, is `Φ ∘ D`.
  set φ := extChartAt I x₀
  have hh : ContDiffAt ℝ k (fun v ↦ (ι ∘ φ.symm) (φ x₀ + v)) 0 :=
    ContDiffAt.comp (g := ι ∘ φ.symm) (0 : F)
      (by rw [add_zero]; exact hs.contDiffAt_comp_extChartAt_symm)
      (contDiffAt_const.add contDiffAt_id)
  have hhD : HasFDerivAt (fun v ↦ (ι ∘ φ.symm) (φ x₀ + v)) D 0 := by
    simpa [Function.comp_def] using HasFDerivAt.comp (g := ι ∘ φ.symm) (0 : F)
      (by rw [id, add_zero]; exact hD.hasFDerivAt_comp_extChartAt_symm)
      ((hasFDerivAt_id (0 : F)).const_add _)
  obtain ⟨Φ, h0, hΦe, hΦD, hΦ, hΦs⟩ := hh.exists_openPartialHomeomorph_comp_eq hhD
    (.of_injective_of_finiteDimensional hinj) hk
  simp only [map_zero, add_zero] at h0 hΦD hΦ hΦs
  let e : F ≃L[ℝ] D.range := (LinearEquiv.ofInjective D.toLinearMap hinj).toContinuousLinearEquiv
  have he (v : F) : Φ (e v) = ι (φ.symm (φ x₀ + v)) := hΦe v
  have hφ₀ : ι (φ.symm (φ x₀)) = ι x₀ := congrArg ι (φ.left_inv (mem_extChartAt_source x₀))
  rw [comp_apply, hφ₀] at hΦs
  have hΦ0 : Φ 0 = ι x₀ := by simpa [hφ₀] using hΦe 0
  have ha : ContMDiffAt I 𝓘(ℝ, D.range) k (fun x ↦ e (φ x - φ x₀)) x₀ :=
    (e.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp x₀
      contMDiffAt_extChartAt
  have hΦa : ∀ᶠ x in 𝓝 x₀, Φ (e (φ x - φ x₀) : D.range) = ι x := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
    rw [he, add_sub_cancel]
    exact congrArg ι (φ.left_inv hx)
  -- A point of `range ι` close to `ι x₀` is `ι x` for some `x` close to `x₀`.
  have hgood : ∀ᶠ y in 𝓝 (ι x₀), ∀ x, ι x = y →
      Φ (e (φ x - φ x₀) : D.range) = y ∧ ((e (φ x - φ x₀) : D.range) : E) ∈ Φ.source := by
    have h := hΦa.and ((continuous_subtypeVal.continuousAt.comp ha.continuousAt).eventually_mem
      (Φ.open_source.mem_nhds (by simpa using h0)))
    rw [hι.nhds_eq_comap, eventually_comap] at h
    filter_upwards [h] with y hy x hx
    obtain ⟨h₁, h₂⟩ := hy x hx
    exact ⟨h₁.trans hx, h₂⟩
  refine ⟨Φ, fun x ↦ e (φ x - φ x₀), h0, hΦ0, hΦ, hΦs, hΦD, by simp, ha, hΦa, ?_, hgood⟩
  filter_upwards [(hΦ0 ▸ hΦ.continuousAt.tendsto).eventually hgood, Φ.open_source.mem_nhds h0]
    with y hy hys
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hx₁, hx₂⟩ := hy x hx
    rw [← Φ.injOn hx₂ hys hx₁]
    exact Subtype.property _
  · intro hyD
    refine ⟨φ.symm (φ x₀ + e.symm ⟨y, hyD⟩), ?_⟩
    have h := he (e.symm ⟨y, hyD⟩)
    rw [e.apply_symm_apply] at h
    exact h.symm

end TauCeti
