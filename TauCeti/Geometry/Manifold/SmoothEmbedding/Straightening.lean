/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Straightening an embedded submanifold of a vector space onto its tangent space

Let `ι : N → E` be a topological embedding of a manifold in a finite-dimensional real normed
space, of class `C^k` near `x₀` with injective differential `D` at `x₀`. This file constructs a
local `C^k` diffeomorphism `Φ` of `E`, with `Φ 0 = ι x₀` and derivative the identity at `0`, which
carries the tangent space `D(T N)`, a linear subspace of `E`, onto `ι(N)` near `ι x₀`
(`TauCeti.exists_openPartialHomeomorph_mem_range_iff`). The tangent space thereby becomes a chart
of `N`: near `x₀` one has `ι = Φ ∘ a` for a `C^k` map `a` from `N` to the subspace.

Since the derivative of `Φ` at `0` is the identity, it commutes with every linear structure on `E`,
for instance multiplication by `i`. A nonlinear boundary condition `u(∂D) ⊆ ι(N)` for a differential
equation is thus replaced, near a constant solution, by a linear boundary condition, and the
principal part of the equation at the constant solution is unchanged.

The map is `Φ y = ι (φ⁻¹ (φ x₀ + D⁻¹ (π y))) + (y - π y)`, for a chart `φ` of `N` at `x₀` and a
linear projection `π` onto the tangent space.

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

/-- Read in the chart of the source at `x₀`, a map into a vector space keeps its regularity and its
derivative at `x₀`. -/
private theorem contDiffAt_and_hasFDerivAt_comp_extChartAt_symm [I.Boundaryless] {k : ℕ∞ω}
    {ι : N → E} {x₀ : N} (hs : ContMDiffAt I 𝓘(ℝ, E) k ι x₀) {D : F →L[ℝ] E}
    (hD : HasMFDerivAt I 𝓘(ℝ, E) ι x₀ D) :
    ContDiffAt ℝ k (ι ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x₀) ∧
      HasFDerivAt (ι ∘ (extChartAt I x₀).symm) D (extChartAt I x₀ x₀) := by
  have h₁ := (contMDiffAt_iff.1 hs).2
  have h₂ := hD.2
  rw [I.range_eq_univ, contDiffWithinAt_univ] at h₁
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h₂
  exact ⟨by simpa [Function.comp_def] using h₁, h₂.congr_fderiv (by ext v; rfl)⟩

/-- A map `h : F → E` which is `C^k` at `c` with injective derivative `D` extends, along the
range of `D`, to a local diffeomorphism `Φ` of `E` at `0` with derivative the identity. -/
private theorem exists_openPartialHomeomorph_apply_eq [FiniteDimensional ℝ E] {k : ℕ∞ω}
    (hk : k ≠ 0) {h : F → E} {c : F} {D : F →L[ℝ] E} (hh : ContDiffAt ℝ k h c)
    (hhD : HasFDerivAt h D c) (hinj : Injective D) :
    ∃ (Φ : OpenPartialHomeomorph E E) (e : F ≃L[ℝ] D.range), 0 ∈ Φ.source ∧
      ContDiffAt ℝ k Φ 0 ∧ ContDiffAt ℝ k Φ.symm (h c) ∧ HasFDerivAt Φ (.id ℝ E) 0 ∧
      ∀ v, Φ (e v) = h (c + v) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : FiniteDimensional ℝ F := FiniteDimensional.of_injective D.toLinearMap hinj
  let e : F ≃L[ℝ] D.range := (LinearEquiv.ofInjective D.toLinearMap hinj).toContinuousLinearEquiv
  have he (v : F) : ((e v : D.range) : E) = D v := rfl
  have hDe (y : D.range) : D (e.symm y) = y := by rw [← he, e.apply_symm_apply]
  obtain ⟨π, hπ⟩ : D.range.ClosedComplemented := .of_finiteDimensional _
  -- Parametrize along `D.range` by `h` and translate along the kernel of the projection `π`.
  let κ : E →L[ℝ] F := e.symm.toContinuousLinearMap ∘L π
  let σ : E →L[ℝ] E := .id ℝ E - D.range.subtypeL ∘L π
  let Ψ : E → E := fun y ↦ h (c + κ y) + σ y
  have hΨ0 : Ψ 0 = h c := by simp [Ψ]
  have hΨ : ContDiffAt ℝ k Ψ 0 :=
    (ContDiffAt.comp (g := h) (0 : E) (by simpa using hh)
      (contDiffAt_const.add κ.contDiff.contDiffAt)).add σ.contDiff.contDiffAt
  have hΨD : HasFDerivAt Ψ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
    refine ((HasFDerivAt.comp (g := h) (0 : E) (by simpa using hhD)
      (κ.hasFDerivAt.const_add c)).add σ.hasFDerivAt).congr_fderiv ?_
    ext y
    simp [κ, σ, hDe]
  have hΦ : ⇑(hΨ.toOpenPartialHomeomorph Ψ hΨD hk) = Ψ := hΨ.toOpenPartialHomeomorph_coe hΨD hk
  refine ⟨hΨ.toOpenPartialHomeomorph Ψ hΨD hk, e,
    hΨ.mem_toOpenPartialHomeomorph_source hΨD hk, by rwa [hΦ], ?_, by rwa [hΦ], fun v ↦ ?_⟩
  · rw [← hΨ0]
    exact hΨ.to_localInverse hΨD hk
  · rw [hΦ]
    simp [Ψ, κ, σ, hπ]

/-- **Straightening a submanifold of a vector space.** Let `ι : N → E` induce the topology of `N`,
be `C^k` at `x₀` for some `k ≠ 0`, and have injective differential `D` at `x₀`. There are a local
homeomorphism `Φ` of `E` and a map `a` from `N` to the range of `D` such that

* `Φ 0 = ι x₀`, both `Φ` and `Φ⁻¹` are `C^k` at these points, and `Φ` has derivative the identity
  at `0`;
* `a x₀ = 0`, `a` is `C^k` at `x₀`, and `Φ (a x) = ι x` for `x` near `x₀`;
* for `y` near `0`, the point `Φ y` lies on `ι(N)` if and only if `y` lies in the range of `D`. -/
theorem exists_openPartialHomeomorph_mem_range_iff [FiniteDimensional ℝ E] [I.Boundaryless]
    {k : ℕ∞ω} (hk : k ≠ 0) {ι : N → E} {x₀ : N} (hι : Topology.IsInducing ι)
    (hs : ContMDiffAt I 𝓘(ℝ, E) k ι x₀) {D : F →L[ℝ] E} (hD : HasMFDerivAt I 𝓘(ℝ, E) ι x₀ D)
    (hinj : Injective D) :
    ∃ (Φ : OpenPartialHomeomorph E E) (a : N → D.range), 0 ∈ Φ.source ∧ Φ 0 = ι x₀ ∧
      ContDiffAt ℝ k Φ 0 ∧ ContDiffAt ℝ k Φ.symm (ι x₀) ∧ HasFDerivAt Φ (.id ℝ E) 0 ∧
      a x₀ = 0 ∧ ContMDiffAt I 𝓘(ℝ, D.range) k a x₀ ∧ (∀ᶠ x in 𝓝 x₀, Φ (a x) = ι x) ∧
      ∀ᶠ y in 𝓝 0, Φ y ∈ range ι ↔ y ∈ D.range := by
  -- The local parametrization `ι ∘ φ⁻¹`, for the chart `φ` at `x₀`.
  set φ := extChartAt I x₀
  obtain ⟨hh, hhD⟩ := contDiffAt_and_hasFDerivAt_comp_extChartAt_symm hs hD
  obtain ⟨Φ, e, h0, hΦ, hΦs, hΦD, hΦe⟩ := exists_openPartialHomeomorph_apply_eq hk hh hhD hinj
  have hφ₀ : (ι ∘ φ.symm) (φ x₀) = ι x₀ := congrArg ι (φ.left_inv (mem_extChartAt_source x₀))
  have hΦ0 : Φ 0 = ι x₀ := by
    have h := hΦe 0
    rw [map_zero, Submodule.coe_zero, add_zero] at h
    exact h.trans hφ₀
  have ha : ContMDiffAt I 𝓘(ℝ, D.range) k (fun x ↦ e (φ x - φ x₀)) x₀ :=
    (e.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp x₀
      contMDiffAt_extChartAt
  have hΦa : ∀ᶠ x in 𝓝 x₀, Φ (e (φ x - φ x₀) : D.range) = ι x := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
    rw [hΦe, add_sub_cancel]
    exact congrArg ι (φ.left_inv hx)
  refine ⟨Φ, fun x ↦ e (φ x - φ x₀), h0, hΦ0, hΦ, hφ₀ ▸ hΦs, hΦD, by simp, ha, hΦa, ?_⟩
  -- A point of `range ι` close to `ι x₀` is `ι x` for some `x` close to `x₀`.
  have hgood := hΦa.and ((continuous_subtypeVal.continuousAt.comp ha.continuousAt).eventually_mem
    (Φ.open_source.mem_nhds (by simpa using h0)))
  rw [hι.nhds_eq_comap, eventually_comap] at hgood
  filter_upwards [(hΦ0 ▸ hΦ.continuousAt.tendsto).eventually hgood, Φ.open_source.mem_nhds h0]
    with y hy hys
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hx₁, hx₂⟩ := hy x hx
    rw [← Φ.injOn hx₂ hys (hx₁.trans hx)]
    exact Subtype.property _
  · intro hyD
    refine ⟨φ.symm (φ x₀ + e.symm ⟨y, hyD⟩), ?_⟩
    have h := hΦe (e.symm ⟨y, hyD⟩)
    rw [e.apply_symm_apply] at h
    exact h.symm

end TauCeti
