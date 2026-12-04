/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.BumpFunction

/-!
# Maps of sections semilinear over a diffeomorphism

Let `Ψ : X → Y` be a `C^n` diffeomorphism, `n ≤ ∞`, and let `G₁ → Y` and `G₂ → X` be complex vector
bundles. A smooth bundle map `G₁ → G₂` covering `Ψ⁻¹`, with fibre maps `α_x : (G₁)_{Ψ x} → (G₂)_x`,
acts on sections by `(T s)(x) = α_x (s (Ψ x))`, and this action is semilinear over the composition
with `Ψ`: `T (g s) = (g ∘ Ψ) T s` for every complex-valued `C^n` function `g` on `Y`.

This file shows that this law alone makes `T` local. If `s` vanishes on an open set `U ⊆ Y`, then
`T s` vanishes on `Ψ⁻¹(U)` (`TauCeti.apply_eq_zero_of_isOpen_of_map_smul`): for a bump function
`ρ` supported in `U` and equal to `1` near `Ψ x`, `ρ s = 0`, so
`0 = T (ρ s) = ρ(Ψ x) (T s)(x) = (T s)(x)`. Hence `T` moves closed supports by `Ψ⁻¹`
(`TauCeti.tsupport_subset_preimage_of_map_smul`). For `Ψ` the identity this is the locality of
operators which are linear over the smooth functions.

## Main results

* `TauCeti.apply_eq_zero_of_isOpen_of_map_smul`: `T s` vanishes on the preimage of an open set on
  which `s` vanishes.
* `TauCeti.tsupport_subset_preimage_of_map_smul`: the support of `T s` lies in the preimage of the
  support of `s`.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {I : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
  [T2Space Y] {n : ℕ∞ω} [ENat.LEInfty n] [IsManifold J n Y]
  {U₁ : Type*} [NormedAddCommGroup U₁] [NormedSpace ℂ U₁]
  {G₁ : Y → Type*} [TopologicalSpace (TotalSpace U₁ G₁)] [∀ y, AddCommGroup (G₁ y)]
  [∀ y, Module ℝ (G₁ y)] [∀ y, Module ℂ (G₁ y)] [∀ y, TopologicalSpace (G₁ y)]
  [FiberBundle U₁ G₁] [VectorBundle ℝ U₁ G₁] [VectorBundle ℂ U₁ G₁]
  {U₂ : Type*} [NormedAddCommGroup U₂] [NormedSpace ℂ U₂]
  {G₂ : X → Type*} [TopologicalSpace (TotalSpace U₂ G₂)] [∀ x, AddCommGroup (G₂ x)]
  [∀ x, Module ℝ (G₂ x)] [∀ x, Module ℂ (G₂ x)] [∀ x, TopologicalSpace (G₂ x)]
  [FiberBundle U₂ G₂] [VectorBundle ℝ U₂ G₂] [VectorBundle ℂ U₂ G₂]
  {Ψ : X ≃ₘ^n⟮I, J⟯ Y} {T : Cₛ^n⟮J; U₁, G₁⟯ →ₗ[ℂ] Cₛ^n⟮I; U₂, G₂⟯}

/-- **Maps of sections semilinear over a diffeomorphism are local.** Let `Ψ : X → Y` be a
diffeomorphism and `T` a map from the sections of a bundle over `Y` to those of a bundle over `X`
with `T (g s) = (g ∘ Ψ) T s` for every complex-valued function `g` on `Y`. If `s` vanishes on an
open set `U`, then `T s` vanishes on `Ψ⁻¹(U)`. -/
theorem apply_eq_zero_of_isOpen_of_map_smul
    (hT : ∀ (g : C^n⟮J, Y; 𝓘(ℝ, ℂ), ℂ⟯) s, T (g • s) = Ψ.compRightComplexAlgEquiv g • T s)
    {s : Cₛ^n⟮J; U₁, G₁⟯} {U : Set Y} (hU : IsOpen U) (hs : ∀ y ∈ U, s y = 0) {x : X}
    (hx : Ψ x ∈ U) : T s x = 0 := by
  -- A bump function `ρ` supported in `U` and equal to `1` at `Ψ x` kills `s`.
  obtain ⟨ρ, hρU, hρ⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (I := J) (n := n)
    (hU.mem_nhds hx)
  have h0 : ContMDiffMap.ofReal ρ • s = 0 := by
    ext y
    by_cases hy : y ∈ U
    · simp [hs y hy]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hρU h)]
  have h := congrArg (fun r ↦ r x) (hT (ContMDiffMap.ofReal ρ) s)
  simpa [h0, hρ.self_of_nhds] using h.symm

/-- **Supports under maps semilinear over a diffeomorphism.** If `T (g s) = (g ∘ Ψ) T s` for every
complex-valued function `g`, then `T s` is supported in the preimage under `Ψ` of the support of
`s`. -/
theorem tsupport_subset_preimage_of_map_smul
    (hT : ∀ (g : C^n⟮J, Y; 𝓘(ℝ, ℂ), ℂ⟯) s, T (g • s) = Ψ.compRightComplexAlgEquiv g • T s)
    (s : Cₛ^n⟮J; U₁, G₁⟯) : (T s).tsupport ⊆ Ψ ⁻¹' s.tsupport := by
  rw [ContMDiffSection.tsupport_def]
  refine closure_minimal (fun x hx ↦ ?_) (s.isClosed_tsupport.preimage Ψ.continuous)
  by_contra h
  exact hx (apply_eq_zero_of_isOpen_of_map_smul hT s.isClosed_tsupport.isOpen_compl
    (fun _ hy ↦ s.eq_zero_of_notMem_tsupport hy) h)

end TauCeti
