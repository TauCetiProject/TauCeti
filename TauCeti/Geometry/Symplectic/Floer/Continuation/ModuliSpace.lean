/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity

/-!
# The space of continuation cylinders between two loops

Let `ω` be a two-form on a manifold `M`, let `G(s, t)` be a homotopy of time-dependent Hamiltonians
and `J(s, t)` a homotopy of almost complex structures. A *continuation cylinder* from a loop `x₀` to
a loop `x₁` is a `C¹` map `u : ℝ × ℝ → M` of period one in `t` with
`∂ₛu + J(s, t, u) (∂ₜu - X_{G(s, t)}(u)) = 0`, whose loops `u(s, ·)` converge to `x₀` as `s → -∞`
and to `x₁` as `s → ∞`. When `G` and `J` are constant in `s` for `|s|` large, and `x₀` and `x₁` are
one-periodic orbits of the Hamiltonians at the two ends, these are the cylinders counted by the
continuation map between the Floer complexes of the two ends.

This file defines the continuation cylinders and the space of those with values in a set `Q`, and
gives their elementary properties. No energy bound is part of the definition, and `ω` need not be
closed. The loops need not be contractible.

## Main definitions

* `TauCeti.SmoothTwoForm.IsContinuationCylinder`: the continuation cylinders from `x₀` to `x₁`.
* `TauCeti.SmoothTwoForm.continuationCylinderSpace`: the space of those with values in `Q`.

## Main results

* `TauCeti.SmoothTwoForm.IsContinuationCylinder.left_unique`,
  `TauCeti.SmoothTwoForm.IsContinuationCylinder.right_unique`: a continuation cylinder determines
  its end loops.
* `TauCeti.SmoothTwoForm.IsContinuationCylinder.contMDiff`: for smooth data, continuation cylinders
  are smooth, by elliptic regularity.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on the moduli spaces of
  continuation cylinders.
-/

public section

open Filter Function Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {G : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Q : Set M} {x₀ x₁ : ℝ → M}

/-- **Continuation cylinders.** The map `u : ℝ × ℝ → M` is a continuation cylinder from the loop
`x₀` to the loop `x₁`, for the homotopies `G(s, t)` of Hamiltonians and `J(s, t)` of almost complex
structures: it is `C¹`, of period one in `t`, solves
`∂ₛu + J(s, t, u) (∂ₜu - X_{G(s, t)}(u)) = 0`, and its loops `u(s, ·)` converge to `x₀` as `s → -∞`
and to `x₁` as `s → ∞`, locally uniformly. -/
structure IsContinuationCylinder (ω : SmoothTwoForm I M) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (x₀ x₁ : ℝ → M)
    (u : ℝ × ℝ → M) : Prop where
  /-- The map is `C¹`. -/
  contMDiff_one : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u
  /-- The map has period one in `t`. -/
  apply_add_one : ∀ s t, u (s, t + 1) = u (s, t)
  /-- The map solves the Floer equation of the homotopy. -/
  isComplexLinearMap : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) G u z).toLinearMap
  /-- The loops converge to `x₀` as `s → -∞`, locally uniformly in `t`. -/
  tendsto_atBot : ∀ t, Tendsto u (atBot ×ˢ 𝓝 t) (𝓝 (x₀ t))
  /-- The loops converge to `x₁` as `s → ∞`, locally uniformly in `t`. -/
  tendsto_atTop : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x₁ t))

namespace IsContinuationCylinder

variable {u : ℝ × ℝ → M}

/-- The loops of a continuation cylinder converge pointwise to `x₀` as `s → -∞`. -/
theorem tendsto_apply_atBot (hu : IsContinuationCylinder ω G J x₀ x₁ u) (t : ℝ) :
    Tendsto (fun s ↦ u (s, t)) atBot (𝓝 (x₀ t)) :=
  (hu.tendsto_atBot t).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The loops of a continuation cylinder converge pointwise to `x₁` as `s → ∞`. -/
theorem tendsto_apply_atTop (hu : IsContinuationCylinder ω G J x₀ x₁ u) (t : ℝ) :
    Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (x₁ t)) :=
  (hu.tendsto_atTop t).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- A continuation cylinder determines the loop from which it starts. -/
theorem left_unique [T2Space M] {y₀ y₁ : ℝ → M} (hu : IsContinuationCylinder ω G J x₀ x₁ u)
    (hu' : IsContinuationCylinder ω G J y₀ y₁ u) : x₀ = y₀ :=
  funext fun t ↦ tendsto_nhds_unique (hu.tendsto_apply_atBot t) (hu'.tendsto_apply_atBot t)

/-- A continuation cylinder determines the loop at which it ends. -/
theorem right_unique [T2Space M] {y₀ y₁ : ℝ → M} (hu : IsContinuationCylinder ω G J x₀ x₁ u)
    (hu' : IsContinuationCylinder ω G J y₀ y₁ u) : x₁ = y₁ :=
  funext fun t ↦ tendsto_nhds_unique (hu.tendsto_apply_atTop t) (hu'.tendsto_apply_atTop t)

/-- **Continuation cylinders are smooth** if the homotopies of Hamiltonians and of almost complex
structures are smooth and `ω` is nondegenerate, by elliptic regularity. -/
theorem contMDiff [FiniteDimensional ℝ E] [I.Boundaryless]
    (hu : IsContinuationCylinder ω G J x₀ x₁ u) (hω : ω.IsNondegenerate)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u := by
  rw [← contMDiffOn_univ]
  exact ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv isOpen_univ hJ
    (fun β ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω β)
    (fun β ↦ hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := ⊤) (fun z _ x ↦ hG (z, x)) β)
    hu.contMDiff_one.contMDiffOn fun z _ ↦ hu.isComplexLinearMap z

end IsContinuationCylinder

/-- The **space of continuation cylinders** from `x₀` to `x₁` with values in `Q`, a subset of the
space `C(ℝ × ℝ, M)` of continuous maps with the compact-open topology. -/
def continuationCylinderSpace (ω : SmoothTwoForm I M) (G : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (Q : Set M)
    (x₀ x₁ : ℝ → M) : Set C(ℝ × ℝ, M) :=
  {u | IsContinuationCylinder ω G J x₀ x₁ u ∧ ∀ z, u z ∈ Q}

@[simp]
theorem mem_continuationCylinderSpace {u : C(ℝ × ℝ, M)} :
    u ∈ continuationCylinderSpace ω G J Q x₀ x₁ ↔
      IsContinuationCylinder ω G J x₀ x₁ u ∧ ∀ z, u z ∈ Q :=
  Iff.rfl

end TauCeti.SmoothTwoForm
