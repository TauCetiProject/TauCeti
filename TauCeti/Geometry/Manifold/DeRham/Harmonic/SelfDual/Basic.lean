/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Hodge

/-!
# The Poisson equation for self-dual forms

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, of even
dimension `2p` with `p ≥ 1`, such as a closed oriented four-manifold (`p = 2`). The Hodge star
squares to `(-1) ^ p` on middle-degree forms, and the self-dual forms are those with `⋆γ = γ`
(`TauCeti.SmoothForm.selfDualForms`). This file solves the Poisson equation inside the self-dual
forms: every smooth self-dual `p`-form `γ` is a harmonic form plus the Hodge Laplacian of a smooth
self-dual form,

`γ = h + Δβ`, `h` harmonic, `β` self-dual

(`TauCeti.exists_mem_selfDualForms_sub_hodgeLaplacian_mem_harmonicForms`). The harmonic part
`h = γ - Δβ` is then self-dual as well, since `Δ` preserves self-dual forms
(`TauCeti.SmoothForm.hodgeLaplacian_mem_selfDualForms`).

The proof takes a solution `β₀` of the Poisson equation `Δβ₀ = γ - H γ` for the harmonic projection
`H γ` (`TauCeti.exists_hodgeLaplacian_eq_sub_harmonicProjection`) and replaces it by its self-dual
part `β = (β₀ + ⋆β₀) / 2`. Since `⋆` commutes with `Δ`
(`TauCeti.SmoothForm.hodgeStar_hodgeLaplacian`) and `γ` is self-dual, `Δβ = γ - (H γ + ⋆H γ) / 2`,
and `⋆` preserves harmonic forms. When `p` is odd, `⋆⋆ = -1` and the only self-dual form is zero.

On a four-manifold this is the input that identifies the cokernel of the anti-self-dual
deformation operator `(-d*, √2 d⁺)` with the harmonic self-dual forms.

A self-dual form is closed exactly when it is coclosed, so it is harmonic exactly when it is
closed (`TauCeti.mem_harmonicForms_iff_mextDeriv_eq_zero_of_mem_selfDualForms`); this needs no
elliptic theory.

## Main results

* `TauCeti.exists_mem_selfDualForms_sub_hodgeLaplacian_mem_harmonicForms`: a self-dual form is
  the Hodge Laplacian of a self-dual form up to a harmonic form.
* `TauCeti.harmonicProjection_mem_selfDualForms`: the harmonic projection of a self-dual form is
  self-dual.
* `TauCeti.mem_harmonicForms_iff_mextDeriv_eq_zero_of_mem_selfDualForms`: a self-dual form is
  harmonic exactly when it is closed.
* `TauCeti.finiteDimensional_comap_subtype_selfDualForms_harmonicForms`: the harmonic self-dual
  forms are finite-dimensional.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press
  (1990), §1.1.5 and §4.2.1 (self-dual harmonic forms and the deformation complex).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

section Instances

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

-- Instance search for the additive group of this subspace of forms can time out, so it is
-- declared directly, as for the harmonic forms (`TauCeti.instAddCommGroupHarmonicForms`).
/-- The additive group of the harmonic self-dual forms, as a submodule. -/
instance instAddCommGroupComapSubtypeSelfDualFormsHarmonicForms
    (o : Manifold.Orientation I M (Fin (k + k))) :
    AddCommGroup ((harmonicForms o rfl).comap (SmoothForm.selfDualForms o).subtype) :=
  Submodule.addCommGroup _

end Instances

section Closed

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

/-- **A self-dual form is harmonic exactly when it is closed.** On a compact oriented Riemannian
manifold of dimension `2 (k + 1)` without boundary, a smooth self-dual `(k + 1)`-form is closed
exactly when it is coclosed, so it is harmonic exactly when it is closed. -/
theorem mem_harmonicForms_iff_mextDeriv_eq_zero_of_mem_selfDualForms
    (o : Manifold.Orientation I M (Fin ((k + 1) + (k + 1)))) {γ : SmoothForm I M ℝ (k + 1)}
    (hγ : γ ∈ SmoothForm.selfDualForms o) :
    γ ∈ harmonicForms o rfl ↔ mextDerivₗ I (k + 1) γ = 0 :=
  (mem_harmonicForms_add_one_iff o rfl γ).trans
    ⟨And.left, fun h ↦ ⟨h,
      (SmoothForm.codifferential_eq_zero_iff_mextDeriv_eq_zero_of_mem_selfDualForms o hγ).2 h⟩⟩

end Closed

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {k : ℕ}

/-- **The Poisson equation for self-dual forms.** On a compact oriented Riemannian manifold of
dimension `2 (k + 1)` without boundary, modelled on `ℝⁿ`, every smooth self-dual `(k + 1)`-form
`γ` differs from the Hodge Laplacian `Δβ` of a smooth self-dual form `β` by a harmonic form. -/
theorem exists_mem_selfDualForms_sub_hodgeLaplacian_mem_harmonicForms
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin ((k + 1) + (k + 1))))
    {γ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} (hγ : γ ∈ SmoothForm.selfDualForms o) :
    ∃ β ∈ SmoothForm.selfDualForms o,
      γ - SmoothForm.hodgeLaplacian o rfl β ∈ harmonicForms o rfl := by
  rcases Nat.even_or_odd (k + 1) with hk | hk
  · borelize M
    have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
    -- Solve `Δβ₀ = γ - H γ` and take the self-dual part of `β₀`.
    obtain ⟨β₀, hβ₀⟩ := exists_hodgeLaplacian_eq_sub_harmonicProjection o
      (show k + 1 + 1 + k = (k + 1) + (k + 1) by omega) rfl γ
    set h := harmonicProjection o (show k + 1 + 1 + k = (k + 1) + (k + 1) by omega) rfl γ
    refine ⟨SmoothForm.selfDualPart o β₀, SmoothForm.selfDualPart_mem_selfDualForms o hk β₀, ?_⟩
    -- `Δβ = (Δβ₀ + ⋆Δβ₀) / 2 = γ - (h + ⋆h) / 2`.
    have hΔ : SmoothForm.hodgeLaplacian o rfl (SmoothForm.selfDualPart o β₀) =
        γ - (2⁻¹ : ℝ) • ((h : SmoothForm _ M ℝ (k + 1)) + SmoothForm.hodgeStar o rfl h) := by
      rw [SmoothForm.selfDualPart_apply, map_smul, map_add,
        ← SmoothForm.hodgeStar_hodgeLaplacian o rfl rfl, hβ₀, map_sub,
        SmoothForm.mem_selfDualForms.1 hγ]
      module
    rw [hΔ, sub_sub_cancel]
    exact Submodule.smul_mem _ _
      (add_mem h.property (hodgeStar_mem_harmonicForms o rfl rfl h.property))
  · -- For odd `k + 1`, `⋆⋆γ = -γ` and `⋆γ = γ` force `γ = 0`.
    have hγ0 : γ = 0 := by
      have h := SmoothForm.hodgeStar_hodgeStar o rfl rfl γ
      rw [SmoothForm.mem_selfDualForms.1 hγ, SmoothForm.mem_selfDualForms.1 hγ,
        (hk.mul hk).neg_one_pow] at h
      linear_combination (norm := module) (2⁻¹ : ℝ) • h
    refine ⟨0, zero_mem _, ?_⟩
    rw [hγ0, map_zero, sub_zero]
    exact zero_mem _

/-- The harmonic projection of a self-dual form is self-dual. -/
theorem harmonicProjection_mem_selfDualForms [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin ((k + 1) + (k + 1))))
    {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} (hφ : φ ∈ SmoothForm.selfDualForms o) :
    (harmonicProjection o (show k + 1 + 1 + k = (k + 1) + (k + 1) by omega) rfl φ :
      SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) ∈ SmoothForm.selfDualForms o := by
  obtain ⟨β, hβ, h⟩ := exists_mem_selfDualForms_sub_hodgeLaplacian_mem_harmonicForms o hφ
  have := coe_harmonicProjection_of_mem o (show k + 1 + 1 + k = (k + 1) + (k + 1) by omega) rfl h
  rw [map_sub, harmonicProjection_hodgeLaplacian, sub_zero] at this
  rw [this]
  exact sub_mem hφ (SmoothForm.hodgeLaplacian_mem_selfDualForms o hβ)

/-- **The harmonic self-dual forms are finite-dimensional.** On a compact oriented Riemannian
manifold of dimension `2 (k + 1)` without boundary, modelled on `ℝⁿ`, the smooth self-dual
`(k + 1)`-forms that are harmonic form a finite-dimensional space, a subspace of the harmonic
`(k + 1)`-forms. -/
theorem finiteDimensional_comap_subtype_selfDualForms_harmonicForms
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin ((k + 1) + (k + 1)))) :
    FiniteDimensional ℝ ((harmonicForms o rfl).comap (SmoothForm.selfDualForms o).subtype) := by
  have := finiteDimensional_harmonicForms o rfl
  -- The subtype map carries these forms isomorphically onto a subspace of the harmonic forms.
  have := Submodule.finiteDimensional_of_le
    (Submodule.map_comap_le (SmoothForm.selfDualForms o).subtype (harmonicForms o rfl))
  exact Module.Finite.equiv
    (Submodule.equivMapOfInjective _ (SmoothForm.selfDualForms o).injective_subtype _).symm

end TauCeti
