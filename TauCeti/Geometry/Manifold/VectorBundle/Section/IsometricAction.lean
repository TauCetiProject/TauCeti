/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Semilinear
public import TauCeti.Topology.VectorBundle.IsometricAction

/-!
# Isometric bundle actions move smooth sections semilinearly

Let a group `G` act on a manifold `M`, and on a complex vector bundle `E → M` by linear isometries
of the fibres covering this action (`TauCeti.IsometricBundleAction`), written
`Φ h y : E_{h⁻¹ y} → E_y`. An element `h` moves a section `u` of `E` to the section
`y ↦ Φ h y (u (h⁻¹ • y))`. When `y ↦ h⁻¹ • y` is a diffeomorphism `κ` of `M`, this move is
semilinear over the composition with `κ`: moving `g u`, for a complex-valued function `g` on `M`,
gives `g ∘ κ` times the moved `u`
(`TauCeti.IsometricBundleAction.map_smul_eq_compRightComplexAlgEquiv_smul`). This is the law under
which maps of sections act on the Sobolev spaces of sections
(`LinearEquiv.sectionChartSobolevEquiv`), and it is the action form of
`TauCeti.map_smul_eq_compRightComplexAlgEquiv_smul`, whose fibre maps start at the fibre over
`κ y` itself rather than over the point `h⁻¹ • y`, which is only propositionally equal to it.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.IsometricBundleAction

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {n : ℕ∞ω} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {G : Type*} [Group G] [MulAction G M]

/-- **Moving sections by an isometric bundle action is semilinear.** Let `Φ` be an action of `G`
on `E` by linear isometries of the fibres, and let `κ` be a diffeomorphism of `M` acting as
`h⁻¹`. If `A` moves sections by `h`, that is `A u y = Φ h y (u (h⁻¹ • y))`, then
`A (g u) = (g ∘ κ) A u` for every complex-valued `C^n` function `g` on `M`. -/
theorem map_smul_eq_compRightComplexAlgEquiv_smul (Φ : IsometricBundleAction ℂ V E G) {h : G}
    {κ : M ≃ₘ^n⟮I, I⟯ M} (hκ : ∀ y, κ y = h⁻¹ • y)
    {A : Cₛ^n⟮I; V, E⟯ → Cₛ^n⟮I; V, E⟯} (hA : ∀ u y, A u y = Φ h y (u (h⁻¹ • y)))
    (g : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Cₛ^n⟮I; V, E⟯) :
    A (g • u) = κ.compRightComplexAlgEquiv g • A u := by
  ext y
  simp [hA, hκ]

end TauCeti.IsometricBundleAction
