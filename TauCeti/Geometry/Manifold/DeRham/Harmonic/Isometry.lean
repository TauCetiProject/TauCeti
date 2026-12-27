/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.HodgeStar

/-!
# Isometries and harmonic forms

Let `f : M → N` be an orientation-preserving local Riemannian isometry between oriented
Riemannian manifolds of the same dimension, for instance an orientation-preserving isometry. Then
`f` commutes with the Hodge Laplacian
(`TauCeti.IsLocalRiemannianIsometry.hodgeLaplacian_mpullback`), so pulling back along `f` carries
harmonic forms of `N` to harmonic forms of `M`
(`TauCeti.IsLocalRiemannianIsometry.mpullback_mem_harmonicForms`).

If moreover `N = M` is compact and boundaryless and `f` acts trivially on de Rham cohomology, for
instance because it is smoothly homotopic to the identity, then `f` fixes every harmonic form
(`TauCeti.IsLocalRiemannianIsometry.mpullback_eq_self_of_mem_harmonicForms`): `f^* α` is a harmonic
form with the same de Rham class as `α`, and a class has only one harmonic representative
(`TauCeti.harmonicForms.toDeRhamCohomology_injective`). For instance every translation of the flat
torus is such an isometry, so the harmonic forms of the flat torus are translation-invariant
(`TauCeti.Geometry.Manifold.DeRham.Harmonic.FlatTorus`).

## Main results

* `TauCeti.IsLocalRiemannianIsometry.mpullback_mem_harmonicForms`: orientation-preserving local
  isometries preserve harmonic forms.
* `TauCeti.IsLocalRiemannianIsometry.mpullback_eq_self_of_mem_harmonicForms`: on a compact
  manifold, those acting trivially on de Rham cohomology fix every harmonic form.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6 (the Hodge theorem).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace IsLocalRiemannianIsometry

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)}

/-- **Orientation-preserving local isometries preserve harmonic forms**: the pullback of a
harmonic form along such a map is harmonic. -/
theorem mpullback_mem_harmonicForms [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N]
    [ChartedSpace H' N] [FiniteDimensional ℝ F] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {o' : Manifold.Orientation J N (Fin m)} {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    (ho : ∀ x, o.IsOrientationPreservingAt o' f x) (hkl : k + l = m)
    {α : SmoothForm J N ℝ k} (hα : α ∈ harmonicForms o' hkl) :
    SmoothForm.mpullback f hf.contMDiff α ∈ harmonicForms o hkl := by
  rw [mem_harmonicForms] at hα ⊢
  rw [hf.hodgeLaplacian_mpullback ho, hα, map_zero]

/-- **An isometry acting trivially on de Rham cohomology fixes every harmonic form**: on a compact
oriented boundaryless Riemannian manifold, if an orientation-preserving local isometry `f` induces
the identity on `H^k_dR(M)`, for instance because it is smoothly homotopic to the identity, then
`f^* α = α` for every harmonic `k`-form `α`. -/
theorem mpullback_eq_self_of_mem_harmonicForms [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] {f : M → M} (hf : IsLocalRiemannianIsometry I I f)
    (ho : ∀ x, o.IsOrientationPreservingAt o f x)
    (hmap : deRhamCohomology.map f hf.contMDiff k = LinearMap.id) (hkl : k + l = m)
    {α : SmoothForm I M ℝ k} (hα : α ∈ harmonicForms o hkl) :
    SmoothForm.mpullback f hf.contMDiff α = α := by
  -- `f^* α` is harmonic and has the class of `α`, its only harmonic representative.
  have hc := LinearMap.congr_fun hmap
    (deRhamCohomology.mk I k ⟨α, harmonicForms_le_closedForms o hkl hα⟩)
  rw [deRhamCohomology.map_mk, LinearMap.id_apply] at hc
  have h := harmonicForms.toDeRhamCohomology_injective o hkl
    (a₁ := ⟨SmoothForm.mpullback f hf.contMDiff α, hf.mpullback_mem_harmonicForms ho hkl hα⟩)
    (a₂ := ⟨α, hα⟩) ?_
  · exact congrArg Subtype.val h
  rw [harmonicForms.toDeRhamCohomology_apply, harmonicForms.toDeRhamCohomology_apply, ← hc]
  congr 1
  ext1
  rw [closedForms.coe_mpullback]

end IsLocalRiemannianIsometry

end TauCeti
