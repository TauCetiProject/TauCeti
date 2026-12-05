/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Flux
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Action
import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Flux

/-!
# The energy of seamed Floer cylinders on the torus-class cover

Let `φ` be a diffeomorphism of a manifold `M` preserving a closed two-form `σ`, and `X_t` a
time-dependent vector field whose one-forms `θ_t = ι_(X_t) σ` are closed, as for a symplectic
vector field when `σ` is symplectic. The Floer theory of `φ` perturbed by `X` studies maps
`u : ℝ × ℝ → M` with the seam relation `u (s, t + 1) = φ⁻¹ (u (s, t))`, solving

`∂_s u + J (∂_t u - X_t(u)) = 0`

for almost complex structures `J` for which `σ(J ·, ·)` is a metric: these are the flow lines of
the formal negative gradient of the closed action one-form `Y_X` on the space of `φ⁻¹`-seamed
paths. Its periods are the period character `P_X` of the swept tori, so in general `Y_X` has no
primitive on the space of seamed paths, only on the torus-class cover
`TauCeti.Floer.TorusClassCover γ₀` of the path component of a seamed path `γ₀`. There the action
with a flux term `TauCeti.Floer.IsSmoothReferenceCylinder.torusClassCoverFluxAction` is a function
on each fibre, the action `∫ σ + ∫₀¹ ∫₀¹ θ_t(∂_s w) ds dt` of any smooth reference cylinder `w` to
`γ₀` at the point of `w`. Measured against cylinders to `γ₀`, it is a primitive of `-Y_X`.

This file proves the energy identity of a Floer cylinder in this form. Let `u` restricted to
`[s₀, s₁] × [0, 1]` run from the seamed path `γ = u (s₀, ·)` to `γ' = u (s₁, ·)`, and let `e₊`
be the point of a smooth reference cylinder `w` from `γ'` to `γ₀`. Gluing the rescaled restriction
of `u` in front of `w` gives a reference cylinder from `γ` to `γ₀`
(`TauCeti.Floer.IsSmoothReferenceCylinder.rectangleTrans`), whose point `e₋` is obtained from
`e₊` by continuing along the flow line backwards
(`TauCeti.Floer.IsSmoothReferenceCylinder.toUniversalCover_rectangleTrans`): `e₋` and `e₊` are
the lifts of the ends of the flow line through the cover. Then

`∫_{[s₀, s₁] × [0, 1]} σ(J ∂_s u, ∂_s u) = A_X(e₊) - A_X(e₋)`

(`TauCeti.Floer.setIntegral_apply_apply_self_eq_torusClassCoverFluxAction_sub`). For the
primitive `-A_X` of `Y_X` this is the energy identity `E = (-A_X)(e₋) - (-A_X)(e₊)` of the formal
negative gradient flow, from the input end to the output end. When `σ(J ·, ·)` is nonnegative the
action therefore does not decrease from the input to the output
(`TauCeti.Floer.torusClassCoverFluxAction_le_torusClassCoverFluxAction`).

## Main results

* `TauCeti.Floer.setIntegral_apply_apply_self_eq_torusClassCoverFluxAction_sub`: the energy of a
  seamed Floer cylinder over a strip is the difference of the actions with a flux term of the lifts
  of its ends to the torus-class cover.
* `TauCeti.Floer.torusClassCoverFluxAction_le_torusClassCoverFluxAction`: for nonnegative energy
  density, the action of the lift of the input end is at most that of the output end.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §§3.1–3.2, on the action one-form of a
  symplectomorphism perturbed by a symplectic vector field, its primitive on the covering space of
  the space of sections of the mapping torus, and the energy of its gradient flow lines.
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M] [I.Boundaryless]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
  (hσc : σ.IsClosed) {γ₀ γ γ' : SeamedPath φ.toHomeomorph.symm}
  [LocallyPathConnectedSpace (pathComponent γ₀)]
  [SemilocallySimplyConnectedSpace (pathComponent γ₀)]
  {X : ℝ → (x : M) → TangentSpace I x} {u w r r' : ℝ × ℝ → M} {s₀ s₁ : ℝ}

/-- **The energy of a seamed Floer cylinder on the torus-class cover.** Let `σ` be a closed
two-form preserved by `φ`, and `X_t` a time-dependent vector field whose one-forms
`θ_t = ι_(X_t) σ` are closed and jointly `C¹` in the time `t ∈ [0, 1]` and the point. Let
`u : ℝ × ℝ → M` be smooth with the seam relation `u (s, t + 1) = φ⁻¹ (u (s, t))`, running from the
seamed path `γ = u (s₀, ·)` to `γ' = u (s₁, ·)`, and solving the Floer equation
`∂_s u + J (∂_t u - X_t(u)) = 0` on `[s₀, s₁] × [0, 1]`. Let `w` be a smooth reference cylinder
from `γ'` to `γ₀`, with point `e₊` on the torus-class cover, and `e₋` the point of the glued
reference cylinder from `γ` that runs through `u` and then through `w`, the lift of `γ` along the
flow line. Then the energy `∫ σ(J ∂_s u, ∂_s u)` over `[s₀, s₁] × [0, 1]` is `A_X(e₊) - A_X(e₋)`,
for the action with a flux term `A_X` on the fibres over `γ'` and over `γ`, defined from any smooth
reference cylinders `r'` and `r`. -/
theorem setIntegral_apply_apply_self_eq_torusClassCoverFluxAction_sub
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hs : s₀ ≤ s₁)
    (h₀ : ∀ t : unitInterval, u (s₀, t) = γ.val t) (h₁ : ∀ t : unitInterval, u (s₁, t) = γ'.val t)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (s₀, 0) (s₁, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hw : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ' γ₀ w)
    (hr : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ r)
    (hr' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ' γ₀ r') :
    ∫ z in Icc (s₀, 0) (s₁, 1), σ.val (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] =
      hr'.torusClassCoverFluxAction hσ hσc (fun t ↦ RoughForm.interior (X t) σ.val)
          hw.toTorusClassCover -
        hr.torusClassCoverFluxAction hσ hσc (fun t ↦ RoughForm.interior (X t) σ.val)
          ((isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁).rectangleTrans
            hw).toTorusClassCover := by
  have hv := isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁
  have hσ₀ : IsSmoothForm I 0 σ.val := σ.isSmoothForm.of_le (by simp)
  have hX₀ (x : M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (hX x t ht).of_le zero_le_one
  -- The energy is minus the action of the rescaled strip, and the action of the glued cylinder is
  -- the action of the strip plus that of `w`.
  rw [setIntegral_apply_apply_self_eq_neg_cylinderFluxAction hσ₀ hX₀ (hu.of_le (by simp)) hs J hJ,
    hr'.torusClassCoverFluxAction_toTorusClassCover hσ hσc hX hXc hw,
    hr.torusClassCoverFluxAction_toTorusClassCover hσ hσc hX hXc (hv.rectangleTrans hw),
    cylinderFluxAction_rectangleTrans hσ₀ hX₀ (hv.contMDiff.of_le (by simp))
      (hw.contMDiff.of_le (by simp)) (hv.apply_one_eq_apply_zero hw)]
  ring

/-- **The action increases along a seamed Floer cylinder.** Under the hypotheses of
`TauCeti.Floer.setIntegral_apply_apply_self_eq_torusClassCoverFluxAction_sub`, if moreover
`σ(J z v, v) ≥ 0` for every tangent vector `v` at `u z` and every `z` in the strip, as for
structures `J` for which `σ(J ·, ·)` is a metric, then the action with a flux term of the lift `e₋`
of the input end is at most that of the lift `e₊` of the output end. -/
theorem torusClassCoverFluxAction_le_torusClassCoverFluxAction
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hs : s₀ ≤ s₁)
    (h₀ : ∀ t : unitInterval, u (s₀, t) = γ.val t) (h₁ : ∀ t : unitInterval, u (s₁, t) = γ'.val t)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (s₀, 0) (s₁, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hpos : ∀ z ∈ Icc (s₀, 0) (s₁, 1), ∀ v : TangentSpace I (u z), 0 ≤ σ.val (u z) ![J z v, v])
    (hw : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ' γ₀ w)
    (hr : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ γ₀ r)
    (hr' : IsSmoothReferenceCylinder I φ.toHomeomorph.symm γ' γ₀ r') :
    hr.torusClassCoverFluxAction hσ hσc (fun t ↦ RoughForm.interior (X t) σ.val)
        ((isSmoothReferenceCylinder_comp_prodMap_affine hu hseam h₀ h₁).rectangleTrans
          hw).toTorusClassCover ≤
      hr'.torusClassCoverFluxAction hσ hσc (fun t ↦ RoughForm.interior (X t) σ.val)
        hw.toTorusClassCover := by
  have hE := setIntegral_apply_apply_self_eq_torusClassCoverFluxAction_sub hσ hσc hX hXc hu hseam
    hs h₀ h₁ J hJ hw hr hr'
  have h : 0 ≤ ∫ z in Icc (s₀, 0) (s₁, 1), σ.val (u z)
      ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] :=
    setIntegral_nonneg measurableSet_Icc fun z hz ↦ hpos z hz _
  linarith

end TauCeti.Floer
