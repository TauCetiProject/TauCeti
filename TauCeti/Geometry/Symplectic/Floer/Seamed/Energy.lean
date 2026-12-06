/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Flux
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Action
import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Flux
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# The energy of seamed Floer cylinders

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

A Floer cylinder that is periodic in `s`, `u (s + T, t) = u (s, t)` for a period `T ≥ 0`, is a
closed formal flow line: its paths `u (s, ·)` form a loop of seamed paths, with a torus class `A`
in the second homology of the mapping torus of `φ⁻¹`; such a loop always exists
(`TauCeti.SeamedPath.exists_genLoop_apply_eq_of_apply_add`). No reference cylinder is needed to
measure its energy: over one period, `[0, T] × [0, 1]`, it is

`∫ σ(J ∂_s u, ∂_s u) = -P_X(A) = N_X(A)`

(`TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter`), for the period character
`P_X` of the time average `θ_X = ∫₀¹ θ_t dt` (`TauCeti.SmoothMappingTorus.periodCharacter`) and
the Novikov character `N_X = -P_X`. When `σ(J ·, ·)` is nonnegative, `N_X(A) ≥ 0`
(`TauCeti.Floer.periodCharacter_torusClassHom_nonpos`). When it is positive definite and the flow
line is not stationary, `N_X(A) > 0` (`TauCeti.Floer.periodCharacter_torusClassHom_neg`); so a
periodic Floer cylinder whose class has `N_X(A) ≤ 0`, for instance when `N_X` vanishes on the
classes considered, has `∂_s u = 0` on `[0, T] × [0, 1]`
(`TauCeti.Floer.mfderiv_apply_eq_zero_of_periodCharacter_nonneg`). In fact the energy vanishes
exactly when `u` does not depend on `s`, a stationary solution
(`TauCeti.Floer.periodCharacter_torusClassHom_eq_zero_iff`), so every closed formal flow that is
not stationary has `N_X(A) > 0`
(`TauCeti.Floer.periodCharacter_torusClassHom_neg_of_exists_apply_ne`).

## Main results

* `TauCeti.Floer.setIntegral_apply_apply_self_eq_torusClassCoverFluxAction_sub`: the energy of a
  seamed Floer cylinder over a strip is the difference of the actions with a flux term of the lifts
  of its ends to the torus-class cover.
* `TauCeti.Floer.torusClassCoverFluxAction_le_torusClassCoverFluxAction`: for nonnegative energy
  density, the action of the lift of the input end is at most that of the output end.
* `TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter`: the energy of a periodic
  seamed Floer cylinder over one period is minus the period character of its torus class.
* `TauCeti.Floer.periodCharacter_torusClassHom_nonpos`,
  `TauCeti.Floer.periodCharacter_torusClassHom_neg`: for nonnegative, respectively positive
  definite, energy density the period character of that class is nonpositive, respectively
  negative unless `∂_s u` vanishes on `[0, T] × [0, 1]`.
* `TauCeti.Floer.mfderiv_apply_eq_zero_of_periodCharacter_nonneg`: if that class has nonnegative
  period character, then `∂_s u` vanishes on `[0, T] × [0, 1]`.
* `TauCeti.Floer.periodCharacter_torusClassHom_eq_zero_iff`,
  `TauCeti.Floer.periodCharacter_torusClassHom_neg_of_exists_apply_ne`: for positive definite
  `σ(J ·, ·)`, the period character vanishes exactly for stationary solutions, and is negative for
  every closed formal flow that is not stationary.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §§3.1–3.2, on the action one-form of a
  symplectomorphism perturbed by a symplectic vector field, its primitive on the covering space of
  the space of sections of the mapping torus, and the energy of its gradient flow lines.
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), 861–888, on the zeta function of the closed
  orbits of a gradient flow of a closed one-form.
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped Manifold ContDiff Topology.Homotopy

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

/-! ### Periodic Floer cylinders -/

section Periodic

variable {T : ℝ} {p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ}

/-- **The energy of a periodic seamed Floer cylinder is minus its period character.** Let `σ` be a
closed two-form preserved by `φ`, and `X_t` a time-dependent vector field whose one-forms
`θ_t = ι_(X_t) σ` are closed and jointly `C¹` in the time `t ∈ [0, 1]` and the point. Let
`u : ℝ × ℝ → M` be smooth with the seam relation `u (s, t + 1) = φ⁻¹ (u (s, t))`, periodic of
period `T ≥ 0` in `s`, and solving the Floer equation `∂_s u + J (∂_t u - X_t(u)) = 0` on
`[0, T] × [0, 1]`. Its paths `u (s, ·)` form a loop `p` of `φ⁻¹`-seamed paths, traced at the
speed `T`, whose torus class `A` lies in the second homology of the mapping torus. Then the energy
`∫ σ(J ∂_s u, ∂_s u)` over `[0, T] × [0, 1]` is `-P_X(A) = N_X(A)`, for the period character `P_X`
of the time average `θ_X = ∫₀¹ θ_t dt`. -/
theorem setIntegral_apply_apply_self_eq_neg_periodCharacter
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 ≤ T)
    (hper : ∀ s t, u (s + T, t) = u (s, t))
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (0, 0) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0) :
    ∫ z in Icc (0, 0) (T, 1), σ.val (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] =
      -SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (volume.restrict (Icc 0 1))
          fun t ↦ RoughForm.interior (X t) σ.val)
        (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) := by
  have hσ₀ : IsSmoothForm I 0 σ.val := σ.isSmoothForm.of_le (by simp)
  have hX₀ (x : M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (hX x t ht).of_le zero_le_one
  -- The energy is minus the action of the strip rescaled to `v (s, t) = u (T s, t)`. This is a
  -- `1`-periodic smooth seamed map tracing the loop `p`, whose period character is that action.
  rw [setIntegral_apply_apply_self_eq_neg_cylinderFluxAction hσ₀ hX₀ (hu.of_le (by simp)) hT J hJ,
    SmoothMappingTorus.periodCharacter_parametricIntegral_torusClassHom hσ hσc
      (hu.comp (contMDiff_prodMap_affine 0 T)) (fun s t ↦ by simp [hseam])
      (fun s t ↦ by simp [mul_add, hper]) p (fun s t ↦ (hp s t).trans (by simp)) hX hXc,
    cylinderFluxAction_def]
  simp only [pathIntegral_def]

/-- **The period character is nonpositive on a periodic seamed Floer cylinder.** Under the
hypotheses of `TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter`, if moreover
`σ(J z v, v) ≥ 0` for every tangent vector `v` at `u z` and every `z` in `[0, T] × [0, 1]`, as for
structures `J` for which `σ(J ·, ·)` is a metric, then the period character of the torus class of
the loop of paths of `u` is nonpositive: `N_X(A) ≥ 0`. -/
theorem periodCharacter_torusClassHom_nonpos
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 ≤ T)
    (hper : ∀ s t, u (s + T, t) = u (s, t))
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (0, 0) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hpos : ∀ z ∈ Icc (0, 0) (T, 1), ∀ v : TangentSpace I (u z), 0 ≤ σ.val (u z) ![J z v, v]) :
    SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (volume.restrict (Icc 0 1))
          fun t ↦ RoughForm.interior (X t) σ.val)
        (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) ≤ 0 := by
  have hE := setIntegral_apply_apply_self_eq_neg_periodCharacter hσ hσc hX hXc hu hseam hT hper hp
    J hJ
  have h : 0 ≤ ∫ z in Icc (0, 0) (T, 1), σ.val (u z)
      ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] :=
    setIntegral_nonneg measurableSet_Icc fun z hz ↦ hpos z hz _
  linarith

/-- **The period character is negative on a nonstationary periodic seamed Floer cylinder.** Under
the hypotheses of `TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter`, with a
positive period `T`, if moreover `σ(J z v, v) > 0` for every nonzero tangent vector `v` at `u z`
and every `z` in `[0, T] × [0, 1]`, as for structures `J` for which `σ(J ·, ·)` is a metric, and
`∂_s u` does not vanish at some point of `[0, T] × [0, 1]`, then the period character of the torus
class `A` of the loop of paths of `u` is negative: the energy `N_X(A)` is positive. -/
theorem periodCharacter_torusClassHom_neg
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 < T)
    (hper : ∀ s t, u (s + T, t) = u (s, t))
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (0, 0) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hpos : ∀ z ∈ Icc (0, 0) (T, 1), ∀ v : TangentSpace I (u z), v ≠ 0 →
      0 < σ.val (u z) ![J z v, v])
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ Icc (0, 0) (T, 1)) (hu₀ : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z₀ (1, 0) ≠ 0) :
    SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (volume.restrict (Icc 0 1))
          fun t ↦ RoughForm.interior (X t) σ.val)
        (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) < 0 := by
  have hσ₀ : IsSmoothForm I 0 σ.val := σ.isSmoothForm.of_le (by simp)
  have hE := setIntegral_apply_apply_self_eq_neg_periodCharacter hσ hσc hX hXc hu hseam hT.le hper
    hp J hJ
  -- The energy density is continuous and nonnegative on the closed box `[0, T] × [0, 1]`, and
  -- positive at `z₀`, which is adherent to the open box.
  have hc := continuousOn_apply_apply_self hσ₀ (fun x t ht ↦ (hX x t ht).of_le zero_le_one)
    (hu.of_le (by simp)) J hJ
  have hnn : ∀ z ∈ Icc ((0 : ℝ), (0 : ℝ)) (T, 1), 0 ≤ σ.val (u z)
      ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] := by
    intro z hz
    by_cases h : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) = 0
    · exact ((σ.val (u z)).map_coord_zero 1 (by simp [h])).symm.le
    · exact (hpos z hz _ h).le
  have hcl : z₀ ∈ closure (interior (Icc ((0 : ℝ), (0 : ℝ)) (T, 1))) := by
    simpa only [Icc_prod_eq, interior_prod_eq, interior_Icc, closure_prod_eq, closure_Ioo hT.ne,
      closure_Ioo zero_ne_one] using hz₀
  have h := hc.setIntegral_pos_of_mem_closure_interior (μ := volume)
    (hc.integrableOn_compact isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc hnn) hz₀ hcl (hpos z₀ hz₀ _ hu₀)
  linarith

/-- **A periodic seamed Floer cylinder of nonnegative period character has `∂_s u = 0`.** Under the
hypotheses of `TauCeti.Floer.periodCharacter_torusClassHom_neg`, if the period character of the
torus class of the loop of paths of `u` is nonnegative, for instance if `N_X` vanishes on it, then
`∂_s u = 0` throughout `[0, T] × [0, 1]`. -/
theorem mfderiv_apply_eq_zero_of_periodCharacter_nonneg
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 < T)
    (hper : ∀ s t, u (s + T, t) = u (s, t))
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (0, 0) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hpos : ∀ z ∈ Icc (0, 0) (T, 1), ∀ v : TangentSpace I (u z), v ≠ 0 →
      0 < σ.val (u z) ![J z v, v])
    (hA : 0 ≤ SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (volume.restrict (Icc 0 1))
          fun t ↦ RoughForm.interior (X t) σ.val)
        (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧))) :
    ∀ z ∈ Icc (0, 0) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) = 0 := fun z hz ↦ by
  by_contra h
  exact (periodCharacter_torusClassHom_neg hσ hσc hX hXc hu hseam hT hper hp J hJ hpos hz
    h).not_ge hA

/-- **A closed formal flow has zero energy exactly when it is stationary.** Under the hypotheses
of `TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter`, with period
`T > 0` and `σ(J z v, v) > 0` for every nonzero tangent vector `v` at `u z` and every `z` in
`[0, T] × [0, 1]`, as for structures `J` for which `σ(J ·, ·)` is a metric, the period character
`P_X(A)` of the torus class of the loop of `u` vanishes exactly when `u` does not depend on `s`. -/
theorem periodCharacter_torusClassHom_eq_zero_iff
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 < T)
    (hper : ∀ s t, u (s + T, t) = u (s, t))
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc ((0 : ℝ), (0 : ℝ)) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hpos : ∀ z ∈ Icc ((0 : ℝ), (0 : ℝ)) (T, 1), ∀ v : TangentSpace I (u z), v ≠ 0 →
      0 < σ.val (u z) ![J z v, v]) :
    SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (volume.restrict (Icc 0 1))
          fun t ↦ RoughForm.interior (X t) σ.val)
        (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) = 0 ↔
      ∀ s t, u (s, t) = u (0, t) := by
  have hE := setIntegral_apply_apply_self_eq_neg_periodCharacter hσ hσc hX hXc hu
    hseam hT.le hper hp J hJ
  constructor
  · intro h
    rw [h, neg_zero] at hE
    have hX₀ (x : M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (hX x t ht).of_le zero_le_one
    -- Zero energy over one period makes `u` independent of `s` on `[0, T] × [0, 1]`.
    have hrect (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc (0 : ℝ) 1) : u (s, t) = u (0, t) :=
      apply_eq_of_setIntegral_apply_apply_self_eq_zero (σ.isSmoothForm.of_le (by simp)) hT
        zero_lt_one hX₀ (hu.of_le (by simp)) J hJ hpos hE ⟨⟨hs.1, ht.1⟩, ⟨hs.2, ht.2⟩⟩
    intro s t
    -- Periodicity in `s` and the seam relation in `t` extend this to the whole plane.
    refine (φ.toHomeomorph.symm.injective.eq_of_apply_add_one (g₁ := fun t ↦ u (s, t))
      (g₂ := fun t ↦ u (0, t)) (fun t ↦ hseam s t) (fun t ↦ hseam 0 t) (fun t ↦ ?_) t)
    obtain ⟨y, hy, hsy⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun s ↦ u (s, t)) (c := T)
      (fun s ↦ hper s t) hT s
    exact hsy.trans (hrect y t (Ico_subset_Icc_self hy) t.property)
  · intro h
    -- A map independent of `s` has `∂_s u = 0`, hence zero energy density.
    have hd (z : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) = 0 :=
      Manifold.mfderiv_apply_one_zero_eq_zero_of_apply_eq ((hu z).mdifferentiableAt (by simp))
        fun s ↦ h s z.2
    have h0 (z : ℝ × ℝ) : σ.val (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] = 0 := by
      rw [hd z, map_zero]
      exact (σ.val (u z)).map_coord_zero 0 rfl
    simp only [h0, integral_zero] at hE
    linarith

/-- **A closed formal flow that is not stationary has positive Novikov character.** Under the
hypotheses of `TauCeti.Floer.periodCharacter_torusClassHom_eq_zero_iff`, if `u` depends on `s`,
then `P_X(A) < 0` for the torus class `A` of its loop: its energy `N_X(A) = -P_X(A)` is
positive. -/
theorem periodCharacter_torusClassHom_neg_of_exists_apply_ne
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 < T)
    (hper : ∀ s t, u (s + T, t) = u (s, t))
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc ((0 : ℝ), (0 : ℝ)) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hpos : ∀ z ∈ Icc ((0 : ℝ), (0 : ℝ)) (T, 1), ∀ v : TangentSpace I (u z), v ≠ 0 →
      0 < σ.val (u z) ![J z v, v])
    (hne : ∃ s t, u (s, t) ≠ u (0, t)) :
    SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (volume.restrict (Icc 0 1))
          fun t ↦ RoughForm.interior (X t) σ.val)
        (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) < 0 := by
  have hpos' (z : ℝ × ℝ) (hz : z ∈ Icc ((0 : ℝ), (0 : ℝ)) (T, 1)) (v : TangentSpace I (u z)) :
      0 ≤ σ.val (u z) ![J z v, v] := by
    by_cases hv : v = 0
    · rw [hv, map_zero]
      exact ((σ.val (u z)).map_coord_zero 0 rfl).ge
    · exact (hpos z hz v hv).le
  refine (periodCharacter_torusClassHom_nonpos hσ hσc hX hXc hu hseam hT.le hper hp J hJ
    hpos').lt_of_ne fun h ↦ ?_
  obtain ⟨s, t, hst⟩ := hne
  exact hst ((periodCharacter_torusClassHom_eq_zero_iff hσ hσc hX hXc hu hseam hT hper hp J hJ
    hpos).1 h s t)

end Periodic

end TauCeti.Floer
