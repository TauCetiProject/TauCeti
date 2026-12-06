/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Flux
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Action

/-!
# The energy of periodic seamed Floer solutions

Let `φ` be a diffeomorphism of a manifold `M` preserving a closed two-form `σ`, and `X_t` a
time-dependent vector field whose one-forms `θ_t = ι_(X_t) σ` are closed. A **closed formal flow**
of period `T > 0` is a smooth map `u : ℝ × ℝ → M` with the seam relation
`u (s, t + 1) = φ⁻¹ (u (s, t))`, periodic in `s`, `u (s + T, t) = u (s, t)`, and solving the Floer
equation `∂_s u + J (∂_t u - X_t(u)) = 0`: a periodic orbit of the formal negative gradient flow
of the closed action one-form `Y_X` on the space of `φ⁻¹`-seamed paths. These are the solutions on
`S¹_T × S¹` counted by the zeta function of the Floer–Novikov torsion of `φ`.

Its loop of seamed paths `s ↦ u (T s, ·)` sweeps out a torus in the mapping torus, whose class `A`
is the torus class of the loop (`TauCeti.SeamedPath.torusClassHom`); such a loop always exists
(`TauCeti.Floer.exists_genLoop_apply_eq_of_apply_add`). The period of `Y_X` around the loop is the
period character `P_X(A)` of the time average `θ_X = ∫₀¹ θ_t dt`
(`TauCeti.SmoothMappingTorus.periodCharacter`). Since the energy of a Floer cylinder is minus the
integral of `Y_X` along it, the energy of `u` over one period is

`∫_{[0, T] × [0, 1]} σ(J ∂_s u, ∂_s u) = -P_X(A) = N_X(A)`

(`TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter_torusClassHom`), where
`N_X = -P_X` is the Novikov character. When `σ(J ·, ·)` is nonnegative, as for a metric, the class
of a closed formal flow therefore has `N_X(A) ≥ 0`
(`TauCeti.Floer.periodCharacter_torusClassHom_nonpos`). When `σ(J ·, ·)` is positive definite, the
energy vanishes exactly when `u` does not depend on `s`, a stationary solution
(`TauCeti.Floer.periodCharacter_torusClassHom_eq_zero_iff`), so every closed formal flow that is
not stationary has `N_X(A) > 0` (`TauCeti.Floer.periodCharacter_torusClassHom_lt_zero`). In
particular, in a class on which `N_X` vanishes every closed formal flow is stationary.

## Main results

* `TauCeti.Floer.exists_genLoop_apply_eq_of_apply_add`: a seamed map periodic in `s` traces a loop
  of seamed paths.
* `TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter_torusClassHom`: the energy of
  a closed formal flow over one period is `N_X(A) = -P_X(A)` for the torus class `A` of its loop.
* `TauCeti.Floer.periodCharacter_torusClassHom_nonpos`: for nonnegative energy density,
  `P_X(A) ≤ 0`.
* `TauCeti.Floer.periodCharacter_torusClassHom_eq_zero_iff`: for positive definite `σ(J ·, ·)`,
  `P_X(A) = 0` exactly for stationary solutions.
* `TauCeti.Floer.periodCharacter_torusClassHom_lt_zero`: a closed formal flow that is not
  stationary has `P_X(A) < 0`, that is `N_X(A) > 0`.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §§3.1–3.2, on the action one-form of a
  symplectomorphism perturbed by a symplectic vector field, its period character, and the energy
  of its closed gradient flow lines.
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
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **A seamed map periodic in `s` traces a loop of seamed paths.** If a continuous map
`u : ℝ × ℝ → M` satisfies the seam relation `u (s, t + 1) = ψ (u (s, t))` and is periodic in `s`
with period `T`, then the seamed paths `u (T s, ·)`, `s ∈ [0, 1]`, form a loop of `ψ`-seamed
paths at the seamed path `u (0, ·)`. -/
theorem exists_genLoop_apply_eq_of_apply_add {ψ : M ≃ₜ M} {γ : SeamedPath ψ} {u : ℝ × ℝ → M}
    (hu : Continuous u) (hseam : ∀ s t, u (s, t + 1) = ψ (u (s, t))) {T : ℝ}
    (hper : ∀ s t, u (s + T, t) = u (s, t)) (h₀ : ∀ t : unitInterval, u (0, t) = γ.val t) :
    ∃ p : Ω^ (Fin 1) (SeamedPath ψ) γ,
      ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t) := by
  have hF : Continuous fun q : unitInterval × unitInterval ↦ u (T * q.1, q.2) :=
    hu.comp (by fun_prop)
  refine ⟨(genLoopEquivOfUnique (Fin 1)).symm
    (SeamedPath.ofContinuousFamily _ hF (fun s ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)), fun s t ↦ ?_⟩
  · simpa using hseam (T * s) 0
  · simpa using h₀ t
  · simpa using (hper 0 t).trans (h₀ t)
  · rw [GenLoop.genLoopEquivOfUnique_symm_apply, SeamedPath.ofContinuousFamily_apply]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] [I.Boundaryless]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
  (hσc : σ.IsClosed) {γ : SeamedPath φ.toHomeomorph.symm}
  {X : ℝ → (x : M) → TangentSpace I x} {u : ℝ × ℝ → M} {T : ℝ}

/-- **The energy of a closed formal flow is the Novikov character of its torus class.** Let `σ` be
a closed two-form preserved by `φ`, and `X_t` a time-dependent vector field whose one-forms
`θ_t = ι_(X_t) σ` are closed and jointly `C¹` in the time `t ∈ [0, 1]` and the point. Let
`u : ℝ × ℝ → M` be smooth with the seam relation `u (s, t + 1) = φ⁻¹ (u (s, t))`, periodic in `s`
with period `T ≥ 0`, and solving the Floer equation `∂_s u + J (∂_t u - X_t(u)) = 0` on
`[0, T] × [0, 1]`. Let `p` be its loop of seamed paths `s ↦ u (T s, ·)`. Then the energy of `u`
over one period is `-P_X(A)`, for the torus class `A` of `p` and the period character `P_X` of
the time average `θ_X = ∫₀¹ θ_t dt`. -/
theorem setIntegral_apply_apply_self_eq_neg_periodCharacter_torusClassHom
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 ≤ T)
    (hper : ∀ s t, u (s + T, t) = u (s, t)) (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc ((0 : ℝ), (0 : ℝ)) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0) :
    ∫ z in Icc ((0 : ℝ), (0 : ℝ)) (T, 1), σ.val (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] =
      -SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (volume.restrict (Icc 0 1))
          fun t ↦ RoughForm.interior (X t) σ.val)
        (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) := by
  have hσ₀ : IsSmoothForm I 0 σ.val := σ.isSmoothForm.of_le (by simp)
  have hX₀ (x : M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (hX x t ht).of_le zero_le_one
  -- The energy over one period is minus the action of the period rescaled to `[0, 1]`, which is
  -- `1`-periodic in `s` and traces the loop `p`; that action is the period character of `p`.
  rw [setIntegral_apply_apply_self_eq_neg_cylinderFluxAction hσ₀ hX₀ (hu.of_le (by simp)) hT J hJ,
    SmoothMappingTorus.periodCharacter_parametricIntegral_torusClassHom hσ hσc
      (hu.comp (contMDiff_prodMap_affine 0 T))
      (fun s t ↦ by simp [hseam, Diffeomorph.coe_toHomeomorph_symm])
      (fun s t ↦ by simpa [mul_add] using hper (T * s) t) p (fun s t ↦ by simpa using hp s t)
      hX hXc,
    cylinderFluxAction_def]
  simp only [← pathIntegral_def]

/-- **The class of a closed formal flow has nonnegative Novikov character.** Under the hypotheses
of `TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter_torusClassHom`, if moreover
`σ(J z v, v) ≥ 0` for every tangent vector `v` at `u z` and every `z` in `[0, T] × [0, 1]`, as for
structures `J` for which `σ(J ·, ·)` is a metric, then `P_X(A) ≤ 0` for the torus class `A` of the
loop of `u`. -/
theorem periodCharacter_torusClassHom_nonpos
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 ≤ T)
    (hper : ∀ s t, u (s + T, t) = u (s, t)) (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc ((0 : ℝ), (0 : ℝ)) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hpos : ∀ z ∈ Icc ((0 : ℝ), (0 : ℝ)) (T, 1), ∀ v : TangentSpace I (u z),
      0 ≤ σ.val (u z) ![J z v, v]) :
    SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (volume.restrict (Icc 0 1))
          fun t ↦ RoughForm.interior (X t) σ.val)
        (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) ≤ 0 := by
  have hE := setIntegral_apply_apply_self_eq_neg_periodCharacter_torusClassHom hσ hσc hX hXc hu
    hseam hT hper p hp J hJ
  have h : 0 ≤ ∫ z in Icc ((0 : ℝ), (0 : ℝ)) (T, 1), σ.val (u z)
      ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] :=
    setIntegral_nonneg measurableSet_Icc fun z hz ↦ hpos z hz _
  linarith

/-- **A closed formal flow has zero energy exactly when it is stationary.** Under the hypotheses
of `TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter_torusClassHom`, with period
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
    (hper : ∀ s t, u (s + T, t) = u (s, t)) (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)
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
  have hE := setIntegral_apply_apply_self_eq_neg_periodCharacter_torusClassHom hσ hσc hX hXc hu
    hseam hT.le hper p hp J hJ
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
theorem periodCharacter_torusClassHom_lt_zero
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 < T)
    (hper : ∀ s t, u (s + T, t) = u (s, t)) (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)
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
  refine (periodCharacter_torusClassHom_nonpos hσ hσc hX hXc hu hseam hT.le hper p hp J hJ
    hpos').lt_of_ne fun h ↦ ?_
  obtain ⟨s, t, hst⟩ := hne
  exact hst ((periodCharacter_torusClassHom_eq_zero_iff hσ hσc hX hXc hu hseam hT hper p hp J hJ
    hpos).1 h s t)

end TauCeti.Floer
