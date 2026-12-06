/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Symplectic.Floer.Seamed.Energy

/-!
# Multiply covered closed formal flow lines

Let `φ` be a diffeomorphism of a manifold `M`. A seamed Floer cylinder `u : ℝ × ℝ → M`, with
`u (s, t + 1) = φ⁻¹ (u (s, t))`, that is periodic in `s` with a period `T > 0` is a *closed formal
flow line*: its paths `u (s, ·)` form a loop of seamed paths, with a torus class `A` in the second
homology of the mapping torus (`TauCeti.SeamedPath.torusClassHom`), and its energy over one period
is the Novikov character `N_X(A)`
(`TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter`).
The period `T` is not determined by `u`: every positive multiple of a period is a period. This file
separates a closed formal flow line from the simple one it covers.

Translating in `s` is a flow on the continuous maps of the plane (`TauCeti.translationFlow`), whose
periods at `u` are exactly the `s`-periods of `u`
(`TauCeti.mem_periods_translationFlow_fst_iff`). If `u` depends on `s`, it is not a rest
point, and together with the period `T` it is a periodic trajectory of this flow
(`ContinuousMap.translationTrajectory`). The general theory of closed orbits of flows then applies:
the `s`-periods of `u` are the integer multiples of its minimal period `T₀ > 0`
(`Flow.periods_eq_zmultiples_minimalPeriod`), the **multiplicity** `m = T / T₀` is a positive
integer (`Flow.ClosedOrbit.multiplicity`), and the stabilizer of `u` for the translation action of
the circle `ℝ / T ℤ` is the cyclic group of order `m` (`Flow.ClosedOrbit.zmodEquivReparamSubgroup`).
The *simple* closed formal flow line underlying `u` is `u` with the period `T₀`, and `u` with the
period `T` is its `m`-fold cover.

* **Torus classes of covers.** The loop of seamed paths traced over the period `T` runs `m` times
  around the loop traced over `T₀`, so its torus class is `m` times the class `A₀` of the simple
  flow line: `A = m A₀` (`TauCeti.Floer.torusClassHom_eq_multiplicity_smul`). Only continuity and
  the seam relation are used. This is the class relation behind the weights `1 / m` of the covers
  in the zeta function of closed formal flow lines: an `m`-fold cover of a simple flow line of
  class `A₀` contributes to the coefficient of `e^(m A₀)`.
* **Energy of covers.** For a nonstationary periodic Floer cylinder with positive energy density,
  the simple flow line has negative period character, `N_X(A₀) > 0`
  (`TauCeti.Floer.periodCharacter_torusClassHom_minimalPeriod_neg`), and the energy over the
  period `T` is `m N_X(A₀)` (`TauCeti.Floer.setIntegral_apply_apply_self_eq_multiplicity_smul`).
* **The period as a parameter.** Rescaling `v (r, t) = u (T r, t)` puts every closed formal flow
  line on the fixed torus `ℝ / ℤ × ℝ / ℤ`, where the period becomes a coefficient of the equation:
  `v` solves `∂_r v + T J (∂_t v - X_t(v)) = 0`
  (`TauCeti.Floer.mfderiv_rescale_add_smul_eq_zero`). The section is affine in `T`, with
  derivative `J (∂_t v - X_t(v))`; at a solution with `T ≠ 0` this is `-T⁻¹ ∂_r v`, the
  infinitesimal translation.

## Main results

* `TauCeti.Floer.torusClassHom_eq_multiplicity_smul`: the torus class of a closed seamed loop is
  its multiplicity times the class of the underlying simple loop.
* `TauCeti.Floer.periodCharacter_torusClassHom_minimalPeriod_neg`: the simple closed formal flow
  line underlying a nonstationary periodic Floer cylinder has positive energy.
* `TauCeti.Floer.setIntegral_apply_apply_self_eq_multiplicity_smul`: the energy of an `m`-fold
  cover is `m` times the energy of the simple flow line.
* `TauCeti.Floer.mfderiv_rescale_add_smul_eq_zero`: the rescaled Floer equation on the fixed torus.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, §7.6 (the weights `1 / m` of multiply covered closed orbits in the zeta function).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §§3–4 (closed formal flow lines of a
  symplectomorphism perturbed by a symplectic vector field, on tori of variable period).
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.Floer

/-! ### Torus classes of covers -/

section TorusClass

variable {F : Type} [TopologicalSpace F] [T1Space F] {φ : F ≃ₜ F} {γ : SeamedPath φ}
  {u : C(ℝ × ℝ, F)} {T : ℝ}

/-- **The torus class of a multiply covered closed seamed loop.** Let `u : ℝ × ℝ → F` be continuous
with the seam relation `u (s, t + 1) = φ (u (s, t))`, periodic in `s` with period `T > 0`, and
depending on `s`, with minimal period `T₀` in `s` and multiplicity `m = T / T₀`. Let `p` be the loop
of seamed paths `u (T s, ·)` and `p₀` the loop `u (T₀ s, ·)` of the underlying simple loop, both at
`γ`. Then the torus class of `p` is `m` times that of `p₀`. -/
theorem torusClassHom_eq_multiplicity_smul (hseam : ∀ s t, u (s, t + 1) = φ (u (s, t)))
    (hT : 0 < T) (hper : ∀ s t, u (s + T, t) = u (s, t)) (hne : ∃ s t, u (s, t) ≠ u (0, t))
    {p p₀ : Ω^ (Fin 1) (SeamedPath φ) γ}
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (T * s, t))
    (hp₀ : ∀ s t : unitInterval, (p₀ fun _ ↦ s).val t =
      u ((translationFlow ((1, 0) : ℝ × ℝ)).minimalPeriod u * s, t)) :
    SeamedPath.torusClassHom φ γ (Additive.ofMul ⟦p⟧) =
      ((Flow.ClosedOrbit.mk (u.translationTrajectory hT hper hne)).multiplicity : ℤ) •
        SeamedPath.torusClassHom φ γ (Additive.ofMul ⟦p₀⟧) := by
  refine SeamedPath.torusClassHom_ofMul_mk_eq_zsmul_of_apply_add φ u.continuous hseam
    apply_add_minimalPeriod_translationFlow_fst _ hp₀ fun s t ↦ ?_
  rw [hp]
  congr 2
  have hm := (u.translationTrajectory hT hper hne).multiplicity_mul_minimalPeriod
  rw [ContinuousMap.point_translationTrajectory, ContinuousMap.period_translationTrajectory] at hm
  push_cast at hm ⊢
  linear_combination (-(s : ℝ)) * hm

end TorusClass

/-! ### Energy of covers -/

section Energy

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M] [I.Boundaryless]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
  (hσc : σ.IsClosed) {γ : SeamedPath φ.toHomeomorph.symm}
  {X : ℝ → (x : M) → TangentSpace I x} {u : C(ℝ × ℝ, M)} {T : ℝ}
  {p p₀ : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ}

include hσ hσc

/-- **The simple flow line underlying a nonstationary periodic Floer cylinder has positive
energy.** Under the hypotheses of `TauCeti.Floer.periodCharacter_torusClassHom_neg_of_apply_ne`
for a period `T > 0`, the loop `p₀` of seamed paths traced over the minimal period `T₀` of `u` in
`s` has negative period character: the energy `N_X(A₀)` of the simple closed formal flow line is
positive. -/
theorem periodCharacter_torusClassHom_minimalPeriod_neg
    (hX : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (RoughForm.interior (X q.1) σ.val q.2)) (t, x))
    (hXc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (RoughForm.interior (X t) σ.val) = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.toHomeomorph.symm (u (s, t))) (hT : 0 < T)
    (hper : ∀ s t, u (s + T, t) = u (s, t))
    (hp₀ : ∀ s t : unitInterval, (p₀ fun _ ↦ s).val t =
      u ((translationFlow ((1, 0) : ℝ × ℝ)).minimalPeriod u * s, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (0, 0) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hpos : ∀ z ∈ Icc (0, 0) (T, 1), ∀ v : TangentSpace I (u z), v ≠ 0 →
      0 < σ.val (u z) ![J z v, v])
    (hne : ∃ s t, u (s, t) ≠ u (0, t)) :
    SmoothMappingTorus.periodCharacter hσ hσc
        (RoughForm.parametricIntegral (volume.restrict (Icc 0 1))
          fun t ↦ RoughForm.interior (X t) σ.val)
        (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p₀⟧)) < 0 := by
  let γ₁ := u.translationTrajectory hT hper hne
  have hT₀ : 0 < (translationFlow ((1, 0) : ℝ × ℝ)).minimalPeriod u := by
    simpa [γ₁] using γ₁.minimalPeriod_pos
  -- The box `[0, T₀] × [0, 1]` lies in the box `[0, T] × [0, 1]`, since `T₀ ≤ T`.
  have hsub : Icc ((0 : ℝ), (0 : ℝ)) ((translationFlow ((1, 0) : ℝ × ℝ)).minimalPeriod u, 1) ⊆
      Icc (0, 0) (T, 1) :=
    Icc_subset_Icc le_rfl (Prod.mk_le_mk.2 ⟨by
      simpa [γ₁] using (Flow.ClosedOrbit.mk γ₁).minimalPeriod_le_period, le_rfl⟩)
  exact periodCharacter_torusClassHom_neg_of_apply_ne hσ hσc hX hXc hu hseam hT₀
    apply_add_minimalPeriod_translationFlow_fst hp₀ J (fun z hz ↦ hJ z (hsub hz))
    (fun z hz ↦ hpos z (hsub hz)) hne

/-- **The energy of a multiply covered closed formal flow line.** Under the hypotheses of
`TauCeti.Floer.setIntegral_apply_apply_self_eq_neg_periodCharacter` for a period `T > 0`, if `u`
depends on `s`, with multiplicity `m` and minimal period `T₀` in `s`, then the energy over the
period `T` is `m` times the energy `N_X(A₀) = -P_X(A₀)` of the simple flow line, the period
character of the torus class of the loop `p₀` traced over `T₀`. -/
theorem setIntegral_apply_apply_self_eq_multiplicity_smul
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
    (hp₀ : ∀ s t : unitInterval, (p₀ fun _ ↦ s).val t =
      u ((translationFlow ((1, 0) : ℝ × ℝ)).minimalPeriod u * s, t))
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (0, 0) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0)
    (hne : ∃ s t, u (s, t) ≠ u (0, t)) :
    ∫ z in Icc (0, 0) (T, 1), σ.val (u z) ![J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0)] =
      ((Flow.ClosedOrbit.mk (u.translationTrajectory hT hper hne)).multiplicity : ℤ) •
        -SmoothMappingTorus.periodCharacter hσ hσc
          (RoughForm.parametricIntegral (volume.restrict (Icc 0 1))
            fun t ↦ RoughForm.interior (X t) σ.val)
          (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p₀⟧)) := by
  rw [setIntegral_apply_apply_self_eq_neg_periodCharacter hσ hσc hX hXc hu hseam hT.le hper hp J
    hJ, torusClassHom_eq_multiplicity_smul hseam hT hper hne hp hp₀, map_zsmul, smul_neg]

end Energy

/-! ### The period as a parameter -/

section Rescaling

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X : ℝ → (x : M) → TangentSpace I x} {u : ℝ × ℝ → M} {T : ℝ}

/-- **The Floer equation on the fixed torus.** If `u` solves the Floer equation
`∂_s u + J (∂_t u - X_t(u)) = 0` on `[0, T] × [0, 1]` for some `T ≥ 0`, then its rescaling
`v (r, t) = u (T r, t)` solves `∂_r v + T J (∂_t v - X_t(v)) = 0` on `[0, 1] × [0, 1]`, with the
almost complex structure `J (T r, t)`. In this form the period `T` of a closed formal flow line is
a parameter of the equation on the fixed torus `ℝ / ℤ × ℝ / ℤ`. -/
theorem mfderiv_rescale_add_smul_eq_zero (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) (hT : 0 ≤ T)
    (J : (z : ℝ × ℝ) → AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc (0, 0) (T, 1), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) - X z.2 (u z)) = 0) :
    ∀ z ∈ Icc ((0 : ℝ), (0 : ℝ)) (1, 1),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w : ℝ × ℝ ↦ u (T * w.1, w.2)) z (1, 0) +
        T • J (T * z.1, z.2) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w : ℝ × ℝ ↦ u (T * w.1, w.2)) z (0, 1) -
          X z.2 (u (T * z.1, z.2))) = 0 := by
  intro z hz
  -- The rescaling is the linear map `L (r, t) = (T r, t)`, its own derivative.
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (T • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hv : (fun w : ℝ × ℝ ↦ u (T * w.1, w.2)) = u ∘ L := (rfl)
  -- By the chain rule, `∂_r v = T ∂_s u` and `∂_t v = ∂_t u` at `(T r, t)`.
  have hd (a : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w : ℝ × ℝ ↦ u (T * w.1, w.2)) z a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (L z) (L a) := by
    rw [hv, mfderiv_comp z (hu (L z)) L.mdifferentiableAt, L.mfderiv_eq]
    rfl
  have hL₁ : L (1, 0) = T • ((1, 0) : ℝ × ℝ) := by ext <;> simp [L]
  have hL₂ : L (0, 1) = ((0, 1) : ℝ × ℝ) := by ext <;> simp [L]
  -- The tangent spaces of the plane are `ℝ × ℝ` itself, so the derivatives at `L z` apply to
  -- `L (1, 0)` and `L (0, 1)` as vectors of `ℝ × ℝ`.
  have h₁ : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w : ℝ × ℝ ↦ u (T * w.1, w.2)) z (1, 0) =
      T • mfderiv 𝓘(ℝ, ℝ × ℝ) I u (L z) (1, 0) :=
    (hd _).trans ((congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (L z)) hL₁).trans (map_smul _ _ _))
  have h₂ : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun w : ℝ × ℝ ↦ u (T * w.1, w.2)) z (0, 1) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (L z) (0, 1) :=
    (hd _).trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (L z)) hL₂)
  have hmem : L z ∈ Icc ((0 : ℝ), (0 : ℝ)) (T, 1) :=
    ⟨⟨mul_nonneg hT hz.1.1, hz.1.2⟩, ⟨mul_le_of_le_one_right hT hz.2.1, hz.2.2⟩⟩
  rw [h₁, h₂]
  -- `L z = (T r, t)`, so this is `T` times the Floer equation of `u` at `L z`.
  exact (smul_add T _ _).symm.trans
    ((congrArg (T • ·) (hJ (L z) hmem)).trans (smul_zero (A := E) T))

end Rescaling

end TauCeti.Floer
