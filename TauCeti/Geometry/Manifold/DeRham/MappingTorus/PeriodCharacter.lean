/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.FiberPeriod
public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.FluxTransgression
public import TauCeti.Geometry.Manifold.DifferentialForm.ParametricIntegral

/-!
# The period character of loops of seamed paths

Let `φ` be a diffeomorphism of a manifold `M` preserving a closed two-form `σ`, for instance a
symplectomorphism and its symplectic form, and let `θ` be a closed one-form on `M`. In the Floer
theory of `f = φ⁻¹` perturbed by a symplectic vector field `X_t`, the space of `f`-seamed paths
`γ`, with `γ 1 = f (γ 0)`, carries the closed action one-form

`Y_X(γ)(ξ) = -∫₀¹ σ(∂_t γ, ξ) dt + ∫₀¹ θ_(X,t)(ξ) dt`, with `θ_(X,t) = ι_(X_t) σ`.

A loop `s ↦ γ_s` of seamed paths sweeps out a torus `(t, s) ↦ [γ_s(t), t]` in the mapping torus,
oriented by `dt ∧ ds`, with class `A` in its second homology (`TauCeti.SeamedPath.torusClassHom`).
The **period character** of `θ` (`TauCeti.SmoothMappingTorus.periodCharacter`) is the
homomorphism of this second homology

`P(A) = -⟨[σ^f], A⟩ + ⟨[θ], ∂f A⟩`,

the flux transgression of `θ`, its period on the loop of start points
(`TauCeti.MappingTorus.fluxTransgression`), minus the area transgression of `σ`, the period of the
closed fiber form `σ^f` (`TauCeti.SmoothMappingTorus.areaTransgression`). For `θ` the time average
`θ_X = ∫₀¹ θ_(X,t) dt` it is the period character `P_X` of `Y_X`, and `N_X = -P_X` is the character
of the Novikov ring of the Floer–Novikov complex of `f`.

The period character is computed from the swept integral of the action one-form. Let `s ↦ γ_s` be
traced by a smooth map `u : ℝ × ℝ → M`, `γ_s(t) = u (s, t)`. Then the integral of `Y_X` along the
loop, `∫₀¹ Y_X(γ_s)(∂_s γ_s) ds`, is

`-∫₀¹ ∫₀¹ σ(∂_t u, ∂_s u) dt ds + ∫₀¹ ∫₀¹ θ_(X,t)(∂_s u) ds dt`,

and the first term is the integral `∫_u σ` of `σ` over `u` in the orientation `ds ∧ dt` of
`TauCeti.rectangleIntegral`. If the periods of `θ` on `H₁(M; ℤ)` are the time averages of the
periods of the `θ_(X,t)`, this swept integral is `P(A)`
(`TauCeti.SmoothMappingTorus.periodCharacter_torusClassHom_of_timeAverage`). On a boundaryless
manifold, the time average `θ_X = ∫₀¹ θ_(X,t) dt` (`TauCeti.RoughForm.parametricIntegral` for the
Lebesgue measure on `[0, 1]`) of a family of closed one-forms that is jointly `C¹` in the time and
the point is a closed `C¹` form whose line integrals are the time averages of those of the
`θ_(X,t)`, and its period character is this swept integral
(`TauCeti.SmoothMappingTorus.periodCharacter_parametricIntegral_torusClassHom`). For an autonomous
one-form the second term is the line integral of `θ` along any of the loops `s ↦ u (s, t)`, which
are freely homotopic to each other (`TauCeti.SmoothMappingTorus.periodCharacter_torusClassHom`).
In particular a loop of constant seamed paths `γ_s ≡ x_s` has period character the flux `∮ θ` of
`θ` along the circle `s ↦ x_s`, which vanishes for `θ = 0`
(`TauCeti.SmoothMappingTorus.periodCharacter_torusClassHom_of_const`).

## Main definitions

* `TauCeti.SmoothMappingTorus.periodCharacter hσ hσc θ`: the period character
  `A ↦ -⟨[σ^f], A⟩ + ⟨[θ], ∂f A⟩` on the second homology of the mapping torus of `φ⁻¹`.

## Main results

* `TauCeti.SmoothMappingTorus.periodCharacter_singularHomologyMap_sectionFamily`,
  `TauCeti.SmoothMappingTorus.periodCharacter_torusClassHom`: the period character of the torus
  swept out by a smooth loop of seamed paths is `∫_u σ` plus the line integral of `θ` along one of
  its loops.
* `TauCeti.SmoothMappingTorus.periodCharacter_torusClassHom_of_timeAverage`:
  with time-dependent forms `θ_t` whose periods average to those of `θ`, it is the swept integral
  of the action one-form.
* `TauCeti.SmoothMappingTorus.periodCharacter_parametricIntegral_torusClassHom`: the period
  character of the time average of a jointly `C¹` family of closed one-forms is the swept integral
  of the action one-form.
* `TauCeti.SmoothMappingTorus.periodCharacter_torusClassHom_of_const`: a loop of constant seamed
  paths has period character the flux of `θ` around the circle it traces.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1, on the closed action one-form of a
  symplectomorphism perturbed by a symplectic vector field and its period character.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 10.2, on flux.
-/

public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}

variable (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (hσc : σ.IsClosed)

/-- **The period character of loops of seamed paths**: for a closed two-form `σ` preserved by `φ`
and a one-form `θ` on `M`, the homomorphism `A ↦ -⟨[σ^f], A⟩ + ⟨[θ], ∂f A⟩` on the second homology
of the topological mapping torus of `φ⁻¹`, the negative of the area transgression of `σ` plus the
flux transgression of `θ`. On the torus class of a loop of `φ⁻¹`-seamed paths it is the integral
of the closed action one-form `-∫₀¹ σ(∂_t γ, ·) dt + θ` along the loop
(`TauCeti.SmoothMappingTorus.periodCharacter_torusClassHom`); it is meaningful for closed `C¹`
forms `θ`. -/
def periodCharacter (θ : RoughForm I M ℝ 1) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (MappingTorus φ.toHomeomorph.symm)) →+ ℝ :=
  -areaTransgression hσ hσc + MappingTorus.fluxTransgression φ.toHomeomorph.symm θ

/-- The period character is the flux transgression minus the area transgression. -/
theorem periodCharacter_apply (θ : RoughForm I M ℝ 1)
    (A : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (MappingTorus φ.toHomeomorph.symm))) :
    periodCharacter hσ hσc θ A =
      -areaTransgression hσ hσc A + MappingTorus.fluxTransgression φ.toHomeomorph.symm θ A :=
  (rfl)

/-- Without a one-form, the period character is the negative of the area transgression. -/
@[simp]
theorem periodCharacter_zero :
    periodCharacter hσ hσc (0 : RoughForm I M ℝ 1) = -areaTransgression hσ hσc := by
  rw [periodCharacter, MappingTorus.fluxTransgression_zero, add_zero]

/-- The period character of `θ + ψ` adds the flux transgression of `ψ` to that of `θ`, for closed
`C¹` one-forms `θ` and `ψ`. -/
theorem periodCharacter_add {θ ψ : RoughForm I M ℝ 1} (hθ : IsSmoothForm I 1 θ)
    (hθc : mextDeriv θ = 0) (hψ : IsSmoothForm I 1 ψ) (hψc : mextDeriv ψ = 0) :
    periodCharacter hσ hσc (θ + ψ) =
      periodCharacter hσ hσc θ + MappingTorus.fluxTransgression φ.toHomeomorph.symm ψ := by
  rw [periodCharacter, periodCharacter, MappingTorus.fluxTransgression_add _ hθ hθc hψ hψc,
    add_assoc]

/-- The period character only depends on the de Rham class of the one-form: adding an exact form
does not change it. -/
theorem periodCharacter_add_mextDeriv {θ : RoughForm I M ℝ 1} {g : RoughForm I M ℝ 0}
    (hθ : IsSmoothForm I 1 θ) (hθc : mextDeriv θ = 0) (hg : IsSmoothForm I 2 g) :
    periodCharacter hσ hσc (θ + mextDeriv g) = periodCharacter hσ hσc θ := by
  rw [periodCharacter_add hσ hσc hθ hθc (isSmoothForm_mextDeriv hg (by norm_num))
    (mextDeriv_mextDeriv g ((isSmoothBundleForm_def 2 g).mpr hg.contMDiff)),
    MappingTorus.fluxTransgression_mextDeriv _ hg, add_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
/-- The loops `s ↦ u (s, t)` of a smooth map `u : ℝ × ℝ → M` are `C¹`. -/
private theorem contMDiff_apply_mk_const {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I 1 fun s ↦ u (s, t) :=
  (hu.comp (contDiff_id.prodMk contDiff_const).contMDiff).of_le (by simp)

/-- **The period character of a smooth loop of seamed paths.** Let `u : ℝ × ℝ → M` be smooth with
`u (s, t + 1) = φ⁻¹ (u (s, t))`, let `ℓ` be a circle of `φ⁻¹`-seamed paths with `ℓ [s] = u (s, ·)`
on `[0, 1]`, and let `θ` be a closed `C¹` one-form. The period character of the torus swept out by
`ℓ` is `∫_u σ = ∫₀¹ ∫₀¹ σ(∂_s u, ∂_t u) dt ds` plus the line integral of `θ` along the loop
`s ↦ u (s, t)`, for any time `t ∈ [0, 1]`. -/
theorem periodCharacter_singularHomologyMap_sectionFamily {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hseam : ∀ s t, u (s, t + 1) = φ.symm (u (s, t)))
    (ℓ : C(UnitAddCircle, SeamedPath φ.toHomeomorph.symm))
    (hℓ : ∀ (s : ℝ) (t : unitInterval), (ℓ s).val t = u (s, t))
    {θ : RoughForm I M ℝ 1} (hθ : IsSmoothForm I 1 θ) (hθc : mextDeriv θ = 0)
    (t : unitInterval) :
    periodCharacter hσ hσc θ (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ ℓ).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) =
      rectangleIntegral σ.val u (0, 0) (1, 1) + pathIntegral θ (fun s ↦ u (s, t)) 0 1 := by
  -- `rw [periodCharacter_apply]` fails here: the class is stated in the homology of the singular
  -- chains, which is the domain of `periodCharacter` only up to unfolding
  -- `singularHomologyFunctor`.
  refine (periodCharacter_apply hσ hσc θ _).trans ?_
  rw [areaTransgression_singularHomologyMap_sectionFamily hσ hσc hu hseam ℓ hℓ, neg_neg,
    MappingTorus.fluxTransgression_singularHomologyMap_sectionFamily _ hθ hθc ℓ t
      (contMDiff_apply_mk_const hu t)
      fun s ↦ hℓ s t]

/-- **The period character of the torus class of a smooth loop of seamed paths.** Let `p` be a
loop of `φ⁻¹`-seamed paths traced by a smooth map `u : ℝ × ℝ → M`, so that `p s = u (s, ·)` on
`[0, 1]`, with `u` periodic in `s` and `u (s, t + 1) = φ⁻¹ (u (s, t))`, and let `θ` be a closed
`C¹` one-form. The period character of the torus class of `p` is
`∫_u σ = ∫₀¹ ∫₀¹ σ(∂_s u, ∂_t u) dt ds` plus the line integral of `θ` along the loop
`s ↦ u (s, t)`, for any time `t ∈ [0, 1]`: the integral along `p` of the closed action one-form
`γ ↦ -∫₀¹ σ(∂_t γ, ·) dt + θ`. -/
theorem periodCharacter_torusClassHom {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hseam : ∀ s t, u (s, t + 1) = φ.symm (u (s, t))) (hper : ∀ s t, u (s + 1, t) = u (s, t))
    {γ : SeamedPath φ.toHomeomorph.symm} (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (s, t))
    {θ : RoughForm I M ℝ 1} (hθ : IsSmoothForm I 1 θ) (hθc : mextDeriv θ = 0)
    (t : unitInterval) :
    periodCharacter hσ hσc θ (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) =
      rectangleIntegral σ.val u (0, 0) (1, 1) + pathIntegral θ (fun s ↦ u (s, t)) 0 1 := by
  obtain ⟨ℓ, hℓ⟩ := GenLoop.exists_unitAddCircle_apply_eq p
  rw [periodCharacter_apply, areaTransgression_torusClassHom hσ hσc hu hseam hper p hp, neg_neg,
    MappingTorus.fluxTransgression_torusClassHom _ hθ hθc p ℓ hℓ t
      (contMDiff_apply_mk_const hu t)
      fun s ↦ (congrArg (fun γ : SeamedPath _ ↦ γ.val t) (hℓ s)).trans (hp s t)]

/-- **The period character is the swept integral of the action one-form.** Let `θ_t` be a family
of closed `C¹` one-forms, `t ∈ [0, 1]`, and `θ` a one-form whose periods on `H₁(M; ℤ)` are the
time averages of the periods of the `θ_t`, as those of `∫₀¹ θ_t dt` are for a family regular
enough to integrate under the periods. Let `p` be a loop of
`φ⁻¹`-seamed paths traced by a smooth map `u : ℝ × ℝ → M`, so that `p s = u (s, ·)` on `[0, 1]`,
with `u` periodic in `s` and `u (s, t + 1) = φ⁻¹ (u (s, t))`. Then the period character of `θ` on
the torus class of `p` is

`∫_u σ + ∫₀¹ ∫₀¹ θ_t(∂_s u(s, t)) ds dt`,

the integral along `p` of the closed action one-form `γ ↦ -∫₀¹ σ(∂_t γ, ·) dt + ∫₀¹ θ_t(·) dt`,
where `∫_u σ = ∫₀¹ ∫₀¹ σ(∂_s u, ∂_t u) dt ds = -∫₀¹ ∫₀¹ σ(∂_t u, ∂_s u) dt ds`. -/
theorem periodCharacter_torusClassHom_of_timeAverage {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hseam : ∀ s t, u (s, t + 1) = φ.symm (u (s, t)))
    (hper : ∀ s t, u (s + 1, t) = u (s, t))
    {γ : SeamedPath φ.toHomeomorph.symm} (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (s, t))
    {θ : RoughForm I M ℝ 1} {θt : ℝ → RoughForm I M ℝ 1}
    (hθt : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothForm I 1 (θt t))
    (hθtc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (θt t) = 0)
    (hθ : ∀ c, homologyPeriodHom θ c = ∫ t in (0 : ℝ)..1, homologyPeriodHom (θt t) c) :
    periodCharacter hσ hσc θ (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) =
      rectangleIntegral σ.val u (0, 0) (1, 1) +
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          θt t (u (s, t)) fun _ ↦ Manifold.curveVelocity I (fun s ↦ u (s, t)) s := by
  obtain ⟨ℓ, hℓ⟩ := GenLoop.exists_unitAddCircle_apply_eq p
  rw [periodCharacter_apply, areaTransgression_torusClassHom hσ hσc hu hseam hper p hp, neg_neg,
    ← MappingTorus.intervalIntegral_fluxTransgression_torusClassHom _ hθt hθtc p ℓ hℓ
      (fun t ↦ contMDiff_apply_mk_const hu t)
      fun s t ↦ (congrArg (fun γ : SeamedPath _ ↦ γ.val t) (hℓ s)).trans (hp s t)]
  simp only [MappingTorus.fluxTransgression_apply, hθ]

/-- **The period character of the time average is the swept integral of the action one-form.**
On a boundaryless manifold, let `θ_t` be a family of closed one-forms, `t ∈ [0, 1]`, jointly `C¹` in
the time and the point, for instance the forms `θ_(X,t) = ι_(X_t) σ` of a smooth time-dependent
symplectic vector field. Their time average `θ_X = ∫₀¹ θ_t dt`
(`TauCeti.RoughForm.parametricIntegral` for the Lebesgue measure on `[0, 1]`) is a closed `C¹`
one-form, and its period character on the torus class of a loop `p` of `φ⁻¹`-seamed paths traced by
a smooth map `u : ℝ × ℝ → M`, periodic in `s` with `u (s, t + 1) = φ⁻¹ (u (s, t))`, is

`∫_u σ + ∫₀¹ ∫₀¹ θ_t(∂_s u(s, t)) ds dt`,

the integral along `p` of the closed action one-form `γ ↦ -∫₀¹ σ(∂_t γ, ·) dt + ∫₀¹ θ_t(·) dt`. -/
theorem periodCharacter_parametricIntegral_torusClassHom [I.Boundaryless] {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hseam : ∀ s t, u (s, t + 1) = φ.symm (u (s, t)))
    (hper : ∀ s t, u (s + 1, t) = u (s, t))
    {γ : SeamedPath φ.toHomeomorph.symm} (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = u (s, t))
    {θt : ℝ → RoughForm I M ℝ 1}
    (hθt : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun q : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) q.2
          (θt q.1 q.2)) (t, x))
    (hθtc : ∀ t ∈ Icc (0 : ℝ) 1, mextDeriv (θt t) = 0) :
    periodCharacter hσ hσc
        (RoughForm.parametricIntegral (MeasureTheory.volume.restrict (Icc 0 1)) θt)
        (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) =
      rectangleIntegral σ.val u (0, 0) (1, 1) +
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          θt t (u (s, t)) fun _ ↦ Manifold.curveVelocity I (fun s ↦ u (s, t)) s := by
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hμK : MeasureTheory.volume (Icc (0 : ℝ) 1) ≠ ⊤ := by simp
  -- Each `θ_t` is a closed `C¹` form, and so is their time average.
  have hθt' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IsSmoothForm I 1 (θt t) :=
    (isSmoothForm_def _ _).mpr fun x ↦
      (hθt x t ht).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hθ : IsSmoothForm I 1 (RoughForm.parametricIntegral
      (MeasureTheory.volume.restrict (Icc 0 1)) θt) :=
    RoughForm.isSmoothForm_parametricIntegral (n := 1) hK hμK hθt
  have hθc := RoughForm.mextDeriv_parametricIntegral_eq_zero hK hμK hθt hθtc
  -- The loop at time `t` of `u`, along which the flux is computed.
  have hloop (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I 1 fun s ↦ u (s, t) :=
    (hu.comp (contDiff_id.prodMk contDiff_const).contMDiff).of_le (by simp)
  -- For a closed `θ_t`, the line integral along the loop at time `0` is the one at time `t`.
  have hshift (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      pathIntegral (θt t) (fun s ↦ u (s, 0)) 0 1 = pathIntegral (θt t) (fun s ↦ u (s, t)) 0 1 := by
    have h₀ := periodCharacter_torusClassHom hσ hσc hu hseam hper p hp (hθt' t ht) (hθtc t ht) 0
    have h₁ := periodCharacter_torusClassHom hσ hσc hu hseam hper p hp (hθt' t ht) (hθtc t ht)
      ⟨t, ht⟩
    exact add_left_cancel (h₀.symm.trans h₁)
  rw [periodCharacter_torusClassHom hσ hσc hu hseam hper p hp hθ hθc 0, Set.Icc.coe_zero,
    RoughForm.pathIntegral_parametricIntegral hK hμK
      (fun x t ht ↦ (hθt x t ht).of_le (by norm_num)) (hloop 0),
    MeasureTheory.setIntegral_congr_fun measurableSet_Icc hshift,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [pathIntegral_def]

/-- **A loop of constant seamed paths has period character the flux around the circle it
traces.** If each path of a loop `p` of `φ⁻¹`-seamed paths is constant, at a smooth `1`-periodic
family `x s`, the torus it sweeps out lies over the circle `s ↦ x s` of fixed points of `φ`. Its
area transgression vanishes, and its period character is the line integral of the closed `C¹`
one-form `θ` around that circle. -/
theorem periodCharacter_torusClassHom_of_const {x : ℝ → M} (hx : ContMDiff 𝓘(ℝ) I ∞ x)
    (hper : ∀ s, x (s + 1) = x s)
    {γ : SeamedPath φ.toHomeomorph.symm} (p : Ω^ (Fin 1) (SeamedPath φ.toHomeomorph.symm) γ)
    (hp : ∀ s t : unitInterval, (p fun _ ↦ s).val t = x s)
    {θ : RoughForm I M ℝ 1} (hθ : IsSmoothForm I 1 θ) (hθc : mextDeriv θ = 0) :
    periodCharacter hσ hσc θ (SeamedPath.torusClassHom _ γ (Additive.ofMul ⟦p⟧)) =
      pathIntegral θ x 0 1 := by
  obtain ⟨ℓ, hℓ⟩ := GenLoop.exists_unitAddCircle_apply_eq p
  rw [periodCharacter_apply, areaTransgression_torusClassHom_eq_zero_of_const hσ hσc hx hper p hp,
    neg_zero, zero_add,
    MappingTorus.fluxTransgression_torusClassHom _ hθ hθc p ℓ hℓ 0 (hx.of_le (by simp))
      fun s ↦ (congrArg (fun γ : SeamedPath _ ↦ γ.val 0) (hℓ s)).trans (hp s 0)]

end TauCeti.SmoothMappingTorus
