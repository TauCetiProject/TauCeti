/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Acoustical
public import TauCeti.Geometry.Manifold.Lorentzian.Pullback
public import TauCeti.Geometry.Manifold.Lorentzian.Static

/-!
# Acoustical metrics of a fluid at rest

For velocity `v = 0` and a sound speed `L : N → ℝ` that does not depend on time, the acoustical
metric `-L² dt² + h` over a Riemannian metric `h` on `N` is static: on an open subset `U` of `ℝ × N`
it is the restriction of `TauCeti.Manifold.staticMetric`, with the sound speed as lapse. The
material field is then `∂_t`, so the two spacetimes have the same time orientation.

## Main results

* `Bundle.ContMDiffRiemannianMetric.acousticalMetric_zero_eq_restrictOpenTangentSpace_staticMetric`:
  the acoustical metric of a fluid at rest is the restricted static metric.
* `Bundle.ContMDiffRiemannianMetric.acousticalMaterialField_zero_apply`: its material field is the
  restriction of `∂_t`.
* `Bundle.ContMDiffRiemannianMetric.isFutureCausal_acousticalTimeOrientation_zero_iff`: its time
  orientation has the same future-directed causal vectors as the restriction of `[∂_t]`.

## References

* M. Visser, *Acoustic black holes: horizons, ergospheres and Hawking radiation*, Classical
  Quantum Gravity **15** (1998), 1767–1791, §2.
-/

public section

open Bundle TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

open TauCeti TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {k : ℕ∞ω}
  {U : Opens (ℝ × N)} (h : ContMDiffRiemannianMetric J k F (fun x : N ↦ TangentSpace J x))
  {L : N → ℝ} (hL : ContMDiff J 𝓘(ℝ) k L) (hL₀ : ∀ y, L y ≠ 0)
  (hc : ContMDiffOn (𝓘(ℝ).prod J) 𝓘(ℝ) k (fun p : ℝ × N ↦ L p.2) U)
  (hv : ContMDiffOn (𝓘(ℝ).prod J) J.tangent k
    (fun p : ℝ × N ↦ TotalSpace.mk' F (E := TangentSpace J) p.2 0) U)
  (hc₀ : ∀ p ∈ U, L p.2 ≠ 0)

/-- **The acoustical metric of a fluid at rest is static.** For velocity `0` and a sound speed `L`
that does not depend on time, the acoustical metric on `U` is the restriction to `U` of the static
metric `-L² dt² + h` with lapse `L`. -/
theorem acousticalMetric_zero_eq_restrictOpenTangentSpace_staticMetric :
    acousticalMetric h (v := fun _ _ ↦ 0) hc hv hc₀ =
      (staticMetric L hL hL₀ h).restrictOpenTangentSpace U :=
  Subtype.ext <| ContMDiffNondegenerateMetric.ext fun p u w ↦ by
    rw [LorentzianMetric.val_apply, LorentzianMetric.val_apply, acousticalMetric_apply,
      LorentzianMetric.restrictOpenTangentSpace_apply, staticMetric_apply]
    simp only [smul_zero, sub_zero, openTangentSpaceTimeProdEquiv_apply,
      tangentSpaceTimeProdEquiv_apply]

/-- The material field of a fluid at rest is the restriction of the field `∂_t` of the static
spacetime. -/
theorem acousticalMaterialField_zero_apply (p : U) :
    acousticalMaterialField h (v := fun _ _ ↦ 0) hc hv hc₀ p =
      (staticTimeField hL hL₀ h).restrict U p := by
  apply (openTangentSpaceTimeProdEquiv p).injective
  rw [openTangentSpaceTimeProdEquiv_acousticalMaterialField]
  -- The two excluded `simp` lemmas identify different tangent spaces, which hides the splittings.
  simpa [openTangentSpaceTimeProdEquiv_apply, LorentzianMetric.TimelikeVectorField.restrict_apply,
    tangentSpaceTimeProdEquiv_apply, staticTimeField_apply, tangentSpaceProdEquiv_prodVectorField,
    -tangentSpaceOpenEquiv_symm_apply, -tangentSpaceProdEquiv_apply]
    using (NormedSpace.fromTangentSpace_apply p.val.1 (1 : ℝ)).symm

/-- **The time orientation of a fluid at rest is that of the static spacetime.** A tangent vector is
future-directed causal for the class of the material field exactly when it is for the restriction of
`[∂_t]`. -/
theorem isFutureCausal_acousticalTimeOrientation_zero_iff {p : U}
    {w : TangentSpace (𝓘(ℝ).prod J) p} :
    (acousticalTimeOrientation h (v := fun _ _ ↦ 0) hc hv hc₀).IsFutureCausal w ↔
      ((staticTimeOrientation hL hL₀ h).restrict U).IsFutureCausal w := by
  rw [acousticalTimeOrientation_eq_mk, staticTimeOrientation_eq_mk,
    LorentzianMetric.TimeOrientation.restrict_mk,
    LorentzianMetric.TimeOrientation.isFutureCausal_mk_iff,
    LorentzianMetric.TimeOrientation.isFutureCausal_mk_iff,
    acousticalMaterialField_zero_apply h hL hL₀,
    acousticalMetric_zero_eq_restrictOpenTangentSpace_staticMetric h hL hL₀]

/-- A tangent vector is future-directed timelike for a fluid at rest exactly when it is for the
restriction of the time orientation `[∂_t]` of the static spacetime. -/
theorem isFutureTimelike_acousticalTimeOrientation_zero_iff {p : U}
    {w : TangentSpace (𝓘(ℝ).prod J) p} :
    (acousticalTimeOrientation h (v := fun _ _ ↦ 0) hc hv hc₀).IsFutureTimelike w ↔
      ((staticTimeOrientation hL hL₀ h).restrict U).IsFutureTimelike w := by
  rw [LorentzianMetric.TimeOrientation.isFutureTimelike_iff,
    LorentzianMetric.TimeOrientation.isFutureTimelike_iff,
    isFutureCausal_acousticalTimeOrientation_zero_iff h hL hL₀,
    acousticalMetric_zero_eq_restrictOpenTangentSpace_staticMetric h hL hL₀]

end Bundle.ContMDiffRiemannianMetric
