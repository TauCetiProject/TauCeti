/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Vertical
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Symplectic.Manifold.Distribution.Chern
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Horizontal
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The vertical symplectic bundles of a symplectic suspension

Let `φ` be a diffeomorphism of a locally compact Hausdorff smooth manifold `M` preserving a
two-form `σ`, let `Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its smooth mapping torus, with
projection `p : Y_φ → ℝ / ℤ`, vector field `T = ∂_t` and fiber form `σ_v`, and let
`X_φ = (ℝ / ℤ)_s × Y_φ`, with `ω_v` the pullback of `σ_v` along the projection `X_φ → Y_φ`.

The vertical tangent spaces `V_Y = ker dp` form a smooth distribution of rank `dim M` on `Y_φ`
(`TauCeti.SmoothMappingTorus.isContMDiffDistribution_ker_mfderiv_proj`). This file shows that their
pullback `V_X` to `X_φ` (`TauCeti.SmoothMappingTorus.suspensionVerticalSubspace`), the tangent
vectors with zero circle component and vertical mapping torus component, is the kernel of the
differential of the submersion `(s, y) ↦ (s, p y)` onto the torus `(ℝ / ℤ) × (ℝ / ℤ)`. So `V_X` is
a smooth distribution of rank `dim M` on `X_φ` as well, and the vertical projections along the
horizontal plane `H = span(∂_s, T)` used for pseudoholomorphic curves in `X_φ` are projections onto
the fibres of a smooth vector bundle.

When `σ` is nondegenerate, both vertical bundles are symplectic vector bundles. On `Y_φ` the kernel
of `σ_v` is the line spanned by `T` (`TauCeti.SmoothMappingTorus.ker_bilinFormAt_fiberForm`), which
is complementary to `V_Y`, so `σ_v` is nondegenerate on every fibre of `V_Y`. On `X_φ` the kernel of
`ω_v` is exactly the horizontal plane `H`, which is complementary to `V_X`, so `ω_v` is
nondegenerate on every fibre of `V_X`. This is the symplectic structure against which the
restriction of a block almost complex structure to `V_X` is tamed.

Since the restrictions of a smooth two-form to a smooth distribution form a smooth section of the
bundle of bilinear forms on it (`TauCeti.SmoothTwoForm.contMDiff_restrictFlat`), `V_Y` with `σ_v`
and `V_X` with `ω_v` are smooth symplectic vector bundles. When `M` is σ-compact, each therefore
carries a smooth complex structure compatible with its fibrewise symplectic forms, the polar
normalization for a smooth bundle metric
(`TauCeti.SmoothTwoForm.exists_compatible_restrictSymplecticForm_contMDiff`).
These are constructed on the bundles themselves, with no `φ`-invariant almost complex structure on
`M` and no choice of a path of structures across the seam `t ∼ t + 1`.

The first Chern number of `(V_Y, σ_v)` on a map of the torus into `Y_φ`
(`TauCeti.SmoothMappingTorus.verticalTorusChernNumber`) is the torus clutching number of `V_Y`
for any of these structures, and indeed for every continuous complex structure on `V_Y` tamed by
`σ_v` (`TauCeti.SmoothMappingTorus.torusClutchingNumber_eq_verticalTorusChernNumber`): the
canonical first Chern class `c₁(V_Y)` of the vertical bundle, evaluated on tori, does not depend on
the choice of a compatible structure. On a torus inside a fibre `x ↦ [t, x]` it is the first
Chern number of `(TM, σ)`, the torus clutching number of `TM` for any almost complex structure
tamed by `σ` (`TauCeti.SmoothMappingTorus.verticalTorusChernNumber_comp_mk`).

The sign of the vertical Chern number depends on the convention for tameness. A complex structure
`J` on `V_Y` with `σ_v(J v, v) > 0`, the tameness convention in which a compatible `J` makes
`σ_v(J ·, ·)` a metric, is the opposite `-I` of a structure `I` tamed by `σ_v`, and its torus
clutching number is minus the vertical Chern number
(`TauCeti.SmoothMappingTorus.torusClutchingNumber_eq_neg_verticalTorusChernNumber`):
`c₁(V_Y, J) = -c₁(V_Y, I)`. Equivalently, the vertical Chern number of `-σ` is minus that of `σ`
(`TauCeti.SmoothMappingTorus.verticalTorusChernNumber_neg`).

## Main definitions

* `TauCeti.SmoothMappingTorus.verticalTorusChernNumber`: the first Chern number of `(V_Y, σ_v)` on
  a map of the torus into the mapping torus.

## Main results

* `TauCeti.SmoothMappingTorus.suspensionVerticalSubspace_eq_ker_mfderiv`: `V_X` is the kernel of
  the differential of `(s, y) ↦ (s, p y)`.
* `TauCeti.SmoothMappingTorus.isContMDiffDistribution_suspensionVerticalSubspace`: `V_X` is a
  `C^m` distribution of rank `dim M` for every `m ≤ ∞`.
* `TauCeti.SmoothMappingTorus.eval₂_suspensionForm_of_mem_suspensionVerticalSubspace`: on `V_X`
  the suspension form `Ω = ds ∧ dt + σ_v` is `ω_v`.
* `TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_pos_of_tames`: an `Ω`-tame almost
  complex structure preserving `V_X` is tamed by `ω_v` on `V_X`.
* `TauCeti.SmoothMappingTorus.nondegenerate_restrict_bilinFormAt_fiberForm`: `σ_v` is
  nondegenerate on `V_Y`.
* `TauCeti.SmoothMappingTorus.ker_bilinFormAt_mpullback_snd_fiberForm`: the kernel of `ω_v` is the
  horizontal plane `H`.
* `TauCeti.SmoothMappingTorus.nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm`: `ω_v`
  is nondegenerate on `V_X`.
* `TauCeti.SmoothMappingTorus.exists_compatible_restrictSymplecticForm_fiberForm_contMDiff`:
  `V_Y` carries a smooth complex structure compatible with `σ_v`.
* `exists_compatible_restrictSymplecticForm_mpullback_snd_fiberForm_contMDiff`, in the namespace
  `TauCeti.SmoothMappingTorus`: `V_X` carries a smooth complex structure compatible with `ω_v`.
* `TauCeti.SmoothMappingTorus.torusClutchingNumber_eq_verticalTorusChernNumber`: the first Chern
  number of `(V_Y, σ_v)` on tori is the torus clutching number of every complex structure on `V_Y`
  tamed by `σ_v`.
* `TauCeti.SmoothMappingTorus.verticalTorusChernNumber_eq_zero_of_not_periodic`: it is `0` on a map
  of the square that does not agree on opposite edges.
* `TauCeti.SmoothMappingTorus.verticalTorusChernNumber_eq_of_model`: it does not depend on the
  complex model fibre.
* `TauCeti.SmoothMappingTorus.verticalTorusChernNumber_comp_squareSwap`: it changes sign when the
  two coordinates of the torus are exchanged.
* `TauCeti.SmoothMappingTorus.torusClutchingNumber_eq_neg_verticalTorusChernNumber`: a complex
  structure `J` on `V_Y` with `σ_v(J v, v) > 0` has torus clutching number minus the vertical Chern
  number.
* `TauCeti.SmoothMappingTorus.verticalTorusChernNumber_neg`: the vertical Chern number of `-σ` is
  minus that of `σ`.
* `TauCeti.SmoothMappingTorus.verticalTorusChernNumber_comp_mk`: on a torus in a fibre it is the
  first Chern number of `(TM, σ)`.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (the vertical tangent bundle of a mapping torus
  and the symplectic suspension).
-/

public section

open Manifold Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M]
  (φ : M ≃ₘ⟮I, I⟯ M)

/-! ### The vertical distribution of `X_φ` -/

/-- The vertical space `V_X` of `X_φ = (ℝ / ℤ) × Y_φ` at `q` is the kernel of the differential of
the map `(s, y) ↦ (s, p y)` to the torus `(ℝ / ℤ) × (ℝ / ℤ)`. -/
theorem suspensionVerticalSubspace_eq_ker_mfderiv (q : UnitAddCircle × SmoothMappingTorus φ) :
    suspensionVerticalSubspace φ q =
      (mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod 𝓘(ℝ)) (Prod.map id (proj φ)) q).ker := by
  ext ξ
  obtain ⟨v, rfl⟩ :=
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).symm.surjective ξ
  simp only [mem_suspensionVerticalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Manifold.mfderiv_prodMap_apply mdifferentiableAt_id
      ((contMDiff_proj φ).mdifferentiableAt (by simp)),
    ContinuousLinearEquiv.map_eq_zero_iff, mfderiv_id, ContinuousLinearMap.id_apply,
    Prod.mk_eq_zero]

/-- **The vertical distribution of a symplectic suspension.** The vertical spaces `V_X` of
`X_φ = (ℝ / ℤ) × Y_φ` form a `C^m` distribution of rank `dim M` for every `m ≤ ∞`. -/
theorem isContMDiffDistribution_suspensionVerticalSubspace [FiniteDimensional ℝ E] {m : ℕ∞ω}
    (hm : m + 1 ≤ ∞) :
    IsContMDiffDistribution (𝓘(ℝ).prod (𝓘(ℝ).prod I)) m (finrank ℝ E)
      (suspensionVerticalSubspace φ) := by
  have hid : IsSubmersionOfComplement PUnit.{1} 𝓘(ℝ) 𝓘(ℝ) ∞ (@id UnitAddCircle) :=
    IsSubmersionOfComplement.id
  have h := (hid.prodMap
    (isSubmersionOfComplement_proj φ)).isSubmersion.isContMDiffDistribution_ker_mfderiv hm
  rw [funext (suspensionVerticalSubspace_eq_ker_mfderiv φ)]
  -- The rank is `dim (ℝ × (ℝ × E)) - dim (ℝ × ℝ) = dim E`.
  rwa [finrank_prod, finrank_prod, finrank_prod, finrank_self,
    show 1 + (1 + finrank ℝ E) - (1 + 1) = finrank ℝ E by omega] at h

variable {φ} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}

/-! ### The suspension form on the vertical bundle -/

/-- On the vertical space `V_X`, the suspension form `Ω = ds ∧ dt + σ_v` is the pulled back fiber
form `ω_v`. -/
theorem eval₂_suspensionForm_of_mem_suspensionVerticalSubspace
    {q : UnitAddCircle × SmoothMappingTorus φ} {v w : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}
    (hv : v ∈ suspensionVerticalSubspace φ q) (hw : w ∈ suspensionVerticalSubspace φ q) :
    SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) q v w =
      SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q
        v w := by
  -- Both circle components vanish, so the `ds ∧ dt` term does.
  rw [eval₂_suspensionForm, SmoothForm.eval₂_mpullback_snd, AddCircle.timeForm_apply,
    AddCircle.timeForm_apply, Matrix.cons_val_zero, Matrix.cons_val_zero,
    (mem_suspensionVerticalSubspace_iff.1 hv).1, (mem_suspensionVerticalSubspace_iff.1 hw).1]
  -- The zero of `T_{q.1} (ℝ / ℤ)` is the real number `0`.
  change (0 : ℝ) * _ - (0 : ℝ) * _ + _ = _
  rw [zero_mul, zero_mul, sub_zero, zero_add]

/-- **An `Ω`-tame structure preserving `V_X` is tamed by `ω_v` there.** If the suspension form
`Ω = ds ∧ dt + σ_v` tames an almost complex structure `J` on `X_φ`, then `ω_v(v, J v) > 0` for
every nonzero vertical vector `v` with `J v` vertical. -/
theorem eval₂_mpullback_snd_fiberForm_pos_of_tames
    {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ)}
    (hJ : (suspensionForm φ σ hσ).Tames J) {q : UnitAddCircle × SmoothMappingTorus φ}
    {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hv : v ∈ suspensionVerticalSubspace φ q)
    (hJv : J q v ∈ suspensionVerticalSubspace φ q) (hv₀ : v ≠ 0) :
    0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q
      v (J q v) := by
  rw [← eval₂_suspensionForm_of_mem_suspensionVerticalSubspace hv hJv]
  exact SmoothTwoForm.tames_iff.1 hJ q v hv₀

/-! ### Nondegeneracy on the vertical bundles -/

/-- The fiber form `σ_v` of a nondegenerate two-form `σ` preserved by `φ` is nondegenerate on the
vertical tangent space `ker dp` at every point of the mapping torus. -/
theorem nondegenerate_restrict_bilinFormAt_fiberForm (h : σ.IsNondegenerate)
    (y : SmoothMappingTorus φ) :
    (((fiberForm φ σ hσ).bilinFormAt y).restrict
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker).Nondegenerate :=
  LinearMap.BilinForm.IsRefl.nondegenerate_restrict_of_isCompl_ker
    (SmoothForm.isAlt_bilinFormAt _ y).isRefl
    (ker_bilinFormAt_fiberForm (hσ := hσ) h y ▸
      (isCompl_span_timeVectorField_ker_mfderiv_proj φ y).symm)

/-- For a nondegenerate two-form `σ` preserved by `φ`, the kernel of the pulled back fiber form
`ω_v` at a point of `X_φ = (ℝ / ℤ) × Y_φ` is the horizontal plane `H = span(∂_s, T)`. -/
theorem ker_bilinFormAt_mpullback_snd_fiberForm (h : σ.IsNondegenerate)
    (q : UnitAddCircle × SmoothMappingTorus φ) :
    LinearMap.ker ((SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)).bilinFormAt q) =
      suspensionHorizontalSubspace φ q := by
  rw [SmoothTwoForm.ker_bilinFormAt_mpullback contMDiff_snd _
    (by rw [mfderiv_snd]; exact LinearMap.snd_surjective), ker_bilinFormAt_fiberForm h]
  -- Both sides ask that the mapping torus component of `ξ` lie in `ℝ ∙ T`.
  ext ξ
  rw [mem_suspensionHorizontalSubspace_iff, Submodule.mem_comap, mfderiv_snd,
    Manifold.tangentSpaceProdEquiv_apply]
  -- `TangentSpace (I.prod J) q` is by definition the product of the factor tangent spaces, so
  -- `ContinuousLinearMap.snd` applied to `ξ` unfolds to `ξ.2`. Rewriting with
  -- `ContinuousLinearMap.coe_snd'` fails, as its domain is only definitionally the type of `ξ`.
  rfl

/-- The pulled back fiber form `ω_v` of a nondegenerate two-form `σ` preserved by `φ` is
nondegenerate on the vertical space `V_X` at every point of `X_φ = (ℝ / ℤ) × Y_φ`. -/
theorem nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm (h : σ.IsNondegenerate)
    (q : UnitAddCircle × SmoothMappingTorus φ) :
    (((SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)).bilinFormAt q).restrict
      (suspensionVerticalSubspace φ q)).Nondegenerate :=
  LinearMap.BilinForm.IsRefl.nondegenerate_restrict_of_isCompl_ker
    (SmoothForm.isAlt_bilinFormAt _ q).isRefl
    (ker_bilinFormAt_mpullback_snd_fiberForm h q ▸
      isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q)

/-! ### Compatible complex structures on the vertical bundles -/

/-- **The vertical bundle of a symplectic mapping torus carries a smooth compatible complex
structure.** For a nondegenerate two-form `σ` preserved by `φ`, on a σ-compact manifold modelled on
a finite-dimensional space, the vertical tangent bundle `V_Y = ker dp` of the mapping torus carries
a continuous complex structure, compatible on every fibre with the restriction of the fiber form
`σ_v`, which is a smooth section of the endomorphism bundle of `V_Y`. -/
theorem exists_compatible_restrictSymplecticForm_fiberForm_contMDiff [FiniteDimensional ℝ E]
    [SigmaCompactSpace M] (h : σ.IsNondegenerate) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ∃ J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
        (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker),
      (∀ y, (SmoothTwoForm.restrictSymplecticForm (fiberForm φ σ hσ) y _
        (nondegenerate_restrict_bilinFormAt_fiberForm h y)).Compatible
          (J.almostComplexStructureAt y)) ∧
      ContMDiff (𝓘(ℝ).prod I)
        ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
        (fun y ↦ Bundle.TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
          (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker →L[ℝ]
            (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker) y (J y)) :=
  SmoothTwoForm.exists_compatible_restrictSymplecticForm_contMDiff (fiberForm φ σ hσ)
    (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp))
    (nondegenerate_restrict_bilinFormAt_fiberForm h)

/-- **The vertical bundle of a symplectic suspension carries a smooth compatible complex
structure.** For a nondegenerate two-form `σ` preserved by `φ`, on a σ-compact manifold modelled on
a finite-dimensional space, the vertical bundle `V_X` of `X_φ = (ℝ / ℤ) × Y_φ` carries a continuous
complex structure, compatible on every fibre with the restriction of the pulled back fiber form
`ω_v`, which is a smooth section of the endomorphism bundle of `V_X`. -/
theorem exists_compatible_restrictSymplecticForm_mpullback_snd_fiberForm_contMDiff
    [FiniteDimensional ℝ E] [SigmaCompactSpace M] (h : σ.IsNondegenerate) :
    letI := (isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)).fiberBundle
    letI := (isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp)).vectorBundle
    ∃ J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
        (fun q ↦ suspensionVerticalSubspace φ q),
      (∀ q, (SmoothTwoForm.restrictSymplecticForm
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
        (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm h q)).Compatible
          (J.almostComplexStructureAt q)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
          𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))) ∞
        (fun q ↦ Bundle.TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
          (E := fun q ↦ suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q) q
          (J q)) :=
  SmoothTwoForm.exists_compatible_restrictSymplecticForm_contMDiff
    (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))
    (isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp))
    (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm h)

/-! ### The first Chern number of the vertical bundle on tori -/

section Chern

variable [FiniteDimensional ℝ E] [SigmaCompactSpace M]

/-- **The vertical Chern number of a symplectic mapping torus on a torus.** For a nondegenerate
two-form `σ` preserved by `φ`, the first Chern number of the vertical tangent bundle
`V_Y = ker dp` of the mapping torus, with the fiber form `σ_v`, on a map `u` of the torus into
`Y_φ`, read as a map of the square agreeing on opposite edges. It is the torus clutching number of
`V_Y` for every continuous complex structure on it tamed by `σ_v`, with any complex model fibre
(`TauCeti.SmoothMappingTorus.torusClutchingNumber_eq_verticalTorusChernNumber`). -/
noncomputable def verticalTorusChernNumber (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (h : σ.IsNondegenerate) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]
    (u : C(Fin 2 → unitInterval, SmoothMappingTorus φ)) : ℤ :=
  SmoothTwoForm.restrictTorusChernNumber (fiberForm φ σ hσ)
    (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp))
    (nondegenerate_restrict_bilinFormAt_fiberForm h) G u

/-- The vertical Chern number is the first Chern number of the symplectic distribution
`(V_Y, σ_v)` on tori. -/
theorem verticalTorusChernNumber_def (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (h : σ.IsNondegenerate) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]
    (u : C(Fin 2 → unitInterval, SmoothMappingTorus φ)) :
    verticalTorusChernNumber hσ h G u =
      SmoothTwoForm.restrictTorusChernNumber (fiberForm φ σ hσ)
        (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp))
        (nondegenerate_restrict_bilinFormAt_fiberForm h) G u :=
  (rfl)

/-- The vertical Chern number is `0` on a map of the square that does not agree on opposite
edges. -/
theorem verticalTorusChernNumber_eq_zero_of_not_periodic
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate) (G : Type*)
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]
    {u : C(Fin 2 → unitInterval, SmoothMappingTorus φ)}
    (hu : ¬((∀ t, u ![1, t] = u ![0, t]) ∧ ∀ s, u ![s, 1] = u ![s, 0])) :
    verticalTorusChernNumber hσ h G u = 0 := by
  rw [verticalTorusChernNumber_def]
  exact SmoothTwoForm.restrictTorusChernNumber_eq_zero_of_not_periodic _ _ _ _ hu

/-- **The vertical Chern number is that of every tame structure.** On a map `u` of the square into
the mapping torus, the vertical Chern number is the torus clutching number of `J.Fiber` for every
continuous complex structure `J` on `V_Y = ker dp` tamed by the fiber form on every fibre, with
any complex model fibre `G'`. -/
theorem torusClutchingNumber_eq_verticalTorusChernNumber
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate) (G G' : Type*)
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)] [NormedAddCommGroup G']
    [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G')]
    (u : C(Fin 2 → unitInterval, SmoothMappingTorus φ)) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ∀ J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
        (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker),
      (∀ y, (SmoothTwoForm.restrictSymplecticForm (fiberForm φ σ hσ) y _
        (nondegenerate_restrict_bilinFormAt_fiberForm h y)).Tames (J.almostComplexStructureAt y)) →
        torusClutchingNumber G' J.Fiber u = verticalTorusChernNumber hσ h G u :=
  SmoothTwoForm.torusClutchingNumber_eq_restrictTorusChernNumber (fiberForm φ σ hσ) _
    (nondegenerate_restrict_bilinFormAt_fiberForm h) G G' u

/-- **The vertical Chern number does not depend on the model fibre.** On a map of the square into
the mapping torus, the vertical Chern number is the same for any two complex model fibres `G` and
`G'`. -/
theorem verticalTorusChernNumber_eq_of_model (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (h : σ.IsNondegenerate) (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]
    [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G')]
    (u : C(Fin 2 → unitInterval, SmoothMappingTorus φ)) :
    verticalTorusChernNumber hσ h G' u = verticalTorusChernNumber hσ h G u :=
  SmoothTwoForm.restrictTorusChernNumber_eq_of_model (fiberForm φ σ hσ) _
    (nondegenerate_restrict_bilinFormAt_fiberForm h) G G' u

/-- **Homotopy invariance of the vertical Chern number.** If `H` is a homotopy through maps of the
torus into the mapping torus, its ends `H (0, ·)` and `H (1, ·)` have the same vertical Chern
number. -/
theorem verticalTorusChernNumber_eq_of_homotopy (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (h : σ.IsNondegenerate) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]
    (H : C(unitInterval × (Fin 2 → unitInterval), SmoothMappingTorus φ))
    (hR : ∀ r t, H (r, ![1, t]) = H (r, ![0, t])) (hT : ∀ r s, H (r, ![s, 1]) = H (r, ![s, 0])) :
    verticalTorusChernNumber hσ h G (H.curry 0) = verticalTorusChernNumber hσ h G (H.curry 1) :=
  SmoothTwoForm.restrictTorusChernNumber_eq_of_homotopy (fiberForm φ σ hσ) _
    (nondegenerate_restrict_bilinFormAt_fiberForm h) G H hR hT

/-- **Transposing the torus reverses the vertical Chern number.** The vertical Chern number on
`(s, t) ↦ u (t, s)` is minus that on `u`: the transposition reverses the orientation of the
torus. -/
theorem verticalTorusChernNumber_comp_squareSwap (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (h : σ.IsNondegenerate) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]
    (u : C(Fin 2 → unitInterval, SmoothMappingTorus φ)) :
    verticalTorusChernNumber hσ h G (u.comp SingularCube.squareSwap) =
      -verticalTorusChernNumber hσ h G u :=
  SmoothTwoForm.restrictTorusChernNumber_comp_squareSwap (fiberForm φ σ hσ) _
    (nondegenerate_restrict_bilinFormAt_fiberForm h) G u

/-- **The vertical Chern number for a complex structure with `σ_v(J v, v) > 0`.** On a map `u` of
the square into the mapping torus, the torus clutching number of `J.Fiber` is minus the
vertical Chern number for every continuous complex structure `J` on `V_Y = ker dp` with
`σ_v(J v, v) > 0` for every nonzero vertical vector `v`, with any complex model fibre `G'`. Such a
`J` is the opposite `-I` of a complex structure `I` tamed by `σ_v`, so `c₁(V_Y, J) = -c₁(V_Y, I)`:
the first Chern class of the vertical bundle depends on which of the two conventions for tameness
its complex structure follows. -/
theorem torusClutchingNumber_eq_neg_verticalTorusChernNumber
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (h : σ.IsNondegenerate) (G G' : Type*)
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)] [NormedAddCommGroup G']
    [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G')]
    (u : C(Fin 2 → unitInterval, SmoothMappingTorus φ)) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    ∀ J : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
        (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker),
      (∀ y (v : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker), v ≠ 0 →
        0 < (fiberForm φ σ hσ).eval₂ y (J y v : TangentSpace (𝓘(ℝ).prod I) y)
          (v : TangentSpace (𝓘(ℝ).prod I) y)) →
        torusClutchingNumber G' J.Fiber u = -verticalTorusChernNumber hσ h G u :=
  SmoothTwoForm.torusClutchingNumber_eq_neg_restrictTorusChernNumber (fiberForm φ σ hσ) _
    (nondegenerate_restrict_bilinFormAt_fiberForm h) G G' u

/-- **The vertical Chern number of the reversed form.** On a map `u` of the square into the mapping
torus, the vertical Chern number of `-σ` is minus that of `σ`, since the fiber form of `-σ` is
`-σ_v` (`TauCeti.SmoothMappingTorus.fiberForm_neg`). -/
theorem verticalTorusChernNumber_neg (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (hσ' : SmoothForm.mpullback φ φ.contMDiff (-σ) = -σ) (h : σ.IsNondegenerate) (G : Type*)
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)]
    (u : C(Fin 2 → unitInterval, SmoothMappingTorus φ)) :
    verticalTorusChernNumber hσ' h.neg G u = -verticalTorusChernNumber hσ h G u := by
  rw [verticalTorusChernNumber_def, verticalTorusChernNumber_def]
  convert SmoothTwoForm.restrictTorusChernNumber_neg (fiberForm φ σ hσ) _
    (nondegenerate_restrict_bilinFormAt_fiberForm h) G
    (fiberForm_neg hσ' ▸ nondegenerate_restrict_bilinFormAt_fiberForm h.neg) u using 2
  exact fiberForm_neg hσ'

/-- **On a fibre, the vertical Chern number is the first Chern number of `M`.** For a map `u` of
the square into `M` and a time `t`, the vertical Chern number of the map `[t, u]` into the fibre of
the mapping torus over `t` is the torus clutching number of `(TM, J)` on `u` for every almost
complex structure `J` on `M` tamed by `σ`, with any complex model fibre `G'`. -/
theorem verticalTorusChernNumber_comp_mk (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (h : σ.IsNondegenerate) {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J)
    (G G' : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ E) → ℝ) = 2 * finrank ℂ G)] [NormedAddCommGroup G']
    [NormedSpace ℂ G'] [FiniteDimensional ℂ G'] [Fact (finrank ℝ E = 2 * finrank ℂ G')] (t : ℝ)
    (u : C(Fin 2 → unitInterval, M)) :
    verticalTorusChernNumber hσ h G ((⟨mk φ t, (contMDiff_mk φ t).continuous⟩ :
        C(M, SmoothMappingTorus φ)).comp u) =
      torusClutchingNumber G' (J.toContMDiff 0).toContinuousComplexStructure.Fiber u := by
  -- The differential of the fibre inclusion `x ↦ [t, x]` identifies `(TM, σ)` with `(V_Y, σ_v)`.
  refine (SmoothTwoForm.torusClutchingNumber_eq_restrictTorusChernNumber_comp
    (fiberForm φ σ hσ) _ (nondegenerate_restrict_bilinFormAt_fiberForm h)
    ((contMDiff_mk φ t).of_le (by simp)) (range_mfderiv_mk φ t) (σ' := σ) (fun x v w ↦ ?_) _
    (fun x v hv ↦ ?_) G G' u
    fun hu ↦ ⟨fun s ↦ mk_injective φ t (hu.1 s), fun s ↦ mk_injective φ t (hu.2 s)⟩).symm
  · exact eval₂_fiberForm_mfderiv_mk t x v w
  · rw [ContMDiffAlmostComplexStructure.toContinuousComplexStructure_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    exact SmoothTwoForm.tames_iff.1 hJ x v hv

end Chern

end SmoothMappingTorus

end TauCeti
