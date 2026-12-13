/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Submersion
public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# The vertical distribution of a smooth mapping torus

Let `φ : M ≃ₘ^n⟮I, I⟯ M` be a `C^n` diffeomorphism of a locally compact Hausdorff `C^n` manifold
modelled on `E`, and let `p : Y_φ → ℝ / ℤ`, `[t, x] ↦ [t]`, be the projection of its mapping torus
to the circle (`TauCeti.SmoothMappingTorus.proj`). This file proves that `p` is a `C^n`
submersion, with the model space `E` of the fibre as complement. On the covering space `ℝ × M` it
is the first projection followed by the quotient map `ℝ → ℝ / ℤ`, and both the orbit projection
`ℝ × M → Y_φ` and the quotient map of the circle are local diffeomorphisms.

Consequently, when `E` is finite-dimensional, the kernels `V_y = ker dp_y` form a `C^m`
distribution of rank `dim E` on `Y_φ` for every `m` with `m + 1 ≤ n`, the **vertical
distribution** of the mapping torus. Its local frames are the submersion-coordinate frames of
`Manifold.IsSubmersionAtOfComplement.isDistributionFrameOn_ker_mfderiv`, and
`TauCeti.IsContMDiffDistribution.contMDiffVectorBundle` makes it a `C^m` vector bundle, the
vertical tangent bundle of `Y_φ`. At each point it is the tangent space of the fibre through that
point (`TauCeti.SmoothMappingTorus.range_mfderiv_mk`), and it is complementary to the line spanned
by the suspension vector field `T = ∂_t`
(`TauCeti.SmoothMappingTorus.isCompl_span_timeVectorField_ker_mfderiv_proj`). No compactness of
`M` is needed.

## Main results

* `TauCeti.SmoothMappingTorus.isSubmersionOfComplement_proj`,
  `TauCeti.SmoothMappingTorus.isSubmersion_proj`: the projection of the mapping torus to the
  circle is a `C^n` submersion with complement `E`.
* `TauCeti.SmoothMappingTorus.isContMDiffDistribution_ker_mfderiv_proj`: the vertical
  distribution `y ↦ ker dp_y` of a `C^n` mapping torus is a `C^m` distribution of rank `dim E`
  for every `m` with `m + 1 ≤ n`.
* `TauCeti.SmoothMappingTorus.continuous_mfderiv_mk`: the vertical vectors `d[t, ·]ₓ w` along the
  suspension orbit through `x` form a continuous path in the tangent bundle.
* `TauCeti.SmoothMappingTorus.mfderivMkEquiv`: the differential of the fibre inclusion
  `x ↦ [t, x]` as a linear isomorphism of `T_x M` onto the vertical tangent space at `[t, x]`.
* `TauCeti.SmoothMappingTorus.finrank_ker_mfderiv_proj`: each vertical tangent space has
  dimension `dim E`.
* `TauCeti.SmoothMappingTorus.contMDiff_totalSpace_mfderivMkEquiv`: the vertical vectors
  `d[t, ·]ₓ v` depend smoothly on `t` and on `v ∈ T M`, as points of the vertical bundle.
* `TauCeti.SmoothMappingTorus.mk_mfderivMkEquiv_congr`: a vertical vector `d[t, ·]ₓ v` only
  depends on the point `x` and on `v`, as a point of the vertical bundle.
* `TauCeti.SmoothMappingTorus.mk_mfderivMkEquiv_one`: the seam of the vertical bundle,
  `d[1, ·]_(φ⁻¹ x) (dφ⁻¹ v) = d[0, ·]ₓ v`, as points of the vertical bundle.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 4 (submersions) and Chapter 19 (distributions).
-/

public section

open Manifold Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [LocallyCompactSpace M]

section Submersion

variable {n : ℕ∞ω} [IsManifold I n M] (φ : M ≃ₘ^n⟮I, I⟯ M)

/-- The projection `[t, x] ↦ [t]` of the mapping torus to the circle is a `C^n` submersion, with
the model space `E` of the fibre as complement. Lifted to `ℝ × M` it is the first projection
followed by the quotient map `ℝ → ℝ / ℤ`. -/
theorem isSubmersionOfComplement_proj :
    IsSubmersionOfComplement E (𝓘(ℝ).prod I) 𝓘(ℝ) n (proj φ) := by
  refine isSubmersionOfComplement_iff.2 fun y ↦ ?_
  obtain ⟨p, rfl⟩ := uncurry_mk_surjective φ y
  have hlift : proj φ ∘ Function.uncurry (mk φ) = ((↑) : ℝ → UnitAddCircle) ∘ Prod.fst :=
    funext fun p ↦ proj_mk φ p.1 p.2
  rw [← (isLocalDiffeomorph_uncurry_mk φ p).isSubmersionAtOfComplement_comp_iff, hlift]
  exact (AddCircle.isLocalDiffeomorph_coe 1 n p.1).comp_isSubmersionAtOfComplement
    (isSubmersionOfComplement_fst.isSubmersionAt p)

/-- The projection `[t, x] ↦ [t]` of the mapping torus to the circle is a `C^n` submersion. -/
theorem isSubmersion_proj : IsSubmersion (𝓘(ℝ).prod I) 𝓘(ℝ) n (proj φ) :=
  (isSubmersionOfComplement_proj φ).isSubmersion

end Submersion

/-- **The vertical distribution of a mapping torus.** For a `C^n` diffeomorphism `φ` of a manifold
modelled on a finite-dimensional space `E`, the vertical tangent spaces `ker dp_y` of the
projection `p : Y_φ → ℝ / ℤ` form a `C^m` distribution of rank `dim E` on the mapping torus, for
every `m` with `m + 1 ≤ n`. The `C^1` manifold structure of `Y_φ` used in the statement is found
by instance search when `n = ∞`, and comes from `IsManifold.of_le` otherwise. -/
theorem isContMDiffDistribution_ker_mfderiv_proj [FiniteDimensional ℝ E] {n : ℕ∞ω}
    [IsManifold I n M] (φ : M ≃ₘ^n⟮I, I⟯ M) [IsManifold (𝓘(ℝ).prod I) 1 (SmoothMappingTorus φ)]
    {m : ℕ∞ω} (hm : m + 1 ≤ n) :
    IsContMDiffDistribution (𝓘(ℝ).prod I) m (finrank ℝ E)
      fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker := by
  have h := (isSubmersion_proj φ).isContMDiffDistribution_ker_mfderiv hm
  rwa [finrank_prod, finrank_self, Nat.add_sub_cancel_left] at h

section Vertical

variable [IsManifold I ∞ M] (φ : M ≃ₘ⟮I, I⟯ M)

/-- The vertical vectors `d[t, ·]ₓ w` along the suspension orbit through `x` depend continuously on
`t`: on `ℝ × M` they form the constant vector field `(0, w)` along `t ↦ (t, x)`. -/
theorem continuous_mfderiv_mk (x : M) (w : TangentSpace I x) :
    Continuous fun t : ℝ ↦ (⟨mk φ t x, mfderiv I (𝓘(ℝ).prod I) (mk φ t) x w⟩ :
      TangentBundle (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) :=
  -- `tangentMap I _ (mk φ t) ⟨x, w⟩` unfolds by `rfl` to the stated point of the tangent bundle.
  ((contMDiff_uncurry_mk φ).contMDiff_tangentMap_family (n := 0) (by simp)).continuous.comp
    (continuous_id.prodMk (continuous_const (y := (⟨x, w⟩ : TangentBundle I M))))

/-- The differential of the fibre inclusion `x ↦ [t, x]`, as a linear isomorphism of `T_x M` onto
the vertical tangent space `ker dp` of the mapping torus at `[t, x]`
(`TauCeti.SmoothMappingTorus.range_mfderiv_mk`). -/
noncomputable def mfderivMkEquiv (t : ℝ) (x : M) :
    TangentSpace I x ≃ₗ[ℝ] (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (mk φ t x)).ker :=
  (LinearEquiv.ofInjective (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x).toLinearMap
      (injective_mfderiv_mk φ (by simp) t x)).trans
    (LinearEquiv.ofEq _ _ (range_mfderiv_mk φ t x))

@[simp]
theorem coe_mfderivMkEquiv_apply (t : ℝ) (x : M) (v : TangentSpace I x) :
    (mfderivMkEquiv φ t x v : TangentSpace (𝓘(ℝ).prod I) (mk φ t x)) =
      mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v :=
  (rfl)

/-- The differential of the fibre inclusion `x ↦ [t, x]` undoes the inverse of
`TauCeti.SmoothMappingTorus.mfderivMkEquiv` on the vertical tangent space at `[t, x]`. -/
@[simp]
theorem mfderiv_mk_mfderivMkEquiv_symm_apply (t : ℝ) (x : M)
    (w : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) (mk φ t x)).ker) :
    mfderiv I (𝓘(ℝ).prod I) (mk φ t) x ((mfderivMkEquiv φ t x).symm w) = w := by
  rw [← coe_mfderivMkEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The vertical tangent spaces `ker dp_y` of the mapping torus have the dimension of the model
space `E` of the fibre. -/
theorem finrank_ker_mfderiv_proj (y : SmoothMappingTorus φ) :
    finrank ℝ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker = finrank ℝ E := by
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ y
  exact (mfderivMkEquiv φ t x).finrank_eq.symm

/-- The differentials `dι_t v` of the fibre inclusions `ι_t : x ↦ [t, x]` depend smoothly on `t`
and on the tangent vector `v` of `M`, as points of the total space of the vertical bundle. -/
theorem contMDiff_totalSpace_mfderivMkEquiv [FiniteDimensional ℝ E] :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    ContMDiff (𝓘(ℝ).prod I.tangent) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)) ∞
      (fun r : ℝ × TangentBundle I M ↦
        (⟨mk φ r.1 r.2.proj, mfderivMkEquiv φ r.1 r.2.proj r.2.snd⟩ :
          Bundle.TotalSpace (Fin (Module.finrank ℝ E) → ℝ)
            fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)) := by
  have hD := isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)
  let := hD.fiberBundle
  -- In `T Y_φ`, `dι_t v` is the image of `(0, v)` at `(t, x)` under the differential of
  -- `(t, x) ↦ [t, x]`.
  have hA : ContMDiff (𝓘(ℝ).prod I.tangent) (𝓘(ℝ).prod I).tangent ∞
      (fun r : ℝ × TangentBundle I M ↦
        (equivTangentBundleProd 𝓘(ℝ) ℝ I M).symm
          (Bundle.zeroSection ℝ (TangentSpace 𝓘(ℝ)) r.1, r.2)) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).comp contMDiff_fst).prodMk
        contMDiff_snd)
  have hT : ContMDiff (𝓘(ℝ).prod I).tangent (𝓘(ℝ).prod I).tangent ∞
      (tangentMap (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (Function.uncurry (mk φ))) :=
    (contMDiff_uncurry_mk φ).contMDiff_tangentMap (by simp)
  have hw : ContMDiff (𝓘(ℝ).prod I.tangent) (𝓘(ℝ).prod I).tangent ∞
      (fun r : ℝ × TangentBundle I M ↦
        (⟨mk φ r.1 r.2.proj, mfderivMkEquiv φ r.1 r.2.proj r.2.snd⟩ :
          TangentBundle (𝓘(ℝ).prod I) (SmoothMappingTorus φ))) := by
    refine (hT.comp hA).congr ?_
    rintro ⟨t, x, v⟩
    simp only [Function.comp_apply, tangentMap, equivTangentBundleProd_symm_apply_snd,
      Bundle.zeroSection_snd, coe_mfderivMkEquiv_apply]
    rw [mfderiv_mk_apply φ (by simp), Manifold.tangentSpaceProdEquiv_symm_apply]
    -- Both sides are `⟨[t, x], d(t, x)[·] (0, v)⟩` by unfolding: the base point of
    -- `(equivTangentBundleProd …).symm (zeroSection t, ⟨x, v⟩)` is `(t, x)`, and
    -- `uncurry (mk φ) (t, x)` is `mk φ t x`.
    rfl
  exact fun r ↦ hD.contMDiffAt_totalSpace_mk (hw r)
    fun r ↦ (mfderivMkEquiv φ r.1 r.2.proj r.2.snd).property

omit [IsManifold I ∞ M] in
/-- Two vectors of the vertical bundle over equal points with equal underlying tangent vectors are
the same point of its total space. -/
theorem totalSpace_mk_eq {y y' : SmoothMappingTorus φ} (hy : y = y')
    {w : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker}
    {w' : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y').ker}
    (hw : (w : TangentSpace (𝓘(ℝ).prod I) y) = (w' : TangentSpace (𝓘(ℝ).prod I) y')) :
    Bundle.TotalSpace.mk' (Fin (Module.finrank ℝ E) → ℝ)
        (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker) y w =
      Bundle.TotalSpace.mk' (Fin (Module.finrank ℝ E) → ℝ) y' w' := by
  subst hy
  rw [Subtype.ext hw]

/-- A vector `d[t, ·]ₓ v` of the vertical bundle only depends on the point `x` and on `v`, as a
point of the total space. -/
theorem mk_mfderivMkEquiv_congr {t : ℝ} {x x' : M} (hx : x = x') (v : E) :
    Bundle.TotalSpace.mk' (Fin (Module.finrank ℝ E) → ℝ)
        (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
        (mk φ t x) (mfderivMkEquiv φ t x v) =
      Bundle.TotalSpace.mk' (Fin (Module.finrank ℝ E) → ℝ) (mk φ t x')
        (mfderivMkEquiv φ t x' v) := by
  subst hx
  rfl

/-- **The seam of the vertical bundle.** Since `[1, φ⁻¹ x] = [0, x]`, the differential of the fibre
inclusion at time `1` and `φ⁻¹ x`, after the differential of `φ⁻¹`, is the differential of the fibre
inclusion at time `0` and `x`, as points of the vertical bundle. -/
theorem mk_mfderivMkEquiv_one {x y : M} (hxy : y = φ.symm x) {v : TangentSpace I x}
    {w : TangentSpace I y} (hvw : w = mfderiv I I φ.symm x v) :
    Bundle.TotalSpace.mk' (Fin (Module.finrank ℝ E) → ℝ)
        (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
        (mk φ 1 y) (mfderivMkEquiv φ 1 y w) =
      Bundle.TotalSpace.mk' (Fin (Module.finrank ℝ E) → ℝ) (mk φ 0 x) (mfderivMkEquiv φ 0 x v) := by
  subst hxy hvw
  refine totalSpace_mk_eq φ (by simpa using mk_add_one φ 0 (φ.symm x)) ?_
  have h := mfderiv_mk_add_one_mfderiv_symm φ (by simp) 0 x v
  rw [zero_add] at h
  rw [coe_mfderivMkEquiv_apply, coe_mfderivMkEquiv_apply, h]

end Vertical

end SmoothMappingTorus

end TauCeti
