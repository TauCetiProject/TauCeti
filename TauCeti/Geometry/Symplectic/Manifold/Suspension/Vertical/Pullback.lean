/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Prescribed
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Complex structures on the vertical bundle of a mapping torus as seam families

Let `φ` be a diffeomorphism of a finite-dimensional locally compact Hausdorff manifold `M`, let
`Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its smooth mapping torus, with projection
`p : Y_φ → ℝ / ℤ`, and let `X_φ = (ℝ / ℤ)_s × Y_φ`. Block almost complex structures on `X_φ` are
built upstairs on `(ℝ × ℝ) × M`, from vertical families `K_((s,t),x)` of complex structures on
`T_x M` which are periodic in `s` and satisfy the seam identity
`dφ⁻¹ ∘ K_((s, t), x) = K_((s, t + 1), φ⁻¹ x) ∘ dφ⁻¹`
(`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`). This file connects such families
with data given on the mapping torus itself: complex structures on its vertical tangent bundle
`V_Y = ker dp`.

The differential of the fibre inclusion `ι_t : x ↦ [t, x]` is an isomorphism of `T_x M` onto the
vertical tangent space at `[t, x]` (`TauCeti.SmoothMappingTorus.mfderivMkEquiv`). So a complex
structure `J` on `V_Y` pulls back to the family

`K_(t, x) = (dι_t)⁻¹ ∘ J_[t, x] ∘ dι_t`

of complex structures on the tangent spaces of `M`
(`TauCeti.SmoothMappingTorus.verticalPullback`), the unique family for which every `dι_t` is
complex linear (`TauCeti.SmoothMappingTorus.eq_verticalPullback_iff`). Since
`[t + 1, φ⁻¹ x] = [t, x]`, it satisfies the seam identity
(`TauCeti.SmoothMappingTorus.mfderiv_symm_verticalPullback`), and since the fibre inclusions pull
the fiber form `σ_v` back to `σ`, it is compatible with `σ` exactly where `J` is compatible with
`σ_v` on `V_Y` (`TauCeti.SmoothMappingTorus.compatible_verticalPullback_iff`). It is smooth
wherever `J` is a smooth section of the endomorphism bundle of `V_Y`, jointly with a parameter
(`TauCeti.SmoothMappingTorus.contMDiffAt_verticalPullback`): near `(t, x)` it is read through a
local inverse of the covering map `(t, x) ↦ [t, x]`. Hence spatial data on the vertical symplectic
bundle `(V_Y, σ_v)` over an open set of `Y_φ` pull back to deck-compatible tensors over its
preimage in `ℝ × M`.

Combined with the relative construction of seam-compatible families
(`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_eqOn`), this prescribes block
structures on closed regions of the mapping torus by complex structures on its vertical bundle.
Let `J λ` be `σ_v`-compatible complex structures on `V_Y`, smooth in `(λ, y)` over an open set
`W ⊆ Λ × Y_φ`, and let `C ⊆ W` be closed; `C` may be a closed parameter face `F × Y_φ`, a closed
spatial region `Λ × C'` of `Y_φ`, or a union of such sets. Then there is a smooth family of
almost complex structures on `X_φ`, compatible with `Ω = ds ∧ dt + σ_v`, sending `∂_s` to the
suspension vector field, acting as `J λ` on the vertical vectors over `C` and as a prescribed
background family outside `W`
(`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_eqOn_verticalPullback`).
No `φ`-invariant structure on `M` is needed, and the prescribed data need not extend beyond `W`.

## Main definitions

* `TauCeti.SmoothMappingTorus.verticalPullback J`: the pullback of a complex structure `J` on the
  vertical tangent bundle of the mapping torus to the fibres, a family of complex structures on
  the tangent spaces of `M` indexed by `ℝ × M`.

## Main results

* `TauCeti.SmoothMappingTorus.mfderiv_mk_verticalPullback_apply`,
  `TauCeti.SmoothMappingTorus.eq_verticalPullback_iff`: the differentials of the fibre
  inclusions are complex linear from the pullback to `J`, and this characterizes the pullback.
* `TauCeti.SmoothMappingTorus.mfderiv_symm_verticalPullback`: the seam identity.
* `TauCeti.SmoothMappingTorus.compatible_verticalPullback_iff`,
  `TauCeti.SmoothMappingTorus.tames_verticalPullback_iff`: compatibility with, and taming by, `σ`
  are those of `J` with `σ_v` on the vertical tangent spaces.
* `TauCeti.SmoothMappingTorus.contMDiffAt_verticalPullback`: the pullback of a smooth family is
  smooth.
* `TauCeti.SmoothMappingTorus.continuous_verticalPullback_apply`: the pullback of a smooth complex
  structure carries continuous families of tangent vectors to continuous families.
* `TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_eqOn_verticalPullback`:
  compatible block structures on `X_φ` with vertical part prescribed by complex structures on the
  vertical bundle of `Y_φ` over a closed set.

## Implementation notes

The fibre and vector bundle structures of `V_Y` come from its smooth distribution structure, which
chooses local frames, so they are not instances. The statements bind them with `letI`, exactly as
`TauCeti.SmoothMappingTorus.exists_compatible_restrictSymplecticForm_fiberForm_contMDiff` does, so
that its output can be passed to them directly.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  symplectic mapping tori).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Sections 2.6 and 4.1 (compatible complex structures on symplectic vector
  bundles and their relative extension).
-/

public noncomputable section

open Bundle Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}

/-! ### The pullback of a complex structure on the vertical bundle -/

variable (J : ∀ y : SmoothMappingTorus φ,
  AlmostComplexStructure (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)

/-- The pullback of a complex structure `J` on the vertical tangent bundle `ker dp` of the mapping
torus to the fibres: at `(t, x)` it is the complex structure `(dι_t)⁻¹ ∘ J_[t, x] ∘ dι_t` on
`T_x M`, where `ι_t : x ↦ [t, x]` is the inclusion of a fibre. -/
def verticalPullback (p : ℝ × M) : AlmostComplexStructure (TangentSpace I p.2) :=
  (J (mk φ p.1 p.2)).transport (mfderivMkEquiv φ p.1 p.2).symm

theorem verticalPullback_apply (t : ℝ) (x : M) (v : TangentSpace I x) :
    verticalPullback J (t, x) v =
      (mfderivMkEquiv φ t x).symm (J (mk φ t x) (mfderivMkEquiv φ t x v)) :=
  (rfl)

/-- The pullback of `J` at `(t, x)` corresponds to `J` at `[t, x]` under the differential of the
fibre inclusion. -/
@[simp]
theorem mfderivMkEquiv_verticalPullback_apply (t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderivMkEquiv φ t x (verticalPullback J (t, x) v) = J (mk φ t x) (mfderivMkEquiv φ t x v) :=
  LinearEquiv.apply_symm_apply _ _

/-- **The fibre inclusions are complex linear.** Every differential of a fibre inclusion
`x ↦ [t, x]` is complex linear from the pullback of `J` to `J`. -/
@[simp]
theorem mfderiv_mk_verticalPullback_apply (t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I (𝓘(ℝ).prod I) (mk φ t) x (verticalPullback J (t, x) v) =
      J (mk φ t x) (mfderivMkEquiv φ t x v) := by
  rw [← coe_mfderivMkEquiv_apply, mfderivMkEquiv_verticalPullback_apply]

/-- **The pullback is characterized by the fibre inclusions.** The pullback of `J` is the only
family of complex structures on the tangent spaces of `M` for which every differential of a fibre
inclusion `x ↦ [t, x]` is complex linear to `J`. -/
theorem eq_verticalPullback_iff (K : ∀ p : ℝ × M, AlmostComplexStructure (TangentSpace I p.2)) :
    K = verticalPullback J ↔
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x),
        mfderiv I (𝓘(ℝ).prod I) (mk φ t) x (K (t, x) v) =
          J (mk φ t x) (mfderivMkEquiv φ t x v) := by
  refine ⟨fun h ↦ h ▸ mfderiv_mk_verticalPullback_apply J, fun h ↦ funext fun ⟨t, x⟩ ↦ ?_⟩
  refine AlmostComplexStructure.ext fun v ↦ injective_mfderiv_mk φ (by simp) t x ?_
  rw [h, mfderiv_mk_verticalPullback_apply]

omit [IsManifold I ∞ M] in
/-- The vertical vector `J_y w` only depends on the point `y` and the tangent vector `w`, not on
how `y` is written. -/
private theorem coe_apply_congr {y y' : SmoothMappingTorus φ} (h : y = y')
    (w : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
    (w' : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y').ker)
    (hw : (w : TangentSpace (𝓘(ℝ).prod I) y) = (w' : TangentSpace (𝓘(ℝ).prod I) y')) :
    (J y w : TangentSpace (𝓘(ℝ).prod I) y) = (J y' w' : TangentSpace (𝓘(ℝ).prod I) y') := by
  subst h
  rw [Subtype.ext hw]

/-- **The seam identity.** The pullback of `J` satisfies
`dφ⁻¹ ∘ K_(t, x) = K_(t + 1, φ⁻¹ x) ∘ dφ⁻¹`, since `[t + 1, φ⁻¹ x] = [t, x]`. -/
theorem mfderiv_symm_verticalPullback (t : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I I φ.symm x (verticalPullback J (t, x) v) =
      verticalPullback J (t + 1, φ.symm x) (mfderiv I I φ.symm x v) := by
  apply injective_mfderiv_mk φ (by simp) (t + 1) (φ.symm x)
  have hmk : mk φ t x = mk φ (t + 1) (φ.symm x) := by simp [mk_add_one]
  rw [mfderiv_mk_add_one_mfderiv_symm φ (by simp), mfderiv_mk_verticalPullback_apply,
    mfderiv_mk_verticalPullback_apply]
  refine coe_apply_congr J hmk _ _ ?_
  simp only [coe_mfderivMkEquiv_apply, mfderiv_mk_add_one_mfderiv_symm φ (by simp)]

/-! ### Compatibility with the fiber form -/

section Compatible

variable {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  (hσn : σ.IsNondegenerate)

/-- The symplectic form `σ_x` is the transport of the restriction of the fiber form to the
vertical tangent space at `[t, x]` along the inverse of the differential of the fibre inclusion. -/
private theorem symplecticFormAt_eq_transport (t : ℝ) (x : M) :
    hσn.symplecticFormAt x =
      (SmoothTwoForm.restrictSymplecticForm (fiberForm φ σ hσ) (mk φ t x) _
        (nondegenerate_restrict_bilinFormAt_fiberForm hσn (mk φ t x))).transport
          (mfderivMkEquiv φ t x).symm := by
  refine SymplecticForm.toBilinForm_injective (LinearMap.ext₂ fun v w ↦ ?_)
  simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, SymplecticForm.transport_apply,
    LinearEquiv.symm_symm, SmoothTwoForm.restrictSymplecticForm_apply, coe_mfderivMkEquiv_apply,
    eval₂_fiberForm_mfderiv_mk]

/-- **Compatibility of the pullback.** The pullback of `J` is compatible with `σ` at `(t, x)`
exactly when `J` is compatible at `[t, x]` with the restriction of the fiber form `σ_v` to the
vertical tangent space. -/
theorem compatible_verticalPullback_iff (t : ℝ) (x : M) :
    (hσn.symplecticFormAt x).Compatible (verticalPullback J (t, x)) ↔
      (SmoothTwoForm.restrictSymplecticForm (fiberForm φ σ hσ) (mk φ t x) _
        (nondegenerate_restrict_bilinFormAt_fiberForm hσn (mk φ t x))).Compatible
          (J (mk φ t x)) := by
  rw [symplecticFormAt_eq_transport hσn t x, verticalPullback,
    SymplecticForm.compatible_transport_iff]

/-- **Tameness of the pullback.** The pullback of `J` is tamed by `σ` at `(t, x)` exactly when `J`
is tamed at `[t, x]` by the restriction of the fiber form `σ_v` to the vertical tangent space. -/
theorem tames_verticalPullback_iff (t : ℝ) (x : M) :
    (hσn.symplecticFormAt x).Tames (verticalPullback J (t, x)) ↔
      (SmoothTwoForm.restrictSymplecticForm (fiberForm φ σ hσ) (mk φ t x) _
        (nondegenerate_restrict_bilinFormAt_fiberForm hσn (mk φ t x))).Tames (J (mk φ t x)) := by
  rw [symplecticFormAt_eq_transport hσn t x, verticalPullback,
    SymplecticForm.tames_transport_iff]

end Compatible

/-! ### Smoothness -/

section Smooth

variable [FiniteDimensional ℝ E]

variable {EΛ HΛ Λ : Type*} [NormedAddCommGroup EΛ] [NormedSpace ℝ EΛ] [TopologicalSpace HΛ]
  {IΛ : ModelWithCorners ℝ EΛ HΛ} [TopologicalSpace Λ] [ChartedSpace HΛ Λ]

/-- The pullback of a smooth family, as a family over `M` with parameters `(λ, t)`: near
`(t, x)`, it is read through the differential of a local inverse of `(t, x) ↦ [t, x]`. -/
private theorem contMDiffAt_verticalPullback_prod
    {J : Λ → ∀ y : SmoothMappingTorus φ,
      AlmostComplexStructure (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker}
    {l : Λ} {t₀ : ℝ} {x₀ : M}
    (hJ :
      letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
      letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
      ContMDiffAt (IΛ.prod (𝓘(ℝ).prod I))
        ((𝓘(ℝ).prod I).prod
          𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))) ∞
        (fun r : Λ × SmoothMappingTorus φ ↦
          TotalSpace.mk' ((Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
            (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker →L[ℝ]
              (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
            r.2 (J r.1 r.2).toLinearMap.toContinuousLinearMap)
        (l, mk φ t₀ x₀)) :
    ContMDiffAt ((IΛ.prod 𝓘(ℝ)).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : (Λ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2 (verticalPullback (J r.1.1) (r.1.2, r.2)).toLinearMap.toContinuousLinearMap)
      ((l, t₀), x₀) := by
  have hD := isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)
  let := hD.fiberBundle
  let := hD.vectorBundle
  refine (TauCeti.contMDiffAt_hom_bundle_prod_iff _ ((l, t₀), x₀)).2 fun v₀ ↦ ?_
  have hloc := isLocalDiffeomorph_uncurry_mk φ (n := ∞) (t₀, x₀)
  -- The vertical vector `dι_t v` at `[t, x]`, as a point of the vertical bundle.
  have hpr : ContMDiff ((IΛ.prod 𝓘(ℝ)).prod I.tangent) (𝓘(ℝ).prod I.tangent) ∞
      (fun r : (Λ × ℝ) × TangentBundle I M ↦ (r.1.2, r.2)) :=
    (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd
  have hV := (contMDiff_totalSpace_mfderivMkEquiv φ).contMDiffAt.comp
    ((l, t₀), (⟨x₀, v₀⟩ : TangentBundle I M)) hpr.contMDiffAt
  have hJ' := (TauCeti.contMDiffAt_hom_bundle_prod_iff (F₁ := Fin (Module.finrank ℝ E) → ℝ)
    (F₂ := Fin (Module.finrank ℝ E) → ℝ)
    (E₁ := fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
    (E₂ := fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
    (fun r : Λ × SmoothMappingTorus φ ↦ (J r.1 r.2).toLinearMap.toContinuousLinearMap)
    (l, mk φ t₀ x₀)).1 hJ (mfderivMkEquiv φ t₀ x₀ v₀)
  -- Back to `T(ℝ × M)` through the differential of a local inverse `s` of `(t, x) ↦ [t, x]`.
  have hs : ContMDiffAt (𝓘(ℝ).prod I).tangent (𝓘(ℝ).prod I).tangent ∞
      (tangentMap (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) hloc.localInverse)
      (⟨mk φ t₀ x₀, J l (mk φ t₀ x₀) (mfderivMkEquiv φ t₀ x₀ v₀)⟩ :
        TangentBundle (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) :=
    hloc.contMDiffAt_localInverse.contMDiffAt_tangentMap (by simp)
  have hsnd : ContMDiff (𝓘(ℝ).prod I).tangent I.tangent ∞
      (fun w : TangentBundle (𝓘(ℝ).prod I) (ℝ × M) ↦ (equivTangentBundleProd 𝓘(ℝ) ℝ I M w).2) :=
    contMDiff_snd.comp contMDiff_equivTangentBundleProd
  set y₀ : (Λ × ℝ) × TangentBundle I M := ((l, t₀), ⟨x₀, v₀⟩)
  have hC := hsnd.contMDiffAt.comp y₀ (hs.comp y₀
    (hD.contMDiff_totalSpace_inclusion.contMDiffAt.comp y₀
      (hJ'.comp y₀ ((contMDiffAt_fst.comp y₀ contMDiffAt_fst).prodMk hV))))
  refine hC.congr_of_eventuallyEq ?_
  -- Over the target of `s`, `s [t, x] = (t, x)`, and `ds` undoes the differential of
  -- `(t, x) ↦ [t, x]`.
  have hcont : ContinuousAt (fun y : (Λ × ℝ) × TangentBundle I M ↦ (y.1.2, y.2.proj)) y₀ :=
    ((continuous_snd.comp continuous_fst).prodMk
      ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd)).continuousAt
  filter_upwards [hcont.preimage_mem_nhds
    (hloc.localInverse.open_target.mem_nhds hloc.localInverse_mem_target)] with ⟨⟨l', t⟩, x, v⟩ hy
  have hsx : hloc.localInverse (mk φ t x) = (t, x) := hloc.localInverse_left_inv hy
  have hv : mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) hloc.localInverse (mk φ t x)
      (J l' (mk φ t x) (mfderivMkEquiv φ t x v)) =
        (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)).symm
          (0, verticalPullback (J l') (t, x) v) := by
    rw [← mfderiv_mk_verticalPullback_apply (J l') t x v, mfderiv_mk_apply φ (by simp)]
    exact hloc.mfderiv_localInverse_apply_mfderiv_apply (by simp) hy _
  refine TotalSpace.ext (congrArg Prod.snd hsx).symm (heq_of_eq ?_)
  simp only [Function.comp_apply, tangentMap, LinearMap.coe_toContinuousLinearMap']
  rw [equivTangentBundleProd_apply]
  rw [Manifold.tangentSpaceProdEquiv_symm_apply] at hv
  exact (congrArg Prod.snd hv).symm


/-- **Smoothness of the pullback.** Let `J λ` be complex structures on the vertical tangent bundle
of the mapping torus, depending on a parameter `λ`. If `(λ, y) ↦ J λ y` is a smooth section of the
endomorphism bundle of `ker dp` at `(λ, [t, x])`, then the pullbacks `(λ, (t, x)) ↦ K_(t, x)` of
`J λ` form a smooth section of the tangent endomorphism bundle of `M` at `(λ, (t, x))`. -/
theorem contMDiffAt_verticalPullback
    {J : Λ → ∀ y : SmoothMappingTorus φ,
      AlmostComplexStructure (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker}
    {l : Λ} {p : ℝ × M}
    (hJ :
      letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
      letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
      ContMDiffAt (IΛ.prod (𝓘(ℝ).prod I))
        ((𝓘(ℝ).prod I).prod
          𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))) ∞
        (fun r : Λ × SmoothMappingTorus φ ↦
          TotalSpace.mk' ((Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
            (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker →L[ℝ]
              (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
            r.2 (J r.1 r.2).toLinearMap.toContinuousLinearMap)
        (l, mk φ p.1 p.2)) :
    ContMDiffAt (IΛ.prod (𝓘(ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × (ℝ × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (verticalPullback (J r.1) r.2).toLinearMap.toContinuousLinearMap) (l, p) := by
  -- Reassociate the domain as `(Λ × ℝ) × M`.
  have hre : ContMDiff (IΛ.prod (𝓘(ℝ).prod I)) ((IΛ.prod 𝓘(ℝ)).prod I) ∞
      (fun r : Λ × (ℝ × M) ↦ ((r.1, r.2.1), r.2.2)) :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  exact (contMDiffAt_verticalPullback_prod hJ).comp (l, p) (hre _)

/-- **Continuity of the pullback.** If `J` is a smooth section of the endomorphism bundle of
`ker dp`, its pullback carries continuous families of tangent vectors to continuous families: along
a continuous map `g` to `ℝ × M`, if `x ↦ v x ∈ T_(g x).2 M` is continuous into the tangent bundle,
so is `x ↦ K_(g x) (v x)`. -/
theorem continuous_verticalPullback_apply
    (hJ :
      letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
      letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
      ContMDiff (𝓘(ℝ).prod I)
        ((𝓘(ℝ).prod I).prod
          𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))) ∞
        (fun y : SmoothMappingTorus φ ↦
          TotalSpace.mk' ((Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
            (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker →L[ℝ]
              (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
            y (J y).toLinearMap.toContinuousLinearMap))
    {X : Type*} [TopologicalSpace X] {g : X → ℝ × M} {v : ∀ x, TangentSpace I (g x).2}
    (hg : Continuous g) (hv : Continuous fun x ↦ (⟨(g x).2, v x⟩ : TangentBundle I M)) :
    Continuous fun x ↦ (⟨(g x).2, verticalPullback J (g x) (v x)⟩ : TangentBundle I M) := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  -- The pullback as a section over `ℝ × M`, smooth with a dummy real parameter.
  have hK : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : ℝ × (ℝ × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) r.2.2
        (verticalPullback J r.2).toLinearMap.toContinuousLinearMap) :=
    fun r ↦ contMDiffAt_verticalPullback (IΛ := 𝓘(ℝ)) (J := fun _ ↦ J) ((hJ.comp contMDiff_snd) _)
  -- Applied to the tangent vectors, it is a continuous map `ℝ × TM → TM`.
  have hW : ContMDiff (𝓘(ℝ).prod I.tangent) I.tangent 0
      (fun w : ℝ × TangentBundle I M ↦
        (⟨w.2.proj, verticalPullback J (w.1, w.2.proj) w.2.snd⟩ : TangentBundle I M)) :=
    ((hK.of_le (by simp)).comp (contMDiff_fst.prodMk (contMDiff_fst.prodMk
      ((Bundle.contMDiff_proj (TangentSpace I)).comp contMDiff_snd)))).clm_bundle_apply
        contMDiff_snd
  exact (contMDiff_zero_iff.1 hW).comp (hg.fst.prodMk hv)

/-! ### Prescribed vertical structures over closed regions of the mapping torus -/

/-- The smooth sections of the endomorphism bundle of `ker dp` over an open set of parameters and
points of the mapping torus pull back to smooth families on the covering space. -/
private theorem contMDiffOn_verticalPullback_comp
    {J : Λ → ∀ y : SmoothMappingTorus φ,
      AlmostComplexStructure (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker}
    {W : Set (Λ × SmoothMappingTorus φ)} (hW : IsOpen W)
    (hJ :
      letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
      letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
      ContMDiffOn (IΛ.prod (𝓘(ℝ).prod I))
        ((𝓘(ℝ).prod I).prod
          𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))) ∞
        (fun r : Λ × SmoothMappingTorus φ ↦
          TotalSpace.mk' ((Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
            (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker →L[ℝ]
              (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
            r.2 (J r.1 r.2).toLinearMap.toContinuousLinearMap) W) :
    ContMDiffOn (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        r.2.2 (verticalPullback (J r.1) (r.2.1.2, r.2.2)).toLinearMap.toContinuousLinearMap)
      {r | (r.1, mk φ r.2.1.2 r.2.2) ∈ W} := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  rintro ⟨l, ⟨s, t⟩, x⟩ (hr : (l, mk φ t x) ∈ W)
  have hK := contMDiffAt_verticalPullback (p := (t, x))
    ((hJ (l, mk φ t x) hr).contMDiffAt (hW.mem_nhds hr))
  -- The time coordinate `(s, t) ↦ t` of the model space `ℝ × ℝ`.
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd.contMDiff
  have hg : ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (IΛ.prod (𝓘(ℝ).prod I)) ∞
      (fun r : Λ × ((ℝ × ℝ) × M) ↦ (r.1, (r.2.1.2, r.2.2))) :=
    contMDiff_fst.prodMk (((hsnd.comp contMDiff_fst).comp contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_snd))
  exact (hK.comp (l, ((s, t), x)) (hg _)).contMDiffWithinAt

variable {σ : SmoothTwoForm I M} (hσn : σ.IsNondegenerate)
  {K₀ : Λ → ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  (hK₀ : ContMDiff (IΛ.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun r : Λ × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      r.2.2 (K₀ r.1 r.2).toLinearMap.toContinuousLinearMap))
  (hs₀ : ∀ l (p : (ℝ × ℝ) × M), K₀ l (p.1 + (1, 0), p.2) = K₀ l p)
  (ht₀ : ∀ l (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K₀ l p v) =
      K₀ l (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v))
  (hK₀c : ∀ l p, (hσn.symplecticFormAt p.2).Compatible (K₀ l p))

include hK₀ hs₀ ht₀ hK₀c in
/-- **Compatible block structures with vertical part prescribed on the mapping torus.** Let `φ`
preserve a nondegenerate two-form `σ`, and let `K₀ λ` be a background family of vertical
structures on `(ℝ × ℝ) × M`, jointly smooth in `(λ, ((s, t), x))`, periodic in `s`,
seam-compatible and `σ`-compatible. Let `W ⊆ Λ × Y_φ` be open and let `J λ` be complex structures
on the vertical tangent bundle `ker dp` of the mapping torus which are a smooth section of its
endomorphism bundle over `W` and compatible there with the fiber form `σ_v`. For a closed set
`C ⊆ W`, on a Hausdorff second-countable finite-dimensional parameter manifold and for a
second-countable `M`, there is a family `J' λ` of almost complex structures on
`X_φ = (ℝ / ℤ) × Y_φ`, jointly smooth in `(λ, q)` and each compatible with `Ω = ds ∧ dt + σ_v`,
which sends `∂_s` to the suspension vector field, acts as `J λ y` on the vertical vectors
`0 ∂_s + w`, `w ∈ ker dp_y`, at every point `(θ, y)` with `(λ, y) ∈ C`, and, outside `W`, sends
`a ∂_s + b ∂_t + v` at `([s], [t, x])` to `-b ∂_s + a ∂_t + K₀ λ ((s, t), x) v` in the coordinates
`(s, t, x)`. -/
theorem exists_suspensionAlmostComplexStructure_eqOn_verticalPullback [IsManifold IΛ ∞ Λ]
    [FiniteDimensional ℝ EΛ] [T2Space Λ] [SecondCountableTopology Λ] [SecondCountableTopology M]
    (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) {W : Set (Λ × SmoothMappingTorus φ)}
    (hW : IsOpen W)
    {J : Λ → ∀ y : SmoothMappingTorus φ,
      AlmostComplexStructure (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker}
    (hJ :
      letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
      letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
      ContMDiffOn (IΛ.prod (𝓘(ℝ).prod I))
        ((𝓘(ℝ).prod I).prod
          𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))) ∞
        (fun r : Λ × SmoothMappingTorus φ ↦
          TotalSpace.mk' ((Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
            (E := fun y ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker →L[ℝ]
              (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
            r.2 (J r.1 r.2).toLinearMap.toContinuousLinearMap) W)
    (hJc : ∀ l y, (l, y) ∈ W →
      (SmoothTwoForm.restrictSymplecticForm (fiberForm φ σ hσ) y _
        (nondegenerate_restrict_bilinFormAt_fiberForm hσn y)).Compatible (J l y))
    {C : Set (Λ × SmoothMappingTorus φ)} (hC : IsClosed C) (hCW : C ⊆ W) :
    ∃ J' : Λ → SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ),
      ContMDiff (IΛ.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
        ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))) ∞
        (fun r : Λ × (UnitAddCircle × SmoothMappingTorus φ) ↦
          TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))
            (E := fun y : UnitAddCircle × SmoothMappingTorus φ ↦
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y →L[ℝ]
                TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y) r.2
            ((J' r.1).toEndomorphism r.2)) ∧
      (∀ l, (suspensionForm φ σ hσ).Compatible (J' l)) ∧
      (∀ l y, J' l y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) ∧
      (∀ l (q : UnitAddCircle × SmoothMappingTorus φ), (l, q.2) ∈ C →
        ∀ w : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) q.2).ker,
          J' l q ((Manifold.tangentSpaceProdEquiv q).symm
              ((0 : ℝ), (w : TangentSpace (𝓘(ℝ).prod I) q.2))) =
            (Manifold.tangentSpaceProdEquiv q).symm
              ((0 : ℝ), (J l q.2 w : TangentSpace (𝓘(ℝ).prod I) q.2))) ∧
      (∀ l (s t : ℝ) (x : M), (l, mk φ t x) ∉ W →
        ∀ (a b : ℝ) (v : TangentSpace I x),
          J' l ((s : UnitAddCircle), mk φ t x)
              ((Manifold.tangentSpaceProdEquiv _).symm
                (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                  ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
            (Manifold.tangentSpaceProdEquiv _).symm
              (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
                ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, K₀ l ((s, t), x) v)))) := by
  have hpr : Continuous fun r : Λ × (UnitAddCircle × SmoothMappingTorus φ) ↦ (r.1, r.2.2) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  -- Prescribe the pullback of `J` over the preimages of `W` and `C` in `Λ × X_φ`.
  have hU : IsOpen {r : Λ × (UnitAddCircle × SmoothMappingTorus φ) | (r.1, r.2.2) ∈ W} :=
    hW.preimage hpr
  have hmem (l : Λ) (p : (ℝ × ℝ) × M) :
      (l, suspensionCover φ p) ∈ {r : Λ × (UnitAddCircle × SmoothMappingTorus φ) |
        (r.1, r.2.2) ∈ W} ↔ (l, mk φ p.1.2 p.2) ∈ W := by
    obtain ⟨⟨s, t⟩, x⟩ := p
    rw [suspensionCover_apply]
    rfl
  obtain ⟨J', hJ', hc, hs, hA, hbg, -⟩ := exists_suspensionAlmostComplexStructure_eqOn hσn hK₀ hs₀
    ht₀ hK₀c hU (K₁ := fun l p ↦ verticalPullback (J l) (p.1.2, p.2))
    ((contMDiffOn_verticalPullback_comp hW hJ).mono fun r hr ↦ (hmem r.1 r.2).1 hr)
    (fun l p _ ↦ by rw [Prod.snd_add, add_zero])
    (fun l p _ v ↦ by
      simpa only [Prod.snd_add] using mfderiv_symm_verticalPullback (J l) p.1.2 p.2 v)
    (fun l p hp ↦ (compatible_verticalPullback_iff (J l) hσn p.1.2 p.2).2
      (hJc l _ ((hmem l p).1 hp)))
    hσ (A := {r | (r.1, r.2.2) ∈ C}) (hC.preimage hpr) fun r hr ↦ hCW hr
  refine ⟨J', hJ', hc, hs, ?_, fun l s t x h ↦ hbg l s t x h⟩
  -- Read the prescribed values in the coordinates `(s, t, x)`.
  rintro l ⟨θ, y⟩ hq w
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨⟨t, x⟩, rfl⟩ := uncurry_mk_surjective φ y
  obtain ⟨v, rfl⟩ := (mfderivMkEquiv φ t x).surjective w
  have h₁ : (mfderivMkEquiv φ t x v : TangentSpace (𝓘(ℝ).prod I) (mk φ t x)) =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm (0, v)) :=
    (coe_mfderivMkEquiv_apply φ t x v).trans (mfderiv_mk_apply φ (by simp) t x v)
  have h₂ : (J l (mk φ t x) (mfderivMkEquiv φ t x v) : TangentSpace (𝓘(ℝ).prod I) (mk φ t x)) =
      mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm (0, verticalPullback (J l) (t, x) v)) :=
    (mfderiv_mk_verticalPullback_apply (J l) t x v).symm.trans
      (mfderiv_mk_apply φ (by simp) t x _)
  have h := hA l s t x hq 0 0 v
  rw [neg_zero] at h
  rw [h₁]
  exact h.trans (congrArg (fun w ↦ (Manifold.tangentSpaceProdEquiv
    ((s : UnitAddCircle), mk φ t x)).symm (0, w)) h₂.symm)

end Smooth

end TauCeti.SmoothMappingTorus
