/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Groupoid.ReducedForm
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Naturality

/-!
# Naturality of the reduced form of a groupoid action

Let `Γ ⇉ M` be a Lie groupoid with a two-form `Ω` on its arrows, acting smoothly on `X` along the
momentum map `μ : X → M` and on `X'` along `μ' : X' → M`. Let `φ : X → X'` be a smooth equivariant
map (`TauCeti.GroupoidAction.IsEquivariant`): `μ' ∘ φ = μ` and `φ (g · x) = g · φ x`. Let `σ` and
`σ'` be two-forms on `X` and `X'` with `φ^* σ' = σ`. This file shows that the reduction of
`TauCeti.Geometry.Symplectic.Groupoid.ReducedForm` is natural for such maps.

* **Multiplicativity.** If `σ'` is multiplicative for the action on `X'`, then `σ = φ^* σ'` is
  multiplicative for the action on `X`, with the same `Ω`
  (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.of_isEquivariant`).
* **Restricted forms.** Let `ξ` be a regular value of `μ` and `μ'`, with levels `Z = μ⁻¹(ξ)` and
  `Z' = μ'⁻¹(ξ)` and inclusions `i` and `i'`. The restriction `φ_Z : Z → Z'` of `φ` pulls the
  restricted form back to the restricted form, `φ_Z^* (i'^* σ') = i^* σ`
  (`TauCeti.GroupoidAction.IsEquivariant.mpullback_fiberRestrict_mpullback_coe_fiber`).
* **Kernels.** Let `Ω` be nondegenerate and multiplicative, let `σ` be nondegenerate and let `σ'` be
  multiplicative for the action. The kernel of `i^* σ` at `z` is the full preimage of the kernel of
  `i'^* σ'` at `φ z` under the differential of `φ_Z`
  (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.comap_ker_bilinFormAt_mpullback_coe_fiber`). If
  `σ'` is nondegenerate too, both kernels are the orbit directions of the isotropy group `Γ_ξ`, and
  the differential of `φ_Z` carries the first onto the second
  (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.map_ker_bilinFormAt_mpullback_coe_fiber`).
* **Reduced forms.** When `Γ_ξ` acts freely and properly on `Z` and `Z'`, the induced map
  `[z] ↦ [φ z]` from `Z / Γ_ξ` to `Z' / Γ_ξ` pulls the reduced form back to the reduced form
  (`TauCeti.SmoothTwoForm.IsMultiplicativeAction.mpullback_isotropyQuotientMap_reducedForm`).
  An equivariant symplectomorphism induces a symplectomorphism of the reduced spaces
  (`isSymplectomorphism_isotropyQuotientDiffeomorph`, in the namespace
  `TauCeti.SmoothTwoForm.IsMultiplicativeAction`).

The induced maps respect identities and composites
(`TauCeti.GroupoidAction.IsEquivariant.isotropyQuotientMap_id`,
`TauCeti.GroupoidAction.IsEquivariant.isotropyQuotientMap_comp`).

## Main results

* `TauCeti.SmoothTwoForm.IsMultiplicativeAction.of_isEquivariant`: pullbacks of multiplicative
  forms along equivariant maps are multiplicative.
* `TauCeti.SmoothTwoForm.IsMultiplicativeAction.map_ker_bilinFormAt_mpullback_coe_fiber`,
  `TauCeti.SmoothTwoForm.IsMultiplicativeAction.comap_ker_bilinFormAt_mpullback_coe_fiber`:
  naturality of the kernel of the restricted form.
* `TauCeti.SmoothTwoForm.IsMultiplicativeAction.mpullback_isotropyQuotientMap_reducedForm`:
  naturality of the reduced form.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Section 14.4 (reduction of symplectic
  groupoid actions).
* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
-/

public section

noncomputable section

open CategoryTheory Function Module Manifold
open scoped Manifold ContDiff

namespace TauCeti

variable {E H E' H' EX HX EY HY : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX} [K.Boundaryless]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY] [TopologicalSpace HY]
  {L : ModelWithCorners ℝ EY HY} [L.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace HY X'] [IsManifold L ∞ X']
  {μ : X → C} {μ' : X' → C} [GroupoidAction C μ] [GroupoidAction C μ']
  [IsLieGroupoidAction I J K μ] [IsLieGroupoidAction I J L μ'] {φ : X → X'} {ξ : C}

/-! ### Restricted forms -/

variable (I J) in
/-- **Naturality of the restricted form.** Let `φ` be a smooth equivariant map with `φ^* σ' = σ`
for forms `σ` and `σ'` of any degree, and let `ξ` be a regular value of both anchors. The
restriction `φ_Z` of `φ` to the levels over `ξ`, with inclusions `i` and `i'`, satisfies
`φ_Z^* (i'^* σ') = i^* σ`. -/
theorem GroupoidAction.IsEquivariant.mpullback_fiberRestrict_mpullback_coe_fiber {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {σ : SmoothForm K X F k}
    {σ' : SmoothForm L X' F k} (hφ : GroupoidAction.IsEquivariant μ μ' φ) (hφs : ContMDiff K L ∞ φ)
    (hσ : SmoothForm.mpullback φ hφs σ' = σ) (hξ : IsRegularValue K I μ ξ)
    (hξ' : IsRegularValue L I μ' ξ) :
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ'
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ'
    SmoothForm.mpullback (hφ.fiberRestrict ξ)
        (hφ.contMDiff_fiberRestrict I J le_rfl hφs hξ hξ')
        (SmoothForm.mpullback Subtype.val
          (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ').contMDiff σ') =
      SmoothForm.mpullback Subtype.val
        (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff σ := by
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ'
  have := IsLieGroupoidAction.isManifold_fiber I J hξ
  have := IsLieGroupoidAction.isManifold_fiber I J hξ'
  rw [← hσ]
  exact SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _ (hφ.coe_comp_fiberRestrict ξ) σ'

namespace SmoothTwoForm

namespace IsMultiplicativeAction

variable {Ω : SmoothTwoForm J (Quiver.Total C)} {σ : SmoothTwoForm K X} {σ' : SmoothTwoForm L X'}

/-! ### Multiplicativity -/

/-- **Pullbacks of multiplicative forms along equivariant maps are multiplicative.** If `σ'` is
multiplicative for the action along `μ'` and `φ` is a smooth equivariant map, then `σ = φ^* σ'` is
multiplicative for the action along `μ`, with the same form `Ω` on the arrows. -/
theorem of_isEquivariant (h' : σ'.IsMultiplicativeAction Ω I μ')
    (hφ : GroupoidAction.IsEquivariant μ μ' φ) (hφs : ContMDiff K L ∞ φ)
    (hσ : SmoothForm.mpullback φ hφs σ' = σ) : σ.IsMultiplicativeAction Ω I μ := by
  subst hσ
  have hμ := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := μ)
  have hμ' := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := L) (p := μ')
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ
  let := IsLieGroupoid.actionDomainChartedSpace I J hμ'
  have := IsLieGroupoid.isManifold_actionDomain I J hμ
  have := IsLieGroupoid.isManifold_actionDomain I J hμ'
  -- The map `(g, x) ↦ (g, φ x)` of action domains intertwines the action maps through `φ`.
  let Φ : {q : Quiver.Total C × X // q.1.left = μ q.2} →
      {q : Quiver.Total C × X' // q.1.left = μ' q.2} :=
    fun q ↦ ⟨(q.val.1, φ q.val.2), q.property.trans (hφ.p_comp q.val.2).symm⟩
  have hΦ : ContMDiff 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EY - finrank ℝ E) → ℝ) ∞ Φ :=
    (IsLieGroupoid.contMDiff_actionDomain_iff I J hμ' le_rfl).2
      ⟨(IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hμ).contMDiff.fst,
        hφs.comp (IsLieGroupoid.isSubmersion_snd_actionDomain I J hμ).contMDiff⟩
  have hact : φ ∘ (fun q : {q : Quiver.Total C × X // q.1.left = μ q.2} ↦
      GroupoidAction.act q.val.1 q.val.2 q.property) =
      (fun q : {q : Quiver.Total C × X' // q.1.left = μ' q.2} ↦
        GroupoidAction.act q.val.1 q.val.2 q.property) ∘ Φ :=
    funext fun q ↦ hφ.map_act _ _ _
  have key := congrArg (SmoothForm.mpullback Φ hΦ) (isMultiplicativeAction_iff_mpullback.1 h')
  rw [isMultiplicativeAction_iff_mpullback]
  simp only [map_add, SmoothForm.mpullback_mpullback] at key ⊢
  simp only [hact]
  -- Both projections of `Φ q = (g, φ x)` are read off by unfolding `Φ`.
  exact key

/-! ### Kernels of the restricted forms -/

/-- **Equivariant maps carry the kernel of the restricted form onto the kernel.** Let `Ω` be a
nondegenerate multiplicative form on the arrows and `σ`, `σ'` nondegenerate forms multiplicative for
the two actions, let `ξ` be a regular value of `μ` and `μ'`, and let `φ` be an equivariant map
differentiable at a point `z` of the level `μ⁻¹(ξ)`. The differential at `z` of the restriction of
`φ` to the levels carries the kernel of the restriction of `σ` at `z` onto the kernel of the
restriction of `σ'` at `φ z`. No relation between `σ` and `σ'` is assumed. -/
theorem map_ker_bilinFormAt_mpullback_coe_fiber (h : σ.IsMultiplicativeAction Ω I μ)
    (h' : σ'.IsMultiplicativeAction Ω I μ') (hΩ : Ω.IsMultiplicative I) (hnd : Ω.IsNondegenerate)
    (hσnd : σ.IsNondegenerate) (hσnd' : σ'.IsNondegenerate)
    (hφ : GroupoidAction.IsEquivariant μ μ' φ) (hξ : IsRegularValue K I μ ξ)
    (hξ' : IsRegularValue L I μ' ξ) (z : {x : X // μ x = ξ}) (hφz : MDifferentiableAt K L φ z) :
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ'
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ'
    (LinearMap.ker ((SmoothForm.mpullback Subtype.val
        (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff σ).bilinFormAt z)).map
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
          𝓘(ℝ, Fin (finrank ℝ EY - finrank ℝ E) → ℝ) (hφ.fiberRestrict ξ) z).toLinearMap =
      LinearMap.ker ((SmoothForm.mpullback Subtype.val
        (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ').contMDiff σ').bilinFormAt
          (hφ.fiberRestrict ξ z)) := by
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ'
  have := IsLieGroupoidAction.isManifold_fiber I J hξ
  have := IsLieGroupoidAction.isManifold_fiber I J hξ'
  -- Both kernels are the orbit directions of the isotropy group, which `φ` intertwines.
  rw [h.ker_bilinFormAt_mpullback_coe_fiber hΩ hnd hσnd hξ z,
    h'.ker_bilinFormAt_mpullback_coe_fiber hΩ hnd hσnd' hξ' (hφ.fiberRestrict ξ z)]
  ext w
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, (hφ.mfderiv_fiberRestrict_mfderiv_smul I J hξ hξ' z hφz u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨u, rfl⟩, hφ.mfderiv_fiberRestrict_mfderiv_smul I J hξ hξ' z hφz u⟩

/-- **The kernel of the restricted form is the preimage of the kernel.** Let `Ω` be a nondegenerate
multiplicative form on the arrows, `σ'` a form multiplicative for the action along `μ'`, and `φ` a
smooth equivariant map for which `σ = φ^* σ'` is nondegenerate, and let `ξ` be a regular value of
`μ` and `μ'`. A tangent vector of the level `μ⁻¹(ξ)` at `z` is in the kernel of the restriction of
`σ` exactly when the differential of the restriction of `φ` to the levels carries it into the kernel
of the restriction of `σ'` at `φ z`. The form `σ'` may be degenerate. -/
theorem comap_ker_bilinFormAt_mpullback_coe_fiber (h' : σ'.IsMultiplicativeAction Ω I μ')
    (hΩ : Ω.IsMultiplicative I) (hnd : Ω.IsNondegenerate) (hσnd : σ.IsNondegenerate)
    (hφ : GroupoidAction.IsEquivariant μ μ' φ) (hφs : ContMDiff K L ∞ φ)
    (hσ : SmoothForm.mpullback φ hφs σ' = σ) (hξ : IsRegularValue K I μ ξ)
    (hξ' : IsRegularValue L I μ' ξ) (z : {x : X // μ x = ξ}) :
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ
    letI := IsLieGroupoidAction.fiberChartedSpace I J hξ'
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ
    haveI := IsLieGroupoidAction.isManifold_fiber I J hξ'
    (LinearMap.ker ((SmoothForm.mpullback Subtype.val
        (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ').contMDiff σ').bilinFormAt
          (hφ.fiberRestrict ξ z))).comap
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)
          𝓘(ℝ, Fin (finrank ℝ EY - finrank ℝ E) → ℝ) (hφ.fiberRestrict ξ) z).toLinearMap =
      LinearMap.ker ((SmoothForm.mpullback Subtype.val
        (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff σ).bilinFormAt z) := by
  let := IsLieGroupoid.isotropyChartedSpace I J ξ
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ'
  have := IsLieGroupoidAction.isManifold_fiber I J hξ
  have := IsLieGroupoidAction.isManifold_fiber I J hξ'
  refine le_antisymm (fun v hv ↦ LinearMap.mem_ker.2 (LinearMap.ext fun w ↦ ?_)) ?_
  · -- `(i^* σ)(v, w) = (i'^* σ')(dφ v, dφ w)`, and `dφ v` is in the kernel of `i'^* σ'`.
    rw [← hφ.mpullback_fiberRestrict_mpullback_coe_fiber I J hφs hσ hξ hξ',
      SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback, ← SmoothForm.bilinFormAt_apply]
    exact LinearMap.congr_fun (LinearMap.mem_ker.1 (Submodule.mem_comap.1 hv)) _
  · -- The kernel of `i^* σ` consists of orbit directions, which `dφ` carries to orbit directions.
    rw [(h'.of_isEquivariant hφ hφs hσ).ker_bilinFormAt_mpullback_coe_fiber hΩ hnd hσnd hξ z]
    rintro _ ⟨u, rfl⟩
    exact h'.range_mfderiv_smul_le_ker_bilinFormAt_mpullback_coe_fiber hξ' (hφ.fiberRestrict ξ z)
      ⟨u, (hφ.mfderiv_fiberRestrict_mfderiv_smul I J hξ hξ' z
        (hφs.mdifferentiable (by simp) z.val) u).symm⟩

/-! ### Reduced forms -/

variable [ProperSMul (Isotropy C ξ) {x : X // μ x = ξ}]
  [IsCancelSMul (Isotropy C ξ) {x : X // μ x = ξ}]
  [ProperSMul (Isotropy C ξ) {x : X' // μ' x = ξ}]
  [IsCancelSMul (Isotropy C ξ) {x : X' // μ' x = ξ}]

/-- **Naturality of the reduced form.** Let `φ : X → X'` be a smooth equivariant map with
`φ^* σ' = σ`, for forms `σ` and `σ'` multiplicative for the two actions, and let `ξ` be a regular
value of `μ` and `μ'` at which the isotropy group `Γ_ξ` acts freely and properly on both levels.
The induced map `[z] ↦ [φ z]` from `μ⁻¹(ξ) / Γ_ξ` to `μ'⁻¹(ξ) / Γ_ξ` pulls the reduced form of `σ'`
back to the reduced form of `σ`. -/
theorem mpullback_isotropyQuotientMap_reducedForm (h : σ.IsMultiplicativeAction Ω I μ)
    (h' : σ'.IsMultiplicativeAction Ω I μ') (hφ : GroupoidAction.IsEquivariant μ μ' φ)
    (hφs : ContMDiff K L ∞ φ) (hσ : SmoothForm.mpullback φ hφs σ' = σ)
    (hξ : IsRegularValue K I μ ξ) (hξ' : IsRegularValue L I μ' ξ) :
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ'
    haveI := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
    haveI := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ'
    SmoothForm.mpullback (hφ.isotropyQuotientMap ξ)
        (hφ.contMDiff_isotropyQuotientMap I J le_rfl hφs hξ hξ') (h'.reducedForm hξ') =
      h.reducedForm hξ := by
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ
  let := IsLieGroupoidAction.fiberChartedSpace I J hξ'
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ'
  have := IsLieGroupoidAction.isManifold_fiber I J hξ
  have := IsLieGroupoidAction.isManifold_fiber I J hξ'
  have := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
  have := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ'
  have hq := IsLieGroupoidAction.isSubmersion_quotientMk_isotropy I J hξ
  exact SmoothForm.mpullback_eq_of_mpullback_eq
    (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ).contMDiff hq.contMDiff
    (IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I J hξ').contMDiff
    (IsLieGroupoidAction.isSubmersion_quotientMk_isotropy I J hξ').contMDiff
    (h.mpullback_quotientMk_reducedForm hξ) (h'.mpullback_quotientMk_reducedForm hξ')
    Quotient.mk''_surjective (hq.surjective_mfderiv (by simp))
    (hφ.contMDiff_fiberRestrict I J le_rfl hφs hξ hξ')
    (hφ.mpullback_fiberRestrict_mpullback_coe_fiber I J hφs hσ hξ hξ')
    (hφ.contMDiff_isotropyQuotientMap I J le_rfl hφs hξ hξ')
    (hφ.isotropyQuotientMap_comp_quotientMk ξ)

/-- **Equivariant symplectomorphisms induce symplectomorphisms of the reduced spaces.** Let
`e : X → X'` be an equivariant diffeomorphism that is a symplectomorphism from `σ` to `σ'`, for
forms multiplicative for the two actions, and let `ξ` be a regular value of `μ` and `μ'` at which
the isotropy group `Γ_ξ` acts freely and properly on both levels. The induced diffeomorphism
`[z] ↦ [e z]` from `μ⁻¹(ξ) / Γ_ξ` to `μ'⁻¹(ξ) / Γ_ξ` is a symplectomorphism of the reduced forms. -/
theorem isSymplectomorphism_isotropyQuotientDiffeomorph (h : σ.IsMultiplicativeAction Ω I μ)
    (h' : σ'.IsMultiplicativeAction Ω I μ') {e : X ≃ₘ⟮K, L⟯ X'}
    (he : GroupoidAction.IsEquivariant μ μ' e) (hσ : σ.IsSymplectomorphism σ' e)
    (hξ : IsRegularValue K I μ ξ) (hξ' : IsRegularValue L I μ' ξ) :
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
    letI := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ'
    haveI := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
    haveI := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ'
    (h.reducedForm hξ).IsSymplectomorphism (h'.reducedForm hξ')
      (he.isotropyQuotientDiffeomorph I J hξ hξ') := by
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ
  let := IsLieGroupoidAction.isotropyQuotientChartedSpace I J hξ'
  have := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ
  have := IsLieGroupoidAction.isManifold_isotropyQuotient I J hξ'
  rw [isSymplectomorphism_iff_mpullback_eq] at hσ ⊢
  exact (SmoothForm.mpullback_congr _ _ (he.coe_isotropyQuotientDiffeomorph I J hξ hξ') _).trans
    (h.mpullback_isotropyQuotientMap_reducedForm h' he e.contMDiff hσ hξ hξ')

end IsMultiplicativeAction

end SmoothTwoForm

end TauCeti
