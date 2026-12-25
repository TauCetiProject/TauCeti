/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
public import TauCeti.AlgebraicGeometry.NashModification.Basic

import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# The universal property of the Nash modification

Let `F` be a quasi-coherent sheaf on a scheme `X` which is finite locally free of constant rank `r`
over an open `U`, and let `N = N(X, F, r, U)` be its Nash modification, with projection
`π_N : N ⟶ X` and rank-`r` quotient `π_N^* F ⟶ L_F` classified by the inclusion `N ⟶ G(r, F)`.

Let `h : Z ⟶ X` be a morphism such that `h⁻¹(U)` is scheme-theoretically dense in `Z`; for a reduced
`Z` it suffices that `h⁻¹(U)` is dense (`AlgebraicGeometry.Opens.isDominant_ι` and
`AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_isDominant`).
Over `h⁻¹(U)` every morphism `Z ⟶ G(r, F)` lying over `h` is `σ_U` composed with the restriction of
`h`, since over `U` the Grassmannian of `F` is `U` itself. As `G(r, F)` is separated over `X`, two
morphisms `Z ⟶ G(r, F)` over `h` are therefore equal
(`AlgebraicGeometry.Scheme.Modules.grassmannian_hom_ext_of_isSchemeTheoreticallyDominant`). In
particular `h^* F` has, up to unique isomorphism, at most one finite locally free quotient of
constant rank `r`
(`AlgebraicGeometry.Scheme.Modules.existsUnique_iso_comp_eq_of_isSchemeTheoreticallyDominant`).

If `q : h^* F ⟶ Q` is such a quotient, its classifying morphism `Z ⟶ G(r, F)` agrees with `σ_U` on
the dense `h⁻¹(U)`, so it factors through the scheme-theoretic image `N` of `σ_U`. This is the
**universal property of the Nash modification**: there is a morphism
`AlgebraicGeometry.Scheme.Modules.nashModificationLift : Z ⟶ N` over `X` along which `L_F` pulls
back to `Q` (`AlgebraicGeometry.Scheme.Modules.nashModificationLiftQuotientIso`), and it is the
only morphism `Z ⟶ N` over `X` (`AlgebraicGeometry.Scheme.Modules.eq_nashModificationLift`): the
uniqueness needs no condition on quotients.

If moreover `U` is reduced and `h` is surjective, the lift is an isomorphism exactly when the
classifying morphism `Z ⟶ G(r, F)` is a closed immersion
(`AlgebraicGeometry.Scheme.Modules.isIso_nashModificationLift_iff`). Surjectivity is needed: for
`X` the disjoint union of two copies of a nonempty scheme `Y`, `F` free of rank `r`, `U = X` and
`Z` one of the two copies, the classifying morphism is a closed immersion but the lift is not
surjective. Reducedness of `U` is needed: for `X = U = Spec k[ε]/(ε²)`, `F = 𝒪_X` and `r = 1` the
Nash modification is `X`, and for `Z = Spec k` the morphism classifying the identity quotient of
`h^* F = 𝒪_Z` is a closed immersion, while the lift is the closed immersion `Spec k ⟶ X`, which is
not an isomorphism.

The density hypothesis is needed. On the affine line `X = Spec k[x]` with `F = 𝒪 ⊕ 𝒪/(x)`, `r = 1`
and `U = D(x)`, the Nash modification is `X` with `L_F = 𝒪`, the quotient by the torsion summand.
For `Z = Spec k` mapping to the origin, `h⁻¹(U)` is empty, and the quotient `(a, b) ↦ b` of
`h^* F = k²` is not the pullback of `L_F` along the only morphism `Z ⟶ N` over `X`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.nashModificationLift`: the morphism `Z ⟶ N(X, F, r, U)` over
  `X` defined by a finite locally free quotient of `h^* F` of constant rank `r`.
* `AlgebraicGeometry.Scheme.Modules.nashModificationLiftQuotientIso`: the pullback of `L_F` along
  it is the given quotient.

## Main results

* `AlgebraicGeometry.Scheme.Modules.grassmannian_hom_ext_of_isSchemeTheoreticallyDominant`:
  morphisms `Z ⟶ G(r, F)` over `h` are unique.
* `AlgebraicGeometry.Scheme.Modules.existsUnique_iso_comp_eq_of_isSchemeTheoreticallyDominant`:
  uniqueness of the finite locally free quotients of `h^* F` of rank `r`.
* `AlgebraicGeometry.Scheme.Modules.nashModification_hom_ext` and
  `AlgebraicGeometry.Scheme.Modules.eq_nashModificationLift`: uniqueness of morphisms
  `Z ⟶ N(X, F, r, U)` over `h`.
* `AlgebraicGeometry.Scheme.Modules.isIso_nashModificationLift_iff`: the isomorphism criterion.

## References

* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Sections 2 and 3.
* G. González-Sprinberg, *Résolution de Nash des points doubles rationnels*, Ann. Inst. Fourier
  32 (1982), 111–178, §1.2.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] (r : ℕ) (U : X.Opens)
  (hF : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback U.ι).obj F))
  (hr : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pullback U.ι).obj F, hF⟩ x = r)
  {Z : Scheme.{u}} {h : Z ⟶ X}

/-- Over `h⁻¹(U)`, a morphism `Z ⟶ G(r, F)` over `h : Z ⟶ X` is `σ_U` composed with the
restriction of `h`. -/
theorem preimage_ι_comp_eq_nashModificationSection (f : Z ⟶ grassmannian F r)
    (hf : f ≫ grassmannianToBase F r = h) :
    (h ⁻¹ᵁ U).ι ≫ f = h ∣_ U ≫ nashModificationSection F r U hF hr :=
  eq_comp_nashModificationSection F r U hF hr (h ∣_ U) _ (by
    rw [Category.assoc, hf, morphismRestrict_ι])

include hF hr in
/-- **Uniqueness of morphisms to the Grassmannian over a dense preimage of `U`.** If `h⁻¹(U)` is
scheme-theoretically dense in `Z`, two morphisms `Z ⟶ G(r, F)` over `h` are equal. -/
theorem grassmannian_hom_ext_of_isSchemeTheoreticallyDominant
    [IsSchemeTheoreticallyDominant (h ⁻¹ᵁ U).ι] {f₁ f₂ : Z ⟶ grassmannian F r}
    (hf₁ : f₁ ≫ grassmannianToBase F r = h) (hf₂ : f₂ ≫ grassmannianToBase F r = h) :
    f₁ = f₂ :=
  TauCeti.ext_of_isSchemeTheoreticallyDominant (h ⁻¹ᵁ U).ι (grassmannianToBase F r)
    (hf₁.trans hf₂.symm)
    ((preimage_ι_comp_eq_nashModificationSection F r U hF hr f₁ hf₁).trans
      (preimage_ι_comp_eq_nashModificationSection F r U hF hr f₂ hf₂).symm)

include hF hr in
/-- **Uniqueness of the quotient.** If `h⁻¹(U)` is scheme-theoretically dense in `Z`, any two
finite locally free quotients of `h^* F` of constant rank `r` are isomorphic, by a unique
isomorphism compatible with the projections from `h^* F`. -/
theorem existsUnique_iso_comp_eq_of_isSchemeTheoreticallyDominant
    [IsSchemeTheoreticallyDominant (h ⁻¹ᵁ U).ι] {Q₁ Q₂ : FiniteLocallyFreeSheaf Z}
    (q₁ : (pullback h).obj F ⟶ Q₁.obj) (q₂ : (pullback h).obj F ⟶ Q₂.obj) [Epi q₁] [Epi q₂]
    (hq₁ : ∀ z, Q₁.rank z = r) (hq₂ : ∀ z, Q₂.rank z = r) :
    ∃! e : Q₁.obj ≅ Q₂.obj, q₁ ≫ e.hom = q₂ := by
  have heq : q₁.grassmannianClassifyingHom hq₁ = q₂.grassmannianClassifyingHom hq₂ :=
    grassmannian_hom_ext_of_isSchemeTheoreticallyDominant F r U hF hr (h := h) (by simp) (by simp)
  have h₁ : q₁ ≫ (q₁.grassmannianClassifiedQuotientIso hq₁).inv =
      h.grassmannianClassifiedQuotientπ (q₁.grassmannianClassifyingHom hq₁) (by simp) := by
    rw [Iso.comp_inv_eq, Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom]
  refine ⟨(q₁.grassmannianClassifiedQuotientIso hq₁).symm ≪≫
    q₂.grassmannianClassifiedQuotientIsoOfEq hq₂ _ _ heq, ?_, fun e he ↦ ?_⟩
  · dsimp only
    rw [Iso.trans_hom, Iso.symm_hom, reassoc_of% h₁,
      Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom]
  · ext1
    rw [← cancel_epi q₁, he, Iso.trans_hom, Iso.symm_hom, reassoc_of% h₁,
      Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom]

/-- **Uniqueness of morphisms to the Nash modification.** If `h⁻¹(U)` is scheme-theoretically dense
in `Z`, two morphisms `Z ⟶ N(X, F, r, U)` over `h` are equal. -/
theorem nashModification_hom_ext [IsSchemeTheoreticallyDominant (h ⁻¹ᵁ U).ι]
    {f₁ f₂ : Z ⟶ nashModification F r U hF hr}
    (hf₁ : f₁ ≫ nashModificationToBase F r U hF hr = h)
    (hf₂ : f₂ ≫ nashModificationToBase F r U hF hr = h) : f₁ = f₂ := by
  rw [← cancel_mono (nashModificationι F r U hF hr)]
  exact grassmannian_hom_ext_of_isSchemeTheoreticallyDominant F r U hF hr (h := h)
    (by rw [Category.assoc, nashModificationι_grassmannianToBase, hf₁])
    (by rw [Category.assoc, nashModificationι_grassmannianToBase, hf₂])

variable {Q : FiniteLocallyFreeSheaf Z} (q : (pullback h).obj F ⟶ Q.obj) [Epi q]
  (hq : ∀ z, Q.rank z = r) [IsSchemeTheoreticallyDominant (h ⁻¹ᵁ U).ι]

/-- **The universal property of the Nash modification.** For `h : Z ⟶ X` with `h⁻¹(U)`
scheme-theoretically dense in `Z`, the morphism `Z ⟶ N(X, F, r, U)` over `X` defined by a finite
locally free quotient `q : h^* F ⟶ Q` of constant rank `r`: the factorization through
`N(X, F, r, U)` of the morphism `Z ⟶ G(r, F)` classifying `q`. -/
def nashModificationLift : Z ⟶ nashModification F r U hF hr :=
  IsClosedImmersion.lift (nashModificationι F r U hF hr) (q.grassmannianClassifyingHom hq) (by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.Hom.ker_le_ker_of_comp_eq (h ⁻¹ᵁ U).ι _ (h ∣_ U) _
      (preimage_ι_comp_eq_nashModificationSection F r U hF hr _ (by simp)))

/-- The lift followed by the inclusion of the Nash modification into `G(r, F)` is the morphism
classifying `q`. -/
@[reassoc (attr := simp)]
theorem nashModificationLift_nashModificationι :
    nashModificationLift F r U hF hr q hq ≫ nashModificationι F r U hF hr =
      q.grassmannianClassifyingHom hq :=
  IsClosedImmersion.lift_fac _ _ _

/-- The lift lies over `h`. -/
@[reassoc (attr := simp)]
theorem nashModificationLift_nashModificationToBase :
    nashModificationLift F r U hF hr q hq ≫ nashModificationToBase F r U hF hr = h := by
  rw [← nashModificationι_grassmannianToBase, nashModificationLift_nashModificationι_assoc,
    Hom.grassmannianClassifyingHom_toBase]

/-- Over `h⁻¹(U)`, the lift is the restriction of `h` followed by `U ⟶ N(X, F, r, U)`. -/
@[reassoc (attr := simp)]
theorem preimage_ι_nashModificationLift :
    (h ⁻¹ᵁ U).ι ≫ nashModificationLift F r U hF hr q hq =
      h ∣_ U ≫ toNashModification F r U hF hr := by
  rw [← cancel_mono (nashModificationι F r U hF hr), Category.assoc,
    nashModificationLift_nashModificationι, Category.assoc, Scheme.Hom.toImage_imageι]
  exact preimage_ι_comp_eq_nashModificationSection F r U hF hr _ (by simp)

/-- **The lift is unique.** Every morphism `Z ⟶ N(X, F, r, U)` over `h` is the lift defined by
`q`. -/
theorem eq_nashModificationLift (f : Z ⟶ nashModification F r U hF hr)
    (hf : f ≫ nashModificationToBase F r U hF hr = h) :
    f = nashModificationLift F r U hF hr q hq :=
  nashModification_hom_ext F r U hF hr hf (nashModificationLift_nashModificationToBase ..)

/-- **The lift pulls `L_F` back to `Q`.** The pullback along the lift of the rank-`r` quotient of
`π_N^* F` classified by the inclusion of `N(X, F, r, U)` into `G(r, F)` is `Q`, compatibly with the
projections from `h^* F`
(`AlgebraicGeometry.Scheme.Modules.pullback_map_nashModificationLiftQuotientIso_hom`). -/
def nashModificationLiftQuotientIso :
    (pullback (nashModificationLift F r U hF hr q hq)).obj
        ((nashModificationToBase F r U hF hr).grassmannianClassifiedQuotient
          (nashModificationι F r U hF hr) (nashModificationι_grassmannianToBase F r U hF hr)).obj ≅
      Q.obj :=
  (Hom.grassmannianClassifiedQuotientPullbackIso (nashModificationLift F r U hF hr q hq)
      (nashModificationLift_nashModificationToBase F r U hF hr q hq)
      (nashModificationι F r U hF hr) (nashModificationι_grassmannianToBase F r U hF hr)
      (q.grassmannianClassifyingHom_toBase hq)
      (nashModificationLift_nashModificationι F r U hF hr q hq)).symm ≪≫
    q.grassmannianClassifiedQuotientIso hq

/-- Under `nashModificationLiftQuotientIso`, the pullback along the lift of the projection onto
`L_F` is `q`. -/
@[reassoc (attr := simp)]
theorem pullback_map_nashModificationLiftQuotientIso_hom :
    (pullbackCongr (nashModificationLift_nashModificationToBase F r U hF hr q hq).symm).hom.app F ≫
        (pullbackComp (nashModificationLift F r U hF hr q hq)
          (nashModificationToBase F r U hF hr)).inv.app F ≫
        (pullback (nashModificationLift F r U hF hr q hq)).map
          ((nashModificationToBase F r U hF hr).grassmannianClassifiedQuotientπ
            (nashModificationι F r U hF hr) (nashModificationι_grassmannianToBase F r U hF hr)) ≫
        (nashModificationLiftQuotientIso F r U hF hr q hq).hom =
      q := by
  rw [nashModificationLiftQuotientIso, Iso.trans_hom, Iso.symm_hom,
    ← Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPullbackIso_hom_assoc _
      (nashModificationLift_nashModificationToBase F r U hF hr q hq) _ _
      (q.grassmannianClassifyingHom_toBase hq)
      (nashModificationLift_nashModificationι F r U hF hr q hq),
    Iso.hom_inv_id_assoc, Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom]

/-- **When the lift is an isomorphism.** If `U` is reduced and `h` is surjective, the lift
`Z ⟶ N(X, F, r, U)` is an isomorphism exactly when the morphism `Z ⟶ G(r, F)` classifying `q` is a
closed immersion. -/
theorem isIso_nashModificationLift_iff [IsReduced U] [Surjective h] :
    IsIso (nashModificationLift F r U hF hr q hq) ↔
      IsClosedImmersion (q.grassmannianClassifyingHom hq) := by
  let f := nashModificationLift F r U hF hr q hq
  let π := nashModificationToBase F r U hF hr
  rw [← nashModificationLift_nashModificationι F r U hF hr q hq, IsClosedImmersion.comp_iff]
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  -- The closed range of the lift contains the dense part of `N(X, F, r, U)` over `U`: a point `z`
  -- there is hit by any `y` with `h y = π_N z`, as `π_N` is injective over `U`.
  have hsurj : Function.Surjective f := by
    refine Set.range_eq_univ.mp (Set.eq_univ_of_univ_subset ?_)
    rw [← (dense_preimage_nashModificationToBase F r U hF hr).closure_eq]
    refine f.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr fun z hz ↦ ?_
    obtain ⟨y, hy⟩ := h.surjective (π z)
    have hfy : π (f y) = π z := by
      rw [← Scheme.Hom.comp_apply, nashModificationLift_nashModificationToBase, hy]
    have hfyU : f y ∈ π ⁻¹ᵁ U := by
      rw [Scheme.Hom.mem_preimage, hfy]
      exact hz
    refine ⟨y, congrArg Subtype.val ((π ∣_ U).isOpenEmbedding.injective
      (a₁ := (⟨f y, hfyU⟩ : (π ⁻¹ᵁ U).toScheme)) (a₂ := (⟨z, hz⟩ : (π ⁻¹ᵁ U).toScheme))
      (Subtype.ext ?_))⟩
    exact (morphismRestrict_base_coe π U _).trans
      (hfy.trans (morphismRestrict_base_coe π U (⟨z, hz⟩ : (π ⁻¹ᵁ U).toScheme)).symm)
  have : Surjective f := ⟨hsurj⟩
  exact isIso_of_isClosedImmersion_of_surjective f

end

end AlgebraicGeometry.Scheme.Modules
