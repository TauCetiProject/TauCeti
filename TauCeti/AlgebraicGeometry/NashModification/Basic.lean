/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Properties
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# The Nash modification of a sheaf

Let `F` be a quasi-coherent `𝒪_X`-module on a scheme `X`, `r` a natural number and `U` an open of
`X` over which `F` is finite locally free of constant rank `r`. The identity of `F|_U` is then a
rank-`r` quotient of `F|_U`, so it is classified by a morphism
`σ_U : U ⟶ G(r, F)` to the relative Grassmannian of rank-`r` quotients of `F`, lying over the
inclusion of `U` (`AlgebraicGeometry.Scheme.Modules.nashModificationSection`). The **Nash
modification** `N(X, F, r, U)` is the scheme-theoretic image of `σ_U`, a closed subscheme of
`G(r, F)`, with the restriction `π_N : N ⟶ X` of the structure morphism of the Grassmannian
(`AlgebraicGeometry.Scheme.Modules.nashModification`,
`AlgebraicGeometry.Scheme.Modules.nashModificationToBase`). Applied to the sheaf of differentials
of a variety and its smooth locus, the construction gives the Nash blowup, which replaces each
point by the limits of the tangent spaces at nearby smooth points.

Over `U` the Grassmannian of the finite locally free sheaf `F|_U` of rank `r` is `U` itself, so
`σ_U` is the only morphism `U ⟶ G(r, F)` over the inclusion of `U`
(`AlgebraicGeometry.Scheme.Modules.eq_nashModificationSection`). Consequently `π_N` is an
isomorphism over `U` (`AlgebraicGeometry.Scheme.Modules.nashModificationRestrictIso`), with no
hypothesis on `X`. When `U` is reduced, the Nash modification is reduced, its support is the
closure of `σ_U(U)`, the part over `U` is dense in it, and it does not change when `U` is replaced
by a smaller open that is still dense in `U`
(`AlgebraicGeometry.Scheme.Modules.ker_nashModificationSection_of_le`). When `F` is of finite type,
`π_N` is proper. If `F` is finite locally free of rank `r` on all of `X`, then `π_N` is an
isomorphism.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.nashModificationSection F r U hF hr`: the morphism
  `σ_U : U ⟶ G(r, F)` classifying the identity quotient of `F|_U`.
* `AlgebraicGeometry.Scheme.Modules.nashModification F r U hF hr`: the Nash modification
  `N(X, F, r, U)`, the scheme-theoretic image of `σ_U`, with its closed immersion
  `AlgebraicGeometry.Scheme.Modules.nashModificationι` into `G(r, F)`, the morphism
  `AlgebraicGeometry.Scheme.Modules.toNashModification` from `U`, and the projection
  `AlgebraicGeometry.Scheme.Modules.nashModificationToBase` to `X`.
* `AlgebraicGeometry.Scheme.Modules.nashModificationRestrictIso`: the part of `N(X, F, r, U)` over
  `U` is `U`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.eq_nashModificationSection`: uniqueness of `σ_U`.
* `AlgebraicGeometry.Scheme.Modules.isProper_nashModificationToBase`: `π_N` is proper when `F` is
  of finite type.
* `AlgebraicGeometry.Scheme.Modules.range_nashModificationι` and
  `AlgebraicGeometry.Scheme.Modules.dense_preimage_nashModificationToBase`: for reduced `U`, the
  support of `N(X, F, r, U)` is the closure of `σ_U(U)`, and the part over `U` is dense.
* `AlgebraicGeometry.Scheme.Modules.ker_nashModificationSection_of_le`: independence of the open.
* `AlgebraicGeometry.Scheme.Modules.isIso_nashModificationToBase_of_eq_top`: if `F` is finite
  locally free of rank `r` on `X`, the Nash modification is `X`.

## References

* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 3, for the Nash
  modification of a sheaf as the closure of the graph of `σ_U` in the Grassmannian.
* G. González-Sprinberg, *Résolution de Nash des points doubles rationnels*, Ann. Inst. Fourier
  32 (1982), 111–178, §1.1.
* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] (r : ℕ) (U : X.Opens)
  (hF : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback U.ι).obj F))
  (hr : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pullback U.ι).obj F, hF⟩ x = r)

/-- The morphism `σ_U : U ⟶ G(r, F)` classifying the identity quotient of `F|_U`, for an open `U`
over which `F` is finite locally free of constant rank `r`. It lies over the inclusion of `U`
(`AlgebraicGeometry.Scheme.Modules.nashModificationSection_toBase`) and is the only morphism
`U ⟶ G(r, F)` that does (`AlgebraicGeometry.Scheme.Modules.eq_nashModificationSection`). -/
def nashModificationSection : U.toScheme ⟶ grassmannian F r :=
  Scheme.Modules.Hom.grassmannianClassifyingHom (Q := ⟨_, hF⟩)
    (𝟙 ((Scheme.Modules.pullback U.ι).obj F)) hr

/-- The morphism `σ_U` lies over the inclusion of `U`. -/
@[reassoc (attr := simp)]
theorem nashModificationSection_toBase :
    nashModificationSection F r U hF hr ≫ grassmannianToBase F r = U.ι :=
  Scheme.Modules.Hom.grassmannianClassifyingHom_toBase _ _

include hF hr in
/-- Two morphisms to `G(r, F)` lying over the same morphism `T ⟶ U ⟶ X` are equal: over `U`, the
Grassmannian of the finite locally free sheaf `F|_U` of rank `r` is `U`. -/
private theorem nashModification_hom_ext {T : Scheme.{u}} {a b : T ⟶ grassmannian F r} (j : T ⟶ U)
    (ha : a ≫ grassmannianToBase F r = j ≫ U.ι) (hb : b ≫ grassmannianToBase F r = j ≫ U.ι) :
    a = b :=
  have := FiniteLocallyFreeSheaf.isIso_grassmannianToBase_of_rank_eq ⟨_, hF⟩ hr
  grassmannian_hom_ext_of_isIso F r U.ι j ha hb

/-- **Uniqueness of `σ_U`.** Every morphism `U ⟶ G(r, F)` over the inclusion of `U` is the
morphism classifying the identity quotient of `F|_U`. -/
theorem eq_nashModificationSection (f : U.toScheme ⟶ grassmannian F r)
    (hf : f ≫ grassmannianToBase F r = U.ι) : f = nashModificationSection F r U hF hr :=
  nashModification_hom_ext F r U hF hr (𝟙 _) (by simpa using hf) (by simp)

/-- For opens `U' ≤ U` over which `F` is finite locally free of rank `r`, the morphism `σ_{U'}`
is the restriction of `σ_U`. -/
theorem homOfLE_nashModificationSection {U' : X.Opens} (hle : U' ≤ U)
    (hF' : Scheme.Modules.isFiniteLocallyFree U' ((Scheme.Modules.pullback U'.ι).obj F))
    (hr' : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pullback U'.ι).obj F, hF'⟩ x = r) :
    X.homOfLE hle ≫ nashModificationSection F r U hF hr = nashModificationSection F r U' hF' hr' :=
  eq_nashModificationSection F r U' hF' hr' _ (by simp)

/-- The **Nash modification** `N(X, F, r, U)` of a quasi-coherent sheaf `F` along an open `U`
over which `F` is finite locally free of constant rank `r`: the scheme-theoretic image of the
morphism `σ_U : U ⟶ G(r, F)` classifying the identity quotient of `F|_U`. -/
abbrev nashModification : Scheme.{u} :=
  (nashModificationSection F r U hF hr).image

/-- The closed immersion of the Nash modification into the relative Grassmannian `G(r, F)`. -/
abbrev nashModificationι : nashModification F r U hF hr ⟶ grassmannian F r :=
  (nashModificationSection F r U hF hr).imageι

/-- The morphism from `U` to the Nash modification `N(X, F, r, U)`; composed with the inclusion of
`N(X, F, r, U)` into `G(r, F)` it is `σ_U`. -/
abbrev toNashModification : U.toScheme ⟶ nashModification F r U hF hr :=
  (nashModificationSection F r U hF hr).toImage

/-- The projection `π_N : N(X, F, r, U) ⟶ X` of the Nash modification, the restriction of the
structure morphism of the relative Grassmannian `G(r, F)`. -/
def nashModificationToBase : nashModification F r U hF hr ⟶ X :=
  nashModificationι F r U hF hr ≫ grassmannianToBase F r

/-- The projection of the Nash modification is the inclusion into `G(r, F)` followed by the
structure morphism of the Grassmannian. -/
theorem nashModificationToBase_def :
    nashModificationToBase F r U hF hr =
      nashModificationι F r U hF hr ≫ grassmannianToBase F r :=
  (rfl)

/-- The morphism `U ⟶ N(X, F, r, U)` lies over the inclusion of `U`. -/
@[reassoc (attr := simp)]
theorem toNashModification_nashModificationToBase :
    toNashModification F r U hF hr ≫ nashModificationToBase F r U hF hr = U.ι := by
  rw [nashModificationToBase_def, Scheme.Hom.toImage_imageι_assoc,
    nashModificationSection_toBase]

/-- The projection of the Nash modification to `X` is separated. -/
instance isSeparated_nashModificationToBase :
    IsSeparated (nashModificationToBase F r U hF hr) := by
  rw [nashModificationToBase_def]
  infer_instance

/-- The projection of the Nash modification to `X` is proper when `F` is of finite type, as the
restriction of the proper structure morphism of `G(r, F)` to a closed subscheme. -/
instance isProper_nashModificationToBase [F.IsFiniteType] :
    IsProper (nashModificationToBase F r U hF hr) := by
  rw [nashModificationToBase_def]
  infer_instance

/-- **The Nash modification is `U` over `U`.** The part `π_N⁻¹(U)` of the Nash modification over
`U` is isomorphic to `U` by the restriction of `π_N`; its inverse is the corestriction of the
morphism `U ⟶ N(X, F, r, U)`. No hypothesis on `X` is needed. -/
def nashModificationRestrictIso :
    (nashModificationToBase F r U hF hr ⁻¹ᵁ U).toScheme ≅ U where
  hom := nashModificationToBase F r U hF hr ∣_ U
  inv := IsOpenImmersion.lift (nashModificationToBase F r U hF hr ⁻¹ᵁ U).ι
    (toNashModification F r U hF hr) (Set.range_subset_iff.mpr fun x ↦ by
      rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage,
        ← Scheme.Hom.comp_apply, toNashModification_nashModificationToBase]
      exact x.property)
  hom_inv_id := by
    rw [← cancel_mono ((nashModificationToBase F r U hF hr ⁻¹ᵁ U).ι ≫
      nashModificationι F r U hF hr), Category.assoc, IsOpenImmersion.lift_fac_assoc,
      Category.id_comp]
    refine nashModification_hom_ext F r U hF hr (nashModificationToBase F r U hF hr ∣_ U) ?_ ?_
    · simp
    · rw [Category.assoc, ← nashModificationToBase_def, morphismRestrict_ι]
  inv_hom_id := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc,
      toNashModification_nashModificationToBase, Category.id_comp]

/-- The isomorphism `π_N⁻¹(U) ≅ U` is the restriction of `π_N`. -/
@[simp]
theorem nashModificationRestrictIso_hom :
    (nashModificationRestrictIso F r U hF hr).hom = nashModificationToBase F r U hF hr ∣_ U :=
  (rfl)

/-- The inverse of `π_N⁻¹(U) ≅ U`, followed by the inclusion of `π_N⁻¹(U)`, is the morphism
`U ⟶ N(X, F, r, U)`. -/
@[reassoc (attr := simp)]
theorem nashModificationRestrictIso_inv_ι :
    (nashModificationRestrictIso F r U hF hr).inv ≫
        (nashModificationToBase F r U hF hr ⁻¹ᵁ U).ι =
      toNashModification F r U hF hr :=
  IsOpenImmersion.lift_fac _ _ _

/-- The restriction of `π_N` over `U` is an isomorphism. -/
instance isIso_morphismRestrict_nashModificationToBase :
    IsIso (nashModificationToBase F r U hF hr ∣_ U) :=
  (nashModificationRestrictIso F r U hF hr).isIso_hom

/-- **Trivial case.** If `F` is finite locally free of constant rank `r` on all of `X`, the
projection of the Nash modification along `U = X` is an isomorphism. -/
theorem isIso_nashModificationToBase_of_eq_top (hU : U = ⊤) :
    IsIso (nashModificationToBase F r U hF hr) := by
  subst hU
  rw [← MorphismProperty.isomorphisms.iff]
  exact IsZariskiLocalAtTarget.of_iSup_eq_top (fun _ : Unit ↦ (⊤ : X.Opens)) (by simp)
    fun _ ↦ (MorphismProperty.isomorphisms.iff _).mpr inferInstance

section Reduced

variable [IsReduced U]

/-- The kernel of `σ_U`, which cuts out the Nash modification in `G(r, F)`, is the vanishing ideal
of the closure of `σ_U(U)` when `U` is reduced. -/
theorem ker_nashModificationSection :
    (nashModificationSection F r U hF hr).ker =
      Scheme.IdealSheafData.vanishingIdeal
        (.closure (Set.range (nashModificationSection F r U hF hr))) :=
  (nashModificationSection F r U hF hr).ker_eq_vanishingIdeal_closure_range

/-- The Nash modification along a reduced open is reduced. -/
instance isReduced_nashModification : IsReduced (nashModification F r U hF hr) := by
  rw [nashModification, Scheme.Hom.image, ker_nashModificationSection]
  infer_instance

/-- The support of the Nash modification along a reduced open is the closure of `σ_U(U)`. -/
theorem range_nashModificationι :
    Set.range (nashModificationι F r U hF hr) =
      closure (Set.range (nashModificationSection F r U hF hr)) := by
  rw [nashModificationι, Scheme.IdealSheafData.range_subschemeι, ker_nashModificationSection,
    Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_closure]

/-- The morphism from a reduced open `U` to the Nash modification along it is dominant. -/
instance isDominant_toNashModification : IsDominant (toNashModification F r U hF hr) where
  denseRange := by
    let σ := nashModificationSection F r U hF hr
    rw [denseRange_iff_closure_range,
      σ.imageι.isEmbedding.closure_eq_preimage_closure_image, ← Set.univ_subset_iff,
      ← Set.image_subset_iff, Set.image_univ, ← Set.range_comp, ← TopCat.coe_comp,
      ← Scheme.Hom.comp_base, σ.toImage_imageι]
    exact (range_nashModificationι F r U hF hr).le

/-- The part of the Nash modification over a reduced open `U` is dense in it. -/
theorem dense_preimage_nashModificationToBase :
    Dense (nashModificationToBase F r U hF hr ⁻¹ᵁ U : Set (nashModification F r U hF hr)) := by
  refine (toNashModification F r U hF hr).denseRange.mono ?_
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
    toNashModification_nashModificationToBase]
  exact x.property

/-- **Independence of the open.** If `U' ≤ U` is an open whose closure contains `U`, the Nash
modifications along `U'` and along a reduced `U` are the same closed subscheme of `G(r, F)`: the
morphisms `σ_{U'}` and `σ_U` have the same kernel. -/
theorem ker_nashModificationSection_of_le {U' : X.Opens} (hle : U' ≤ U)
    (hdense : (U : Set X) ⊆ closure U')
    (hF' : Scheme.Modules.isFiniteLocallyFree U' ((Scheme.Modules.pullback U'.ι).obj F))
    (hr' : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pullback U'.ι).obj F, hF'⟩ x = r) :
    (nashModificationSection F r U' hF' hr').ker = (nashModificationSection F r U hF hr).ker := by
  have : IsReduced U' := isReduced_of_isOpenImmersion (X.homOfLE hle)
  rw [ker_nashModificationSection, ker_nashModificationSection,
    ← homOfLE_nashModificationSection F r U hF hr hle hF' hr']
  congr 1
  refine TopologicalSpace.Closeds.ext (subset_antisymm ?_ ?_)
  · exact closure_mono (Set.range_subset_iff.mpr fun x ↦ ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩)
  · refine closure_minimal ?_ isClosed_closure
    -- The points of `U` lying in `U'` are dense in `U`.
    have hd : Dense (Set.range (X.homOfLE hle)) := by
      refine Subtype.dense_iff.mpr (hdense.trans (closure_mono fun y hy ↦ ?_))
      exact ⟨⟨y, hle hy⟩, ⟨⟨y, hy⟩, X.homOfLE_apply' hle y hy⟩, rfl⟩
    refine ((nashModificationSection F r U hF hr).continuous.range_subset_closure_image_dense
      hd).trans (closure_mono ?_)
    rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base]

end Reduced

end

end AlgebraicGeometry.Scheme.Modules
