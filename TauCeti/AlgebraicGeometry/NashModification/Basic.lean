/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Properties
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Restrict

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
(`AlgebraicGeometry.Scheme.Modules.eq_nashModificationSection`); more generally, every morphism
to `G(r, F)` over a morphism `j` to `U` is `j ≫ σ_U`
(`AlgebraicGeometry.Scheme.Modules.eq_comp_nashModificationSection`). Consequently `π_N` is an
isomorphism over `U` (`AlgebraicGeometry.Scheme.Modules.nashModificationRestrictIso`), with no
hypothesis on `X`. When `U` is reduced, the Nash modification is reduced and its support is the
closure of `σ_U(U)`, by the general `AlgebraicGeometry.Scheme.Hom.isReduced_image` and
`AlgebraicGeometry.Scheme.Hom.range_imageι_of_isReduced`; moreover the part over `U` is dense in
it, and it does not change when `U` is replaced by a smaller open that is still dense in `U`
(`AlgebraicGeometry.Scheme.Modules.ker_nashModificationSection_of_le`, which needs only that the
smaller open is scheme-theoretically dense). For the density of the part over `U` it is enough that
the morphism `U ⟶ N(X, F, r, U)` is dominant, which also holds when the inclusion of `U` into `X` is
quasi-compact. When `F` is of finite type, `π_N` is proper, so for dense `U` with
`U ⟶ N(X, F, r, U)` dominant it is a modification of `X`.

If `s` is a section of `G(r, F) ⟶ X`, then `U.ι ≫ s = σ_U`, so `N(X, F, r, U)` lies in the closed
subscheme `s(X)` of `G(r, F)`, and `π_N` is a closed immersion. If `U` is scheme-theoretically dense
in `X`, for instance if `X` is reduced and `U` is dense, then `N(X, F, r, U) = s(X)` and `π_N` is an
isomorphism. So for such `U` the projection `π_N` is an isomorphism if and only if `F` has a finite
locally free quotient of constant rank `r`
(`AlgebraicGeometry.Scheme.Modules.isIso_nashModificationToBase_iff`). In particular it is an
isomorphism if `F` itself is finite locally free of rank `r` on all of `X`.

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

* `AlgebraicGeometry.Scheme.Modules.eq_comp_nashModificationSection`: uniqueness of `σ_U`; every
  morphism to `G(r, F)` over a morphism `j` to `U` is `j ≫ σ_U`.
* `AlgebraicGeometry.Scheme.Modules.eq_nashModificationSection`: `σ_U` is the only morphism
  `U ⟶ G(r, F)` over the inclusion of `U`.
* `AlgebraicGeometry.Scheme.Modules.isProper_nashModificationToBase`: `π_N` is proper when `F` is
  of finite type.
* `AlgebraicGeometry.Scheme.Modules.dense_preimage_nashModificationToBase`: the part of
  `N(X, F, r, U)` over `U` is dense if `U ⟶ N(X, F, r, U)` is dominant, for instance if `U` is
  reduced or its inclusion into `X` is quasi-compact.
* `AlgebraicGeometry.Scheme.Modules.isSchemeTheoreticallyDominant_preimage_nashModificationToBase`:
  the part of `N(X, F, r, U)` over an open containing `U` is scheme-theoretically dense.
* `AlgebraicGeometry.Scheme.Modules.witness_nashModificationToBase` and
  `AlgebraicGeometry.Scheme.Modules.isModification_nashModificationToBase`: if `U` is dense in
  `X` and `U ⟶ N(X, F, r, U)` is dominant, for instance if `U` is also reduced or quasi-compact in
  `X`, then `U` is a modification witness for `π_N`, and `π_N` is a modification when `F` is of
  finite type.
* `AlgebraicGeometry.Scheme.Modules.ker_nashModificationSection_of_le`: independence of the open.
* `AlgebraicGeometry.Scheme.Modules.isIso_nashModificationToBase_of_eq_top`: if `F` is finite
  locally free of rank `r` on `X`, the Nash modification along `U = X` is `X`.
* `AlgebraicGeometry.Scheme.Modules.isIso_nashModificationToBase_iff`: along a scheme-theoretically
  dense open `U`, the projection `π_N` is an isomorphism if and only if `F` has a finite locally
  free quotient of rank `r`.
* `AlgebraicGeometry.Scheme.Modules.isIso_nashModificationToBase_of_isSchemeTheoreticallyDominant`:
  this holds if `F` is finite locally free of rank `r` on `X`.
* `AlgebraicGeometry.Scheme.Modules.isIso_nashModificationToBase_of_dense`: if moreover `X` is
  reduced, the Nash modification along every dense open `U` is `X`.

## References

* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 3, for the Nash
  modification of a sheaf as the closure of the graph of `σ_U` in the Grassmannian, and Section 2,
  for the triviality criterion.
* D. Duarte and L. Núñez-Betancourt, *Nash blowups in prime characteristic*, Rev. Mat. Iberoam. 38
  (2022), Lemma 2.4, for a locally free quotient obtained from a trivial Nash blowup.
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

/-- `σ_U` is quasi-compact when the inclusion of `U` is, for instance when `X` is locally
Noetherian. -/
instance quasiCompact_nashModificationSection [QuasiCompact U.ι] :
    QuasiCompact (nashModificationSection F r U hF hr) :=
  have : QuasiCompact (nashModificationSection F r U hF hr ≫ grassmannianToBase F r) := by
    rwa [nashModificationSection_toBase]
  .of_comp _ (grassmannianToBase F r)

/-- **Uniqueness of `σ_U`.** A morphism `T ⟶ G(r, F)` lying over a morphism `j : T ⟶ U` followed
by the inclusion of `U` factors as `j ≫ σ_U`: over `U`, the Grassmannian of the finite locally free
sheaf `F|_U` of rank `r` is `U`. -/
theorem eq_comp_nashModificationSection {T : Scheme.{u}} (j : T ⟶ U)
    (f : T ⟶ grassmannian F r) (hf : f ≫ grassmannianToBase F r = j ≫ U.ι) :
    f = j ≫ nashModificationSection F r U hF hr :=
  have := FiniteLocallyFreeSheaf.isIso_grassmannianToBase_of_rank_eq ⟨_, hF⟩ hr
  grassmannian_hom_ext_of_mono F r U.ι j hf (by simp)

/-- Every morphism `U ⟶ G(r, F)` over the inclusion of `U` is the morphism `σ_U` classifying the
identity quotient of `F|_U`. -/
theorem eq_nashModificationSection (f : U.toScheme ⟶ grassmannian F r)
    (hf : f ≫ grassmannianToBase F r = U.ι) : f = nashModificationSection F r U hF hr := by
  simpa using eq_comp_nashModificationSection F r U hF hr (𝟙 _) f (by simpa using hf)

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

/-- The inclusion of the Nash modification into `G(r, F)`, followed by the structure morphism of the
Grassmannian, is the projection `π_N`. -/
@[reassoc (attr := simp)]
theorem nashModificationι_grassmannianToBase :
    nashModificationι F r U hF hr ≫ grassmannianToBase F r = nashModificationToBase F r U hF hr :=
  (rfl)

/-- The morphism `U ⟶ N(X, F, r, U)` lies over the inclusion of `U`. -/
@[reassoc (attr := simp)]
theorem toNashModification_nashModificationToBase :
    toNashModification F r U hF hr ≫ nashModificationToBase F r U hF hr = U.ι := by
  rw [← nashModificationι_grassmannianToBase, Scheme.Hom.toImage_imageι_assoc,
    nashModificationSection_toBase]

/-- The Nash modification of a sheaf on a scheme `X` over `S` is a scheme over `S` through the
projection `π_N`. -/
instance overNashModification {S : Scheme.{u}} [X.Over S] : (nashModification F r U hF hr).Over S :=
  ⟨nashModificationToBase F r U hF hr ≫ X ↘ S⟩

/-- The projection of the Nash modification to `X` is a morphism over `S`. -/
instance isOver_nashModificationToBase {S : Scheme.{u}} [X.Over S] :
    (nashModificationToBase F r U hF hr).IsOver S :=
  ⟨rfl⟩

/-- The projection of the Nash modification to `X` is separated. -/
instance isSeparated_nashModificationToBase :
    IsSeparated (nashModificationToBase F r U hF hr) := by
  rw [← nashModificationι_grassmannianToBase]
  infer_instance

/-- The projection of the Nash modification to `X` is proper when `F` is of finite type, as the
restriction of the proper structure morphism of `G(r, F)` to a closed subscheme. -/
instance isProper_nashModificationToBase [F.IsFiniteType] :
    IsProper (nashModificationToBase F r U hF hr) := by
  rw [← nashModificationι_grassmannianToBase]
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
      Category.id_comp, eq_comp_nashModificationSection F r U hF hr
        (nashModificationToBase F r U hF hr ∣_ U)
        ((nashModificationToBase F r U hF hr ⁻¹ᵁ U).ι ≫ nashModificationι F r U hF hr)
        (by rw [Category.assoc, nashModificationι_grassmannianToBase, morphismRestrict_ι])]
    simp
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

/-- Over an open `V` contained in `U`, the projection of the Nash modification is an
isomorphism. -/
theorem isIso_morphismRestrict_nashModificationToBase_of_le {V : X.Opens} (hVU : V ≤ U) :
    IsIso (nashModificationToBase F r U hF hr ∣_ V) :=
  IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
    (isIso_morphismRestrict_nashModificationToBase F r U hF hr) hVU

/-- **Trivial case.** If `F` is finite locally free of constant rank `r` on all of `X`, the
projection of the Nash modification along `U = X` is an isomorphism. -/
theorem isIso_nashModificationToBase_of_eq_top (hU : U = ⊤) :
    IsIso (nashModificationToBase F r U hF hr) := by
  subst hU
  rw [← MorphismProperty.isomorphisms.iff]
  exact IsZariskiLocalAtTarget.of_iSup_eq_top (fun _ : Unit ↦ (⊤ : X.Opens)) (by simp)
    fun _ ↦ (MorphismProperty.isomorphisms.iff _).mpr inferInstance

/-- The part of the Nash modification over `U` is dense in it if `U ⟶ N(X, F, r, U)` is dominant,
for instance if `U` is reduced or its inclusion into `X` is quasi-compact. -/
theorem dense_preimage_nashModificationToBase
    [IsDominant (toNashModification F r U hF hr)] :
    Dense (nashModificationToBase F r U hF hr ⁻¹ᵁ U : Set (nashModification F r U hF hr)) := by
  refine (toNashModification F r U hF hr).denseRange.mono ?_
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
    toNashModification_nashModificationToBase]
  exact x.property

/-- The part of the Nash modification `N(X, F, r, U)` over any open containing `U` is
scheme-theoretically dense. -/
theorem isSchemeTheoreticallyDominant_preimage_nashModificationToBase {V : X.Opens} (hUV : U ≤ V) :
    IsSchemeTheoreticallyDominant (nashModificationToBase F r U hF hr ⁻¹ᵁ V).ι := by
  refine Scheme.Opens.isSchemeTheoreticallyDominant_ι_of_range_subset
    (toNashModification F r U hF hr) ?_
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply,
    toNashModification_nashModificationToBase]
  exact hUV x.property

/-- The part of the Nash modification `N(X, F, r, U)` over `U` is scheme-theoretically dense. So the
lift `AlgebraicGeometry.Scheme.Modules.nashModificationLift` and the uniqueness of morphisms over
`X` apply to the Nash modification itself. -/
instance isSchemeTheoreticallyDominant_preimage_nashModificationToBase_self :
    IsSchemeTheoreticallyDominant (nashModificationToBase F r U hF hr ⁻¹ᵁ U).ι :=
  isSchemeTheoreticallyDominant_preimage_nashModificationToBase F r U hF hr le_rfl

/-- If `W` is scheme-theoretically dense in `U`, the part of the Nash modification `N(X, F, r, U)`
over `W` is scheme-theoretically dense. -/
theorem isSchemeTheoreticallyDominant_preimage_nashModificationToBase_of_le {W : X.Opens}
    (hWU : W ≤ U) [IsSchemeTheoreticallyDominant (X.homOfLE hWU)] :
    IsSchemeTheoreticallyDominant (nashModificationToBase F r U hF hr ⁻¹ᵁ W).ι := by
  refine Scheme.Opens.isSchemeTheoreticallyDominant_ι_of_range_subset
    (X.homOfLE hWU ≫ toNashModification F r U hF hr) ?_
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, Category.assoc,
    toNashModification_nashModificationToBase, X.homOfLE_ι]
  exact x.property

/-- If the open `U` is dense, and reduced or quasi-compact in `X`, it is a modification witness for
the projection of the Nash modification: `U` and its preimage are dense, and the projection is an
isomorphism over `U`. -/
theorem witness_nashModificationToBase [IsDominant (toNashModification F r U hF hr)]
    (hU : Dense (U : Set X)) :
    IsModification.Witness (nashModificationToBase F r U hF hr) U :=
  ⟨hU, dense_preimage_nashModificationToBase F r U hF hr, inferInstance⟩

/-- **The Nash modification is a modification.** For a quasi-coherent sheaf of finite type and a
dense open `U`, reduced or quasi-compact in `X`, the projection of the Nash modification along `U`
is a modification. -/
theorem isModification_nashModificationToBase [F.IsFiniteType]
    [IsDominant (toNashModification F r U hF hr)] (hU : Dense (U : Set X)) :
    IsModification (nashModificationToBase F r U hF hr) :=
  .of_witness _ (witness_nashModificationToBase F r U hF hr hU)

/-- The Nash modification along the empty open is empty. -/
instance isEmpty_nashModification [IsEmpty U] : IsEmpty (nashModification F r U hF hr) := by
  have : IsEmpty U.toScheme := ‹IsEmpty U›
  have (x : U.toScheme) : _root_.IsReduced (U.toScheme.presheaf.stalk x) := isEmptyElim x
  have := isReduced_of_isReduced_stalk U
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨u⟩ := (toNashModification F r U hF hr).denseRange.nonempty_iff.mpr ⟨x⟩
  exact isEmptyElim u

/-- **Independence of the open.** If `U' ≤ U` is an open that is scheme-theoretically dense in `U`
(for instance, `U` is reduced and contained in the closure of `U'`), the Nash modifications along
`U'` and along `U` are the same closed subscheme of `G(r, F)`: the morphisms `σ_{U'}` and `σ_U`
have the same kernel. -/
theorem ker_nashModificationSection_of_le {U' : X.Opens} (hle : U' ≤ U)
    [IsSchemeTheoreticallyDominant (X.homOfLE hle)]
    (hF' : Scheme.Modules.isFiniteLocallyFree U' ((Scheme.Modules.pullback U'.ι).obj F))
    (hr' : ∀ x, FiniteLocallyFreeSheaf.rank ⟨(Scheme.Modules.pullback U'.ι).obj F, hF'⟩ x = r) :
    (nashModificationSection F r U' hF' hr').ker = (nashModificationSection F r U hF hr).ker := by
  rw [← homOfLE_nashModificationSection F r U hF hr hle hF' hr',
    Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant]

section Section

variable {s : X ⟶ grassmannian F r} (hs : s ≫ grassmannianToBase F r = 𝟙 X)

include hs

/-- If the Grassmannian `G(r, F) ⟶ X` has a section `s`, the inclusion of the Nash modification into
`G(r, F)` factors through `s`: over `U` the only section is `σ_U`. -/
theorem nashModificationι_eq_nashModificationToBase_comp :
    nashModificationι F r U hF hr = nashModificationToBase F r U hF hr ≫ s :=
  TauCeti.ext_of_isSchemeTheoreticallyDominant (toNashModification F r U hF hr)
    (grassmannianToBase F r) (by simp [hs]) (by
      rw [Scheme.Hom.toImage_imageι, toNashModification_nashModificationToBase_assoc]
      exact (eq_nashModificationSection F r U hF hr _ (by simp [hs])).symm)

/-- If the Grassmannian `G(r, F) ⟶ X` has a section, the projection of the Nash modification along
any open `U` is a closed immersion. -/
theorem isClosedImmersion_nashModificationToBase_of_section :
    IsClosedImmersion (nashModificationToBase F r U hF hr) := by
  have := s.isClosedImmersion_of_comp_eq_id hs
  have : IsClosedImmersion (nashModificationToBase F r U hF hr ≫ s) := by
    rw [← nashModificationι_eq_nashModificationToBase_comp F r U hF hr hs]
    infer_instance
  exact .of_comp _ s

/-- If the Grassmannian `G(r, F) ⟶ X` has a section, the projection of the Nash modification along a
scheme-theoretically dense open `U` is an isomorphism. -/
theorem isIso_nashModificationToBase_of_section [IsSchemeTheoreticallyDominant U.ι] :
    IsIso (nashModificationToBase F r U hF hr) := by
  have := isClosedImmersion_nashModificationToBase_of_section F r U hF hr hs
  have : IsSchemeTheoreticallyDominant
      (toNashModification F r U hF hr ≫ nashModificationToBase F r U hF hr) := by
    rwa [toNashModification_nashModificationToBase]
  have := IsSchemeTheoreticallyDominant.of_comp (toNashModification F r U hF hr)
    (nashModificationToBase F r U hF hr)
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (Scheme.Hom.ker_eq_bot _)

end Section

/-- If the projection of the Nash modification of `F` along some open is an isomorphism, then `F`
has a finite locally free quotient of constant rank `r`. -/
theorem exists_epi_fixedRank_of_isIso_nashModificationToBase
    [IsIso (nashModificationToBase F r U hF hr)] :
    ∃ (E : FiniteLocallyFreeSheaf.FixedRank X r) (q : F ⟶ E.obj.obj), Epi q :=
  have hs : (inv (nashModificationToBase F r U hF hr) ≫ nashModificationι F r U hF hr) ≫
      grassmannianToBase F r = 𝟙 X := by simp
  ⟨⟨grassmannianSectionQuotient _ hs, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr
    (rank_grassmannianSectionQuotient _ hs)⟩,
    grassmannianSectionQuotientπ _ hs, inferInstance⟩

/-- **When the Nash modification is trivial.** Along a scheme-theoretically dense open `U` (for
instance, a dense open of a reduced scheme), the projection `N(X, F, r, U) ⟶ X` is an isomorphism if
and only if `F` has a finite locally free quotient of constant rank `r` on `X`. -/
theorem isIso_nashModificationToBase_iff [IsSchemeTheoreticallyDominant U.ι] :
    IsIso (nashModificationToBase F r U hF hr) ↔
      ∃ (E : FiniteLocallyFreeSheaf.FixedRank X r) (q : F ⟶ E.obj.obj), Epi q :=
  ⟨fun _ ↦ exists_epi_fixedRank_of_isIso_nashModificationToBase F r U hF hr,
    fun ⟨E, q, _⟩ ↦ isIso_nashModificationToBase_of_section F r U hF hr
      (q.grassmannianSection_toBase E.rank_apply)⟩

/-- On a reduced scheme `X`, the projection of the Nash modification along a dense open `U` is an
isomorphism if and only if `F` has a finite locally free quotient of constant rank `r`. -/
theorem isIso_nashModificationToBase_iff_of_dense [IsReduced X] (hU : Dense (U : Set X)) :
    IsIso (nashModificationToBase F r U hF hr) ↔
      ∃ (E : FiniteLocallyFreeSheaf.FixedRank X r) (q : F ⟶ E.obj.obj), Epi q :=
  have : IsDominant U.ι := Opens.isDominant_ι hU
  have : IsSchemeTheoreticallyDominant U.ι := .of_isDominant _
  isIso_nashModificationToBase_iff F r U hF hr

/-- **Trivial case.** If `F` is finite locally free of constant rank `r` on all of `X`, the
projection of the Nash modification along any scheme-theoretically dense open `U` is an
isomorphism. -/
theorem isIso_nashModificationToBase_of_isSchemeTheoreticallyDominant
    [IsSchemeTheoreticallyDominant U.ι]
    (hFX : Scheme.Modules.isFiniteLocallyFree (⊤ : X.Opens)
      ((Scheme.Modules.pullback (⊤ : X.Opens).ι).obj F))
    (hrX : ∀ x, FiniteLocallyFreeSheaf.rank
      ⟨(Scheme.Modules.pullback (⊤ : X.Opens).ι).obj F, hFX⟩ x = r) :
    IsIso (nashModificationToBase F r U hF hr) :=
  have := isIso_nashModificationToBase_of_eq_top F r ⊤ hFX hrX rfl
  (isIso_nashModificationToBase_iff F r U hF hr).mpr
    (exists_epi_fixedRank_of_isIso_nashModificationToBase F r ⊤ hFX hrX)

/-- **Trivial case.** If `X` is reduced and `F` is finite locally free of constant rank `r` on all
of `X`, the projection of the Nash modification along any dense open `U` is an isomorphism. -/
theorem isIso_nashModificationToBase_of_dense [IsReduced X]
    (hFX : Scheme.Modules.isFiniteLocallyFree (⊤ : X.Opens)
      ((Scheme.Modules.pullback (⊤ : X.Opens).ι).obj F))
    (hrX : ∀ x, FiniteLocallyFreeSheaf.rank
      ⟨(Scheme.Modules.pullback (⊤ : X.Opens).ι).obj F, hFX⟩ x = r)
    (hU : Dense (U : Set X)) :
    IsIso (nashModificationToBase F r U hF hr) :=
  have := isIso_nashModificationToBase_of_eq_top F r ⊤ hFX hrX rfl
  (isIso_nashModificationToBase_iff_of_dense F r U hF hr hU).mpr
    (exists_epi_fixedRank_of_isIso_nashModificationToBase F r ⊤ hFX hrX)

end

end AlgebraicGeometry.Scheme.Modules
