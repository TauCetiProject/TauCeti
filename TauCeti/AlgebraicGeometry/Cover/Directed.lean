/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Presentation

/-!
# Locally directed open covers

The members of a basis of the topology of a scheme `S` form an open cover of `S`, which is locally
directed in the sense of `AlgebraicGeometry.Scheme.Cover.LocallyDirected` when they are ordered by
inclusion.

Every open cover `𝒰` of a scheme `S` is refined by the open cover of `S` by the opens contained in
the image of a member of `𝒰`. These opens form a basis of the topology of `S`, so ordering them by
inclusion makes this refinement locally directed, with a thin index category. Constructions that
need a locally directed cover, such as gluing along
`AlgebraicGeometry.Scheme.Cover.RelativeGluingData`, thereby apply over an arbitrary open cover.

The affine opens of `S` form such a locally directed cover, `S.directedAffineCover`. Pulling it
back along a scheme `X` over `S` and lifting Mathlib's colimit of a locally directed open cover,
`AlgebraicGeometry.Scheme.OpenCover.isColimitCoconeOfLocallyDirected`, to `Over S` shows that `X`
is the colimit, in `Over S`, of its restrictions `X ×_S U` to the affine opens `U` of `S`.

## Main declarations

* `AlgebraicGeometry.Scheme.openCoverOfIsBasis`: the open cover of `S` by the members of a basis of
  its topology, ordered by inclusion and locally directed.
* `AlgebraicGeometry.Scheme.OpenCover.directedRefinement`: the open cover of `S` by the opens
  contained in the image of a member of `𝒰`, ordered by inclusion and locally directed.
* `AlgebraicGeometry.Scheme.OpenCover.fromDirectedRefinement`: the refinement morphism to `𝒰`.
* `AlgebraicGeometry.Scheme.colimitPresentationAffineOpens`: a scheme over `S` is the colimit of
  its restrictions to the affine opens of `S`.
* `AlgebraicGeometry.Scheme.hom_ext_of_fromSpec`: morphisms out of a scheme `Y` agree once they
  agree on `Spec Γ(Y, U)` for every affine open `U` of `Y`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

section IsBasis

variable {S : Scheme.{u}} {P : S.Opens → Prop}
  (hP : TopologicalSpace.Opens.IsBasis {U : S.Opens | P U})

/-- The open cover of `S` by the members of a basis of its topology, indexed by these opens. -/
@[expose, simps! I₀ X f]
def openCoverOfIsBasis : S.OpenCover :=
  S.openCoverOfIsOpenCover (fun U : Subtype P ↦ U.val) hP.isOpenCover

/-- The image of the member of the cover indexed by `U` is `U`. -/
@[simp]
theorem opensRange_openCoverOfIsBasis_f (U : (openCoverOfIsBasis hP).I₀) :
    ((openCoverOfIsBasis hP).f U).opensRange = U.val :=
  -- The map of the cover at `U` is `U.val.ι` by `openCoverOfIsBasis_f`, which cannot be rewritten
  -- because its source object also occurs in `Hom.opensRange`.
  U.val.opensRange_ι

/-- The members of a basis are ordered by inclusion. -/
instance instPreorderOpenCoverOfIsBasis : Preorder (openCoverOfIsBasis hP).I₀ :=
  inferInstanceAs (Preorder (Subtype P))

theorem openCoverOfIsBasis_le_iff {U V : (openCoverOfIsBasis hP).I₀} : U ≤ V ↔ U.val ≤ V.val :=
  Iff.rfl

/-- The open cover by the members of a basis is locally directed by inclusion. -/
noncomputable instance instLocallyDirectedOpenCoverOfIsBasis :
    (openCoverOfIsBasis hP).LocallyDirected :=
  .ofIsBasisOpensRange
    (fun {U V} ↦ by
      simp only [opensRange_openCoverOfIsBasis_f]
      exact (openCoverOfIsBasis_le_iff hP).symm)
    (by
      simp only [opensRange_openCoverOfIsBasis_f]
      -- The index type of the cover is `Subtype P` (`openCoverOfIsBasis_I₀`), so the range is
      -- that of `Subtype.val` on `Subtype P`.
      convert hP using 1
      exact Subtype.range_val_subtype)

/-- The transition maps of the cover by the members of a basis are the inclusions. -/
@[simp]
theorem openCoverOfIsBasis_trans {U V : (openCoverOfIsBasis hP).I₀} (h : U ⟶ V) :
    (openCoverOfIsBasis hP).trans h = S.homOfLE (leOfHom h) :=
  (cancel_mono V.val.ι).mp (((openCoverOfIsBasis hP).trans_map h).trans (S.homOfLE_ι _).symm)

end IsBasis

namespace OpenCover

variable {S : Scheme.{u}} (𝒰 : S.OpenCover)

/-- The opens contained in the image of a member of `𝒰` form a basis of the topology of `S`. -/
theorem isBasis_setOf_le_opensRange :
    TopologicalSpace.Opens.IsBasis {V : S.Opens | ∃ i, V ≤ (𝒰.f i).opensRange} := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  exact fun {U x} hx ↦ ⟨U ⊓ (𝒰.f (𝒰.idx x)).opensRange, ⟨𝒰.idx x, inf_le_right⟩,
    ⟨hx, 𝒰.covers x⟩, inf_le_left⟩

/-- The open cover of `S` by the opens contained in the image of a member of `𝒰`, indexed by these
opens. -/
@[expose, simps! I₀ X f]
def directedRefinement : S.OpenCover := openCoverOfIsBasis 𝒰.isBasis_setOf_le_opensRange

/-- The opens of the directed refinement are ordered by inclusion. -/
instance : Preorder 𝒰.directedRefinement.I₀ :=
  inferInstanceAs (Preorder {V : S.Opens // ∃ i, V ≤ (𝒰.f i).opensRange})

theorem directedRefinement_le_iff {V W : 𝒰.directedRefinement.I₀} : V ≤ W ↔ V.val ≤ W.val :=
  Iff.rfl

/-- The opens contained in the image of a member of `𝒰` form a basis of the topology of `S`, so
the directed refinement is locally directed by inclusion. -/
noncomputable instance : 𝒰.directedRefinement.LocallyDirected :=
  inferInstanceAs (openCoverOfIsBasis 𝒰.isBasis_setOf_le_opensRange).LocallyDirected

/-- Every open of the directed refinement lies over a member of `𝒰`: the directed refinement
refines `𝒰`. -/
noncomputable def fromDirectedRefinement :
    𝒰.directedRefinement.toPreZeroHypercover.Hom 𝒰.toPreZeroHypercover where
  s₀ V := V.property.choose
  h₀ V := IsOpenImmersion.lift (𝒰.f V.property.choose) V.val.ι (by
    have h : (V.val : Set S) ⊆ (𝒰.f V.property.choose).opensRange := V.property.choose_spec
    rwa [← Scheme.Opens.range_ι V.val] at h)
  w₀ _ := IsOpenImmersion.lift_fac _ _ _

end OpenCover

variable (S : Scheme.{u}) (X : Over S)

/-- A scheme `X` over `S` is the colimit, in `Over S`, of its restrictions `X ×_S U` to the affine
opens `U` of `S`, ordered by inclusion, with the projections `X ×_S U ⟶ X`. -/
@[expose] noncomputable def colimitPresentationAffineOpens : ColimitPresentation S.affineOpens X :=
  let 𝒱 : X.left.OpenCover := S.directedAffineCover.pullback₁ X.hom
  { diag := _
    ι := (Over.liftCocone 𝒱.coconeOfLocallyDirected X.hom).ι
    isColimit := Over.isColimitLiftCocone _ X.hom
      (Scheme.OpenCover.isColimitCoconeOfLocallyDirected 𝒱) }

/-- The restriction of `X` to the affine open `U` is `X ×_S U`, lying over `S` through `X`. -/
@[simp]
theorem colimitPresentationAffineOpens_diag_obj (U : S.affineOpens) :
    (S.colimitPresentationAffineOpens X).diag.obj U =
      Over.mk (pullback.fst X.hom U.val.ι ≫ X.hom) :=
  rfl

/-- The transition maps of the presentation are the base changes of the inclusions of affine
opens. -/
@[simp]
theorem colimitPresentationAffineOpens_diag_map_left {U V : S.affineOpens} (f : U ⟶ V) :
    ((S.colimitPresentationAffineOpens X).diag.map f).left =
      pullback.map X.hom U.val.ι X.hom V.val.ι (𝟙 _) (S.homOfLE (leOfHom f)) (𝟙 _)
        (by simp) (by simp) :=
  rfl

/-- The colimit injections of the presentation are the projections `X ×_S U ⟶ X`. -/
@[reassoc (attr := simp)]
theorem colimitPresentationAffineOpens_ι_app_left (U : S.affineOpens) :
    ((S.colimitPresentationAffineOpens X).ι.app U).left = pullback.fst X.hom U.val.ι :=
  rfl

/-- Morphisms out of a scheme `Y` agree when they agree on `Spec Γ(Y, U)` for every affine open
`U` of `Y`. -/
theorem hom_ext_of_fromSpec {Y Z : Scheme.{u}} {f g : Y ⟶ Z}
    (h : ∀ U : Y.affineOpens, U.property.fromSpec ≫ f = U.property.fromSpec ≫ g) : f = g := by
  refine Y.directedAffineCover.hom_ext _ _ fun U ↦ ?_
  have hU : U.val.ι ≫ f = U.val.ι ≫ g := by
    rw [← U.property.isoSpec_hom_fromSpec, Category.assoc, Category.assoc, h U]
  -- The map of `directedAffineCover` at `U` is `U.ι`; the dependent source object blocks `rw`.
  exact Scheme.directedAffineCover_f Y U ▸ hU

end AlgebraicGeometry.Scheme
