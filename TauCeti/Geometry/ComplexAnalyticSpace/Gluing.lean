/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.OpenSubspace
public import Mathlib.Geometry.RingedSpace.PresheafedSpace.Gluing
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GlueMorphisms

/-!
# Gluing complex analytic spaces along open subspaces

Complex analytic spaces glue along open subspaces. Glue data of complex analytic spaces
(`TauCeti.ComplexAnalyticSpace.GlueData`) are Mathlib's glue data of locally ringed spaces
(`AlgebraicGeometry.LocallyRingedSpace.GlueData`: pieces `U i`, open immersions
`f i j : V i j ⟶ U i` and transition morphisms `t i j : V i j ⟶ V j i` satisfying the cocycle
condition), together with structure morphisms of the pieces to `Spec (ULift ℂ)` which make each
piece a complex analytic space and which are respected by the transition morphisms.

The glued locally ringed space then inherits a structure morphism to `Spec (ULift ℂ)` from the
pieces. Its charts `ι i : U i ⟶ glued` are open immersions over `Spec (ULift ℂ)` covering it, so it
satisfies the local-model condition, since that condition is local
(`TauCeti.isComplexAnalyticSpace_iff_forall_exists_isOpenImmersion`). Nilpotents are kept: the
structure sheaf of the glued space restricts on each chart to that of the piece. No Hausdorff
condition is imposed on the pieces or on the glued space. The glued space has the universal
property of the gluing among complex analytic spaces: morphisms out of it are the families of
morphisms out of the pieces which agree on the overlaps
(`TauCeti.ComplexAnalyticSpace.GlueData.desc`). The same holds for morphisms to an arbitrary locally
ringed space over `Spec (ULift ℂ)`, such as a complex scheme
(`TauCeti.ComplexAnalyticSpace.GlueData.descOver`).

Dually, morphisms of complex analytic spaces glue along an open cover of the source
(`TauCeti.ComplexAnalyticSpace.glueMorphisms`): this is
`AlgebraicGeometry.LocallyRingedSpace.glueMorphisms`, which lies over `Spec (ULift ℂ)` because
each restriction does.

## Main definitions

* `TauCeti.ComplexAnalyticSpace.GlueData`: glue data of complex analytic spaces.
* `TauCeti.ComplexAnalyticSpace.GlueData.piece D i`: the piece `U i`, as a complex analytic space.
* `TauCeti.ComplexAnalyticSpace.GlueData.glued D`: the glued complex analytic space.
* `TauCeti.ComplexAnalyticSpace.GlueData.ι D i`: the inclusion of the piece `U i` into the glued
  space.
* `TauCeti.ComplexAnalyticSpace.GlueData.descOver D p hS hp`: the morphism from the glued space to a
  locally ringed space over `Spec (ULift ℂ)` induced by morphisms out of the pieces which agree on
  the overlaps.
* `TauCeti.ComplexAnalyticSpace.GlueData.desc D g hg`: the morphism out of the glued space induced
  by morphisms out of the pieces which agree on the overlaps.
* `TauCeti.ComplexAnalyticSpace.glueMorphisms U hU f hf`: the morphism glued from morphisms on the
  members of an open cover which agree on the intersections.

## Main results

* `TauCeti.ComplexAnalyticSpace.GlueData.isOpenImmersion_ι_hom_left`: the inclusions of the pieces
  are open immersions.
* `TauCeti.ComplexAnalyticSpace.GlueData.ι_jointly_surjective`: the pieces cover the glued space.
* `TauCeti.ComplexAnalyticSpace.GlueData.ι_base_f_base_mem_range`: the overlap of `U j` with `U i`
  lies in the image of `U i`.
* `TauCeti.ComplexAnalyticSpace.GlueData.ι_desc`, `TauCeti.ComplexAnalyticSpace.GlueData.hom_ext`:
  the universal property of the glued space among complex analytic spaces.
* `TauCeti.ComplexAnalyticSpace.ofRestrict_glueMorphisms`,
  `TauCeti.ComplexAnalyticSpace.hom_ext_of_ofRestrict`: morphisms out of a complex analytic space
  are determined by, and glued from, their restrictions to the members of an open cover.
* `TauCeti.ComplexAnalyticSpace.exists_hom_comp_eq_of_forall_exists_isOpenImmersion`: a morphism to
  a locally ringed space `S` lifts through `φ : B ⟶ S`, for `φ` with unique lifts, as soon as it
  does so locally on the source.

## References

* Gerd Fischer, *Complex Analytic Geometry*, Lecture Notes in Mathematics 538, Springer, 1976,
  Chapter 0 (gluing complex spaces).
* Eberhard Freitag, *Complex Spaces*, lecture notes, 2017, Chapter II, Definitions 2.1–2.3 and
  Remark 2.4.
* Mathlib's `AlgebraicGeometry.LocallyRingedSpace.GlueData` provides the underlying gluing; the
  construction follows `AlgebraicGeometry.Scheme.GlueData`.
-/

public noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

namespace ComplexAnalyticSpace

/-- **Glue data of complex analytic spaces.** Glue data of locally ringed spaces
(`AlgebraicGeometry.LocallyRingedSpace.GlueData`), together with a structure morphism of each piece
`U i` to `Spec (ULift ℂ)` making it a complex analytic space, such that the transition morphisms
`t i j : V i j ⟶ V j i` lie over `Spec (ULift ℂ)`. -/
structure GlueData extends toLocallyRingedSpaceGlueData : LocallyRingedSpace.GlueData.{u} where
  /-- The structure morphism of the piece `U i` to `Spec (ULift ℂ)`. -/
  toSpec : ∀ i, U i ⟶ (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace
  /-- Each piece `U i` is a complex analytic space over `Spec (ULift ℂ)`. -/
  isComplexAnalyticSpace : ∀ i, IsComplexAnalyticSpace (Over.mk (toSpec i))
  /-- The transition morphisms lie over `Spec (ULift ℂ)`. -/
  t_comp_toSpec : ∀ i j, t i j ≫ f j i ≫ toSpec j = f i j ≫ toSpec i

namespace GlueData

variable (D : GlueData.{u})

local notation "𝖣" => D.toLocallyRingedSpaceGlueData.toGlueData

/-- The piece `U i` of glue data of complex analytic spaces, as a complex analytic space.

The body is exposed so that the underlying locally ringed space of `D.piece i` is definitionally
`U i` (`piece_obj_left`), as the types of the gluing maps out of `V i j` require. -/
@[expose] def piece (i : D.J) : ComplexAnalyticSpace.{u} :=
  ⟨Over.mk (D.toSpec i), D.isComplexAnalyticSpace i⟩

/-- The underlying locally ringed space of the piece `D.piece i` is `U i`. -/
@[simp]
theorem piece_obj_left (i : D.J) : (D.piece i).obj.left = D.U i :=
  (rfl)

/-- The structure morphism of the piece `D.piece i` is `D.toSpec i`. -/
@[simp]
theorem piece_obj_hom (i : D.J) : (D.piece i).obj.hom = D.toSpec i :=
  (rfl)

/-- The structure morphism of the glued locally ringed space to `Spec (ULift ℂ)`, induced by the
structure morphisms of the pieces. -/
def gluedToSpec :
    𝖣.glued ⟶ (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace :=
  Multicoequalizer.desc 𝖣.diagram _ D.toSpec fun ⟨i, j⟩ ↦
    (D.t_comp_toSpec i j).symm.trans (Category.assoc _ _ _).symm

/-- The structure morphism of the glued locally ringed space restricts on each chart to the
structure morphism of the piece. -/
@[reassoc (attr := simp)]
theorem ι_gluedToSpec (i : D.J) : 𝖣.ι i ≫ D.gluedToSpec = D.toSpec i :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- **The glued locally ringed space is a complex analytic space** over `Spec (ULift ℂ)`, since
the charts of the pieces are open immersions over `Spec (ULift ℂ)` which cover it. -/
theorem isComplexAnalyticSpace_gluedToSpec : IsComplexAnalyticSpace (Over.mk D.gluedToSpec) := by
  refine (isComplexAnalyticSpace_iff_forall_exists_isOpenImmersion _).mpr fun x ↦ ?_
  obtain ⟨i, y, rfl⟩ := D.toLocallyRingedSpaceGlueData.ι_jointly_surjective x
  exact ⟨D.piece i, Over.homMk (𝖣.ι i) (D.ι_gluedToSpec i),
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (𝖣.ι i)), y, rfl⟩

/-- **The glued complex analytic space.** The gluing of the pieces of `D` along the open subspaces
`V i j`, with the structure morphism to `Spec (ULift ℂ)` induced by those of the pieces.

The body is exposed so that the underlying locally ringed space of `D.glued` is definitionally the
gluing of locally ringed spaces (`glued_obj_left`), as the type of its charts requires. -/
@[expose] def glued : ComplexAnalyticSpace.{u} :=
  ⟨Over.mk D.gluedToSpec, D.isComplexAnalyticSpace_gluedToSpec⟩

/-- The underlying locally ringed space of the glued complex analytic space is the gluing of the
underlying locally ringed spaces. -/
@[simp]
theorem glued_obj_left : D.glued.obj.left = 𝖣.glued :=
  (rfl)

/-- The structure morphism of the glued complex analytic space is `D.gluedToSpec`. -/
@[simp]
theorem glued_obj_hom : D.glued.obj.hom = D.gluedToSpec :=
  (rfl)

/-- **The charts of the glued space.** The inclusion of the piece `U i` into the glued complex
analytic space. -/
def ι (i : D.J) : D.piece i ⟶ D.glued :=
  ObjectProperty.homMk (Over.homMk (𝖣.ι i) (D.ι_gluedToSpec i))

/-- The underlying morphism of locally ringed spaces of the chart `D.ι i` is the chart of the
gluing of locally ringed spaces. -/
@[simp]
theorem ι_hom_left (i : D.J) : (D.ι i).hom.left = 𝖣.ι i :=
  (rfl)

/-- The charts of the glued space are open immersions. -/
instance isOpenImmersion_ι_hom_left (i : D.J) :
    LocallyRingedSpace.IsOpenImmersion (D.ι i).hom.left :=
  inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (𝖣.ι i))

/-- **The pieces cover the glued space.** Every point of the glued space lies in the image of some
chart. -/
theorem ι_jointly_surjective (x : D.glued.obj.left) :
    ∃ (i : D.J) (y : (D.piece i).obj.left), (D.ι i).hom.left.base y = x :=
  D.toLocallyRingedSpaceGlueData.ι_jointly_surjective x

/-- A point of the overlap `V j i ⊆ U j` lies in the image of `U i` in the glued space. -/
theorem ι_base_f_base_mem_range (i j : D.J) (z : D.V (j, i)) :
    (D.ι j).hom.left.base ((D.f j i).base z) ∈ Set.range (D.ι i).hom.left.base := by
  have h : (D.t j i ≫ D.f i j ≫ 𝖣.ι i).base z = (D.f j i ≫ 𝖣.ι j).base z := by
    rw [𝖣.glue_condition]
  simp only [LocallyRingedSpace.comp_base, ConcreteCategory.comp_apply] at h
  rw [ι_hom_left, ι_hom_left]
  exact ⟨_, h⟩

section Over

variable {S : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace}

variable {D} in
/-- Two morphisms over `Spec (ULift ℂ)` from the glued space to a locally ringed space are equal
once they agree on every chart. -/
theorem hom_ext_over {a b : D.glued.obj ⟶ S} (h : ∀ i, (D.ι i).hom ≫ a = (D.ι i).hom ≫ b) :
    a = b :=
  Over.OverMorphism.ext <| Multicoequalizer.hom_ext _ _ _ fun i ↦
    congrArg (fun φ : (D.piece i).obj ⟶ S ↦ φ.left) (h i)

variable (p : ∀ i, D.U i ⟶ S.left) (hS : ∀ i, p i ≫ S.hom = D.toSpec i)
  (hp : ∀ i j, D.t i j ≫ D.f j i ≫ p j = D.f i j ≫ p i)

/-- Morphisms `p i : U i ⟶ S` over `Spec (ULift ℂ)` to a locally ringed space which agree on the
overlaps `V i j` induce a morphism from the glued space to `S`. -/
def descOver : D.glued.obj ⟶ S :=
  Over.homMk (Multicoequalizer.desc 𝖣.diagram _ p
      fun ⟨i, j⟩ ↦ (hp i j).symm.trans (Category.assoc _ _ _).symm) <|
    Multicoequalizer.hom_ext _ _ _ fun i ↦
      (Multicoequalizer.π_desc_assoc ..).trans ((hS i).trans (D.ι_gluedToSpec i).symm)

/-- The morphism induced by `p` restricts to `p i` on the chart of `U i`. -/
@[reassoc (attr := simp)]
theorem ι_hom_descOver (i : D.J) :
    (D.ι i).hom ≫ D.descOver p hS hp = Over.homMk (U := (D.piece i).obj) (p i) (hS i) :=
  Over.OverMorphism.ext <| Multicoequalizer.π_desc _ _ _ _ _

/-- A morphism over `Spec (ULift ℂ)` out of the glued space which restricts to `p i` on each chart
is the morphism induced by `p`. -/
theorem eq_descOver (a : D.glued.obj ⟶ S)
    (ha : ∀ i, (D.ι i).hom ≫ a = Over.homMk (U := (D.piece i).obj) (p i) (hS i)) :
    a = D.descOver p hS hp :=
  hom_ext_over fun i ↦ (ha i).trans (D.ι_hom_descOver p hS hp i).symm

end Over

variable {D} {Y : ComplexAnalyticSpace.{u}}

/-- **Two morphisms out of the glued space are equal** once they agree on every chart. -/
theorem hom_ext {a b : D.glued ⟶ Y} (h : ∀ i, D.ι i ≫ a = D.ι i ≫ b) : a = b :=
  ObjectProperty.hom_ext _ <| hom_ext_over fun i ↦ congrArg (fun φ : D.piece i ⟶ Y ↦ φ.hom) (h i)

variable (g : ∀ i, D.piece i ⟶ Y)
  (hg : ∀ i j, D.t i j ≫ D.f j i ≫ (g j).hom.left = D.f i j ≫ (g i).hom.left)

/-- **The universal property of the glued space.** Morphisms `g i : U i ⟶ Y` of complex analytic
spaces which agree on the overlaps `V i j` induce a morphism from the glued space to `Y`. -/
def desc : D.glued ⟶ Y :=
  ObjectProperty.homMk (D.descOver (fun i ↦ (g i).hom.left) (fun i ↦ Over.w (g i).hom) hg)

/-- The morphism induced by `g` restricts to `g i` on the chart of `U i`. -/
@[reassoc (attr := simp)]
theorem ι_desc (i : D.J) : D.ι i ≫ desc g hg = g i :=
  ObjectProperty.hom_ext _ <|
    D.ι_hom_descOver (fun i ↦ (g i).hom.left) (fun i ↦ Over.w (g i).hom) hg i

/-- **Uniqueness in the universal property.** A morphism out of the glued space which restricts to
`g i` on each chart is the morphism induced by `g`. -/
theorem eq_desc (a : D.glued ⟶ Y) (ha : ∀ i, D.ι i ≫ a = g i) : a = desc g hg :=
  hom_ext fun i ↦ (ha i).trans (ι_desc g hg i).symm

end GlueData

/-! ### Gluing morphisms along open covers -/

variable {X Y : ComplexAnalyticSpace.{u}} {ι : Type*} (U : ι → TopologicalSpace.Opens X.obj.left)
  (hU : ⨆ i, U i = ⊤) (f : ∀ i, X.restrict (U i) ⟶ Y)
  (hf : ∀ i j, X.obj.left.restrictHomOfLE (inf_le_left : U i ⊓ U j ≤ U i) ≫ (f i).hom.left =
    X.obj.left.restrictHomOfLE inf_le_right ≫ (f j).hom.left)

/-- **Gluing morphisms along an open cover.** Morphisms `f i : X|_{U i} ⟶ Y` of complex analytic
spaces, for an open cover `U` of `X`, which agree on the intersections `U i ⊓ U j` glue to a
morphism `X ⟶ Y`. -/
def glueMorphisms : X ⟶ Y :=
  ObjectProperty.homMk <| Over.homMk
    (LocallyRingedSpace.glueMorphisms U hU (fun i ↦ (f i).hom.left) hf) <|
    LocallyRingedSpace.hom_ext_of_ofRestrict U hU fun i ↦
      (LocallyRingedSpace.ofRestrict_glueMorphisms_assoc U hU _ hf i _).trans
        ((Over.w (f i).hom).trans (X.restrict_obj_hom (U i)))

/-- The underlying morphism of locally ringed spaces of the glued morphism is the gluing of the
underlying morphisms of locally ringed spaces. -/
@[simp]
theorem glueMorphisms_hom_left :
    (glueMorphisms U hU f hf).hom.left =
      LocallyRingedSpace.glueMorphisms U hU (fun i ↦ (f i).hom.left) hf :=
  (rfl)

/-- The morphism glued from the `f i` restricts to `f i` on each member `U i` of the cover. -/
@[reassoc (attr := simp)]
theorem ofRestrict_glueMorphisms (i : ι) : X.ofRestrict (U i) ≫ glueMorphisms U hU f hf = f i :=
  ObjectProperty.hom_ext _ <| Over.OverMorphism.ext <| by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, ofRestrict_hom_left,
      glueMorphisms_hom_left]
    exact LocallyRingedSpace.ofRestrict_glueMorphisms U hU _ hf i

include hU in
/-- **Two morphisms out of `X` are equal** once they agree on every member of an open cover of
`X`. -/
theorem hom_ext_of_ofRestrict {a b : X ⟶ Y}
    (h : ∀ i, X.ofRestrict (U i) ≫ a = X.ofRestrict (U i) ≫ b) : a = b :=
  ObjectProperty.hom_ext _ <| Over.OverMorphism.ext <|
    LocallyRingedSpace.hom_ext_of_ofRestrict U hU fun i ↦ by
      -- `(X.restrict (U i)).obj.left` is `X.obj.left.restrict _` by `restrict_obj_left`, a
      -- definitional equation, so the two morphism types agree up to unfolding only.
      have hi := congrArg (fun φ : X.restrict (U i) ⟶ Y ↦ φ.hom.left) (h i)
      simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left,
        ofRestrict_hom_left] at hi
      exact hi

/-- **Lifting through a comparison morphism is local on the source.** Let `φ : B ⟶ S` be a
morphism from a complex analytic space to a locally ringed space over `Spec (ULift ℂ)`, such that
morphisms of complex analytic spaces into `B` are determined by their composites with `φ`. A
morphism `f : A ⟶ S` from a complex analytic space factors through `φ` as soon as its restrictions
along open immersions covering `A` do. -/
theorem exists_hom_comp_eq_of_forall_exists_isOpenImmersion {A B : ComplexAnalyticSpace.{u}}
    {S : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace} (φ : B.obj ⟶ S)
    (hφ : ∀ ⦃T : ComplexAnalyticSpace.{u}⦄ (a b : T ⟶ B), a.hom ≫ φ = b.hom ≫ φ → a = b)
    (f : A.obj ⟶ S)
    (h : ∀ x : A.obj.left, ∃ (N : ComplexAnalyticSpace.{u}) (m : N ⟶ A) (l : N ⟶ B),
      LocallyRingedSpace.IsOpenImmersion m.hom.left ∧ x ∈ Set.range m.hom.left.base ∧
        l.hom ≫ φ = m.hom ≫ f) :
    ∃ l : A ⟶ B, l.hom ≫ φ = f := by
  choose N m l hm hx hl using h
  let U (x : A.obj.left) : TopologicalSpace.Opens A.obj.left :=
    ⟨Set.range (m x).hom.left.base, (hm x).base_open.isOpen_range⟩
  have hU : ⨆ x, U x = ⊤ := top_unique fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  have (x : A.obj.left) : IsIso (restrictLift (V := U x) (m x) subset_rfl) :=
    isIso_restrictLift (m x) rfl
  let g (x : A.obj.left) : A.restrict (U x) ⟶ B :=
    inv (restrictLift (V := U x) (m x) subset_rfl) ≫ l x
  have hg (x : A.obj.left) : (g x).hom ≫ φ = (A.ofRestrict (U x)).hom ≫ f := by
    have e : inv (restrictLift (V := U x) (m x) subset_rfl) ≫ m x = A.ofRestrict (U x) := by
      rw [IsIso.inv_comp_eq, restrictLift_comp_ofRestrict]
    rw [← e]
    simp only [g, ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hl]
  let r {V W : TopologicalSpace.Opens A.obj.left} (i : V ≤ W) : A.restrict V ⟶ A.restrict W :=
    restrictLift (A.ofRestrict V) ((range_ofRestrict_hom_left_base A V).trans_subset i)
  have hr {V W : TopologicalSpace.Opens A.obj.left} (i : V ≤ W) :
      (r i).hom.left = A.obj.left.restrictHomOfLE i := by
    have h₁ := congrArg (fun k ↦ k.hom.left) (restrictLift_comp_ofRestrict (A.ofRestrict V)
      ((range_ofRestrict_hom_left_base A V).trans_subset i))
    refine (cancel_mono (A.ofRestrict W).hom.left).mp (h₁.trans ?_)
    rw [ofRestrict_hom_left, ofRestrict_hom_left]
    exact (A.obj.left.restrictHomOfLE_ofRestrict i).symm
  refine ⟨glueMorphisms U hU g fun x y ↦ ?_, Over.OverMorphism.ext
    (LocallyRingedSpace.hom_ext_of_ofRestrict U hU fun x ↦ ?_)⟩
  · have key : r (inf_le_left : U x ⊓ U y ≤ U x) ≫ g x =
        r (inf_le_right : U x ⊓ U y ≤ U y) ≫ g y := by
      refine hφ _ _ ?_
      simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hg]
      rw [← ObjectProperty.FullSubcategory.comp_hom_assoc,
        ← ObjectProperty.FullSubcategory.comp_hom_assoc, restrictLift_comp_ofRestrict,
        restrictLift_comp_ofRestrict]
    rw [← hr, ← hr]
    exact congrArg (fun k ↦ k.hom.left) key
  · have e := congrArg (fun k ↦ k.left) (hg x)
    simp only [Over.comp_left, ofRestrict_hom_left] at e
    rw [Over.comp_left, glueMorphisms_hom_left]
    exact (LocallyRingedSpace.ofRestrict_glueMorphisms_assoc U hU _ _ x _).trans e

end ComplexAnalyticSpace

end TauCeti
