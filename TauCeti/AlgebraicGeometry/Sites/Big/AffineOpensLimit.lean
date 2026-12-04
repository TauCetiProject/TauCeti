/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.Topology.Sheaves.Adapted

/-!
# A big Zariski sheaf is the limit of its values on affine opens

Let `S` be a scheme and `F` a sheaf of sets on the big Zariski site `Over S`. For a scheme `X` over
`S`, the opens `U` of `X`, as schemes over `S` through `X`, form a presheaf `U ↦ F(U)` on the
topological space of `X`, and this presheaf is a sheaf. As the affine opens of `X` form a basis of
its topology, `F(X)` is therefore the limit of the values `F(U)` over the poset of affine opens `U`
of `X`, with the restriction maps along the inclusions `U ⟶ X` as projections. This index poset
is small, unlike the category of all affine schemes over `X`.

## Main declarations

* `AlgebraicGeometry.Scheme.overOpensFunctor`: the opens of `X` as schemes over `S`.
* `AlgebraicGeometry.Scheme.isSheaf_overOpensFunctor_op_comp`: a big Zariski sheaf restricts to
  a sheaf on the opens of `X`.
* `AlgebraicGeometry.Scheme.affineOpensCone`,
  `AlgebraicGeometry.Scheme.isLimitAffineOpensCone`: `F(X)` is the limit of the `F(U)` over the
  affine opens `U` of `X`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe w u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} (X : Over S)

/-- The opens `U` of a scheme `X` over `S`, as schemes over `S` through the inclusion
`U ⟶ X`, with the inclusions of opens as morphisms. -/
@[expose, implicit_reducible, simps! obj_left obj_hom map_left]
noncomputable def overOpensFunctor : X.left.Opens ⥤ Over S where
  obj U := Over.mk (U.ι ≫ X.hom)
  map i := Over.homMk (X.left.homOfLE i.le) (by simp)
  map_id U := by ext1; exact Scheme.homOfLE_rfl _ _
  map_comp i j := by ext1; simp

variable {X}

/-- Two morphisms into opens `U` and `V` of `X` that agree as morphisms into `X` factor through
`U ⊓ V`. -/
theorem exists_overOpensFunctor_inf {Z : Over S} {U V : X.left.Opens}
    (a : Z ⟶ (overOpensFunctor X).obj U) (b : Z ⟶ (overOpensFunctor X).obj V)
    (h : a.left ≫ U.ι = b.left ≫ V.ι) :
    ∃ k : Z ⟶ (overOpensFunctor X).obj (U ⊓ V),
      k ≫ (overOpensFunctor X).map (homOfLE inf_le_left) = a ∧
        k ≫ (overOpensFunctor X).map (homOfLE inf_le_right) = b := by
  have hr : Set.range (a.left ≫ U.ι) ⊆ Set.range (U ⊓ V).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Opens.range_ι, Opens.coe_inf]
    refine ⟨?_, ?_⟩
    · exact (Opens.range_ι U).subset ⟨a.left z, rfl⟩
    · rw [h]
      exact (Opens.range_ι V).subset ⟨b.left z, rfl⟩
  let l := IsOpenImmersion.lift (U ⊓ V).ι (a.left ≫ U.ι) hr
  have hl : l ≫ (U ⊓ V).ι = a.left ≫ U.ι := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.homMk l ?_, ?_, ?_⟩
  · change l ≫ (U ⊓ V).ι ≫ X.hom = Z.hom
    rw [reassoc_of% hl]
    exact Over.w a
  · ext1
    apply (cancel_mono U.ι).1
    simpa using hl
  · ext1
    apply (cancel_mono V.ι).1
    simpa [h] using hl

variable (X)

/-- **A big Zariski sheaf restricts to a sheaf on the opens of `X`.** A family of opens `Uᵢ` of `X`
is a Zariski covering of `⋃ Uᵢ` in `Over S`, and sections on the `Uᵢ` that agree on the
intersections `Uᵢ ⊓ Uⱼ` are compatible in `Over S`, since a morphism into both `Uᵢ` and `Uⱼ`
factors through `Uᵢ ⊓ Uⱼ`. -/
theorem isSheaf_overOpensFunctor_op_comp (F : Sheaf (zariskiTopology.over S) (Type w)) :
    TopCat.Presheaf.IsSheaf ((overOpensFunctor X).op ⋙ F.obj) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
  intro ι U sf hsf
  have hmem : Sieve.ofArrows (fun i ↦ (overOpensFunctor X).obj (U i))
      (fun i ↦ (overOpensFunctor X).map (Opens.leSupr U i)) ∈
        (zariskiTopology.over S) ((overOpensFunctor X).obj (iSup U)) := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact (Scheme.Opens.iSupOpenCover U).mem_grothendieckTopology
  have hF := (Presieve.isSheafFor_iff_generate _).2
    ((isSheaf_iff_isSheaf_of_type _ F.obj).1 F.property _ hmem)
  refine (Presieve.isSheafFor_arrows_iff _ _).1 hF sf fun i j Z a b hab ↦ ?_
  obtain ⟨k, rfl, rfl⟩ := exists_overOpensFunctor_inf a b (by
    simpa using congrArg (fun f ↦ f.left ≫ Scheme.Opens.ι (iSup U)) hab)
  simp only [op_comp, Functor.map_comp_apply]
  exact congrArg (F.obj.map k.op) (hsf i j)

/-- The affine opens of `X`, as schemes over `S`. -/
@[expose, implicit_reducible, simps! obj_left obj_hom map_left]
noncomputable def affineOpensFunctor : X.left.affineOpens ⥤ Over S where
  obj U := (overOpensFunctor X).obj U.val
  map f := (overOpensFunctor X).map (homOfLE (leOfHom f))

/-- The cone exhibiting `F(X)` as the limit of the values `F(U)` on the affine opens `U` of `X`,
with the restriction maps along the inclusions `U ⟶ X` as projections. -/
@[expose, simps pt]
noncomputable def affineOpensCone (F : (Over S)ᵒᵖ ⥤ Type w) :
    Cone ((affineOpensFunctor X).op ⋙ F) where
  pt := F.obj (op X)
  π :=
    { app U := F.map (Over.homMk U.unop.val.ι : (affineOpensFunctor X).obj U.unop ⟶ X).op
      naturality U V f := by
        dsimp
        rw [Category.id_comp, ← Functor.map_comp, ← op_comp]
        congr 2
        ext1
        simp }

/-- The projection of `affineOpensCone` at `U` is restriction along the inclusion `U ⟶ X`. -/
theorem affineOpensCone_π_app (F : (Over S)ᵒᵖ ⥤ Type w) (U : X.left.affineOpensᵒᵖ) :
    (affineOpensCone X F).π.app U =
      F.map (Over.homMk U.unop.val.ι : (affineOpensFunctor X).obj U.unop ⟶ X).op :=
  (rfl)

/-- The index category of the limit in `TopCat.Presheaf.IsAdapted` at `⊤`, for the affine opens
of `X`: the affine opens of `X`, each lying below `⊤`. -/
private abbrev AffineOpensBelowTop :=
  StructuredArrow (op (⊤ : X.left.Opens))
    (inducedFunctor (Subtype.val : X.left.affineOpens → X.left.Opens)).op

/-- An affine open of `X`, as an object of the category of affine opens with all inclusions. -/
private abbrev affineOpensToInduced (U : X.left.affineOpens) :
    InducedCategory X.left.Opens (Subtype.val : X.left.affineOpens → X.left.Opens) :=
  U

/-- An affine open of `X`, as an affine open below `⊤`. -/
private abbrev affineOpensBelowTopMk (U : X.left.affineOpens) : AffineOpensBelowTop X :=
  StructuredArrow.mk (Y := op (affineOpensToInduced X U)) (homOfLE le_top : U.val ⟶ ⊤).op

/-- The affine opens of `X` as the affine opens below `⊤`. -/
private noncomputable def affineOpensToBelowTop : X.left.affineOpensᵒᵖ ⥤ AffineOpensBelowTop X where
  obj U := affineOpensBelowTopMk X U.unop
  map {U V} f := StructuredArrow.homMk (f := affineOpensBelowTopMk X U.unop)
    (f' := affineOpensBelowTopMk X V.unop)
    (InducedCategory.homMk (homOfLE (show V.unop.val ≤ U.unop.val from leOfHom f.unop))).op
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  map_id _ := StructuredArrow.hom_ext _ _
    (Quiver.Hom.unop_inj (InducedCategory.hom_ext (Subsingleton.elim _ _)))
  map_comp _ _ := StructuredArrow.hom_ext _ _
    (Quiver.Hom.unop_inj (InducedCategory.hom_ext (Subsingleton.elim _ _)))

/-- Both index categories are thin, and every affine open lies below `⊤`. -/
private theorem isEquivalence_affineOpensToBelowTop : (affineOpensToBelowTop X).IsEquivalence where
  faithful := ⟨fun _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩
  full := ⟨fun {U V} φ ↦ ⟨(homOfLE (show V.unop ≤ U.unop from φ.right.unop.hom.le)).op,
    StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj (InducedCategory.hom_ext
      (Subsingleton.elim _ _)))⟩⟩
  essSurj := ⟨fun g ↦ ⟨op g.right.unop,
    ⟨StructuredArrow.isoMk (f := affineOpensBelowTopMk X g.right.unop) (Iso.refl _)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))⟩⟩⟩

/-- `X` is the open `⊤` of `X`, as a scheme over `S`. -/
noncomputable def overOpensFunctorTopIso : X ≅ (overOpensFunctor X).obj ⊤ :=
  Over.isoMk X.left.topIso.symm (by simp)

/-- **A big Zariski sheaf is the limit of its values on affine opens.** For a Zariski sheaf `F` on
schemes over `S` and a scheme `X` over `S`, the restriction maps along the inclusions `U ⟶ X` of
the affine opens of `X` exhibit `F(X)` as the limit of the `F(U)` over the poset of affine opens
`U` of `X`. -/
noncomputable def isLimitAffineOpensCone (F : Sheaf (zariskiTopology.over S) (Type w)) :
    IsLimit (affineOpensCone X F.obj) := by
  have hA := ((isSheaf_overOpensFunctor_op_comp X F).isAdapted
    X.left.isBasis_affineOpens).some (op ⊤)
  have := isEquivalence_affineOpensToBelowTop X
  have hA' := hA.whiskerEquivalence (affineOpensToBelowTop X).asEquivalence
  refine IsLimit.equivOfNatIsoOfIso
    (NatIso.ofComponents (G := (affineOpensFunctor X).op ⋙ F.obj) (fun _ ↦ Iso.refl _)
      fun f ↦ ?_) _ (affineOpensCone X F.obj) ?_ hA'
  · exact (Category.id_comp _).symm
  · refine Cone.ext (F.obj.mapIso (overOpensFunctorTopIso X).op) fun U ↦ ?_
    change F.obj.map ((overOpensFunctor X).map (homOfLE le_top)).op ≫ 𝟙 _ ≫ 𝟙 _ =
      F.obj.map (overOpensFunctorTopIso X).hom.op ≫
        F.obj.map (Over.homMk U.unop.val.ι : (affineOpensFunctor X).obj U.unop ⟶ X).op
    rw [Category.comp_id, Category.comp_id, ← Functor.map_comp, ← op_comp]
    congr 2
    ext1
    apply (cancel_mono (Scheme.Opens.ι (⊤ : X.left.Opens))).1
    simp [overOpensFunctorTopIso]

end AlgebraicGeometry.Scheme
