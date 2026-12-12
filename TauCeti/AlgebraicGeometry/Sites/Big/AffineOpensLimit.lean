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
`U ⟶ X`, with the inclusions of opens as morphisms: Mathlib's `Scheme.restrictFunctor` followed by
composition with the structure morphism of `X`. -/
@[expose, implicit_reducible, simps! obj_left obj_hom map_left]
noncomputable def overOpensFunctor : X.left.Opens ⥤ Over S :=
  X.left.restrictFunctor ⋙ Over.map X.hom

variable {X}

/-- Two morphisms into opens `U` and `V` of `X` that agree as morphisms into an open `W` containing
both factor through `U ⊓ V`, which is the pullback of `U` and `V` over `W`. -/
theorem exists_overOpensFunctor_inf {Z : Over S} {U V W : X.left.Opens} (hU : U ≤ W) (hV : V ≤ W)
    (a : Z ⟶ (overOpensFunctor X).obj U) (b : Z ⟶ (overOpensFunctor X).obj V)
    (h : a ≫ (overOpensFunctor X).map (homOfLE hU) = b ≫ (overOpensFunctor X).map (homOfLE hV)) :
    ∃ k : Z ⟶ (overOpensFunctor X).obj (U ⊓ V),
      k ≫ (overOpensFunctor X).map (homOfLE inf_le_left) = a ∧
        k ≫ (overOpensFunctor X).map (homOfLE inf_le_right) = b := by
  have hpb := isPullback_opens_inf_le hU hV
  let l : Z.left ⟶ ((overOpensFunctor X).obj (U ⊓ V)).left :=
    hpb.lift a.left b.left (congrArg CommaMorphism.left h)
  have hl : l ≫ ((overOpensFunctor X).map (homOfLE inf_le_left)).left = a.left :=
    hpb.lift_fst _ _ _
  refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl, Over.OverMorphism.ext (hpb.lift_snd _ _ _)⟩
  rw [← Over.w ((overOpensFunctor X).map (homOfLE inf_le_left)), ← Category.assoc, hl]
  exact Over.w a

variable (X)

/-- **A big Zariski sheaf restricts to a sheaf on the opens of `X`.** For a Zariski sheaf `F` on
schemes over `S`, the presheaf `U ↦ F(U)` on the topological space of `X` is a sheaf. -/
theorem isSheaf_overOpensFunctor_op_comp (F : Sheaf (zariskiTopology.over S) (Type w)) :
    TopCat.Presheaf.IsSheaf ((overOpensFunctor X).op ⋙ F.obj) := by
  -- A family of opens `Uᵢ` is a Zariski covering of `⋃ Uᵢ` in `Over S`, and sections on the `Uᵢ`
  -- that agree on the `Uᵢ ⊓ Uⱼ` are compatible in `Over S`, since a morphism into both `Uᵢ` and
  -- `Uⱼ` factors through `Uᵢ ⊓ Uⱼ`.
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
  intro ι U sf hsf
  have hmem : Sieve.ofArrows (fun i ↦ (overOpensFunctor X).obj (U i))
      (fun i ↦ (overOpensFunctor X).map (Opens.leISup U i)) ∈
        (zariskiTopology.over S) ((overOpensFunctor X).obj (iSup U)) := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact (Scheme.Opens.iSupOpenCover U).mem_grothendieckTopology
  have hF := (Presieve.isSheafFor_iff_generate _).2
    ((isSheaf_iff_isSheaf_of_type _ F.obj).1 F.property _ hmem)
  refine (Presieve.isSheafFor_arrows_iff _ _).1 hF sf fun i j Z a b hab ↦ ?_
  obtain ⟨k, rfl, rfl⟩ :=
    exists_overOpensFunctor_inf (Opens.leISup U i).le (Opens.leISup U j).le a b hab
  simp only [op_comp, Functor.map_comp_apply]
  exact congrArg (F.obj.map k.op) (hsf i j)

/-- The affine opens of `X`, as schemes over `S`: the inclusion of the affine opens into all opens,
followed by `overOpensFunctor X`. -/
@[expose, implicit_reducible, simps! obj_left obj_hom map_left]
noncomputable def affineOpensFunctor : X.left.affineOpens ⥤ Over S :=
  (Subtype.val_monotone (· ∈ X.left.affineOpens)).functor ⋙ overOpensFunctor X

/-- The cone over the values `F(U)` on the affine opens `U` of `X` with apex `F(X)`, whose
projections are the restriction maps along the inclusions `U ⟶ X`. It is a limit cone when `F` is
a Zariski sheaf (`isLimitAffineOpensCone`). -/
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
        exact (Scheme.homOfLE_ι X.left (leOfHom f.unop)).symm }

/-- The projection of `affineOpensCone` at `U` is restriction along the inclusion `U ⟶ X`. -/
@[simp]
theorem affineOpensCone_π_app (F : (Over S)ᵒᵖ ⥤ Type w) (U : X.left.affineOpensᵒᵖ) :
    (affineOpensCone X F).π.app U =
      F.map (Over.homMk U.unop.val.ι : (affineOpensFunctor X).obj U.unop ⟶ X).op :=
  (rfl)

/-- `X` is the open `⊤` of `X`, as a scheme over `S`. -/
@[expose, simps! hom_left inv_left]
noncomputable def overOpensFunctorTopIso : X ≅ (overOpensFunctor X).obj ⊤ :=
  Over.isoMk X.left.topIso.symm (Scheme.toIso_inv_ι_assoc X.left X.hom)

/-- **A big Zariski sheaf is the limit of its values on affine opens.** For a Zariski sheaf `F` on
schemes over `S` and a scheme `X` over `S`, the restriction maps along the inclusions `U ⟶ X` of
the affine opens of `X` exhibit `F(X)` as the limit of the `F(U)` over the poset of affine opens
`U` of `X`. -/
noncomputable def isLimitAffineOpensCone (F : Sheaf (zariskiTopology.over S) (Type w)) :
    IsLimit (affineOpensCone X F.obj) := by
  have h := ((isSheaf_overOpensFunctor_op_comp X F).isAdapted
    X.left.isBasis_affineOpens).isLimitConeTop
  refine IsLimit.equivOfNatIsoOfIso (Iso.refl _) _ _ ?_ h
  refine Cone.ext (F.obj.mapIso (overOpensFunctorTopIso X).op) fun U ↦ ?_
  -- Both sides restrict along the inclusion `U ⟶ X`, read through `X ≅ ⊤`.
  refine (Category.comp_id _).trans (Eq.trans ?_ (F.obj.map_comp _ _))
  refine congrArg F.obj.map (Quiver.Hom.unop_inj ?_)
  ext1
  apply (cancel_mono (Scheme.Opens.ι (⊤ : X.left.Opens))).1
  simp only [Functor.op_map, Quiver.Hom.unop_op, overOpensFunctor_map_left, Iso.op_hom,
    unop_comp, Over.comp_left, overOpensFunctorTopIso_hom_left]
  -- `simp` and `rw` cannot finish: the source of `Over.homMk U.ι` is
  -- `((affineOpensFunctor X).obj U).left`, which is only definitionally the open `U`, so the
  -- rewrites below are applied as terms, where definitional unfolding is allowed.
  calc X.left.homOfLE _ ≫ (⊤ : X.left.Opens).ι
      _ = U.unop.val.ι := Scheme.homOfLE_ι _ _
      _ = U.unop.val.ι ≫ X.left.topIso.inv ≫ (⊤ : X.left.Opens).ι := by
        rw [Scheme.toIso_inv_ι, Category.comp_id]
      _ = _ := (Category.assoc _ _ _).symm

end AlgebraicGeometry.Scheme
