/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Adjunction.Limits
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Preadditive
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Colimits of modules over a functor

Colimits of modules over a presheaf `F` on the algebraic affine site are computed pointwise: the
value of the colimit at a point `x ∈ F(A)` is the colimit of the values at `x`. Its base change
isomorphisms come from the fact that extension of scalars, a left adjoint, preserves colimits.
In particular `Module F` has cokernels computed pointwise, a zero object and finite biproducts.
Kernels are not pointwise, since extension of scalars is not left exact.

## Main declarations

* `TauCeti.FunctorOfPoints.Module.colimitObj K`: the pointwise colimit of a diagram `K`, with
  its cocone `colimitCocone K` and `isColimitColimitCocone K`.
* `TauCeti.FunctorOfPoints.Module.hasColimitsOfShape`: `Module F` has colimits of every shape
  for which the module categories have colimits, and evaluation at each point preserves them
  (`preservesColimitsOfShape_evalAt`). In particular `Module F` has small colimits, cokernels,
  a zero object and finite biproducts (`hasColimitsOfSize`, `hasFiniteColimits`,
  `hasZeroObject`, `hasFiniteBiproducts`, `hasBinaryBiproducts`), and evaluation at each point
  preserves binary biproducts (`preservesBinaryBiproducts_evalAt`).
* `TauCeti.FunctorOfPoints.Module.biprodObjLinearEquiv`,
  `TauCeti.FunctorOfPoints.Module.biproductObjLinearEquiv`: the value of a binary or finite
  biproduct at a point is the product of the values.
* `TauCeti.FunctorOfPoints.Module.epi_iff_surjective`: epimorphisms of modules over `F` are the
  morphisms that are surjective at every point.
-/

public section

universe v w u

open CategoryTheory Opposite Limits

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

namespace Module

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

variable {J : Type*} [Category* J] (K : J ⥤ Module F)
  [∀ A : CommAlgCat.{u} R, HasColimitsOfShape J (ModuleCat.{u} A)]

/-- Base change of the diagram of values of `K` at `x` along `φ` is the diagram of values at
`F(φ) x`. -/
noncomputable def diagramBaseChange {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : F.obj (op (op A))) :
    (K ⋙ evalAt x) ⋙ ModuleCat.extendScalars (φ.hom : A →+* B) ≅ K ⋙ evalAt (F.map φ.op.op x) :=
  NatIso.ofComponents (fun j ↦ (K.obj j).baseChange φ x) fun f ↦ (K.map f).naturality φ x

omit [∀ A : CommAlgCat.{u} R, HasColimitsOfShape J (ModuleCat.{u} A)] in
@[simp]
lemma diagramBaseChange_hom_app {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A)))
    (j : J) : (diagramBaseChange K φ x).hom.app j = ((K.obj j).baseChange φ x).hom :=
  (rfl)

omit [∀ A : CommAlgCat.{u} R, HasColimitsOfShape J (ModuleCat.{u} A)] in
@[simp]
lemma diagramBaseChange_inv_app {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A)))
    (j : J) : (diagramBaseChange K φ x).inv.app j = ((K.obj j).baseChange φ x).inv :=
  (rfl)

/-- The base change isomorphism of the pointwise colimit. -/
noncomputable def colimitBaseChange {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A))) :
    (ModuleCat.extendScalars (φ.hom : A →+* B)).obj (colimit (K ⋙ evalAt x)) ≅
      colimit (K ⋙ evalAt (F.map φ.op.op x)) :=
  preservesColimitIso (ModuleCat.extendScalars _) (K ⋙ evalAt x) ≪≫
    HasColimit.isoOfNatIso (diagramBaseChange K φ x)

@[reassoc (attr := simp)]
lemma map_ι_colimitBaseChange_hom {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : F.obj (op (op A))) (j : J) :
    (ModuleCat.extendScalars (φ.hom : A →+* B)).map (colimit.ι (K ⋙ evalAt x) j) ≫
        (colimitBaseChange K φ x).hom =
      ((K.obj j).baseChange φ x).hom ≫ colimit.ι (K ⋙ evalAt (F.map φ.op.op x)) j := by
  simp only [colimitBaseChange, Iso.trans_hom, ι_preservesColimitIso_hom_assoc,
    HasColimit.ι_isoOfNatIso_hom, diagramBaseChange_hom_app, Functor.comp_obj, evalAt_obj]

/-- The pointwise colimit of a diagram of modules over `F`. -/
@[expose, simps obj baseChange, implicit_reducible]
noncomputable def colimitObj : Module F where
  obj x := colimit (K ⋙ evalAt x)
  baseChange φ x := colimitBaseChange K φ x
  baseChange_id {A} x := by
    apply (isColimitOfPreserves (ModuleCat.extendScalars _) (colimit.isColimit _)).hom_ext
    intro j
    simp only [Functor.mapCocone_ι_app, colimit.cocone_ι, map_ι_colimitBaseChange_hom,
      (K.obj j).baseChange_id]
    -- Abstract the unitor, whose statement only typechecks up to unfolding.
    generalize ModuleCat.extendScalarsId'
      (rfl : ((𝟙 A : A ⟶ A).hom : A →+* A) = RingHom.id A) = e
    have hn := e.hom.naturality (colimit.ι (K ⋙ evalAt x) j)
    simp only [Functor.id_map] at hn
    simp only [reassoc_of% hn, Category.assoc]
    rw [eqToHom_naturality (fun x ↦ colimit.ι (K ⋙ evalAt x) j) (by simp)]
    -- The two sides differ only in writing `(evalAt x).obj (K.obj j)` for `(K.obj j).obj x`.
    rfl
  baseChange_comp {A B C} φ ψ x := by
    apply (isColimitOfPreserves (ModuleCat.extendScalars _) (colimit.isColimit _)).hom_ext
    intro j
    simp only [Functor.mapCocone_ι_app, colimit.cocone_ι, map_ι_colimitBaseChange_hom,
      (K.obj j).baseChange_comp]
    -- Abstract the compositor, whose statement only typechecks up to unfolding, so that the
    -- remaining steps can rewrite freely.
    generalize ModuleCat.extendScalarsComp' (φ.hom : A →+* B) (ψ.hom : B →+* C)
      ((φ ≫ ψ).hom : A →+* C) rfl = c
    have hn := c.hom.naturality (colimit.ι (K ⋙ evalAt x) j)
    simp only [Functor.comp_map] at hn
    simp only [reassoc_of% hn]
    rw [← Functor.map_comp_assoc,
      map_ι_colimitBaseChange_hom, Functor.map_comp_assoc, map_ι_colimitBaseChange_hom_assoc]
    simp only [Category.assoc]
    rw [eqToHom_naturality (fun x ↦ colimit.ι (K ⋙ evalAt x) j)
      (by simp : F.map ψ.op.op (F.map φ.op.op x) = F.map (φ ≫ ψ).op.op x)]
    -- The two sides differ only in writing `(evalAt x).obj (K.obj j)` for `(K.obj j).obj x`.
    rfl

/-- The cocone of a diagram of modules over `F` with vertex its pointwise colimit. -/
-- The body is exposed: the components of its legs, `colimit.ι`, can only be stated after
-- unfolding the vertex `(colimitCocone K).pt` to `colimitObj K`.
@[expose, simps]
noncomputable def colimitCocone : Cocone K where
  pt := colimitObj K
  ι :=
    { app j := ⟨fun x ↦ colimit.ι (K ⋙ evalAt x) j, fun φ x ↦ map_ι_colimitBaseChange_hom K φ x j⟩
      naturality _ _ f := hom_ext fun x ↦
        (colimit.w (K ⋙ evalAt x) f).trans (Category.comp_id _).symm }

/-- The morphism from the pointwise colimit to the vertex of a cocone. -/
noncomputable def colimitDesc (s : Cocone K) : colimitObj K ⟶ s.pt :=
  ⟨fun x ↦ colimit.desc (K ⋙ evalAt x) ((evalAt x).mapCocone s), fun φ x ↦ by
    apply (isColimitOfPreserves (ModuleCat.extendScalars _) (colimit.isColimit _)).hom_ext
    intro j
    dsimp only [Functor.mapCocone_ι_app, colimit.cocone_ι]
    rw [colimitObj_baseChange, map_ι_colimitBaseChange_hom_assoc, colimit.ι_desc,
      ← Functor.map_comp_assoc,
      colimit.ι_desc]
    exact (s.ι.app j).naturality φ x⟩

@[simp]
lemma colimitDesc_app (s : Cocone K) {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    (colimitDesc K s).app x = colimit.desc (K ⋙ evalAt x) ((evalAt x).mapCocone s) :=
  (rfl)

/-- The pointwise colimit cocone is a colimit cocone. -/
noncomputable def isColimitColimitCocone : IsColimit (colimitCocone K) where
  desc := colimitDesc K
  fac _ _ := hom_ext fun _ ↦ colimit.ι_desc _ _
  uniq s _ hm := hom_ext fun x ↦ colimit.hom_ext fun j ↦
    (congrArg (fun f ↦ Hom.app f x) (hm j)).trans
      (colimit.ι_desc ((evalAt x).mapCocone s) j).symm

instance hasColimitsOfShape : HasColimitsOfShape J (Module F) where
  has_colimit K := ⟨⟨⟨_, isColimitColimitCocone K⟩⟩⟩

/-- Evaluation at a point preserves the colimits of modules over `F`: they are pointwise. -/
instance preservesColimitsOfShape_evalAt {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    PreservesColimitsOfShape J (evalAt (F := F) x) where
  preservesColimit {K} :=
    preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone K)
      (colimit.isColimit (K ⋙ evalAt x))

end Module

namespace Module

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

instance hasColimitsOfSize [HasColimitsOfSize.{v, w} AddCommGrpCat.{u}] :
    HasColimitsOfSize.{v, w} (Module F) where
  has_colimits_of_shape _ _ := inferInstance

instance hasFiniteColimits : HasFiniteColimits (Module F) where
  out _ _ _ := inferInstance

instance hasZeroObject : HasZeroObject (Module F) :=
  hasZeroObject_of_hasInitial_object

instance hasFiniteBiproducts : HasFiniteBiproducts (Module F) :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

instance hasBinaryBiproducts : HasBinaryBiproducts (Module F) :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- Evaluation at a point preserves binary biproducts, since it preserves binary coproducts. -/
instance preservesBinaryBiproducts_evalAt {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    PreservesBinaryBiproducts (evalAt (F := F) x) :=
  preservesBinaryBiproducts_of_preservesBinaryCoproducts _

/-- Epimorphisms of modules over `F` are the morphisms that are surjective at every point, since
cokernels of modules over `F` are computed pointwise. -/
theorem epi_iff_surjective {M N : Module F} (f : M ⟶ N) :
    Epi f ↔ ∀ {A : CommAlgCat.{u} R} (x : F.obj (op (op A))), Function.Surjective (f.app x) := by
  refine ⟨fun _ {_} x ↦ (ModuleCat.epi_iff_surjective _).mp
    (inferInstanceAs (Epi ((evalAt x).map f))), fun h ↦ ⟨fun g g' hg ↦ hom_ext fun x ↦ ?_⟩⟩
  have := (ModuleCat.epi_iff_surjective (f.app x)).mpr (h x)
  rw [← cancel_epi (f.app x), ← comp_app, hg, comp_app]

section Biprod

variable {M N : Module F} {A : CommAlgCat.{u} R} (x : F.obj (op (op A)))

/-- The value of the biproduct `M ⊞ N` at a point is the product of the values of `M` and `N`. -/
noncomputable def biprodObjLinearEquiv : (M.obj x × N.obj x) ≃ₗ[A] (M ⊞ N).obj x :=
  ((evalAt x).mapBiprod M N ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.symm

@[simp]
lemma biprodObjLinearEquiv_symm_apply (y : (M ⊞ N).obj x) :
    (biprodObjLinearEquiv x).symm y =
      ((biprod.fst : M ⊞ N ⟶ M).app x y, (biprod.snd : M ⊞ N ⟶ N).app x y) := by
  have h₁ := ConcreteCategory.congr_hom (((evalAt x).mapBiprod M N).hom ≫=
    (ModuleCat.biprodIsoProd _ _).hom_inv_id_assoc biprod.fst) y
  have h₂ := ConcreteCategory.congr_hom (((evalAt x).mapBiprod M N).hom ≫=
    (ModuleCat.biprodIsoProd _ _).hom_inv_id_assoc biprod.snd) y
  simp only [ModuleCat.biprodIsoProd_inv_comp_fst, ModuleCat.biprodIsoProd_inv_comp_snd,
    Functor.mapBiprod_hom, biprod.lift_fst, biprod.lift_snd] at h₁ h₂
  exact Prod.ext h₁ h₂

@[simp]
lemma fst_app_biprodObjLinearEquiv (p : M.obj x × N.obj x) :
    (biprod.fst : M ⊞ N ⟶ M).app x (biprodObjLinearEquiv x p) = p.1 := by
  simpa using congrArg Prod.fst ((biprodObjLinearEquiv_symm_apply x _).symm.trans
    ((biprodObjLinearEquiv x).symm_apply_apply p))

@[simp]
lemma snd_app_biprodObjLinearEquiv (p : M.obj x × N.obj x) :
    (biprod.snd : M ⊞ N ⟶ N).app x (biprodObjLinearEquiv x p) = p.2 := by
  simpa using congrArg Prod.snd ((biprodObjLinearEquiv_symm_apply x _).symm.trans
    ((biprodObjLinearEquiv x).symm_apply_apply p))

end Biprod

section Biproduct

variable {ι : Type} [Finite ι] (M : ι → Module F) {A : CommAlgCat.{u} R} (x : F.obj (op (op A)))

/-- The value of a finite biproduct `⨁ M` at a point is the product of the values of the `M i`. -/
noncomputable def biproductObjLinearEquiv : (∀ i, (M i).obj x) ≃ₗ[A] (⨁ M).obj x :=
  ((evalAt x).mapBiproduct M ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv.symm

@[simp]
lemma biproductObjLinearEquiv_symm_apply (y : (⨁ M).obj x) (i : ι) :
    (biproductObjLinearEquiv M x).symm y i = (biproduct.π M i).app x y := by
  have h := ConcreteCategory.congr_hom (((evalAt x).mapBiproduct M).hom ≫=
    (ModuleCat.biproductIsoPi _).hom_inv_id_assoc (biproduct.π _ i)) y
  simp only [ModuleCat.biproductIsoPi_inv_comp_π, Functor.mapBiproduct_hom] at h
  exact h.trans (ConcreteCategory.congr_hom (biproduct.lift_π _ i) y)

@[simp]
lemma π_app_biproductObjLinearEquiv (p : ∀ i, (M i).obj x) (i : ι) :
    (biproduct.π M i).app x (biproductObjLinearEquiv M x p) = p i := by
  rw [← biproductObjLinearEquiv_symm_apply, LinearEquiv.symm_apply_apply]

end Biproduct

end Module

end TauCeti.FunctorOfPoints
