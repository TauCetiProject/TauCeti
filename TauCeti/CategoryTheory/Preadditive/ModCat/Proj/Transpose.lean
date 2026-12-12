/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj.Dual
import Mathlib.Algebra.Category.Grp.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction

/-!
# The Auslander–Bridger transpose of a finitely generated projective presentation

For a morphism `f : P₁ ⟶ P₀` between finitely generated projective left modules over a
preadditive category `C`, the Auslander–Bridger transpose `Tr f` (`TauCeti.ModCat.transpose`) is
the right module `coker(P₀^∨ ⟶ P₁^∨)`, where `(-)^∨` is the regular dual of finitely generated
projectives (`TauCeti.ModCat.projDualFunctor`). When `f` presents `X = coker f`, the transpose
`Tr f` is the input of Auslander–Bridger duality for finitely presented modules. A morphism
`a : g ⟶ f` of presentations induces a map `Tr f ⟶ Tr g`, so the transpose is a contravariant
functor of the presentation (`TauCeti.ModCat.transposeFunctor`).

Since tensoring with the dual `P^∨` represents `Hom(P, -)` and tensoring is right exact,
`Tr f ⊗_C M` is the cokernel of precomposition `Hom(P₀, M) ⟶ Hom(P₁, M)` with `f`, naturally in
the left module `M` (`TauCeti.ModCat.transposeTensorObjAddEquiv`) and in the presentation, where
the map of transposes acts on these cokernels by precomposition
(`TauCeti.ModCat.transposeTensorObjAddEquiv_tensor_map_transposeFunctor_map_symm_mk`). This is the
comparison used to compute `Tor₁(Tr f, -)`.

## References

* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. 94 (1969),
  Chapter 2, §1, p. 48, for the transpose `coker(P₀* ⟶ P₁*)` of a projective presentation over a
  noetherian ring (written `D M` there).
* H. Krause, *A short proof for Auslander's defect formula*, Linear Algebra Appl. 365 (2003),
  267–270, p. 268, for the identification of `A ⊗ Tr X` with the cokernel of
  `Hom(P₀, A) ⟶ Hom(P₁, A)`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The Auslander–Bridger transpose of a morphism `f : P₁ ⟶ P₀` of finitely generated
projective left modules: the cokernel of the dual map `P₀^∨ ⟶ P₁^∨`, a right module. -/
abbrev transpose {P₁ P₀ : (proj C).FullSubcategory} (f : P₁ ⟶ P₀) : ModCat.{v} Cᵒᵖ :=
  cokernel ((projDualFunctor C).map f.op).hom

section Functor

variable (C) in
/-- The Auslander–Bridger transpose as a contravariant functor of the presentation: a morphism
`a : g ⟶ f` of presentations dualizes to a morphism of the dual presentations (`projDualArrow`),
and so induces a map `Tr f ⟶ Tr g` of their cokernels (`presentationCokernel`). The object
function is spelled `transpose` so that the values unfold reducibly to cokernels. -/
abbrev transposeFunctor : (Arrow (proj C).FullSubcategory)ᵒᵖ ⥤ ModCat.{v} Cᵒᵖ where
  obj f := transpose f.unop.hom
  map a := (ofFinitelyPresented Cᵒᵖ).map ((presentationCokernel Cᵒᵖ).map ((projDualArrow C).map a))
  map_id f := (projDualArrow C ⋙ presentationCokernel Cᵒᵖ ⋙ ofFinitelyPresented Cᵒᵖ).map_id f
  map_comp a b :=
    (projDualArrow C ⋙ presentationCokernel Cᵒᵖ ⋙ ofFinitelyPresented Cᵒᵖ).map_comp a b

instance : (transposeFunctor C).Additive :=
  inferInstanceAs (projDualArrow C ⋙ presentationCokernel Cᵒᵖ ⋙ ofFinitelyPresented Cᵒᵖ).Additive

/-- The map of transposes induced by a morphism of presentations is induced on cokernels by the
dual of the source component. -/
@[reassoc]
theorem π_transposeFunctor_map {f g : (Arrow (proj C).FullSubcategory)ᵒᵖ} (a : f ⟶ g) :
    cokernel.π ((projDualFunctor C).map f.unop.hom.op).hom ≫ (transposeFunctor C).map a =
      ((projDualFunctor C).map a.unop.left.op).hom ≫
        cokernel.π ((projDualFunctor C).map g.unop.hom.op).hom :=
  cokernel.π_desc _ _ _

end Functor

variable {P₁ P₀ : (proj C).FullSubcategory} (f : P₁ ⟶ P₀)

section Tensor

variable [EssentiallySmall.{v} C]

private theorem map_range_tensor_map_projDualFunctor (M : ModCat.{v} C) :
    (((tensor.flip.obj M).map ((projDualFunctor C).map f.op).hom).hom.range).map
        (tensorObjProjDualAddEquiv P₁ M).toAddMonoidHom =
      (Preadditive.leftComp M f.hom).range := by
  have h : (tensorObjProjDualAddEquiv P₁ M).toAddMonoidHom.comp
      ((tensor.flip.obj M).map ((projDualFunctor C).map f.op).hom).hom =
      (Preadditive.leftComp M f.hom).comp (tensorObjProjDualAddEquiv P₀ M).toAddMonoidHom :=
    AddMonoidHom.ext (tensorObjProjDualAddEquiv_naturality_left f M)
  rw [AddMonoidHom.map_range, h, AddMonoidHom.range_comp,
    AddMonoidHom.range_eq_top.2 (tensorObjProjDualAddEquiv P₀ M).surjective, AddSubgroup.map_top]

/-- Tensoring with the transpose of `f : P₁ ⟶ P₀` computes the cokernel of precomposition with
`f`, from `Hom(P₀, M)` to `Hom(P₁, M)`. -/
def transposeTensorObjAddEquiv (M : ModCat.{v} C) :
    tensorObj (transpose f) M ≃+ (P₁.obj ⟶ M) ⧸ (Preadditive.leftComp M f.hom).range :=
  (PreservesCokernel.iso (tensor.flip.obj M) ((projDualFunctor C).map f.op).hom ≪≫
      AddCommGrpCat.cokernelIsoQuotient _).addCommGroupIsoToAddEquiv.trans
    (QuotientAddGroup.congr _ _ (tensorObjProjDualAddEquiv P₁ M)
      (map_range_tensor_map_projDualFunctor f M))

/-- On the image of the tensor of `P₁^∨` with `M`, the equivalence is the class of the map
`P₁ ⟶ M` represented by the tensor. -/
@[simp]
theorem transposeTensorObjAddEquiv_tensor_map_π (M : ModCat.{v} C)
    (z : tensorObj ((projDualFunctor C).obj (op P₁)).obj M) :
    transposeTensorObjAddEquiv f M
        ((tensor.map (cokernel.π ((projDualFunctor C).map f.op).hom)).app M z) =
      (tensorObjProjDualAddEquiv P₁ M z :
        (P₁.obj ⟶ M) ⧸ (Preadditive.leftComp M f.hom).range) := by
  have h₁ := ConcreteCategory.congr_hom (PreservesCokernel.π_iso_hom (tensor.flip.obj M)
    ((projDualFunctor C).map f.op).hom) z
  have h₂ (x) : (AddCommGrpCat.cokernelIsoQuotient
      ((tensor.flip.obj M).map ((projDualFunctor C).map f.op).hom)).hom
      (cokernel.π ((tensor.flip.obj M).map ((projDualFunctor C).map f.op).hom) x) =
        QuotientAddGroup.mk x := by
    simp [AddCommGrpCat.cokernelIsoQuotient]
  simp only [ConcreteCategory.comp_apply] at h₁
  have h₃ : (PreservesCokernel.iso (tensor.flip.obj M) ((projDualFunctor C).map f.op).hom ≪≫
      AddCommGrpCat.cokernelIsoQuotient _).hom
      ((tensor.flip.obj M).map (cokernel.π ((projDualFunctor C).map f.op).hom) z) =
        QuotientAddGroup.mk z := by
    rw [Iso.trans_hom, ConcreteCategory.comp_apply, h₁, h₂]
  exact congrArg (QuotientAddGroup.congr _ _ (tensorObjProjDualAddEquiv P₁ M)
    (map_range_tensor_map_projDualFunctor f M)) h₃

/-- The inverse equivalence sends the class of a map `P₁ ⟶ M` to the image of the corresponding
element of `P₁^∨ ⊗_C M`. -/
@[simp]
theorem transposeTensorObjAddEquiv_symm_mk (M : ModCat.{v} C) (φ : P₁.obj ⟶ M) :
    (transposeTensorObjAddEquiv f M).symm φ =
      (tensor.map (cokernel.π ((projDualFunctor C).map f.op).hom)).app M
        ((tensorObjProjDualAddEquiv P₁ M).symm φ) := by
  rw [AddEquiv.symm_apply_eq, transposeTensorObjAddEquiv_tensor_map_π, AddEquiv.apply_symm_apply]

/-- The equivalence is natural in the left module: a map `u : M ⟶ M'` acts on cokernels of
precomposition by postcomposition. -/
theorem transposeTensorObjAddEquiv_map_symm_mk {M M' : ModCat.{v} C} (u : M ⟶ M')
    (φ : P₁.obj ⟶ M) :
    transposeTensorObjAddEquiv f M' ((tensor.obj (transpose f)).map u
        ((transposeTensorObjAddEquiv f M).symm φ)) =
      (φ ≫ u : (P₁.obj ⟶ M') ⧸ (Preadditive.leftComp M' f.hom).range) := by
  have hn := ConcreteCategory.congr_hom
    ((tensor.map (cokernel.π ((projDualFunctor C).map f.op).hom)).naturality u)
    ((tensorObjProjDualAddEquiv P₁ M).symm φ)
  simp only [ConcreteCategory.comp_apply] at hn
  rw [transposeTensorObjAddEquiv_symm_mk, ← hn, transposeTensorObjAddEquiv_tensor_map_π,
    tensorObjProjDualAddEquiv_naturality_right, AddEquiv.apply_symm_apply]

/-- The equivalence is natural in the presentation: the map of transposes induced by a morphism
`a : g ⟶ f` of presentations acts on cokernels of precomposition by precomposition with the
source component of `a`. -/
theorem transposeTensorObjAddEquiv_tensor_map_transposeFunctor_map_symm_mk
    {f g : Arrow (proj C).FullSubcategory} (a : g ⟶ f) (M : ModCat.{v} C)
    (φ : f.left.obj ⟶ M) :
    transposeTensorObjAddEquiv g.hom M ((tensor.map ((transposeFunctor C).map a.op)).app M
        ((transposeTensorObjAddEquiv f.hom M).symm φ)) =
      (a.left.hom ≫ φ : (g.left.obj ⟶ M) ⧸ (Preadditive.leftComp M g.hom.hom).range) := by
  have h : (tensor.map ((transposeFunctor C).map a.op)).app M
      ((tensor.map (cokernel.π ((projDualFunctor C).map f.hom.op).hom)).app M
        ((tensorObjProjDualAddEquiv f.left M).symm φ)) =
      (tensor.map (cokernel.π ((projDualFunctor C).map g.hom.op).hom)).app M
        ((tensor.map ((projDualFunctor C).map a.left.op).hom).app M
          ((tensorObjProjDualAddEquiv f.left M).symm φ)) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, π_transposeFunctor_map,
      Quiver.Hom.unop_op]
  rw [transposeTensorObjAddEquiv_symm_mk, h, transposeTensorObjAddEquiv_tensor_map_π,
    tensorObjProjDualAddEquiv_naturality_left, AddEquiv.apply_symm_apply]

end Tensor

end TauCeti.ModCat
