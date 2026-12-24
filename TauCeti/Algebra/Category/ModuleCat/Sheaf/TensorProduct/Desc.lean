/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

/-!
# Morphisms out of a tensor product of sheaves of modules

The tensor product `M ⊗ N` of two sheaves of modules is the sheafification of the sectionwise
tensor product of the underlying presheaves of modules. So a morphism `M ⊗ N ⟶ P` to a sheaf of
modules is the same as a morphism `M.val ⊗ N.val ⟶ P.val` of presheaves of modules, that is, a
family of bilinear maps on sections compatible with restriction. This file constructs the former
from the latter and shows that a locally bijective morphism of presheaves gives an isomorphism, since
sheafification inverts the locally bijective morphisms.

## Main definitions

* `TauCeti.SheafOfModules.tensorDesc`: the morphism `M ⊗ N ⟶ P` attached to a morphism
  `M.val ⊗ N.val ⟶ P.val`, characterised by `forget_μ_comp_tensorDesc_val`.

## Main results

* `PresheafOfModules.isIso_sheafification_map_of_isLocallyBijective`: the sheafification of a
  locally injective and locally surjective morphism of presheaves of modules is an isomorphism.
* `TauCeti.SheafOfModules.isIso_tensorDesc`: `tensorDesc f` is an isomorphism when `f` is locally
  injective and locally surjective.
-/

public section

open CategoryTheory MonoidalCategory

universe v u v₁ u₁

/-- **Sheafification inverts locally bijective morphisms**: the sheafification of a locally
injective and locally surjective morphism of presheaves of modules is an isomorphism. -/
theorem PresheafOfModules.isIso_sheafification_map_of_isLocallyBijective {C : Type u₁}
    [Category.{v₁} C] {J : GrothendieckTopology C} {R₀ : Cᵒᵖ ⥤ RingCat.{u}} {R : Sheaf J RingCat.{u}}
    (α : R₀ ⟶ R.obj) [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    [J.WEqualsLocallyBijective AddCommGrpCat.{v}] [HasWeakSheafify J AddCommGrpCat.{v}]
    {M N : PresheafOfModules.{v} R₀} (f : M ⟶ N)
    [Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map f)]
    [Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map f)] :
    IsIso ((PresheafOfModules.sheafification α).map f) :=
  (PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms α).le _
    (J.W_of_isLocallyBijective _)

namespace TauCeti

noncomputable section

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}} {M N P : _root_.SheafOfModules.{u} (ringCatSheaf R)}

/-- The morphism `M ⊗ N ⟶ P` of sheaves of modules attached to a morphism from the sectionwise
tensor product of the underlying presheaves of modules. -/
def tensorDesc (f : M.val ⊗ N.val ⟶ P.val) : M ⊗ N ⟶ P :=
  (M.tensorUnderlyingIso N).hom ≫
    (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).map f ≫
      (sheafificationIso _ P).hom

/-- On the sectionwise tensor product, `tensorDesc f` is `f`. -/
@[reassoc (attr := simp)]
theorem forget_μ_comp_tensorDesc_val (f : M.val ⊗ N.val ⟶ P.val) :
    Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) M N ≫
      (tensorDesc f).val = f := by
  refine (forget_μ_comp_map (tensorDesc f)).trans ?_
  rw [tensorDesc, Iso.inv_hom_id_assoc, Adjunction.homEquiv_unit]
  exact (congrArg (· ≫ _) (sheafificationForgetAdjunction_unit_app R _)).trans
    (unit_comp_val_sheafification_map_comp_sheafificationIso_hom f)

/-- `tensorDesc f` sends the image in `M ⊗ N` of an element `x` of the tensor product of the modules
of sections over `U` to `f x`. -/
theorem tensorDesc_val_app_forget_μ_app (f : M.val ⊗ N.val ⟶ P.val) (U : Cᵒᵖ)
    (x : (M.val ⊗ N.val).obj U) :
    (tensorDesc f).val.app U ((Functor.LaxMonoidal.μ
      (_root_.SheafOfModules.forget (ringCatSheaf R)) M N).app U x) = f.app U x :=
  congrArg (fun g : M.val ⊗ N.val ⟶ P.val ↦ g.app U x) (forget_μ_comp_tensorDesc_val f)

/-- A morphism out of `M ⊗ N` is `tensorDesc` of its restriction to the sectionwise tensor
product. -/
@[simp]
theorem tensorDesc_forget_μ_comp_val (p : M ⊗ N ⟶ P) :
    tensorDesc (Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) M N ≫
      p.val) = p :=
  tensor_hom_ext (forget_μ_comp_tensorDesc_val _)

/-- `tensorDesc f` is an isomorphism when `f` is locally injective and locally surjective. -/
theorem isIso_tensorDesc (f : M.val ⊗ N.val ⟶ P.val)
    [Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map f)]
    [Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map f)] :
    IsIso (tensorDesc f) := by
  have := PresheafOfModules.isIso_sheafification_map_of_isLocallyBijective
    (𝟙 (ringCatSheaf R).obj) f
  rw [tensorDesc]
  infer_instance

end SheafOfModules

end

end TauCeti
