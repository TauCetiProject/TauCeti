/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Gerbe

/-!
# The classifying stack of a sheaf of groups

The classifying stack `BG = [pt/G]` of a sheaf of groups `G` is the quotient stack of the trivial
action of `G` on the terminal sheaf. It is a gerbe over the terminal pseudofunctor. A morphism of
sheaves of groups `φ : H ⟶ G` induces a morphism `BH ⟶ BG`, which is always locally essentially
surjective, because both classifying stacks are locally trivial. If it is a relative gerbe, then
`φ` is locally surjective: an arrow of the trivial object of `BG` is a section of `G`, and lifting
it locally to an arrow of the trivial object of `BH` is lifting the section locally along `φ`.

## Main declarations

* `CategoryTheory.Sheaf.MulActionSheaf.point G`: the terminal sheaf with the trivial action of `G`.
* `TauCeti.Stack.classifying J G`: the classifying stack `BG`.
* `TauCeti.Stack.classifying.isRelativeGerbe_terminal_lift`: `BG ⟶ pt` is a relative gerbe.
* `TauCeti.Stack.classifying.map J φ`: the morphism `BH ⟶ BG` induced by `φ : H ⟶ G`.
* `TauCeti.Stack.classifying.isLocallyEssSurj_map`: it is locally essentially surjective.
* `TauCeti.Stack.classifying.isLocallySurjective_of_isRelativeGerbe_map`: if it is a relative
  gerbe, then `φ` is locally surjective.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
* [Stacks Project, Section 8.11](https://stacks.math.columbia.edu/tag/06NY)
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

namespace CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The constant sheaf of sets with one section over every object, and the trivial action of a
sheaf of groups `G`. -/
@[expose] def point (G : Sheaf J GrpCat.{w}) : MulActionSheaf G where
  sheaf := ⟨(Functor.const Cᵒᵖ).obj PUnit,
    Presheaf.isSheaf_of_isTerminal J Types.isTerminalPUnit⟩
  mulAction _ :=
    { smul _ x := x
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  map_smul _ _ _ _ _ := rfl

instance (G : Sheaf J GrpCat.{w}) (U : Cᵒᵖ) : Unique ((point G).sheaf.obj.obj U) :=
  inferInstanceAs (Unique PUnit)

/-- A morphism `φ : H ⟶ G` of sheaves of groups induces a morphism from the action groupoid of `H`
on the point to the action groupoid of `G` on the point, given by `φ` on arrows. -/
@[expose] def pointHom {H G : Sheaf J GrpCat.{w}} (φ : H ⟶ G) :
    GroupoidObject.Hom (point H).actionGroupoid (point G).actionGroupoid where
  homX := 𝟙 _
  homR :=
    { app U := ↾fun a ↦ (φ.hom.app U a.1, a.2)
      naturality _ _ f := by
        ext a
        · exact NatTrans.naturality_apply φ.hom f a.1
        · rfl }
  s_homR _ _ := rfl
  t_homR _ _ := rfl
  homR_c U r r' _ := Prod.ext (map_mul (φ.hom.app U).hom r'.1 r.1) rfl

end CategoryTheory.Sheaf.MulActionSheaf

namespace TauCeti.Stack

open Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  {H G : Sheaf J GrpCat.{w}}

/-- The classifying stack `BG = [pt/G]` of a sheaf of groups `G`: the quotient stack of the trivial
action of `G` on the terminal sheaf. -/
abbrev classifying (G : Sheaf J GrpCat.{w}) :
    LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max (w + 1) u v} :=
  quotient J (point G).actionGroupoid

namespace classifying

/-- **The classifying stack is a gerbe**: `BG ⟶ pt` is a relative gerbe. -/
instance isRelativeGerbe_terminal_lift (G : Sheaf J GrpCat.{w}) :
    (terminal.lift (classifying J G)).IsRelativeGerbe J :=
  have (U : Cᵒᵖ) : Unique ((point G).actionGroupoid.X.obj U) :=
    inferInstanceAs (Unique ((point G).sheaf.obj.obj U))
  quotient.isRelativeGerbe_terminal_lift J _

/-- The morphism of classifying stacks `BH ⟶ BG` induced by a morphism `φ : H ⟶ G` of sheaves of
groups. -/
abbrev map (φ : H ⟶ G) : classifying J H ⟶ classifying J G :=
  quotient.map J (pointHom φ)

/-- The morphism `BH ⟶ BG` induced by a morphism of sheaves of groups is locally essentially
surjective. -/
instance isLocallyEssSurj_map (φ : H ⟶ G) : (map J φ).IsLocallyEssSurj J :=
  have : Presheaf.IsLocallySurjective J (pointHom φ).homX :=
    inferInstanceAs (Presheaf.IsLocallySurjective J (𝟙 (point H).sheaf.obj))
  quotient.isLocallyEssSurj_map J _

/-- If the morphism `BH ⟶ BG` induced by a morphism `φ : H ⟶ G` of sheaves of groups is a relative
gerbe, then `φ` is locally surjective. -/
theorem isLocallySurjective_of_isRelativeGerbe_map (φ : H ⟶ G) [(map J φ).IsRelativeGerbe J] :
    Sheaf.IsLocallySurjective φ where
  imageSieve_mem {U} g := by
    have := quotient.isRelativeGerbe_toPseudofunctorMap J (pointHom φ)
    obtain ⟨R, hR, h⟩ := (pointHom φ).exists_covering_homR_eq (J := J) (U := U)
      PUnit.unit PUnit.unit (g, PUnit.unit) rfl rfl
    refine J.superset_covering (fun V f hf ↦ ?_) hR
    obtain ⟨r, hr, -⟩ := h f hf
    exact ⟨r.1, congrArg Prod.fst hr⟩

end classifying

end TauCeti.Stack
