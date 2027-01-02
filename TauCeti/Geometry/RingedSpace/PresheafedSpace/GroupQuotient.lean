/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import TauCeti.CategoryTheory.Aut.CategoricalQuotient
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.Geometry.RingedSpace.PresheafedSpace.HasColimits

/-!
# Sections of quotients of presheafed spaces by groups

Let a group `G`, or more generally a monoid, act on a presheafed space `T` by automorphisms,
`σ : G →* Aut T`, and let `p : T ⟶ S` be a categorical quotient of the action. For coefficients in a
concrete category whose limits are computed on underlying sets, such as commutative rings, this file
shows that the sections of `𝒪_S` over an open `U` are the `G`-invariant sections of `𝒪_T` over
`p⁻¹ U`. The colimit property of `p` is a hypothesis, so the results apply to every construction of
the quotient. The case of the quotient by one automorphism is in
`TauCeti.Geometry.RingedSpace.PresheafedSpace.CyclicQuotient`.

## Main results

* `AlgebraicGeometry.PresheafedSpace.c_app_injective_of_isCategoricalQuotient`: a section of the
  quotient is determined by its pullback.
* `AlgebraicGeometry.PresheafedSpace.exists_c_app_eq_iff_of_isCategoricalQuotient`: the pullbacks of
  sections of the quotient are the invariant sections.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.CategoryTheory

namespace AlgebraicGeometry.PresheafedSpace

universe w v u

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type v}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC]
  {G : Type w} [Monoid G] [HasColimitsOfShape (SingleObj G) TopCat.{v}]
  [HasLimitsOfShape (SingleObj G)ᵒᵖ C]
  [PreservesLimitsOfShape (SingleObj G)ᵒᵖ (CategoryTheory.forget C)]
  {T S : PresheafedSpace.{v, u, v} C} {σ : G →* Aut T} {p : T ⟶ S}

/-- Mathlib's `colimitPresheafObjIsoComponentwiseLimit` for the diagram of an action, in terms of
elements. -/
private theorem injective_and_exists_of_isCategoricalQuotient (h : IsCategoricalQuotient σ p)
    (U : Opens S) :
    Function.Injective (p.c.app (op U)) ∧
      ∀ s, (∀ g e, (σ g).asIso.hom.appLE _ _ e s = s) → ∃ t, p.c.app (op U) t = s := by
  let F := SingleObj.functor ((Aut.toEnd (X := T)).comp σ)
  obtain ⟨hc⟩ := h.nonempty_isColimit
  obtain ⟨i, rfl⟩ : ∃ i : Limits.colimit F ≅ S, colimit.ι F (SingleObj.star G) ≫ i.hom = p :=
    ⟨colimit.isoColimitCocone ⟨_, hc⟩, colimit.isoColimitCocone_ι_hom ⟨_, hc⟩ _⟩
  let V := (Opens.map i.hom.base).obj U
  let L := componentwiseDiagram F V
  let E := colimitPresheafObjIsoComponentwiseLimit F V
  have hi : Function.Bijective (i.hom.c.app (op U)) := ConcreteCategory.bijective_of_isIso _
  have hE : Function.Bijective E.hom := ConcreteCategory.bijective_of_isIso _
  have hι (t) : limit.π L (op (SingleObj.star G)) (E.hom t) =
      (colimit.ι F (SingleObj.star G)).c.app (op V) t := by
    rw [← ConcreteCategory.comp_apply]
    exact congr($(colimitPresheafObjIsoComponentwiseLimit_hom_π F V (SingleObj.star G)) t)
  have hcomp (t) : (colimit.ι F (SingleObj.star G) ≫ i.hom).c.app (op U) t =
      (colimit.ι F (SingleObj.star G)).c.app (op V) (i.hom.c.app (op U) t) := by
    rw [← ConcreteCategory.comp_apply]
    exact congr($(comp_c_app (colimit.ι F (SingleObj.star G)) i.hom (op U)) t)
  refine ⟨fun t₁ t₂ ht ↦ ?_, fun s hs ↦ ?_⟩
  · refine hi.injective (hE.injective (Concrete.limit_ext L _ _ fun j ↦ ?_))
    exact (hι _).trans ((hcomp t₁).symm.trans (ht.trans ((hcomp t₂).trans (hι _).symm)))
  · -- an invariant section is a compatible family on the diagram of sections over `U`
    have hinv (g : G) : L.map (Quiver.Hom.op (X := SingleObj.star G) (Y := SingleObj.star G) g) s =
        s := by
      have e := Opens.map_obj_le_of_comp_eq
        (congrArg Hom.base ((Category.id_comp _).trans (h.asIso_hom_comp g).symm)) U
      have hL : L.map (Quiver.Hom.op (X := SingleObj.star G) (Y := SingleObj.star G) g) =
          (σ g).asIso.hom.appLE _ _ e := by
        rw [componentwiseDiagram_map, Hom.appLE_def]
        -- `F.map g` is `(Aut.toEnd (σ g)).asHom`, which is `(σ g).asIso.hom`, by definition (the
        -- type of the restriction map depends on it, so it cannot be rewritten), and the two
        -- restriction maps agree because morphisms of opens are unique
        rfl
      exact congr($hL s).trans (hs g e)
    have hL := isLimitOfPreserves (CategoryTheory.forget C) (limit.isLimit L)
    obtain ⟨t', ht'⟩ := hE.surjective
      ((Types.isLimitEquivSections hL).symm ⟨fun _ ↦ s, fun g ↦ hinv g.unop⟩)
    obtain ⟨t, rfl⟩ := hi.surjective t'
    exact ⟨t, (hcomp t).trans <| (hι _).symm.trans <| (congrArg _ ht').trans <|
      Types.isLimitEquivSections_symm_apply hL _ (op (SingleObj.star G))⟩

/-- A section of a categorical quotient of presheafed spaces is determined by its pullback. -/
theorem c_app_injective_of_isCategoricalQuotient (h : IsCategoricalQuotient σ p) (U : Opens S) :
    Function.Injective (p.c.app (op U)) :=
  (injective_and_exists_of_isCategoricalQuotient h U).1

/-- **The sections of a categorical quotient of presheafed spaces are the invariant sections**: a
section over `p⁻¹ U` is the pullback of a section over `U` exactly when it is invariant. -/
theorem exists_c_app_eq_iff_of_isCategoricalQuotient (h : IsCategoricalQuotient σ p) {U : Opens S}
    {s : ToType (T.presheaf.obj (op ((Opens.map p.base).obj U)))} :
    (∃ t, p.c.app (op U) t = s) ↔ ∀ g e, (σ g).asIso.hom.appLE _ _ e s = s := by
  refine ⟨?_, (injective_and_exists_of_isCategoricalQuotient h U).2 s⟩
  rintro ⟨t, rfl⟩ g e
  simpa only [Hom.appLE_eq_app, ConcreteCategory.comp_apply] using
    congr($(appLE_comp_appLE_of_comp_eq (h.asIso_hom_comp g) le_rfl e le_rfl) t)

end AlgebraicGeometry.PresheafedSpace
