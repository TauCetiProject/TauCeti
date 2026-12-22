/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.GroupSpace.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Sections
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.CategoryTheory.Monoidal.Cartesian.SectionAction
public import TauCeti.CategoryTheory.Sites.Over.YonedaDense

/-!
# Actions of a constant group on an algebraic space

Let `Γ` be a finite group and `S` a scheme. The constant group algebraic space `Γ_S`
(`TauCeti.AlgebraicGeometry.Groups.GroupSpace.constant`) is the group algebraic space of the
constant group scheme. For a presheaf `X` over `h_S` whose underlying presheaf is a Zariski sheaf,
for example an algebraic space, an action of `Γ_S` on `X` is the same as a homomorphism `Γ →* Aut X`
(`TauCeti.AlgebraicGeometry.Groups.Action.constantEquiv`).

A point of `Γ_S` over `T` is a decomposition of `T` into open and closed subschemes `T_γ`. The
action attached to `ρ : Γ →* Aut X` is `ρ γ` on `T_γ`, and these are glued by the sheaf condition.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Obj

namespace TauCeti.AlgebraicGeometry.Groups

open Spaces _root_.AlgebraicGeometry TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) (Γ : Type u) [Group Γ] [Finite Γ]

namespace GroupSpace

/-- The group law of the constant group scheme `Γ_S`, on its underlying object written as
`Over.mk`. -/
noncomputable instance grpObjOverMkConstant : GrpObj (Over.mk (constant S Γ).X.hom) :=
  inferInstanceAs (GrpObj (constant S Γ).X)

/-- The constant group algebraic space `Γ_S` of a finite group `Γ`. -/
@[expose]
noncomputable def constant : GroupSpace S :=
  ofGroupScheme (GroupScheme.constant S Γ).X.hom

/-- The sections `h_S ⟶ Γ_S` at the elements of `Γ`, as a homomorphism from `Γ` to the global
sections of the constant group algebraic space. -/
noncomputable def constantSection : Γ →* (𝟙_ (Over (yoneda.obj S)) ⟶ (constant S Γ).obj) :=
  .mk' (fun i ↦ Functor.LaxMonoidal.ε (Over.post (X := S) yoneda) ≫
      (Over.post yoneda).map (GroupScheme.constantSection S Γ i)) fun i j ↦ by
    refine .trans ?_ (MonObj.comp_mul _ _ _)
    rw [map_mul]
    exact congrArg _ (map_mul ((Over.post (X := S) yoneda).homMonoidHom) _ _)

variable {S Γ}

/-- The section at `i` over a scheme `T` over `S` is the section of the constant group scheme. -/
theorem toUnit_comp_constantSection (T : Over S) (i : Γ) :
    toUnit ((Over.post yoneda).obj T) ≫ constantSection S Γ i =
      (Over.post yoneda).map (toUnit T ≫ GroupScheme.constantSection S Γ i) := by
  rw [Functor.map_comp]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  rw [← cancel_mono (Functor.OplaxMonoidal.η (Over.post (X := S) yoneda))]
  exact toUnit_unique _ _

/-- For a Zariski sheaf `X` over `h_S`, a morphism `Γ_S × T ⟶ X` is the same as a family of
morphisms `T ⟶ X` indexed by `Γ`, by restriction along the sections. -/
theorem sectionsCover_constantSection {X : Over (yoneda.obj S)}
    (hX : Presheaf.IsSheaf Scheme.zariskiTopology X.left) :
    ModObj.SectionsCover (constantSection S Γ) X := by
  refine .of_isSheaf (Y := Over.post yoneda) (J := Scheme.zariskiTopology.over S)
    (isSheaf_overPost_yoneda_op_comp _
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _) X
      ((isSheaf_iff_isSheaf_of_type _ _).mp hX)) (fun T g ↦ ?_) fun T i j hij hne ↦ ?_
  · obtain ⟨p, rfl⟩ := (Over.post yoneda).map_surjective g
    obtain ⟨R, hR, h⟩ := exists_sieve_constantSection p
    refine (Scheme.zariskiTopology.over S).superset_covering (fun V k hk ↦ ?_) hR
    obtain ⟨i, hi⟩ := h k hk
    exact ⟨i, ((Over.post yoneda).map_comp _ _).symm.trans
      ((congrArg _ hi).trans (toUnit_comp_constantSection V i).symm)⟩
  · rw [toUnit_comp_constantSection, toUnit_comp_constantSection] at hij
    have := isEmpty_of_toUnit_comp_constantSection_eq hne ((Over.post yoneda).map_injective hij)
    exact (Scheme.zariskiTopology.over S).superset_covering bot_le
      (Scheme.zariskiTopology.overEquiv_symm_mem_over T _
        (Scheme.bot_mem_grothendieckTopology T.left))

end GroupSpace

variable {S Γ}

/-- An algebraic space is a Zariski sheaf, since the Zariski topology is coarser than the fppf
topology. -/
theorem isSheaf_zariskiTopology_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) : Presheaf.IsSheaf Scheme.zariskiTopology F :=
  (isSheaf_iff_isSheaf_of_type _ _).mpr <|
    Presieve.isSheaf_of_le _ Scheme.zariskiTopology_le_fppfTopology <|
      (isSheaf_iff_isSheaf_of_type _ _).mp hF.isSheaf

/-- **Actions of a constant group.** For a finite group `Γ` and a presheaf `X` over `h_S` whose
underlying presheaf is a Zariski sheaf, actions of the constant group algebraic space `Γ_S` on `X`
are the same as homomorphisms `Γ →* Aut X`, by restriction to the sections at the elements of
`Γ`. -/
@[expose]
noncomputable def Action.constantEquiv {X : Over (yoneda.obj S)}
    (hX : Presheaf.IsSheaf Scheme.zariskiTopology X.left) :
    ModObj (GroupSpace.constant S Γ).obj X ≃ (Γ →* Aut X) :=
  ModObj.equivMonoidHomAut (GroupSpace.sectionsCover_constantSection hX)

/-- The automorphism of `X` attached to `i` by an action is the action of the section at `i`. -/
theorem Action.comp_constantEquiv_apply_hom {X : Over (yoneda.obj S)}
    (hX : Presheaf.IsSheaf Scheme.zariskiTopology X.left)
    (m : ModObj (GroupSpace.constant S Γ).obj X) (i : Γ) {T : Over (yoneda.obj S)} (x : T ⟶ X) :
    x ≫ (constantEquiv hX m i).asIso.hom = (toUnit T ≫ GroupSpace.constantSection S Γ i) • x :=
  ModObj.comp_monoidHomAut_apply_hom _ X i x

/-- The action attached to a homomorphism `ρ : Γ →* Aut X`: the section at `i` acts by `ρ i`. -/
theorem Action.constantSection_smul_constantEquiv_symm {X : Over (yoneda.obj S)}
    (hX : Presheaf.IsSheaf Scheme.zariskiTopology X.left) (ρ : Γ →* Aut X) (i : Γ)
    {T : Over (yoneda.obj S)} (x : T ⟶ X) :
    letI := (constantEquiv hX).symm ρ
    (toUnit T ≫ GroupSpace.constantSection S Γ i) • x = x ≫ (ρ i).asIso.hom := by
  rw [← comp_constantEquiv_apply_hom hX, Equiv.apply_symm_apply]

end TauCeti.AlgebraicGeometry.Groups
