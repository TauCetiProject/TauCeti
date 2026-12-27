/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Preadditive.TorsionFree
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import TauCeti.Algebra.Category.Grp.TorsionFree
import TauCeti.CategoryTheory.Sites.Limits

/-!
# Torsion-free abelian sheaves

Sheafification is exact, so it sends presheaves of torsion-free abelian groups to torsion-free
abelian sheaves. Consequently the constant sheaf `ℤ` is torsion-free, and every abelian sheaf is a
quotient of a torsion-free one, the sheafification of the presheaf of free abelian groups on its
sections.

## Main declarations

* `CategoryTheory.Sheaf.exists_epi_torsionFree`: every abelian sheaf is a quotient of a torsion-free
  one.
* `CategoryTheory.Sheaf.torsionFree_constantSheaf_int`: the constant sheaf `ℤ` is torsion-free.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]

/-- Every abelian sheaf is a quotient of a torsion-free one. -/
theorem exists_epi_torsionFree (F : Sheaf J AddCommGrpCat.{w}) :
    ∃ (Z : Sheaf J AddCommGrpCat.{w}) (f : Z ⟶ F), Epi f ∧ ObjectProperty.torsionFree _ Z := by
  let p := Functor.whiskerLeft F.obj AddCommGrpCat.adj.counit
  have (V : Cᵒᵖ) : Epi (p.app V) :=
    (AddCommGrpCat.epi_iff_surjective _).2 fun x ↦
      ⟨FreeAddCommGroup.of x, FreeAddCommGroup.lift_apply_of _ _⟩
  have : Epi p := NatTrans.epi_of_epi_app _
  refine ⟨_, (presheafToSheaf J _).map p ≫ (sheafificationAdjunction J _).counit.app F,
    inferInstance, (ObjectProperty.torsionFree_of_forall_obj fun V ↦
      (ObjectProperty.torsionFree_addCommGrpCat_iff _).2 ?_).map _⟩
  exact (FreeAddCommGroup.equivFinsupp _).injective.moduleIsTorsionFree _ fun m x ↦
    map_zsmul (FreeAddCommGroup.equivFinsupp _) m x

/-- The constant abelian sheaf `ℤ` is torsion-free. -/
lemma torsionFree_constantSheaf_int :
    ObjectProperty.torsionFree _ ((constantSheaf J AddCommGrpCat.{w}).obj (.of (ULift ℤ))) :=
  (ObjectProperty.torsionFree_of_forall_obj fun _ ↦
    (ObjectProperty.torsionFree_addCommGrpCat_iff _).2
      (inferInstanceAs (Module.IsTorsionFree ℤ (ULift.{w} ℤ)))).map (presheafToSheaf J _)

end CategoryTheory.Sheaf
