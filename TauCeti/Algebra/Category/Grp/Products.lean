/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Coproducts of abelian groups

`AddCommGrpCat.directSumCofanIsColimit` exhibits the direct sum with the inclusions
`DirectSum.of` as a coproduct. It transports Mathlib's `ModuleCat.coproductCoconeIsColimit`
along the equivalence from integer modules to abelian groups. Maps out of the coproduct
are given by `DirectSum.toAddMonoid`, and componentwise maps by `DirectSum.map`.
-/

public section

open CategoryTheory CategoryTheory.Limits DirectSum

namespace AddCommGrpCat

universe v w

variable {ι : Type v} [DecidableEq ι] (A : ι → AddCommGrpCat.{max v w})

/-- The cofan of canonical inclusions of abelian groups into their direct sum. -/
abbrev directSumCofan : Cofan A :=
  Cofan.mk (of (⨁ i, A i)) fun i ↦ ofHom (DirectSum.of (fun j ↦ A j) i)

/-- The direct sum is a coproduct in the category of abelian groups. -/
noncomputable def directSumCofanIsColimit : IsColimit (directSumCofan A) := by
  let M := fun i ↦ ModuleCat.of ℤ (A i)
  refine IsColimit.ofIsoColimit (isColimitCofanMkObjOfIsColimit
    (forget₂ (ModuleCat ℤ) AddCommGrpCat) M _ (ModuleCat.coproductCoconeIsColimit M))
      (Cofan.ext (Iso.refl _) fun i ↦ ?_)
  rw [Iso.refl_hom, Category.comp_id, cofan_mk_inj, ModuleCat.forget₂_map]
  exact hom_ext (AddMonoidHom.ext (DirectSum.lof_eq_of ℤ ι (fun j ↦ A j) i))

/-- The induced map to the vertex of a cofan is the additive map extending its legs. -/
@[simp]
lemma directSumCofanIsColimit_desc (s : Cofan A) :
    (directSumCofanIsColimit A).desc s = ofHom (DirectSum.toAddMonoid fun i ↦ (s.inj i).hom) := by
  refine (directSumCofanIsColimit A).hom_ext fun ⟨i⟩ ↦ ?_
  rw [IsColimit.fac]
  refine hom_ext (AddMonoidHom.ext fun x ↦ ?_)
  simp [directSumCofan, Cofan.inj, DirectSum.toAddMonoid_of]

/-- The coproduct map of a family of additive morphisms acts componentwise on direct sums. -/
@[simp]
lemma directSumCofanIsColimit_map {A B : ι → AddCommGrpCat.{max v w}} (φ : ∀ i, A i ⟶ B i) :
    (directSumCofanIsColimit A).map (directSumCofan B) (Discrete.natTrans fun i ↦ φ i.as) =
      ofHom (DirectSum.map fun i ↦ (φ i).hom) := by
  refine (directSumCofanIsColimit A).hom_ext fun ⟨i⟩ ↦ ?_
  rw [IsColimit.ι_map]
  refine hom_ext (AddMonoidHom.ext fun x ↦ ?_)
  simp [directSumCofan, DirectSum.map_of]

end AddCommGrpCat
