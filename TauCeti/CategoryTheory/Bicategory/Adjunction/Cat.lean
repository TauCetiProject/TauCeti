/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor
import TauCeti.CategoryTheory.Category.Cat

/-!
# Adjunctions and adjoint equivalences in `Cat`

`Bicategory.Equivalence.toEquivalence` converts an adjoint equivalence in `Cat` to an ordinary
equivalence of categories with the given unit and counit.

A pseudofunctor `P` into `Cat` sends any specified adjunction in `B` to an ordinary adjunction
via `CategoryTheory.Adjunction.ofCat (P.mapAdjunction adj)`, and
`CategoryTheory.Adjunction.ofCat_congr_heq` gives heterogeneous congruence for `Adjunction.ofCat`
across equal `1`-morphisms in `Cat`.
When `P` is a `StrictlyUnitaryPseudofunctor`, this construction preserves identity adjunctions up to
heterogeneous equality (`ofCat_mapAdjunction_id_heq`). When `P` is a `StrictPseudofunctor`, the
unit and counit of the induced ordinary adjunction agree heterogeneously with
`(P.map₂ adj.unit).toNatTrans` and `(P.map₂ adj.counit).toNatTrans`, and the construction also
preserves composite adjunctions up to heterogeneous equality.
-/

public section

universe w₁ v₁ u₁ v₂ u₂

namespace CategoryTheory

namespace Bicategory.Equivalence

/-- An adjoint equivalence in `Cat` yields an equivalence of categories with the same functor,
inverse, unit, and counit. -/
-- Exposed so that the dependent unit and counit projections can be stated without casts.
@[expose, simps]
def toEquivalence {C D : Cat.{v₂, u₂}} (e : Bicategory.Equivalence C D) :
    (C : Type u₂) ≌ D where
  functor := e.hom.toFunctor
  inverse := e.inv.toFunctor
  unitIso := Cat.Hom.toNatIso e.unit
  counitIso := Cat.Hom.toNatIso e.counit
  functor_unitIso_comp := (CategoryTheory.Adjunction.ofCat e.adj).left_triangle_components

end Bicategory.Equivalence

open Bicategory

namespace Adjunction

/-- `Adjunction.ofCat` respects heterogeneous equality of bicategorical adjunctions between
equal `1`-morphisms in `Cat`. -/
theorem ofCat_congr_heq {C₁ C₂ : Cat.{v₂, u₂}} {F₁ F₂ : C₁ ⟶ C₂} {G₁ G₂ : C₂ ⟶ C₁}
    (hF : F₁ = F₂) (hG : G₁ = G₂) {adj₁ : Bicategory.Adjunction F₁ G₁}
    {adj₂ : Bicategory.Adjunction F₂ G₂} (h : adj₁ ≍ adj₂) :
    CategoryTheory.Adjunction.ofCat adj₁ ≍ CategoryTheory.Adjunction.ofCat adj₂ := by
  subst hF hG
  cases eq_of_heq h
  rfl

end Adjunction

namespace StrictlyUnitaryPseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- A strictly unitary pseudofunctor into `Cat` sends the identity adjunction to the ordinary
identity adjunction, up to heterogeneous equality. -/
theorem ofCat_mapAdjunction_id_heq (P : StrictlyUnitaryPseudofunctor B Cat.{v₂, u₂}) (a : B) :
    CategoryTheory.Adjunction.ofCat (P.mapAdjunction (Bicategory.Adjunction.id a)) ≍
      CategoryTheory.Adjunction.id (C := P.obj a) :=
  (CategoryTheory.Adjunction.ofCat_congr_heq (P.map_id a) (P.map_id a)
    (P.mapAdjunction_id_heq a)).trans
    (heq_of_eq (Bicategory.Adjunction.ofCat_id (P.obj a)))

end StrictlyUnitaryPseudofunctor

namespace StrictPseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The unit of the ordinary adjunction induced by a strict `2`-functor into `Cat` agrees
heterogeneously with the natural transformation `(P.map₂ adj.unit).toNatTrans`. -/
theorem ofCat_mapAdjunction_unit_heq (P : StrictPseudofunctor B Cat.{v₂, u₂})
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    (CategoryTheory.Adjunction.ofCat (P.mapAdjunction adj)).unit ≍
      (P.map₂ adj.unit).toNatTrans := by
  rw [CategoryTheory.Adjunction.ofCat_unit]
  exact (Cat.Hom₂.heq_iff_toNatTrans_heq (P.map_id a).symm (P.map_comp f g).symm).mp
    (P.mapAdjunction_unit_heq adj)

/-- The counit of the ordinary adjunction induced by a strict `2`-functor into `Cat` agrees
heterogeneously with the natural transformation `(P.map₂ adj.counit).toNatTrans`. -/
theorem ofCat_mapAdjunction_counit_heq (P : StrictPseudofunctor B Cat.{v₂, u₂})
    {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    (CategoryTheory.Adjunction.ofCat (P.mapAdjunction adj)).counit ≍
      (P.map₂ adj.counit).toNatTrans := by
  rw [CategoryTheory.Adjunction.ofCat_counit]
  exact (Cat.Hom₂.heq_iff_toNatTrans_heq (P.map_comp g f).symm (P.map_id b).symm).mp
    (P.mapAdjunction_counit_heq adj)

/-- A strict `2`-functor into `Cat` sends a composite adjunction to the composite of the
induced ordinary adjunctions, up to heterogeneous equality. -/
theorem ofCat_mapAdjunction_comp_heq (P : StrictPseudofunctor B Cat.{v₂, u₂})
    {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : Bicategory.Adjunction f₁ g₁) (adj₂ : Bicategory.Adjunction f₂ g₂) :
    CategoryTheory.Adjunction.ofCat (P.mapAdjunction (adj₁.comp adj₂)) ≍
      (CategoryTheory.Adjunction.ofCat (P.mapAdjunction adj₁)).comp
        (CategoryTheory.Adjunction.ofCat (P.mapAdjunction adj₂)) :=
  (CategoryTheory.Adjunction.ofCat_congr_heq (P.map_comp f₁ f₂) (P.map_comp g₂ g₁)
    (P.mapAdjunction_comp_heq adj₁ adj₂)).trans
    (heq_of_eq (Bicategory.Adjunction.ofCat_comp (P.mapAdjunction adj₁) (P.mapAdjunction adj₂)))

end StrictPseudofunctor

end CategoryTheory
