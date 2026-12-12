/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Adj.Basic

/-!
# Pseudofunctors on specified adjunctions

A pseudofunctor induces a pseudofunctor between the bicategories of specified
adjunctions. It maps both adjoints, the unit and counit, and both members of each
conjugate pair. Its identity and composition comparisons are the original comparisons
on left adjoints and their inverses on right adjoints. This allows evaluation of path
adjunctions to retain its bicategorical coherence, rather than only its local action.
A strictly unitary pseudofunctor preserves identity adjunction arrows by equality;
a strict 2-functor also preserves their composition by equality.

The construction uses Mathlib's `Pseudofunctor.mapAdjunction` and Joël Riou's
bicategory `Bicategory.Adj`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C)

/-- Lift a pseudofunctor to specified adjunctions and conjugate pairs.
The object and arrow maps compute in the types of the mapped conjugate pairs. -/
@[expose, implicit_reducible]
def mapAdj : Adj B ⥤ᵖ Adj C where
  obj a := ⟨F.obj a.obj⟩
  map f := .mk (F.mapAdjunction f.adj)
  map₂ α := {
    τl := F.map₂ α.τl
    τr := F.map₂ α.τr
    conjugateEquiv_τl := by rw [F.conjugateEquiv_map₂, α.conjugateEquiv_τl] }
  map₂_id f := Adj.hom₂_ext (F.map₂_id f.l)
  map₂_comp α β := Adj.hom₂_ext (F.map₂_comp α.τl β.τl)
  mapId a := F.mapAdjunctionIdIso a.obj
  mapComp f g := F.mapAdjunctionCompIso f.adj g.adj
  map₂_whisker_left f g h α := by
    apply Adj.hom₂_ext
    simp
  map₂_whisker_right α h := by
    apply Adj.hom₂_ext
    simp
  map₂_associator f g h := by
    apply Adj.hom₂_ext
    simp
  map₂_left_unitor f := by
    apply Adj.hom₂_ext
    simp
  map₂_right_unitor f := by
    apply Adj.hom₂_ext
    simp

@[simp]
theorem mapAdj_obj (a : Adj B) : F.mapAdj.obj a = ⟨F.obj a.obj⟩ := (rfl)

variable {a b c : Adj B}

@[simp]
theorem mapAdj_map_l (f : a ⟶ b) : (F.mapAdj.map f).l = F.map f.l := (rfl)

@[simp]
theorem mapAdj_map_r (f : a ⟶ b) : (F.mapAdj.map f).r = F.map f.r := (rfl)

@[simp]
theorem mapAdj_map_adj (f : a ⟶ b) :
    (F.mapAdj.map f).adj = F.mapAdjunction f.adj := (rfl)

@[simp]
theorem mapAdj_map₂_τl {f g : a ⟶ b} (α : f ⟶ g) :
    (F.mapAdj.map₂ α).τl = F.map₂ α.τl := (rfl)

@[simp]
theorem mapAdj_map₂_τr {f g : a ⟶ b} (α : f ⟶ g) :
    (F.mapAdj.map₂ α).τr = F.map₂ α.τr := (rfl)

@[simp]
theorem mapAdj_mapId (a : Adj B) :
    F.mapAdj.mapId a = F.mapAdjunctionIdIso a.obj := (rfl)

@[simp]
theorem mapAdj_mapComp (f : a ⟶ b) (g : b ⟶ c) :
    F.mapAdj.mapComp f g = F.mapAdjunctionCompIso f.adj g.adj := (rfl)

/-- Taking left adjoints commutes with the lifted pseudofunctor, including its
identity and composition comparisons. -/
@[simp]
theorem mapAdj_comp_forget₁ :
    F.mapAdj.comp Adj.forget₁ = Adj.forget₁.comp F := by
  dsimp only [mapAdj, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
    Adj.forget₁]
  congr 2
  · funext a
    apply Iso.ext
    -- Compute the forgetful local functor before cancelling the identity comparison.
    change (F.mapAdjunctionIdIso a.obj).hom.τl ≫ 𝟙 _ =
      F.map₂ (𝟙 (𝟙 a.obj)) ≫ (F.mapId a.obj).hom
    simp
  · funext a b c f g
    apply Iso.ext
    -- The binary comparison is the same left component under both composite functors.
    change (F.mapAdjunctionCompIso f.adj g.adj).hom.τl ≫ 𝟙 _ =
      F.map₂ (𝟙 (f.l ≫ g.l)) ≫ (F.mapComp f.l g.l).hom
    simp

/-- Full faithfulness on left-adjoint maps supplies full faithfulness on conjugate
pairs: the right component is forced by conjugacy. -/
def fullyFaithfulMapAdj (a b : Adj B)
    (h : (F.mapFunctor a.obj b.obj).FullyFaithful) :
    (F.mapAdj.mapFunctor a b).FullyFaithful where
  preimage {f g} α := {
    τl := h.preimage α.τl
    τr := conjugateEquiv g.adj f.adj (h.preimage α.τl) }
  map_preimage α := by
    apply Adj.hom₂_ext
    exact h.map_preimage α.τl
  preimage_map α := by
    apply Adj.hom₂_ext
    exact h.preimage_map α.τl

@[simp]
theorem fullyFaithfulMapAdj_preimage_τl (a b : Adj B)
    (h : (F.mapFunctor a.obj b.obj).FullyFaithful)
    {f g : a ⟶ b} (α : F.mapAdj.map f ⟶ F.mapAdj.map g) :
    ((F.fullyFaithfulMapAdj a b h).preimage α).τl = h.preimage α.τl := (rfl)

/-- Faithfulness on left components detects equality of mapped conjugate pairs. -/
instance (a b : Adj B) [(F.mapFunctor a.obj b.obj).Faithful] :
    (F.mapAdj.mapFunctor a b).Faithful where
  map_injective h := Adj.hom₂_ext
    ((F.mapFunctor a.obj b.obj).map_injective (congrArg Adj.Hom₂.τl h))

/-- A preimage of the left component determines a preimage of the conjugate pair. -/
instance (a b : Adj B) [(F.mapFunctor a.obj b.obj).Full] :
    (F.mapAdj.mapFunctor a b).Full where
  map_surjective {f g} α := by
    obtain ⟨τ, hτ⟩ := (F.mapFunctor a.obj b.obj).map_surjective α.τl
    exact ⟨{ τl := τ, τr := conjugateEquiv g.adj f.adj τ }, Adj.hom₂_ext hτ⟩

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.StrictlyUnitaryPseudofunctor

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : StrictlyUnitaryPseudofunctor B C)

/-- A strictly unitary pseudofunctor preserves the full specified identity adjunction as an arrow
of the adjunction bicategory. -/
@[simp]
theorem mapAdj_map_id (a : Adj B) :
    F.toPseudofunctor.mapAdj.map (𝟙 a) = 𝟙 (F.toPseudofunctor.mapAdj.obj a) := by
  have h := (Adjunction.heq_iff_unit_counit rfl rfl
    (heq_of_eq (F.map_id a.obj)) (heq_of_eq (F.map_id a.obj)) _ _).mp
      (F.mapAdjunction_id_heq a.obj)
  exact Adj.Hom.ext (F.map_id _) (F.map_id _) h.1 h.2

end CategoryTheory.StrictlyUnitaryPseudofunctor

namespace CategoryTheory.StrictPseudofunctor

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : StrictPseudofunctor B C)

/-- A strict 2-functor preserves composition of full specified adjunction arrows. -/
@[simp]
theorem mapAdj_map_comp {a b c : Adj B} (f : a ⟶ b) (g : b ⟶ c) :
    F.toPseudofunctor.mapAdj.map (f ≫ g) =
      F.toPseudofunctor.mapAdj.map f ≫ F.toPseudofunctor.mapAdj.map g := by
  have h := (Adjunction.heq_iff_unit_counit rfl rfl
    (heq_of_eq (F.map_comp f.l g.l)) (heq_of_eq (F.map_comp g.r f.r)) _ _).mp
      (F.mapAdjunction_comp_heq f.adj g.adj)
  exact Adj.Hom.ext (F.map_comp _ _) (F.map_comp _ _) h.1 h.2

end CategoryTheory.StrictPseudofunctor
