/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Equivalence

/-!
# Transport of the equipment property along equivalences

Let `D` and `E` be pseudo double categories, `G : E → D` a normal lax double functor and
`F : D ⥤ E` a functor of tight categories with a natural isomorphism `η : 𝟭 D ≅ F ⋙ G`.
Every tight arrow `f : a ⟶ b` of `D` then factors as `η_a ≫ G (F f) ≫ η_b⁻¹`. Since `G` sends
companions to companions and companions compose, `f` has a companion as soon as `F f`, `η_a`
and `η_b⁻¹` do; likewise for conjoints. Applied to the unit of an equivalence in
`DblCat`, this shows that a pseudo double category equivalent to an equipment is an equipment
precisely when each of its tight isomorphisms has a companion.

The hypothesis on tight isomorphisms cannot be dropped: an equivalence need not provide loose
arrows between distinct isomorphic objects. `TauCeti.CodiscreteTightDouble Bool` is equivalent
in `DblCat` to the terminal double category, which is an equipment, but its tight isomorphism
between the two distinct objects has no companion.

## Main declarations

* `TauCeti.HasCompanions.of_natIso`, `TauCeti.HasConjoints.of_natIso`: every tight arrow of `D`
  has a companion (conjoint) when those of `E` and the components of `η` and `η⁻¹` do.
* `TauCeti.IsEquipment.of_equivalence`: a pseudo double category equivalent in `DblCat` to an
  equipment, whose tight isomorphisms have companions, is an equipment.
* `TauCeti.isEquipment_iff_of_equivalence`: for `D` equivalent to an equipment, `D` is an
  equipment iff every tight isomorphism of `D` has a companion.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, §7, for equivalences of double categories
  ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)).
-/

public section

universe u v w x u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory

section NatIso

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Let `G : E → D` be a normal lax double functor and `η : 𝟭 D ≅ F ⋙ G` a natural isomorphism
of tight functors. If every tight arrow of `E` has a companion and the components of `η` and of
its inverse have companions, then every tight arrow of `D` has a companion. -/
theorem HasCompanions.of_natIso [HasCompanions E] (G : LaxDoubleFunctor E D) [G.IsNormal]
    {F : D ⥤ E} (η : 𝟭 D ≅ F ⋙ G.toFunctor) (hhom : ∀ a, Nonempty (Companion (η.hom.app a)))
    (hinv : ∀ a, Nonempty (Companion (η.inv.app a))) : HasCompanions D where
  nonempty_companion {a b} f := by
    obtain ⟨Ca⟩ := hhom a
    obtain ⟨Cb⟩ := hinv b
    obtain ⟨CF⟩ := HasCompanions.nonempty_companion (F.map f)
    -- `NatIso.naturality_2 η f` is `η_a ≫ G (F f) ≫ η_b⁻¹ = f`, up to the `rfl` lemmas
    -- `Functor.comp_map` and `Functor.id_map`.
    exact ⟨(Ca.comp ((G.mapCompanion CF).comp Cb)).cast (NatIso.naturality_2 η f)⟩

/-- Let `G : E → D` be a normal lax double functor and `η : 𝟭 D ≅ F ⋙ G` a natural isomorphism
of tight functors. If every tight arrow of `E` has a conjoint and the components of `η` and of
its inverse have conjoints, then every tight arrow of `D` has a conjoint. -/
theorem HasConjoints.of_natIso [HasConjoints E] (G : LaxDoubleFunctor E D) [G.IsNormal]
    {F : D ⥤ E} (η : 𝟭 D ≅ F ⋙ G.toFunctor) (hhom : ∀ a, Nonempty (Conjoint (η.hom.app a)))
    (hinv : ∀ a, Nonempty (Conjoint (η.inv.app a))) : HasConjoints D where
  nonempty_conjoint {a b} f := by
    obtain ⟨Ca⟩ := hhom a
    obtain ⟨Cb⟩ := hinv b
    obtain ⟨CF⟩ := HasConjoints.nonempty_conjoint (F.map f)
    -- `NatIso.naturality_2 η f` is `η_a ≫ G (F f) ≫ η_b⁻¹ = f`, up to the `rfl` lemmas
    -- `Functor.comp_map` and `Functor.id_map`.
    exact ⟨(Ca.comp ((G.mapConjoint CF).comp Cb)).cast (NatIso.naturality_2 η f)⟩

end NatIso

section Equivalence

variable {D E : DblCat.{u, v, w, x}}

/-- A pseudo double category `D` equivalent in `DblCat` to an equipment is an equipment, provided
every tight isomorphism of `D` has a companion. -/
theorem IsEquipment.of_equivalence (e : Bicategory.Equivalence D E) [IsEquipment E]
    (h : ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom)) : IsEquipment D :=
  let η := e.toTight.unitIso
  -- `(η.app a).hom` and `(η.app a).symm.hom` are `η.hom.app a` and `η.inv.app a` by `rfl`
  -- (`Iso.app_hom`, `Iso.app_inv`), and `e.toTight.inverse` is `e.inv.toFunctor`.
  have := HasCompanions.of_natIso e.inv.toLax η (fun a => h (η.app a))
    (fun a => h (η.app a).symm)
  have := HasConjoints.of_natIso e.inv.toLax η
    (fun a => (h (η.app a).symm).map (Companion.toConjointInv (η.app a).symm))
    (fun a => (h (η.app a)).map (Companion.toConjointInv (η.app a)))
  ⟨⟩

/-- A pseudo double category equivalent in `DblCat` to an equipment is an equipment iff each of
its tight isomorphisms has a companion. -/
theorem isEquipment_iff_of_equivalence (e : Bicategory.Equivalence D E) [IsEquipment E] :
    IsEquipment D ↔ ∀ {a b : D} (i : a ≅ b), Nonempty (Companion i.hom) :=
  ⟨fun _ _ _ i => HasCompanions.nonempty_companion i.hom, IsEquipment.of_equivalence e⟩

end Equivalence

end TauCeti
