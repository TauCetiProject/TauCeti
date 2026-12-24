/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Joins and images of relations on morphisms

Mathlib's `HomRel C` is the type of relations between parallel morphisms of a category `C`,
used to form quotient categories. This file orders these relations by inclusion, so that two
families of equations `r` and `s` can be imposed together as their join `r ⊔ s`, and it
transports a relation along a functor: `HomRel.map F s` relates the images `F.map f` and
`F.map g` of every pair of morphisms related by `s`. Along a quotient functor, the image is the
relation that a second family of equations induces on the first quotient.

## Main definitions and results

* the instance `CompleteLattice (HomRel C)`: the pointwise order, characterized by
  `HomRel.le_iff`, with its operations computed pointwise by `HomRel.sup_iff`, `HomRel.inf_iff`,
  `HomRel.top_iff`, `HomRel.bot_iff`, `HomRel.sSup_iff`, `HomRel.sInf_iff`, `HomRel.iSup_iff` and
  `HomRel.iInf_iff`;
* `HomRel.map F s`: the image of `s` along the functor `F`, with its universal property
  `HomRel.map_le_iff`, its monotonicity `HomRel.map_mono`, and its compatibility with identities,
  composites, the bottom relation and joins (`HomRel.map_id`, `HomRel.map_comp`,
  `HomRel.map_bot`, `HomRel.map_sup`, `HomRel.map_sSup`, `HomRel.map_iSup`).
-/

public section

universe v v' u u'

open CategoryTheory

namespace HomRel

variable {C : Type u} [Category.{v} C]

/-- Relations between parallel morphisms are ordered by inclusion: `r ≤ s` when every pair of
morphisms related by `r` is related by `s`. -/
instance instCompleteLattice : CompleteLattice (HomRel C) :=
  inferInstanceAs (CompleteLattice (∀ ⦃X Y : C⦄, (X ⟶ Y) → (X ⟶ Y) → Prop))

/-- One relation is below another when every pair related by the first is related by the
second. -/
theorem le_iff {r s : HomRel C} :
    r ≤ s ↔ ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → s f g :=
  Iff.rfl

/-- The join of two relations relates the pairs related by either of them. -/
@[simp]
theorem sup_iff {r s : HomRel C} {X Y : C} {f g : X ⟶ Y} : (r ⊔ s) f g ↔ r f g ∨ s f g :=
  Iff.rfl

/-- The meet of two relations relates the pairs related by both of them. -/
@[simp]
theorem inf_iff {r s : HomRel C} {X Y : C} {f g : X ⟶ Y} : (r ⊓ s) f g ↔ r f g ∧ s f g :=
  Iff.rfl

/-- The top relation relates every pair of parallel morphisms. -/
@[simp]
theorem top_iff {X Y : C} {f g : X ⟶ Y} : (⊤ : HomRel C) f g ↔ True :=
  Iff.rfl

/-- The bottom relation relates no pair of parallel morphisms. -/
@[simp]
theorem bot_iff {X Y : C} {f g : X ⟶ Y} : (⊥ : HomRel C) f g ↔ False :=
  Iff.rfl

/-- The supremum of a set of relations relates the pairs related by one of its members. -/
@[simp]
theorem sSup_iff {S : Set (HomRel C)} {X Y : C} {f g : X ⟶ Y} :
    (sSup S) f g ↔ ∃ r ∈ S, r f g :=
  ⟨fun h ↦ le_iff.1 (sSup_le (a := fun ⦃_ _⦄ f g ↦ ∃ r ∈ S, r f g)
    fun r hr ↦ le_iff.2 fun _ _ _ _ h ↦ ⟨r, hr, h⟩) h,
    fun ⟨_, hr, h⟩ ↦ le_iff.1 (le_sSup hr) h⟩

/-- The infimum of a set of relations relates the pairs related by all of its members. -/
@[simp]
theorem sInf_iff {S : Set (HomRel C)} {X Y : C} {f g : X ⟶ Y} :
    (sInf S) f g ↔ ∀ r ∈ S, r f g :=
  ⟨fun h _ hr ↦ le_iff.1 (sInf_le hr) h,
    fun h ↦ le_iff.1 (le_sInf (a := fun ⦃_ _⦄ f g ↦ ∀ r ∈ S, r f g)
      fun r hr ↦ le_iff.2 fun _ _ _ _ h ↦ h r hr) h⟩

/-- The supremum of a family of relations relates the pairs related by one of its members. -/
@[simp]
theorem iSup_iff {ι : Sort*} {r : ι → HomRel C} {X Y : C} {f g : X ⟶ Y} :
    (⨆ i, r i) f g ↔ ∃ i, r i f g := by
  simp [iSup, sSup_iff]

/-- The infimum of a family of relations relates the pairs related by all of its members. -/
@[simp]
theorem iInf_iff {ι : Sort*} {r : ι → HomRel C} {X Y : C} {f g : X ⟶ Y} :
    (⨅ i, r i) f g ↔ ∀ i, r i f g := by
  simp [iInf, sInf_iff]

variable {D : Type u'} [Category.{v'} D]

/-- The image of a relation `s` on the morphisms of `C` along a functor `F : C ⥤ D`: it relates
`F.map f` and `F.map g` whenever `s` relates `f` and `g`. -/
inductive map (F : C ⥤ D) (s : HomRel C) : HomRel D
  | mk {X Y : C} {f g : X ⟶ Y} : s f g → map F s (F.map f) (F.map g)

/-- The image of `s` along `F` is contained in a relation `t` exactly when `t` relates the
images of all pairs related by `s`. -/
theorem map_le_iff {F : C ⥤ D} {s : HomRel C} {t : HomRel D} :
    s.map F ≤ t ↔ ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, s f g → t (F.map f) (F.map g) :=
  ⟨fun h _ _ _ _ hfg ↦ le_iff.1 h (map.mk hfg), fun h ↦ le_iff.2 fun _ _ _ _ hfg ↦ by
    cases hfg with | mk hfg => exact h hfg⟩

/-- Taking images along a functor is monotone. -/
@[gcongr]
theorem map_mono {F : C ⥤ D} {s t : HomRel C} (h : s ≤ t) : s.map F ≤ t.map F :=
  map_le_iff.2 fun _ _ _ _ hfg ↦ map.mk (le_iff.1 h hfg)

/-- The image of the bottom relation is the bottom relation. -/
@[simp]
theorem map_bot (F : C ⥤ D) : (⊥ : HomRel C).map F = ⊥ :=
  le_antisymm (map_le_iff.2 fun _ _ _ _ h ↦ (bot_iff.1 h).elim) bot_le

/-- The image of the supremum of a set of relations is the supremum of their images. -/
@[simp]
theorem map_sSup (F : C ⥤ D) (S : Set (HomRel C)) : (sSup S).map F = ⨆ s ∈ S, s.map F :=
  le_antisymm
    (map_le_iff.2 fun _ _ _ _ h ↦ by
      obtain ⟨s, hs, h⟩ := sSup_iff.1 h
      exact le_iff.1 (le_iSup₂_of_le s hs le_rfl) (map.mk h))
    (iSup₂_le fun _ hs ↦ map_mono (le_sSup hs))

/-- The image of the supremum of a family of relations is the supremum of their images. -/
@[simp]
theorem map_iSup {ι : Sort*} (F : C ⥤ D) (r : ι → HomRel C) :
    (⨆ i, r i).map F = ⨆ i, (r i).map F := by
  rw [iSup, map_sSup, iSup_range]

/-- The image of a relation along the identity functor is the relation itself. -/
@[simp]
theorem map_id (s : HomRel C) : s.map (𝟭 C) = s :=
  le_antisymm (map_le_iff.2 fun _ _ _ _ h ↦ h) (le_iff.2 fun _ _ _ _ h ↦ map.mk h)

/-- The image of a relation along a composite of functors is the image of its image. -/
@[simp]
theorem map_comp {E : Type*} [Category* E] (F : C ⥤ D) (G : D ⥤ E) (s : HomRel C) :
    s.map (F ⋙ G) = (s.map F).map G :=
  le_antisymm (map_le_iff.2 fun _ _ _ _ h ↦ map.mk (map.mk h))
    (map_le_iff.2 fun _ _ _ _ h ↦ by cases h with | mk h => exact map.mk (F := F ⋙ G) h)

/-- The image of the join of two relations is the join of their images. -/
@[simp]
theorem map_sup (F : C ⥤ D) (r s : HomRel C) : (r ⊔ s).map F = r.map F ⊔ s.map F :=
  le_antisymm
    (map_le_iff.2 fun _ _ _ _ h ↦ h.elim (fun h ↦ .inl (map.mk h)) fun h ↦ .inr (map.mk h))
    (sup_le (map_le_iff.2 fun _ _ _ _ h ↦ map.mk (.inl h))
      (map_le_iff.2 fun _ _ _ _ h ↦ map.mk (.inr h)))

end HomRel
