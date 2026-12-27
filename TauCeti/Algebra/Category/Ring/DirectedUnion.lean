/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.Algebra.Category.Ring.FilteredColimits

import TauCeti.Algebra.Category.Ring.Colimits

/-!
# Directed unions of subalgebras as colimits of semirings and rings

A monotone family `S` of `R`-subalgebras of an `R`-algebra `A`, indexed by a preorder `ι`, is a
diagram in `CommSemiRingCat`, or in `CommRingCat` if `R` and `A` are rings, whose transition maps
are the inclusions. When `ι` is directed and the subalgebras exhaust `A`, the inclusions `S i → A`
exhibit `A` as the colimit of this diagram: every element of `A` lies in some `S i`, and the
transition maps are injective. The statement for rings follows from the one for semirings, because
the forgetful functor reflects filtered colimits. Applying `Spec`, `Spec A` is then the cofiltered
limit of the `Spec (S i)`.

## Main declarations

* `TauCeti.CommSemiRingCat.subalgebraDiagram`, `TauCeti.CommSemiRingCat.subalgebraCocone`,
  `TauCeti.CommSemiRingCat.isColimitSubalgebraCocone`: the diagram, cocone and colimit below for
  algebras over commutative semirings.
* `TauCeti.CommRingCat.subalgebraDiagram`: the diagram `i ↦ S i` with the inclusions.
* `TauCeti.CommRingCat.subalgebraCocone`: the cocone of inclusions `S i → A`.
* `TauCeti.CommRingCat.isColimitSubalgebraCocone`: for directed `ι` and `⨆ i, S i = ⊤`, this
  cocone is a colimit.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti.CommSemiRingCat

variable {R : Type*} [CommSemiring R] {A : Type u} [CommSemiring A] [Algebra R A] {ι : Type u}
  [Preorder ι] (S : ι →o Subalgebra R A)

/-- The diagram in `CommSemiRingCat` of a monotone family of subalgebras, whose transition maps
are the inclusions. -/
@[expose]
def subalgebraDiagram : ι ⥤ CommSemiRingCat.{u} where
  obj i := .of (S i)
  map h := CommSemiRingCat.ofHom (Subalgebra.inclusion (S.monotone h.le)).toRingHom

/-- The stage of `subalgebraDiagram S` at `i` is the subalgebra `S i`. -/
@[simp]
lemma subalgebraDiagram_obj (i : ι) : (subalgebraDiagram S).obj i = .of (S i) := (rfl)

/-- The transition maps of `subalgebraDiagram S` are the inclusions of the subalgebras. -/
@[simp]
lemma subalgebraDiagram_map {i j : ι} (h : i ⟶ j) :
    (subalgebraDiagram S).map h =
      CommSemiRingCat.ofHom (Subalgebra.inclusion (S.monotone h.le)).toRingHom := (rfl)

/-- The cocone on `subalgebraDiagram S` with point `A`, given by the inclusions `S i → A`. -/
@[expose]
def subalgebraCocone : Cocone (subalgebraDiagram S) where
  pt := .of A
  ι.app i := CommSemiRingCat.ofHom (S i).val.toRingHom

/-- The point of `subalgebraCocone S` is the ambient algebra. -/
@[simp]
lemma subalgebraCocone_pt : (subalgebraCocone S).pt = .of A := (rfl)

/-- The legs of `subalgebraCocone S` are the inclusions into the ambient algebra. -/
@[simp]
lemma subalgebraCocone_ι_app (i : ι) :
    (subalgebraCocone S).ι.app i = CommSemiRingCat.ofHom (S i).val.toRingHom := (rfl)

/-- An algebra is the colimit in `CommSemiRingCat` of a directed family of subalgebras exhausting
it. -/
noncomputable def isColimitSubalgebraCocone [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (hS : ⨆ i, S i = ⊤) : IsColimit (subalgebraCocone S) := by
  have : ReflectsColimit (subalgebraDiagram S) (forget CommSemiRingCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms ..
  refine isColimitOfReflects (forget _) (Types.FilteredColimit.isColimitOf' _
    ((forget CommSemiRingCat.{u}).mapCocone (subalgebraCocone S)) ?_ ?_)
  · intro (x : A)
    have hx : x ∈ ((⨆ i, S i : Subalgebra R A) : Set A) := by
      rw [hS]
      exact Set.mem_univ x
    rw [Subalgebra.coe_iSup_of_directed S.monotone.directed_le] at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  · intro i x y h
    refine ⟨i, 𝟙 i, ?_⟩
    simp only [CategoryTheory.Functor.map_id, types_id_apply]
    exact Subtype.ext h

end TauCeti.CommSemiRingCat

namespace TauCeti.CommRingCat

variable {R : Type*} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {ι : Type u}
  [Preorder ι] (S : ι →o Subalgebra R A)

/-- The diagram in `CommRingCat` of a monotone family of subalgebras, whose transition maps are
the inclusions. -/
@[expose]
noncomputable def subalgebraDiagram : ι ⥤ CommRingCat.{u} where
  obj i := .of (S i)
  map h := CommRingCat.ofHom (Subalgebra.inclusion (S.monotone h.le)).toRingHom

/-- The stage of `subalgebraDiagram S` at `i` is the subalgebra `S i`. -/
@[simp]
lemma subalgebraDiagram_obj (i : ι) : (subalgebraDiagram S).obj i = .of (S i) := (rfl)

/-- The transition maps of `subalgebraDiagram S` are the inclusions of the subalgebras. -/
@[simp]
lemma subalgebraDiagram_map {i j : ι} (h : i ⟶ j) :
    (subalgebraDiagram S).map h =
      CommRingCat.ofHom (Subalgebra.inclusion (S.monotone h.le)).toRingHom := (rfl)

/-- The cocone on `subalgebraDiagram S` with point `A`, given by the inclusions `S i → A`. -/
@[expose]
noncomputable def subalgebraCocone : Cocone (subalgebraDiagram S) where
  pt := .of A
  ι.app i := CommRingCat.ofHom (S i).val.toRingHom

/-- The point of `subalgebraCocone S` is the ambient algebra. -/
@[simp]
lemma subalgebraCocone_pt : (subalgebraCocone S).pt = .of A := (rfl)

/-- The legs of `subalgebraCocone S` are the inclusions into the ambient algebra. -/
@[simp]
lemma subalgebraCocone_ι_app (i : ι) :
    (subalgebraCocone S).ι.app i = CommRingCat.ofHom (S i).val.toRingHom := (rfl)

/-- An algebra is the colimit in `CommRingCat` of a directed family of subalgebras exhausting
it. -/
noncomputable def isColimitSubalgebraCocone [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (hS : ⨆ i, S i = ⊤) : IsColimit (subalgebraCocone S) :=
  have : ReflectsColimit (subalgebraDiagram S) (forget₂ CommRingCat.{u} CommSemiRingCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms ..
  -- The forgetful functor sends this cocone definitionally to the one of semirings.
  isColimitOfReflects (forget₂ CommRingCat.{u} CommSemiRingCat.{u})
    (CommSemiRingCat.isColimitSubalgebraCocone S hS)

end TauCeti.CommRingCat
