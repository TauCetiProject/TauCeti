/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# Invertible sheaves of modules

Mathlib's `SheafOfModules.IsLocallyFree` remembers local generating families but deliberately
allows their ranks to vary. This file refines that local data by requiring each local generating
type to have exactly one element, which is the site-level content of being locally free of rank
one. Nothing here is specific to schemes, so everything is stated for a sheaf of modules over an
arbitrary site.

## Main declarations

* `SheafOfModules.LocalGeneratorsData.IsInvertible q` says that every presentation
  `free (q.generators i).I ⟶ M.over (q.X i)` is an isomorphism and that each indexing type is
  nonempty and a subsingleton;
* `TauCeti.SheafOfModules.IsInvertible M` says that such data exists for the sheaf of modules `M`;
* `SheafOfModules.isInvertible R` is the corresponding property of objects;
* `SheafOfModules.LocalGeneratorsData.ofIso` transports local generator data along an
  isomorphism of sheaves of modules, and `TauCeti.SheafOfModules.IsInvertible.of_iso` transports
  invertibility along one.

The predicate implies Mathlib's local freeness (and hence quasi-coherence). Every free sheaf whose
indexing type is nonempty and a subsingleton is invertible.

The scheme-level packaging, where such a sheaf is an invertible sheaf on a scheme, is in
`TauCeti/AlgebraicGeometry/LineBundle/Basic.lean`. The construction reuses Mathlib's
`SheafOfModules.LocalGeneratorsData`, `IsLocallyFreeData`, and `IsLocallyFree` API from
`Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree`.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v₁ u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M N : SheafOfModules.{u} R}

/-- Local generators exhibit a sheaf of modules as invertible when they freely generate it
on a cover and every local generating type has exactly one element. -/
structure _root_.SheafOfModules.LocalGeneratorsData.IsInvertible
    (q : SheafOfModules.LocalGeneratorsData M) : Prop where
  /-- The local generators freely generate the restricted sheaf. -/
  isLocallyFreeData : q.IsLocallyFreeData
  /-- Every local free basis has at least one element. -/
  basisNonempty (i : q.I) : Nonempty (q.generators i).I
  /-- Every local free basis has at most one element. -/
  basisSubsingleton (i : q.I) : Subsingleton (q.generators i).I

variable (M) in
/-- A sheaf of modules is invertible if it is locally free of rank one. The witness is
local generator data whose free presentations are isomorphisms and whose basis types have
exactly one element. -/
class IsInvertible : Prop where
  /-- A rank-one local trivialization of the sheaf. -/
  exists_isInvertible :
    ∃ q : SheafOfModules.LocalGeneratorsData.{u₁} M,
      SheafOfModules.LocalGeneratorsData.IsInvertible q

variable (R) in
/-- The property of being an invertible sheaf of modules, as a property of objects. -/
abbrev _root_.SheafOfModules.isInvertible : ObjectProperty (SheafOfModules.{u} R) :=
  IsInvertible

/-- An invertible sheaf is locally free. -/
instance IsInvertible.isLocallyFree (M : SheafOfModules.{u} R) [h : IsInvertible M] :
    M.IsLocallyFree := by
  obtain ⟨q, hq⟩ := h.exists_isInvertible
  have := hq.isLocallyFreeData
  exact q.isLocallyFree

/-- Transport local generator data along an isomorphism of sheaves of modules: the same cover, with
each family of local generators pushed forward along the restricted isomorphism. -/
@[expose, simps]
def _root_.SheafOfModules.LocalGeneratorsData.ofIso (q : SheafOfModules.LocalGeneratorsData M)
    (e : M ≅ N) :
    SheafOfModules.LocalGeneratorsData N where
  I := q.I
  X := q.X
  coversTop := q.coversTop
  generators i := (q.generators i).ofEpi ((SheafOfModules.overFunctor R (q.X i)).mapIso e).hom

/-- Rank-one local generator data stays rank one after transport along an isomorphism. -/
theorem _root_.SheafOfModules.LocalGeneratorsData.IsInvertible.ofIso
    {q : SheafOfModules.LocalGeneratorsData M}
    (hq : SheafOfModules.LocalGeneratorsData.IsInvertible q) (e : M ≅ N) :
    SheafOfModules.LocalGeneratorsData.IsInvertible
      (SheafOfModules.LocalGeneratorsData.ofIso q e) where
  isLocallyFreeData :=
    { isIso := by
        -- `ofIso` leaves the index type of the cover untouched, so the index may be taken in
        -- `q.I`; each transported presentation is then a composite of two isomorphisms.
        change ∀ i : q.I, IsIso ((q.generators i).ofEpi
          ((SheafOfModules.overFunctor R (q.X i)).mapIso e).hom).π
        intro i
        rw [SheafOfModules.GeneratingSections.ofEpi_π]
        exact IsIso.comp_isIso' (hq.isLocallyFreeData.isIso i) inferInstance }
  -- `ofIso` keeps the cover and `ofEpi` keeps each index type, so the transported basis types
  -- are definitionally the original ones. The simp lemmas `ofIso_generators` and `ofEpi_I` cannot
  -- be rewritten with here, since the index `i` lives in the dependent type `(ofIso q e).I`.
  basisNonempty := hq.basisNonempty
  basisSubsingleton := hq.basisSubsingleton

/-- Invertibility transports along an isomorphism of sheaves of modules. -/
theorem IsInvertible.of_iso (e : M ≅ N) [h : IsInvertible M] : IsInvertible N := by
  obtain ⟨q, hq⟩ := h.exists_isInvertible
  exact ⟨SheafOfModules.LocalGeneratorsData.ofIso q e, hq.ofIso e⟩

instance : (SheafOfModules.isInvertible R).IsClosedUnderIsomorphisms where
  of_iso e hM := IsInvertible.of_iso e (h := hM)

section

variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify J AddCommGrpCat.{u}]
  [∀ Y : C, HasSheafify (J.over Y) AddCommGrpCat.{u}] [Limits.HasBinaryProducts C]

/-- A free sheaf whose indexing type has exactly one element is an invertible sheaf. -/
instance free_isInvertible (I : Type u) [Nonempty I] [Subsingleton I] :
    IsInvertible (SheafOfModules.free (R := R) I) where
  exists_isInvertible :=
    ⟨(SheafOfModules.free.generatingSections (R := R) I).localGeneratorsData,
      { isLocallyFreeData := inferInstance
        -- the index type of each generating family of `free.generatingSections I` is
        -- definitionally `I` itself, so the two goals are the ambient instances.
        basisNonempty _ := inferInstanceAs (Nonempty I)
        basisSubsingleton _ := inferInstanceAs (Subsingleton I) }⟩

end

end SheafOfModules

end

end TauCeti
