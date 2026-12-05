/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.Condensed.Limits
public import TauCeti.CategoryTheory.Sites.Coherent.Colimits

/-!
# Colimits of condensed sets

Condensed sets have all small colimits (`CondensedSet.hasColimits`): this is an instance of
Mathlib's construction of colimits of sheaves by sheafification, recorded directly for
`CondensedSet` because the generic search for it is slow.

Filtered colimits of condensed sets are computed sectionwise: the inclusion into presheaves
preserves them (`CondensedSet.preservesColimitsOfShape_sheafToPresheaf`), because on the
coherent site of compact Hausdorff spaces the sheaf condition is a finite limit condition, and
filtered colimits of sets commute with finite limits. Writing a
coproduct as the filtered colimit of its finite subcoproducts, every section over a compact
Hausdorff space `S` of a coproduct `∐ Y` of condensed sets comes from the coproduct of finitely
many of the `Y i` (`CondensedSet.exists_sigmaDesc_app_eq`). This is the compactness of `S`
that makes the condensed sets represented by compact Hausdorff spaces quasicompact.
-/

public section

universe u

open CategoryTheory Limits Opposite CoproductsFromFiniteFiltered

namespace CondensedSet

/-- Condensed sets have all small colimits. -/
instance hasColimits : HasColimits CondensedSet.{u} :=
  have : HasWeakSheafify (coherentTopology CompHaus.{u}) (Type (u + 1)) := inferInstance
  ⟨fun _ _ ↦ inferInstance⟩

/-- Filtered colimits of condensed sets are computed sectionwise. -/
instance preservesColimitsOfShape_sheafToPresheaf {J : Type (u + 1)} [SmallCategory J]
    [IsFiltered J] :
    PreservesColimitsOfShape J (sheafToPresheaf (coherentTopology CompHaus.{u}) (Type (u + 1))) :=
  have := Sheaf.createsColimitsOfShapeCoherent (C := CompHaus.{u}) (A := Type (u + 1)) (J := J)
  inferInstance

/-- Every section over a compact Hausdorff space of a coproduct of condensed sets comes from the
coproduct of finitely many of the summands. -/
theorem exists_sigmaDesc_app_eq {ι : Type (u + 1)} (Y : ι → CondensedSet.{u}) (S : CompHaus.{u})
    (z : (∐ Y).obj.obj (op S)) :
    ∃ (s : Finset ι) (w : (∐ fun i : s ↦ Y i).obj.obj (op S)),
      (Sigma.desc fun i : s ↦ Sigma.ι Y i).hom.app (op S) w = z := by
  classical
  -- The coproduct is the filtered colimit of its finite subcoproducts, indexed by finite sets of
  -- `Discrete ι`, and evaluation at `S` preserves this colimit.
  have hc := isColimitOfPreserves (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op S))
    (isColimitFiniteSubproductsCocone Y)
  obtain ⟨s, w, rfl⟩ : ∃ (s : Finset (Discrete ι)) (w : (∐ fun i : s ↦ Y i.val.as).obj.obj (op S)),
      (Sigma.desc fun i : s ↦ Sigma.ι Y i.val.as).hom.app (op S) w = z :=
    Types.jointly_surjective_of_isColimit hc z
  -- Pass from the finite set `s` of `Discrete ι` to its image in `ι`.
  let r : (∐ fun i : s ↦ Y i.val.as) ⟶ ∐ fun i : s.image Discrete.as ↦ Y i :=
    Sigma.desc fun i ↦ Sigma.ι (fun i : s.image Discrete.as ↦ Y i)
      ⟨i.val.as, Finset.mem_image_of_mem _ i.property⟩
  have h : r ≫ (Sigma.desc fun i : s.image Discrete.as ↦ Sigma.ι Y i) =
      Sigma.desc fun i : s ↦ Sigma.ι Y i.val.as := by
    ext
    simp [r]
  refine ⟨s.image Discrete.as, r.hom.app (op S) w, ?_⟩
  rw [← h, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]

end CondensedSet
