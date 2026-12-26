/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.NormalizedDecalage.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits

/-!
# The normalized décalage and filtered colimits

The degree-`n` term of the normalized décalage `E_p(M)` of a cochain complex `M` of abelian groups
consists of the elements of `Mⁿ` whose differential is divisible by `p`. In a filtered colimit of
cochain complexes every such element comes from such an element of some term of the diagram.

## Main results

* `CochainComplex.isColimit_exists_rep_mem_decalageAddSubgroup`: an element of a filtered colimit
  whose differential is divisible by `p` comes from such an element of a term.
-/

public section

open CategoryTheory Limits

universe u

namespace CochainComplex

variable {J : Type*} [Category* J] [IsFiltered J] [HasColimitsOfShape J AddCommGrpCat.{u}]
  [PreservesColimitsOfShape J (forget AddCommGrpCat.{u})]
  {G : J ⥤ CochainComplex AddCommGrpCat.{u} ℤ} {c : Cocone G}

/-- An element of a filtered colimit of cochain complexes whose differential is divisible by `p`
comes from an element of some term whose differential is divisible by `p`. -/
lemma isColimit_exists_rep_mem_decalageAddSubgroup (hc : IsColimit c) {p : ℕ} {n : ℤ}
    {x : c.pt.X n} (hx : x ∈ c.pt.decalageAddSubgroup p n) :
    ∃ (j : J) (y : (G.obj j).X n), y ∈ (G.obj j).decalageAddSubgroup p n ∧
      ((c.ι.app j).f n).hom y = x := by
  have hw {i j : J} (f : i ⟶ j) (m : ℤ) (y : (G.obj i).X m) :
      ((c.ι.app j).f m).hom (((G.map f).f m).hom y) = ((c.ι.app i).f m).hom y :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (c.w f) m) y
  obtain ⟨z, hz⟩ := (mem_decalageAddSubgroup_iff _ _).1 hx
  obtain ⟨i, x, rfl⟩ := HomologicalComplex.isColimit_exists_rep hc x
  obtain ⟨j, z, rfl⟩ := HomologicalComplex.isColimit_exists_rep hc z
  -- The relation `p • z = d x` holds after moving `x` and `z` to a common later term `k`.
  rw [← hw (IsFiltered.leftToMax i j) n x, ← hw (IsFiltered.rightToMax i j) (n + 1) z,
    HomologicalComplex.Hom.comm_apply, ← map_nsmul,
    HomologicalComplex.isColimit_ι_eq_iff hc] at hz
  obtain ⟨k, f, hf⟩ := hz
  rw [map_nsmul, ← HomologicalComplex.Hom.comm_apply] at hf
  exact ⟨k, _, (mem_decalageAddSubgroup_iff _ _).2 ⟨_, hf⟩, (hw f n _).trans (hw _ n x)⟩

end CochainComplex
