/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import TauCeti.CategoryTheory.EffectiveEpi.Sheaf
public import TauCeti.CategoryTheory.EffectiveEpi.Colimit

/-!
# Filtered colimits with monic legs

A cocone with monic legs over a filtered or empty diagram is colimiting if its legs form
an effective epimorphic family (`Limits.Cocone.isColimitOfMonoOfEffectiveEpiFamily`).
For sheaves of sets, the cocone is colimiting precisely when every section of its point
locally lifts to a stage (`Sheaf.isColimit_iff_exists_sieve`).

## References

* Peter Scholze, *Étale cohomology of diamonds*, §10, Proposition 10.5, pp. 50–51.
  The proof expresses a sub-v-sheaf of a totally disconnected perfectoid space as a
  filtered colimit of subobjects. The criterion here reduces the colimit step to local
  lifting of sections.
-/

public section

namespace CategoryTheory.Limits

variable {J : Type*} [Category* J] [IsFilteredOrEmpty J]
variable {C : Type*} [Category* C] {F : J ⥤ C} (c : Cocone F) [∀ j, Mono (c.ι.app j)]

/-- A cocone over a filtered or empty diagram is colimiting if its legs are monomorphisms
and form an effective epimorphic family. -/
noncomputable def Cocone.isColimitOfMonoOfEffectiveEpiFamily
    [EffectiveEpiFamily F.obj c.ι.app] : IsColimit c := by
  have compatible (s : Cocone F) {Z : C} (i j : J) (f : Z ⟶ F.obj i) (g : Z ⟶ F.obj j)
      (h : f ≫ c.ι.app i = g ≫ c.ι.app j) : f ≫ s.ι.app i = g ≫ s.ι.app j := by
    let u := IsFiltered.leftToMax i j
    let v := IsFiltered.rightToMax i j
    have e : f ≫ F.map u = g ≫ F.map v := by
      apply (cancel_mono (c.ι.app (IsFiltered.max i j))).mp
      simpa only [Category.assoc, c.w] using h
    simpa only [Category.assoc, s.w] using
      congrArg (fun a ↦ a ≫ s.ι.app (IsFiltered.max i j)) e
  exact {
    desc := fun s ↦ EffectiveEpiFamily.desc F.obj c.ι.app s.ι.app (compatible s)
    fac := fun s j ↦ EffectiveEpiFamily.fac F.obj c.ι.app s.ι.app (compatible s) j
    uniq := fun s m hm ↦ EffectiveEpiFamily.hom_ext F.obj c.ι.app m _ fun j ↦
      (hm j).trans (EffectiveEpiFamily.fac F.obj c.ι.app s.ι.app (compatible s) j).symm }

end CategoryTheory.Limits

namespace CategoryTheory.Sheaf

open Limits Opposite

universe w
variable {C : Type*} [Category* C] {K : GrothendieckTopology C}
variable [HasSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]
variable {J : Type*} [Category* J] [IsFilteredOrEmpty J]

/-- A filtered or empty diagram of subsheaves has the ambient sheaf as its colimit precisely
when each section locally lifts to some stage. The stage can vary across the cover. -/
theorem isColimit_iff_exists_sieve {F : J ⥤ Sheaf K (Type w)} (c : Cocone F)
    [∀ j, Mono (c.ι.app j)] :
    Nonempty (IsColimit c) ↔
      ∀ (U : C) (x : c.pt.obj.obj (op U)), ∃ S ∈ K U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
        ∃ i, Presheaf.imageSieve (c.ι.app i).hom x f := by
  rw [← effectiveEpiFamily_iff_exists_sieve]
  exact ⟨fun ⟨hc⟩ ↦ hc.effectiveEpiFamily,
    fun h ↦ by
      have := h
      exact ⟨c.isColimitOfMonoOfEffectiveEpiFamily⟩⟩

end CategoryTheory.Sheaf
