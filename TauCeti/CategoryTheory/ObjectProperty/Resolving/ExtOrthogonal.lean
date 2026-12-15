/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
public import TauCeti.CategoryTheory.ObjectProperty.Resolving.Abelian
import TauCeti.Algebra.Homology.Ext.Efface

/-!
# Ext orthogonals of resolving and coresolving subcategories

The degree-one right orthogonal of a resolving subcategory of an abelian category equals
its positive right orthogonal. Dually, the degree-one and positive left orthogonals of a
coresolving subcategory coincide. To lower the degree of an Ext class, refine an epimorphism
that kills it by an epimorphism from the resolving subcategory. The kernel of the composite
lies in the subcategory, so the long exact sequence reduces vanishing by one degree.
This is the generating case of Positselski and Stovicek's Lemma 7.1, which requires only
self-generation and closure under kernels of admissible epimorphisms, with a dual statement.
The module `TauCeti.CategoryTheory.Exact.ExtOrthogonal.Presentation` gives a separate criterion
for an object property whose objects admit suitable projective or injective presentations.

The positive left orthogonal of any object property is resolving precisely when every object
is a quotient of an object in the orthogonal. This holds in particular when there are enough
projectives. The positive right orthogonal satisfies the dual criterion. For the two halves of
a cotorsion pair in Krause's sense, the required epimorphisms and monomorphisms come from
the approximation sequences, as in his Lemma 7.1.12.

## References

* Leonid Positselski and Jan Stovicek, *Flat quasi-coherent sheaves as directed colimits, and
  quasi-coherent cotorsion periodicity*, Algebras and Representation Theory 27 (2024),
  Lemma 7.1, pp. 2283–2284.
* Maurice Auslander and Idun Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, §3, Lemmas 3.1(a) and 3.2(a).
* Henning Krause, *Homological Theory of Representations*, Cambridge University Press, 2021,
  §7.1, Lemma 7.1.12, for resolving and coresolving classes in a cotorsion pair.
-/

public section

namespace CategoryTheory.ObjectProperty

open Abelian Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (P : ObjectProperty C)

/-- The positive left orthogonal is resolving exactly when every object is a quotient of one
of its objects. -/
theorem isARResolving_positiveExtLeftOrthogonal_iff :
    P.positiveExtLeftOrthogonal.IsARResolving ↔
      ∀ X : C, ∃ (Y : C) (f : Y ⟶ X), P.positiveExtLeftOrthogonal Y ∧ Epi f :=
  ⟨fun _ ↦ IsARResolving.exists_epi, fun h ↦
    { exists_epi := h
      prop_X₁_of_shortExact := fun hS h₂ h₃ ↦
        positiveExtLeftOrthogonal_prop_X₁_of_shortExact hS h₂ h₃ }⟩

/-- The positive right orthogonal is coresolving exactly when every object embeds in one
of its objects. -/
theorem isARCoresolving_positiveExtRightOrthogonal_iff :
    P.positiveExtRightOrthogonal.IsARCoresolving ↔
      ∀ X : C, ∃ (Y : C) (f : X ⟶ Y), P.positiveExtRightOrthogonal Y ∧ Mono f :=
  ⟨fun _ ↦ IsARCoresolving.exists_mono, fun h ↦ IsARCoresolving.mk' _ h
    (fun {_} hS h₁ h₂ ↦ positiveExtRightOrthogonal_prop_X₃_of_shortExact hS h₁ h₂)⟩

instance [EnoughProjectives C] : P.positiveExtLeftOrthogonal.IsARResolving :=
  P.isARResolving_positiveExtLeftOrthogonal_iff.2
    (exists_epi_of_contains_projectives _ P.positiveExtLeftOrthogonal_of_projective)

instance [EnoughInjectives C] : P.positiveExtRightOrthogonal.IsARCoresolving :=
  P.isARCoresolving_positiveExtRightOrthogonal_iff.2
    (exists_mono_of_contains_injectives _ P.positiveExtRightOrthogonal_of_injective)

/-- For a resolving subcategory, degree-one right orthogonality is equivalent to right
orthogonality in every positive degree. -/
theorem extRightOrthogonal_one_eq_positiveExtRightOrthogonal [P.IsARResolving] :
    P.extRightOrthogonal 1 = P.positiveExtRightOrthogonal := by
  refine P.extRightOrthogonal_one_eq_positiveExtRightOrthogonal_of_exists_epi ?_
  intro n X Y hX e
  obtain ⟨Z, f, _, hf⟩ := e.exists_epi_mk₀_comp_eq_zero
  obtain ⟨W, g, hW, _⟩ := IsARResolving.exists_epi (P := P) Z
  refine ⟨W, g ≫ f, inferInstance, IsARResolving.prop_kernel (g ≫ f) hW hX, ?_⟩
  rw [← Ext.mk₀_comp_mk₀_assoc, hf, Ext.comp_zero]

/-- For a coresolving subcategory, degree-one left orthogonality is equivalent to left
orthogonality in every positive degree. -/
theorem extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal [P.IsARCoresolving] :
    P.extLeftOrthogonal 1 = P.positiveExtLeftOrthogonal := by
  refine P.extLeftOrthogonal_one_eq_positiveExtLeftOrthogonal_of_exists_mono ?_
  intro n X Y hY e
  obtain ⟨Z, f, _, hf⟩ := e.exists_mono_comp_mk₀_eq_zero
  obtain ⟨W, g, hW, _⟩ := IsARCoresolving.exists_mono (P := P) Z
  refine ⟨W, f ≫ g, inferInstance, IsARCoresolving.prop_cokernel (f ≫ g) hY hW, ?_⟩
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hf, Ext.zero_comp]

end CategoryTheory.ObjectProperty
