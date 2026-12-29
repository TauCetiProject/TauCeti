/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.QuotientSheaf
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift

/-!
# Presentations of diamonds on a site

For a site with weak sheafification and a morphism property `proet`, a
`TauCeti.Perf.Diamond` is a sheaf presented as a quotient by an
`IsProEtaleEquivRel`. Both objects of the relation belong to the site.
The topology and the class of pro-étale maps are parameters.

* `Diamond.presentation` chooses a `Diamond.Presentation` of a diamond.
* On a subcanonical site, `Diamond.Presentation.atlas` is an epimorphism.
  If identities belong to the given class, `Diamond.uliftYoneda` gives the representable case.
* With full sheafification on a subcanonical site, `Diamond.relation_eq` identifies the
  relation with the fibre product of the atlas with itself.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Definitions 11.1–11.2 and
  Proposition 11.3 (i)–(ii), p. 54. Here the quotient uses the supplied topology.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.CategoryTheory

namespace TauCeti.Perf

universe w v u

variable {C : Type u} [Category.{v} C] {R X : C}

section

variable (proet : MorphismProperty C)

/-- An internal equivalence relation with both projections in the given class. -/
def IsProEtaleEquivRel (s t : R ⟶ X) : Prop :=
  IsEquivalenceRelation s t ∧ proet s ∧ proet t

/-- The relation condition separates the equivalence axioms from the two leg conditions. -/
theorem isProEtaleEquivRel_iff (s t : R ⟶ X) :
    IsProEtaleEquivRel proet s t ↔ IsEquivalenceRelation s t ∧ proet s ∧ proet t :=
  Iff.rfl

/-- The diagonal is a pro-étale equivalence relation if identities are pro-étale. -/
@[simp]
theorem IsProEtaleEquivRel.id [proet.ContainsIdentities] (X : C) :
    IsProEtaleEquivRel proet (𝟙 X) (𝟙 X) :=
  ⟨IsEquivalenceRelation.id X, proet.id_mem X, proet.id_mem X⟩

end

variable (J : GrothendieckTopology C) (proet : MorphismProperty C)
  [HasWeakSheafify J (Type (max v w))]
  (F : Sheaf J (Type (max v w)))

/-- A presentation specifies an atlas object, a relation and the quotient identification. -/
structure Diamond.Presentation where
  /-- The object presenting the sheaf. -/
  X : C
  /-- The object representing the relation. -/
  R : C
  /-- The first projection. -/
  s : R ⟶ X
  /-- The second projection. -/
  t : R ⟶ X
  /-- The relation is an equivalence relation with pro-étale projections. -/
  relation : IsProEtaleEquivRel proet s t
  /-- The quotient takes the legs in reverse order so its kernel pair has projections
  `s`, `t`, in that order. -/
  iso : F ≅ quotientSheaf.{w} J t s

/-- A diamond admits a presentation as a quotient by a pro-étale equivalence relation. -/
def Diamond : Prop := Nonempty (Diamond.Presentation J proet F)

namespace Diamond

/-- A sheaf is a diamond exactly when it admits a presentation. -/
theorem nonempty_presentation : Diamond J proet F ↔ Nonempty (Presentation J proet F) :=
  Iff.rfl

variable {J proet F}

/-- Choose a presentation of a diamond. -/
noncomputable def presentation (h : Diamond J proet F) : Presentation J proet F :=
  Classical.choice ((nonempty_presentation J proet F).mp h)

/-- The quotient by a pro-étale equivalence relation is a diamond. -/
theorem of_quotientSheaf {s t : R ⟶ X} (h : IsProEtaleEquivRel proet s t) :
    Diamond J proet (quotientSheaf.{w} J t s) :=
  ⟨⟨X, R, s, t, h, Iso.refl _⟩⟩

variable [J.Subcanonical]

/-- The diagonal presentation of a representable when identities are pro-étale. -/
noncomputable def diagonal (proet : MorphismProperty C) [proet.ContainsIdentities]
    (X : C) : Presentation J proet (J.uliftYoneda.{w}.obj X) :=
  ⟨X, X, 𝟙 X, 𝟙 X, IsProEtaleEquivRel.id proet X, asIso (quotientSheaf.π J (𝟙 X) (𝟙 X))⟩

/-- The diagonal uses identity legs and the canonical projection as its identification. -/
theorem diagonal_def (proet : MorphismProperty C) [proet.ContainsIdentities] (X : C) :
    diagonal (J := J) proet X =
      (⟨X, X, 𝟙 X, 𝟙 X, IsProEtaleEquivRel.id proet X,
        asIso (quotientSheaf.π J (𝟙 X) (𝟙 X))⟩ :
        Presentation J proet (J.uliftYoneda.{w}.obj X)) := (rfl)

/-- Representables are diamonds if identities are pro-étale. -/
@[simp]
theorem uliftYoneda (proet : MorphismProperty C) [proet.ContainsIdentities] (X : C) :
    Diamond J proet (J.uliftYoneda.{w}.obj X) :=
  ⟨diagonal proet X⟩

variable (P : Presentation J proet F)

/-- The quotient projection transported along the specified identification. -/
noncomputable def Presentation.atlas : J.uliftYoneda.{w}.obj P.X ⟶ F :=
  quotientSheaf.π J P.t P.s ≫ P.iso.inv

/-- Formula for the atlas in terms of the quotient projection. -/
theorem Presentation.atlas_def :
    P.atlas = quotientSheaf.π J P.t P.s ≫ P.iso.inv := (rfl)

/-- Transporting the atlas back recovers the canonical quotient projection. -/
@[reassoc (attr := simp)]
theorem Presentation.atlas_iso_hom : P.atlas ≫ P.iso.hom = quotientSheaf.π J P.t P.s := by
  rw [P.atlas_def, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The atlas of each presentation is an epimorphism. -/
instance Presentation.epi_atlas : Epi P.atlas := by
  rw [P.atlas_def]
  infer_instance

/-- The atlas identifies the two projections of the relation. -/
@[reassoc]
theorem Presentation.condition :
    J.uliftYoneda.{w}.map P.s ≫ P.atlas = J.uliftYoneda.{w}.map P.t ≫ P.atlas := by
  rw [P.atlas_def, quotientSheaf.condition_assoc]

/-- The specified relation is the kernel pair of the atlas. -/
theorem Presentation.isKernelPair [HasSheafify J (Type (max v w))] :
    IsKernelPair P.atlas (J.uliftYoneda.{w}.map P.s) (J.uliftYoneda.{w}.map P.t) := by
  rw [P.atlas_def]
  exact (quotientSheaf.kernelPair P.relation.1).comp_of_mono

/-- The map from the relation to the self-intersection of the atlas is an isomorphism. -/
theorem relation_eq [HasSheafify J (Type (max v w))] :
    IsIso (pullback.lift _ _ P.condition) :=
  P.isKernelPair.isIso_pullbackLift

end Diamond

end TauCeti.Perf

