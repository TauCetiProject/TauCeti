/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.CompHaus.Basic
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
public import TauCeti.Analysis.Normed.Ring.SeminormedCommRingCat

/-!
# The Berkovich spectrum as a functor on seminormed rings

Contractive maps act contravariantly on the original norm-dominated points. The natural
isomorphism `TauCeti.SeminormedCommRingCat.completionSpectrumIso` identifies the spectrum
of a diagram of completed rings with that of the original diagram. In particular one can
compute the spectrum before the last completion in a Banach ring colimit.

See Peter Scholze, *Berkovich Motives*, Definition 2.13 and Proposition 3.2.
-/

public section

open CategoryTheory Opposite UniformSpace

noncomputable section

namespace TauCeti.SeminormedCommRingCat

universe u

/-- The contravariant compact Hausdorff spectrum functor. Its object part reduces to the
native spectrum so that points can be evaluated directly on ring elements. -/
abbrev spectrum : SeminormedCommRingCat.{u}ᵒᵖ ⥤ CompHaus.{u} where
  obj A := CompHaus.of (Spectrum A.unop)
  map f := CompHausLike.ofHom _ (Spectrum.comap f.unop.hom f.unop.isBounded)
  map_id _ := congrArg (CompHausLike.ofHom _) Spectrum.comap_id
  map_comp f g :=
    congrArg (CompHausLike.ofHom _) (Spectrum.comap_comp _ _ f.unop.isBounded
      g.unop.isBounded)

/-- Restriction along completion identifies the two spectrum functors naturally. -/
def completionSpectrumIso : (completion ⋙ isBanach.ι).op ⋙ spectrum ≅ spectrum :=
  NatIso.ofComponents (fun A ↦ CompHausLike.isoOfHomeo (Spectrum.completionHomeomorph
    (A := A.unop))) (by
      intro A B f
      apply ConcreteCategory.ext_apply
      intro x
      apply Spectrum.ext
      intro a
      -- The components act by the completion homeomorphism, and the two functor maps
      -- are pullbacks along the completed and original ring maps.
      change Spectrum.completionHomeomorph
        (Spectrum.comap (completion.map f.unop).hom.hom
          (completion.map f.unop).hom.isBounded x) a =
        Spectrum.comap f.unop.hom f.unop.isBounded (Spectrum.completionHomeomorph x) a
      simp only [Spectrum.completionHomeomorph_apply, Spectrum.comap_apply]
      rw [completion_map_coe])

@[simp↓]
lemma completionSpectrumIso_hom_app (A : SeminormedCommRingCat.{u})
    (x : Spectrum (Completion A)) :
    completionSpectrumIso.hom.app (op A) x = Spectrum.completionHomeomorph x := (rfl)

@[simp↓]
lemma completionSpectrumIso_inv_app (A : SeminormedCommRingCat.{u}) (x : Spectrum A) :
    completionSpectrumIso.inv.app (op A) x = Spectrum.completionHomeomorph.symm x := (rfl)

end TauCeti.SeminormedCommRingCat
