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
isomorphism `TauCeti.SeminormedCommRingCat₁.completionSpectrumIso` identifies the spectrum
of a diagram of completed rings with that of the original diagram. In particular one can
compute the spectrum before the last completion in a Banach ring colimit.

See Peter Scholze, *Berkovich Motives*, Definition 2.13 and Proposition 3.2.
-/

public section

open CategoryTheory Opposite UniformSpace

noncomputable section

namespace TauCeti.SeminormedCommRingCat₁

universe u

/-- The contravariant compact Hausdorff spectrum functor. Its object part reduces to the
native spectrum so that points can be evaluated directly on ring elements. -/
abbrev spectrumFunctor : SeminormedCommRingCat₁.{u}ᵒᵖ ⥤ CompHaus.{u} where
  obj A := CompHaus.of (Spectrum A.unop)
  map f := CompHausLike.ofHom _ (Spectrum.comap f.unop.hom f.unop.isBounded)
  map_id _ := congrArg (CompHausLike.ofHom _) Spectrum.comap_id
  map_comp f g :=
    congrArg (CompHausLike.ofHom _) (Spectrum.comap_comp _ _ f.unop.isBounded
      g.unop.isBounded)

-- Keep this named rewrite for naturality. Ordinary simp already uses Spectrum.comap_apply.
lemma spectrumFunctor_map_apply {A B : SeminormedCommRingCat₁.{u}} (f : A ⟶ B)
    (x : Spectrum B) (a : A) : spectrumFunctor.map f.op x a = x (f.hom a) :=
  Spectrum.comap_apply f.hom f.isBounded x a

/-- Restriction along completion identifies the two spectrum functors naturally. -/
def completionSpectrumIso :
    (completionFunctor ⋙ isBanach.ι).op ⋙ spectrumFunctor ≅ spectrumFunctor :=
  NatIso.ofComponents (fun A ↦ CompHausLike.isoOfHomeo (Spectrum.completionHomeomorph
    (A := A.unop))) (by
      intro A B f
      apply ConcreteCategory.ext_apply
      intro x
      apply Spectrum.ext
      intro a
      -- CompHausLike.isoOfHomeo has no direct application lemma for its hom.
      have app (X Y : CompHaus.{u}) (e : X ≃ₜ Y) (y : X) :
          (CompHausLike.isoOfHomeo e).hom y = e y := rfl
      simp only [Functor.comp_map, Functor.op_map, ObjectProperty.ι_map,
        ConcreteCategory.comp_apply]
      rw [app, app]
      rw [Spectrum.completionHomeomorph_apply, spectrumFunctor_map_apply,
        completionFunctor_map_coe]
      rw [spectrumFunctor_map_apply f.unop]
      rw [Spectrum.completionHomeomorph_apply])

@[simp↓]
lemma completionSpectrumIso_hom_app (A : SeminormedCommRingCat₁.{u})
    (x : Spectrum (Completion A)) :
    completionSpectrumIso.hom.app (op A) x = Spectrum.completionHomeomorph x := (rfl)

@[simp↓]
lemma completionSpectrumIso_inv_app (A : SeminormedCommRingCat₁.{u}) (x : Spectrum A) :
    completionSpectrumIso.inv.app (op A) x = Spectrum.completionHomeomorph.symm x := (rfl)

end TauCeti.SeminormedCommRingCat₁
