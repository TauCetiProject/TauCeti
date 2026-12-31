/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SchemeLocal
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-!
# Flat surjective morphisms of algebraic spaces

If `f : F ⟶ G` is a flat morphism of algebraic spaces which is surjective on points and the
composite `f ≫ g : F ⟶ H` is flat, then `g : G ⟶ H` is flat. For schemes this is
`AlgebraicGeometry.Flat.of_comp_surjective`.

Every morphism from an algebraic space to a reduced scheme with at most one point, for instance to
the spectrum of a field, is flat.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.FlatSpace.of_comp_of_surjectiveOnPoints`: flatness descends
  along flat surjective morphisms.
* `TauCeti.AlgebraicGeometry.Spaces.AlgSpace.flatSpace_hasOfPrecompProperty`: the same statement as
  a cancellation property of morphisms of algebraic spaces.
* `TauCeti.AlgebraicGeometry.Spaces.FlatSpace.of_isReduced_of_subsingleton`: flatness over a
  reduced scheme with at most one point.

## References

* [Stacks Project, Definition 67.30.1](https://stacks.math.columbia.edu/tag/03ML)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

namespace FlatSpace

variable {F G H : SchemePresheaf.{u}}

/-- **Flatness descends along flat surjections.** Let `f : F ⟶ G` and `g : G ⟶ H` be morphisms of
algebraic spaces. If `f` is flat and surjective on points and `f ≫ g` is flat, then `g` is flat. -/
theorem of_comp_of_surjectiveOnPoints
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b)
    (hH : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ H), EtaleAtlas c) {f : F ⟶ G} {g : G ⟶ H}
    (hf : FlatSpace f) (hf' : SurjectiveOnPoints f) (hfg : FlatSpace (f ≫ g)) : FlatSpace g := by
  obtain ⟨_, b₀, hb₀⟩ := hG
  obtain ⟨W, c, hc⟩ := hH
  obtain ⟨V, q, k, hb, w⟩ := hb₀.exists_commSq hc g
  let b : yoneda.obj V ⟶ G := yoneda.map q ≫ b₀
  have w : b ≫ g = yoneda.map k ≫ c := w
  -- The base change `F ×_G V ⟶ V` is flat and surjective. Let `U` be an étale atlas of its source.
  have hV : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ yoneda.obj V), EtaleAtlas c :=
    ⟨V, 𝟙 _, .of_isIso _⟩
  have hsnd := hf.pullback_snd hV b
  have hsnd' : SurjectiveOnPoints (pullback.snd f b) :=
    MorphismProperty.pullback_snd _ _ hf'
  obtain ⟨U, _, a, _, _, ha, -⟩ := EtaleLocal.iff_exists_square.1 (flatSpace_def.le _ hsnd)
  obtain ⟨h, hh⟩ := yoneda.map_surjective (a ≫ pullback.snd f b)
  have : Flat h :=
    (iff_of_etaleAtlas (h := h) ha (EtaleAtlas.of_isIso (𝟙 _)).etale (by simp [hh])).1 hsnd
  have : Surjective h :=
    (SurjectiveOnPoints.iff_surjective_of_comp_eq ha.ofHom_surjective hh.symm).1 hsnd'
  -- The composite `U ⟶ F ×_G V ⟶ F` is étale, so `U ⟶ V ⟶ W` is a chart of `f ≫ g`.
  have : IsStableUnderComposition @Etale.{u} := IsMultiplicative.toIsStableUnderComposition
  have := relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  have := relative_isStableUnderBaseChange (F := yoneda) @Etale.{u}
  have he : MorphismProperty.presheaf @Etale (a ≫ pullback.fst f b) :=
    comp_mem _ _ _ ha.etale (MorphismProperty.pullback_fst _ _ hb.etale)
  have : Flat (h ≫ k) := (flatSpace_def.le _ hfg).prop he hc.etale (by
    rw [Functor.map_comp, Category.assoc (yoneda.map h), ← w, hh]
    simp only [Category.assoc, pullback.condition_assoc])
  exact (iff_of_etaleAtlas hb hc.etale w).2 (.of_comp_surjective h k)

/-- Every morphism from an algebraic space to a reduced scheme with at most one point, for instance
to the spectrum of a field, is flat. -/
theorem of_isReduced_of_subsingleton (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    {S : Scheme.{u}} [IsReduced S] [Subsingleton S] (f : F ⟶ yoneda.obj S) : FlatSpace f := by
  obtain ⟨U, a, ha⟩ := hF
  obtain ⟨h, hh⟩ := yoneda.map_surjective (a ≫ f)
  refine (iff_of_etaleAtlas (h := h) ha (EtaleAtlas.of_isIso (𝟙 _)).etale (by simp [hh])).2 ?_
  cases isEmpty_or_nonempty S
  · have := Function.isEmpty h
    infer_instance
  · have : IrreducibleSpace S := { toNonempty := ‹_› }
    have : IsIntegral S := isIntegral_of_irreducibleSpace_of_isReduced S
    infer_instance

end FlatSpace

namespace AlgSpace

/-- If `f` is flat and surjective on points and `f ≫ g` is flat, then `g` is flat, for morphisms of
algebraic spaces. -/
instance flatSpace_hasOfPrecompProperty :
    (FlatSpace.inverseImage toPresheaf.{u}).HasOfPrecompProperty
      ((FlatSpace ⊓ SurjectiveOnPoints).inverseImage toPresheaf.{u}) where
  of_precomp {_ Y Z} _ _ hf hfg :=
    .of_comp_of_surjectiveOnPoints Y.property.exists_etaleAtlas Z.property.exists_etaleAtlas
      hf.1 hf.2 hfg

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
