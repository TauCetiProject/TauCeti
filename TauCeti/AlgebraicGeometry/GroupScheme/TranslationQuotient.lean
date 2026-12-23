/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.EffectiveEpi.Over
import TauCeti.AlgebraicGeometry.Morphisms.TensorHom
import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation.Relative

/-!
# Quotients of group schemes by translations

Let `i : H ⟶ G` be a monomorphism of group schemes over `S`, with `H` finite locally free over `S`,
and let `φ : G ⟶ G'` be an affine homomorphism that kills `H`. Then translation by `H` has a
quotient `p : G ⟶ Q`, finite locally free and surjective, through which `φ` factors
(`TauCeti.GroupScheme.exists_quotient_of_comp_eq_one`). When `G` is commutative, `Q` is a
commutative group scheme and `p` is a homomorphism
(`TauCeti.GroupScheme.exists_commGrpObj_quotient_of_comp_eq_one`).

The group law descends to any fppf quotient by translations. Let `G` be a commutative group scheme
over `S` and `i : H ⟶ G` a morphism of schemes over `S`. If `p : G ⟶ Q` is flat, surjective and
locally of finite presentation, and its kernel pair is the translation relation along `i`, then the
group law of `G` descends to `Q` and `p` is a homomorphism
(`TauCeti.GroupScheme.exists_commGrpObj_of_isKernelPair_translation_of_flat`). This is
`TauCeti.exists_commGrpObj_of_isKernelPair_translation` in `Over S`: the square and the cube of `p`
are again fppf covers, hence effective epimorphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

section GroupLaw

variable {S : Scheme.{u}} {G H Q : Over S} [GrpObj G] [IsCommMonObj G] (i : H ⟶ G) (p : G ⟶ Q)

/-- **The group law descends to an fppf quotient by translations.** If the kernel pair of a flat,
surjective morphism `p : G ⟶ Q` locally of finite presentation is the translation relation along
`i : H ⟶ G`, then `Q` is a commutative group scheme and `p` is a homomorphism. No group structure
on `H` is needed. -/
theorem exists_commGrpObj_of_isKernelPair_translation_of_flat
    (h : IsKernelPair p (fst G H) (translationAlong i))
    [Flat p.left] [Surjective p.left] [LocallyOfFinitePresentation p.left] :
    ∃ (_ : GrpObj Q), IsCommMonObj Q ∧ IsMonHom p := by
  -- the square and the cube of `p` are fppf covers (`flat_tensorHom_left` and its siblings),
  -- hence effective epimorphisms
  exact exists_commGrpObj_of_isKernelPair_translation i p h

end GroupLaw

section Existence

variable {S : Scheme.{u}} {G H G' : Over S} [GrpObj G] [GrpObj H] [MonObj G'] (i : H ⟶ G)
  [IsMonHom i] [Mono i] [IsFinite H.hom] [Flat H.hom] [LocallyOfFinitePresentation H.hom]
  (φ : G ⟶ G') [IsMonHom φ] [IsAffineHom φ.left] (hφ : i ≫ φ = 1)

include hφ

/-- **The quotient of a group scheme by a finite locally free subgroup scheme.** Let `i : H ⟶ G` be
a monomorphism of group schemes over `S` with `H` finite locally free over `S`, and let
`φ : G ⟶ G'` be an affine homomorphism with `i ≫ φ = 1`. Then `φ` factors as `p ≫ d` with `d`
affine and `p : G ⟶ Q` finite locally free and surjective, with kernel pair the translation
relation along `i`. -/
theorem exists_quotient_of_comp_eq_one :
    ∃ (Q : Over S) (p : G ⟶ Q) (d : Q ⟶ G'), p ≫ d = φ ∧ IsAffineHom d.left ∧
      IsKernelPair p (fst G H) (translationAlong i) ∧ IsFinite p.left ∧ Flat p.left ∧
      Surjective p.left ∧ LocallyOfFinitePresentation p.left := by
  -- the first projection of the translation relation is a base change of the structure map of `H`
  have hs : IsPullback (snd G H).left (fst G H).left H.hom G.hom := by
    simpa only [Over.fst_left, Over.snd_left] using (IsPullback.of_hasPullback G.hom H.hom).flip
  have : IsFinite (fst G H).left := MorphismProperty.of_isPullback hs ‹_›
  have : Flat (fst G H).left := MorphismProperty.of_isPullback hs ‹_›
  have : LocallyOfFinitePresentation (fst G H).left := MorphismProperty.of_isPullback hs ‹_›
  have : IsEquivalenceRelation (fst G H).left (translationAlong i).left :=
    Over.isEquivalenceRelation_left (h := isEquivalenceRelation_translationAlong i)
  obtain ⟨Q, q, d, hd, hda, hk, hqf, hqfl, hqs, hql⟩ := Scheme.Hom.exists_quotient_of_affine_over
    (fst G H).left (translationAlong i).left φ.left (by
      rw [← Over.comp_left, translationAlong_comp_of_comp_eq_one i φ hφ, Over.comp_left])
  let p : G ⟶ Over.mk (d ≫ G'.hom) :=
    Over.homMk q (by simp only [Over.mk_hom, reassoc_of% hd, Over.w])
  let d' : Over.mk (d ≫ G'.hom) ⟶ G' := Over.homMk d
  exact ⟨_, p, d', Over.OverMorphism.ext hd, hda, .of_map_of_faithful (Over.forget S) hk, hqf,
    hqfl, hqs, hql⟩

/-- **The quotient of a commutative group scheme by a finite locally free subgroup scheme.** If `G`
is commutative, the quotient `p : G ⟶ Q` of `exists_quotient_of_comp_eq_one` is a homomorphism of
commutative group schemes. -/
theorem exists_commGrpObj_quotient_of_comp_eq_one [IsCommMonObj G] :
    ∃ (Q : Over S) (_ : GrpObj Q) (p : G ⟶ Q) (d : Q ⟶ G'), IsCommMonObj Q ∧ IsMonHom p ∧
      p ≫ d = φ ∧ IsAffineHom d.left ∧ IsKernelPair p (fst G H) (translationAlong i) ∧
      IsFinite p.left ∧ Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left := by
  obtain ⟨Q, p, d, hd, hda, hk, hf, hfl, hs, hl⟩ := exists_quotient_of_comp_eq_one i φ hφ
  obtain ⟨grp, hcomm, hp⟩ := exists_commGrpObj_of_isKernelPair_translation_of_flat i p hk
  exact ⟨Q, grp, p, d, hcomm, hp, hd, hda, hk, hf, hfl, hs, hl⟩

end Existence

end TauCeti.GroupScheme
