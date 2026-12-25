/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.EffectiveEpi.Over
import TauCeti.AlgebraicGeometry.Pullback.Over
import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation.Relative
import TauCeti.CategoryTheory.Monoidal.Grp.Translation.EquivalenceRelation
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair

/-!
# Quotients of group schemes by translations

Let `i : H ⟶ G` be a monomorphism of group schemes over `S`, with `H` finite locally free over `S`,
and let `φ : G ⟶ G'` be an affine homomorphism that kills `H`. Then translation by `H` has a
quotient `p : G ⟶ Q`, finite locally free and surjective, through which `φ` factors
(`TauCeti.GroupScheme.exists_quotient_of_comp_eq_one`).

The group law descends to any fppf quotient by translations. Let `G` be a commutative group scheme
over `S` and `i : H ⟶ G` a morphism of schemes over `S`. If `p : G ⟶ Q` is flat, surjective and
locally of finite presentation, and its kernel pair is the translation relation along `i`, then the
group law of `G` descends to `Q` and `p` is a homomorphism
(`TauCeti.GroupScheme.exists_commGrpObj_of_isKernelPair_rightTranslationAlong_of_flat`). This is
`TauCeti.exists_commGrpObj_of_isKernelPair_rightTranslationAlong` in `Over S`: the square and the
cube of `p` are again fppf covers, hence effective epimorphisms.

Such a quotient has the expected kernel and rank. If the kernel pair of a finite flat surjection
`p : G ⟶ Q` is the translation relation along `i : H ⟶ G`, then the rank of `p` at a point of `Q` is
the rank of `H` at its image in `S`
(`TauCeti.GroupScheme.finrank_left_eq_finrank_of_isKernelPair`). If moreover `p` is a
homomorphism, a homomorphism out of `G` vanishes on the kernel of `p` exactly when it kills `H`
(`TauCeti.GroupScheme.kernel_ι_comp_eq_zero_iff_comp_eq_one_of_isKernelPair`).

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé V, Théorème 4.1: the
  quotient of a scheme by a finite locally free equivalence relation whose classes lie in affine
  opens.
* B. Edixhoven, G. van der Geer and B. Moonen, *Abelian Varieties*, (4.39): the quotient of a group
  scheme by a finite locally free subgroup scheme.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

/-- The first projection `G × H ⟶ G` over `S` is a base change of the structure map of `H`. -/
private theorem isPullback_snd_left_fst_left {S : Scheme.{u}} (G H : Over S) :
    IsPullback (snd G H).left (fst G H).left H.hom G.hom := by
  simpa only [Over.fst_left, Over.snd_left] using (IsPullback.of_hasPullback G.hom H.hom).flip

section GroupLaw

variable {S : Scheme.{u}} {G H Q : Over S} [GrpObj G] [IsCommMonObj G] (i : H ⟶ G) (p : G ⟶ Q)

/-- **The group law descends to an fppf quotient by translations.** If the kernel pair of a flat,
surjective morphism `p : G ⟶ Q` locally of finite presentation is the translation relation along
`i : H ⟶ G`, then `Q` is a commutative group scheme and `p` is a homomorphism. No group structure
on `H` is needed. -/
theorem exists_commGrpObj_of_isKernelPair_rightTranslationAlong_of_flat
    (h : IsKernelPair p (fst G H) (rightTranslationAlong i))
    [Flat p.left] [Surjective p.left] [LocallyOfFinitePresentation p.left] :
    ∃ (_ : GrpObj Q), IsCommMonObj Q ∧ IsMonHom p := by
  -- the square and the cube of `p` are fppf covers (`Over.flat_tensorHom_left` and its siblings),
  -- hence effective epimorphisms
  exact exists_commGrpObj_of_isKernelPair_rightTranslationAlong i p h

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
      IsKernelPair p (fst G H) (rightTranslationAlong i) ∧ IsFinite p.left ∧ Flat p.left ∧
      Surjective p.left ∧ LocallyOfFinitePresentation p.left := by
  -- the first projection of the translation relation is a base change of the structure map of `H`
  have hs := isPullback_snd_left_fst_left G H
  have : IsFinite (fst G H).left := MorphismProperty.of_isPullback hs ‹_›
  have : Flat (fst G H).left := MorphismProperty.of_isPullback hs ‹_›
  have : LocallyOfFinitePresentation (fst G H).left := MorphismProperty.of_isPullback hs ‹_›
  have : IsEquivalenceRelation (fst G H).left (rightTranslationAlong i).left :=
    Over.isEquivalenceRelation_left (h := isEquivalenceRelation_rightTranslationAlong i)
  obtain ⟨Q, q, d, hd, hda, hk, hqf, hqfl, hqs, hql⟩ := Scheme.Hom.exists_quotient_of_isAffineHom
    (fst G H).left (rightTranslationAlong i).left φ.left (by
      rw [← Over.comp_left, rightTranslationAlong_comp_of_comp_eq_one i φ hφ, Over.comp_left])
  let p : G ⟶ Over.mk (d ≫ G'.hom) :=
    Over.homMk q (by simp only [Over.mk_hom, reassoc_of% hd, Over.w])
  let d' : Over.mk (d ≫ G'.hom) ⟶ G' := Over.homMk d
  exact ⟨_, p, d', Over.OverMorphism.ext hd, hda, .of_map_of_faithful (Over.forget S) hk, hqf,
    hqfl, hqs, hql⟩

end Existence

section KernelPair

variable {S : Scheme.{u}}

/-- **The rank of a translation quotient is the rank of the subgroup.** Let `p : G ⟶ Q` be a
finite, flat and surjective morphism over `S` whose kernel pair is the translation relation along
`i : H ⟶ G`. Then `H` is finite and flat over `S`, being the fibre of `p` over the image of the
unit, and the rank of `p` at a point `y` of `Q` is the rank of `H` at the image of `y` in `S`. -/
theorem finrank_left_eq_finrank_of_isKernelPair {G H Q : Over S} [MonObj G]
    (i : H ⟶ G) (p : G ⟶ Q) (h : IsKernelPair p (fst G H) (rightTranslationAlong i))
    [IsFinite p.left] [Flat p.left] [Surjective p.left] (y : Q.left) :
    p.left.finrank y = H.hom.finrank (Q.hom y) := by
  obtain ⟨x, rfl⟩ := p.left.surjective y
  have hH : IsPullback i.left H.hom p.left (η[G] ≫ p).left :=
    (isPullback_one_of_isKernelPair_rightTranslationAlong i p h).map (Over.forget S)
  have : IsFinite H.hom := MorphismProperty.of_isPullback hH ‹_›
  have : Flat H.hom := MorphismProperty.of_isPullback hH ‹_›
  -- the first projection of the translation relation is a base change of the structure map of `H`
  have hs := isPullback_snd_left_fst_left G H
  have h' : IsPullback (fst G H).left (rightTranslationAlong i).left p.left p.left :=
    h.map (Over.forget S)
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ h'.flip x,
    Scheme.Hom.finrank_of_isPullback _ _ _ _ hs x, ← Scheme.Hom.comp_apply, Over.w p]

/-- **Homomorphisms out of a translation quotient.** Let `q : G ⟶ Q` be a homomorphism of group
schemes whose kernel pair is the translation relation along `i : H ⟶ G`. A homomorphism `g` out of
`G` vanishes on the kernel of `q` if and only if it kills `H`. -/
theorem kernel_ι_comp_eq_zero_iff_comp_eq_one_of_isKernelPair {G Q K : Grp (Over S)} {H : Over S}
    (q : G ⟶ Q) (i : H ⟶ G.X)
    (h : IsKernelPair q.hom.hom (fst G.X H) (rightTranslationAlong i)) (g : G ⟶ K) :
    kernel.ι q ≫ g = 0 ↔ i ≫ g.hom.hom = 1 := by
  -- the points of `G` killed by `q` are exactly the points of `H`
  have key {Z : Over S} (x : Z ⟶ G.X) : x ≫ q.hom.hom = 1 ↔ ∃ c : Z ⟶ H, c ≫ i = x := by
    rw [← MonObj.one_comp q.hom.hom, eq_comm,
      comp_eq_iff_exists_mul_comp_of_isKernelPair_rightTranslationAlong i _ h]
    simp only [_root_.one_mul]
  rw [kernel_ι_comp_eq_zero_iff]
  refine ⟨fun hg ↦ hg _ i ((key i).2 ⟨𝟙 H, Category.id_comp i⟩), fun hg Z x hx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (key x).1 hx
  rw [Category.assoc, hg, MonObj.comp_one]

end KernelPair

end TauCeti.GroupScheme
