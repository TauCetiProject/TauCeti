/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalIso
public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import TauCeti.AlgebraicGeometry.Morphisms.Projective
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Pseudo-projective morphisms

A pseudo-projective morphism is a finite-type morphism that factors as a local isomorphism
followed by a projective morphism. This is the factorization used in the non-separated form of
Chow's lemma. The property is preserved by base change and by precomposition with a
quasi-compact local isomorphism.

For a separated pseudo-projective morphism, Zariski's main theorem embeds the source as an open
subscheme of the relative normalization of the first factor. For a proper pseudo-projective
morphism, the first factor in any such factorization is finite.

## References

* L. Illusie, Y. Laszlo, F. Orgogozo (eds.), *Travaux de Gabber sur l'uniformisation locale et la
  cohomologie étale des schémas quasi-excellents*, [Exposé X](https://arxiv.org/abs/1207.3648v1),
  Definition 3.1.6.
* The Stacks Project, [Tag 03GW](https://stacks.math.columbia.edu/tag/03GW), for the
  relative-normalization form of Zariski's main theorem.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}}

/-- A pseudo-projective morphism is quasi-compact and factors as a local isomorphism followed
by a projective morphism. Local finite type follows from the factorization. -/
class IsPseudoProjective (f : X ⟶ S) : Prop extends QuasiCompact f where
  /-- The factorization by a local isomorphism and a projective morphism. -/
  nonempty_factorization : Nonempty (MorphismProperty.MapFactorizationData
    @IsLocalIso @IsProjective f)

namespace IsPseudoProjective

private local instance : MorphismProperty.ContainsIdentities @LocallyOfFiniteType.{u} :=
  MorphismProperty.IsMultiplicative.toContainsIdentities

private local instance : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
  HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FiniteType)

private local instance : MorphismProperty.ContainsIdentities @LocallyQuasiFinite.{u} :=
  MorphismProperty.IsMultiplicative.toContainsIdentities

private local instance : IsZariskiLocalAtSource @LocallyQuasiFinite.{u} :=
  HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.QuasiFinite)

/-- A quasi-compact local isomorphism into a projective scheme over the base gives a
pseudo-projective composite. -/
theorem of_comp (i : X ⟶ Y) (p : Y ⟶ S) [QuasiCompact i] [IsLocalIso i] [IsProjective p] :
    IsPseudoProjective (i ≫ p) where
  toQuasiCompact := inferInstance
  nonempty_factorization := ⟨⟨Y, i, p, rfl, inferInstance, inferInstance⟩⟩

/-- A pseudo-projective morphism is locally of finite type. -/
instance (priority := 100) locallyOfFiniteType (f : X ⟶ S) [IsPseudoProjective f] :
    LocallyOfFiniteType f := by
  obtain ⟨d⟩ := nonempty_factorization (f := f)
  have : IsProjective d.p := d.hp
  have : LocallyOfFiniteType d.i :=
    IsLocalIso.le_of_isZariskiLocalAtSource @LocallyOfFiniteType.{u} _ _ d.i d.hi
  exact d.fac ▸ (inferInstance : LocallyOfFiniteType (d.i ≫ d.p))

/-- A pseudo-projective morphism factors through a projective scheme by a quasi-compact local
isomorphism. -/
theorem exists_factorization (f : X ⟶ S) [IsPseudoProjective f] :
    ∃ (Y : Scheme.{u}) (i : X ⟶ Y) (p : Y ⟶ S),
      QuasiCompact i ∧ IsLocalIso i ∧ IsProjective p ∧ i ≫ p = f := by
  obtain ⟨d⟩ := nonempty_factorization (f := f)
  have : IsProjective d.p := d.hp
  have : QuasiCompact (d.i ≫ d.p) := d.fac.symm ▸ inferInstance
  exact ⟨d.Z, d.i, d.p, QuasiCompact.of_comp d.i d.p, d.hi, d.hp, d.fac⟩

/-- A morphism is pseudo-projective exactly when it factors as a quasi-compact local
isomorphism followed by a projective morphism. -/
theorem iff_exists_factorization (f : X ⟶ S) :
    IsPseudoProjective f ↔ ∃ (Y : Scheme.{u}) (i : X ⟶ Y) (p : Y ⟶ S),
      QuasiCompact i ∧ IsLocalIso i ∧ IsProjective p ∧ i ≫ p = f := by
  refine ⟨fun _ ↦ exists_factorization f, ?_⟩
  rintro ⟨Y, i, p, _, _, _, rfl⟩
  exact of_comp i p

/-- Projective morphisms are pseudo-projective. -/
instance (priority := 100) of_isProjective (f : X ⟶ S) [IsProjective f] :
    IsPseudoProjective f := by
  have : MorphismProperty.ContainsIdentities @IsLocalIso.{u} :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have : IsLocalIso (𝟙 X) := MorphismProperty.id_mem @IsLocalIso.{u} X
  simpa using of_comp (𝟙 X) f

/-- A quasi-compact open subscheme of a projective scheme is pseudo-projective over the base. -/
theorem of_isOpenImmersion (i : X ⟶ Y) (p : Y ⟶ S)
    [QuasiCompact i] [IsOpenImmersion i] [IsProjective p] :
    IsPseudoProjective (i ≫ p) := by
  have : IsLocalIso i := ⟨fun x ↦ ⟨⊤, by simp, inferInstance⟩⟩
  exact of_comp i p

/-- Precomposition with a quasi-compact local isomorphism preserves pseudo-projectivity. -/
theorem comp_of_isLocalIso (i : X ⟶ Y) (f : Y ⟶ S)
    [QuasiCompact i] [IsLocalIso i] [IsPseudoProjective f] : IsPseudoProjective (i ≫ f) := by
  obtain ⟨_, j, p, _, _, _, rfl⟩ := exists_factorization f
  have : MorphismProperty.IsStableUnderComposition @IsLocalIso.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : IsLocalIso (i ≫ j) := MorphismProperty.comp_mem @IsLocalIso.{u} _ _ ‹_› ‹_›
  simpa only [Category.assoc] using of_comp (i ≫ j) p

/-- Pseudo-projective morphisms are stable under arbitrary base change. -/
instance : MorphismProperty.IsStableUnderBaseChange @IsPseudoProjective.{u} where
  of_isPullback {X Y Y' S g f g' f'} h hf := by
    obtain ⟨T, i, p, _, _, _, rfl⟩ := exists_factorization f
    have hp := IsPullback.of_hasPullback g p
    have hi := h.flip.of_right' hp
    have : QuasiCompact _ := MorphismProperty.of_isPullback hi.flip (‹QuasiCompact i›)
    have : IsLocalIso _ := MorphismProperty.of_isPullback hi.flip (‹IsLocalIso i›)
    have : IsProjective (pullback.fst g p) :=
      MorphismProperty.of_isPullback hp.flip (‹IsProjective p›)
    exact (hp.lift_fst f' (g' ≫ i) _) ▸ of_comp _ (pullback.fst g p)

/-- A separated pseudo-projective morphism factors as an open immersion, an integral morphism
and a projective morphism. The intermediate open immersion is the map into the relative
normalization of a separated, quasi-finite morphism. -/
theorem exists_isOpenImmersion_comp_isIntegralHom (f : X ⟶ S)
    [IsPseudoProjective f] [IsSeparated f] :
    ∃ (N T : Scheme.{u}) (j : X ⟶ N) (q : N ⟶ T) (p : T ⟶ S),
      IsOpenImmersion j ∧ IsIntegralHom q ∧ IsProjective p ∧ j ≫ q ≫ p = f := by
  obtain ⟨T, i, p, _, _, _, rfl⟩ := exists_factorization f
  have : IsSeparated i := IsSeparated.of_comp i p
  have : LocallyOfFiniteType i :=
    IsLocalIso.le_of_isZariskiLocalAtSource @LocallyOfFiniteType.{u} _ _ i ‹_›
  have : LocallyQuasiFinite i :=
    IsLocalIso.le_of_isZariskiLocalAtSource @LocallyQuasiFinite.{u} _ _ i ‹_›
  exact ⟨i.normalization, T, i.toNormalization, i.fromNormalization, p, inferInstance,
    inferInstance, inferInstance, by simp [← Category.assoc]⟩

/-- A proper pseudo-projective morphism admits a factorization through a projective scheme by
a finite local isomorphism. -/
theorem exists_isFinite_factorization (f : X ⟶ S) [IsPseudoProjective f] [IsProper f] :
    ∃ (Y : Scheme.{u}) (i : X ⟶ Y) (p : Y ⟶ S),
      IsFinite i ∧ IsLocalIso i ∧ IsProjective p ∧ i ≫ p = f := by
  obtain ⟨Y, i, p, _, _, _, rfl⟩ := exists_factorization f
  have : IsProper i := IsProper.of_comp i p
  have : LocallyQuasiFinite i :=
    IsLocalIso.le_of_isZariskiLocalAtSource @LocallyQuasiFinite.{u} _ _ i ‹_›
  exact ⟨Y, i, p, IsFinite.of_isProper_of_locallyQuasiFinite i, ‹_›, ‹_›, rfl⟩

end IsPseudoProjective

end TauCeti.AlgebraicGeometry
