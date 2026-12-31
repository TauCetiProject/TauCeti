/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection

/-!
# Relatively very ample invertible sheaves

Let `f : X ⟶ S` be a morphism of schemes. An invertible sheaf `L` on `X` is *relatively very
ample* for `f` if there are a quasi-coherent module `E` on `S` and an immersion
`i : X ⟶ P(E) = Proj_S (Sym E)` over `S` with `i^* 𝒪(1) ≅ L`
(`ProjectiveBundles.IsRelativelyVeryAmple`). Immersions need not be closed, so `X` need not be
proper over `S`. This is the notion of relative very ampleness through which projective
embeddings of moduli problems are constructed.

The twisting sheaf `𝒪(1)` of every projective bundle is relatively very ample for its projection,
witnessed by the identity (`projectiveBundle.isRelativelyVeryAmple_twistingSheaf_one`). Relative
very ampleness passes to immersions into `X` (`IsRelativelyVeryAmple.pullback`) and is stable under
arbitrary base change (`IsRelativelyVeryAmple.of_isPullback`): if `X'` is the base change of `X`
along `g : S' ⟶ S`, then `X'` is also the base change of `X ⟶ P(E)` along `P(g^* E) ⟶ P(E)`,
because `P(g^* E)` is the base change of `P(E)` along `g`, and that morphism pulls `𝒪(1)` back to
`𝒪(1)`.

Since the projection `P(E) ⟶ S` is separated (`projectiveBundle.isSeparated_projection`), an
immersion `X ⟶ P(E)` over `S` is universally closed, hence a closed immersion, as soon as `X` is
universally closed over `S`, for instance proper. Hence a relatively very ample sheaf for a
universally closed morphism is witnessed by a closed immersion
(`IsRelativelyVeryAmple.exists_isClosedImmersion`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ProjectiveBundles.IsRelativelyVeryAmple f L`: the invertible sheaf
  `L` on `X` is relatively very ample for `f : X ⟶ S`.

## Main results

* `projectiveBundle.isRelativelyVeryAmple_twistingSheaf_one`: `𝒪(1)` on `P(E)` is relatively very
  ample for the projection `P(E) ⟶ S`.
* `IsRelativelyVeryAmple.of_isPullback`: relative very ampleness is stable under base change.
* `IsRelativelyVeryAmple.exists_isClosedImmersion`: for a universally closed morphism, relative
  very ampleness is witnessed by a closed immersion.

## References

* [The Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM), for the definition
  of a relatively very ample invertible sheaf.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §4.4.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles

open _root_.AlgebraicGeometry

/-- An invertible sheaf `L` on `X` is **relatively very ample** for `f : X ⟶ S` if there are a
quasi-coherent module `E` on `S` and an immersion `i : X ⟶ P(E)` over `S` such that `L` is
isomorphic to the pullback `i^* 𝒪(1)` of the twisting sheaf of the projective bundle `P(E)`. -/
@[stacks 01VM]
def IsRelativelyVeryAmple {S X : Scheme.{u}} (f : X ⟶ S) (L : InvertibleSheaf X) : Prop :=
  ∃ (E : S.Modules) (_ : E.IsQuasicoherent) (i : X ⟶ projectiveBundle S E),
    IsImmersion i ∧ i ≫ projectiveBundle.projection S E = f ∧
      Nonempty ((Scheme.Modules.pullback i).obj (projectiveBundle.twistingSheaf S E 1).obj ≅ L.obj)

variable {S X : Scheme.{u}} {f : X ⟶ S} {L : InvertibleSheaf X}

/-- Unfolding of `IsRelativelyVeryAmple`: `L` is relatively very ample for `f` exactly when it is
the pullback of `𝒪(1)` along an immersion of `X` over `S` into some projective bundle `P(E)`. -/
theorem isRelativelyVeryAmple_iff :
    IsRelativelyVeryAmple f L ↔
      ∃ (E : S.Modules) (_ : E.IsQuasicoherent) (i : X ⟶ projectiveBundle S E),
        IsImmersion i ∧ i ≫ projectiveBundle.projection S E = f ∧
          Nonempty ((Scheme.Modules.pullback i).obj (projectiveBundle.twistingSheaf S E 1).obj ≅
            L.obj) :=
  Iff.rfl

/-- An immersion `i : X ⟶ P(E)` over `S` together with an isomorphism `i^* 𝒪(1) ≅ L` witnesses that
`L` is relatively very ample. -/
theorem IsRelativelyVeryAmple.of_isImmersion {E : S.Modules} [E.IsQuasicoherent]
    (i : X ⟶ projectiveBundle S E) [IsImmersion i] (hi : i ≫ projectiveBundle.projection S E = f)
    (e : (Scheme.Modules.pullback i).obj (projectiveBundle.twistingSheaf S E 1).obj ≅ L.obj) :
    IsRelativelyVeryAmple f L :=
  ⟨E, inferInstance, i, inferInstance, hi, ⟨e⟩⟩

/-- Relative very ampleness only depends on the isomorphism class of the invertible sheaf. -/
theorem IsRelativelyVeryAmple.of_iso (h : IsRelativelyVeryAmple f L) {L' : InvertibleSheaf X}
    (e : L.obj ≅ L'.obj) : IsRelativelyVeryAmple f L' := by
  obtain ⟨E, _, i, _, hi, ⟨e'⟩⟩ := h
  exact .of_isImmersion i hi (e' ≪≫ e)

/-- **The twisting sheaf `𝒪(1)` of a projective bundle is relatively very ample** for the
projection `P(E) ⟶ S`, witnessed by the identity of `P(E)`. -/
theorem projectiveBundle.isRelativelyVeryAmple_twistingSheaf_one (S : Scheme.{u})
    (E : S.Modules) [E.IsQuasicoherent] :
    IsRelativelyVeryAmple (projectiveBundle.projection S E)
      (projectiveBundle.twistingSheaf S E 1) :=
  .of_isImmersion (𝟙 _) (Category.id_comp _) ((Scheme.Modules.pullbackId _).app _)

/-- **Relative very ampleness passes to immersions.** If `L` is relatively very ample for
`f : X ⟶ S` and `j : Y ⟶ X` is an immersion, then `j^* L` is relatively very ample for `j ≫ f`. -/
theorem IsRelativelyVeryAmple.pullback (h : IsRelativelyVeryAmple f L) {Y : Scheme.{u}}
    (j : Y ⟶ X) [IsImmersion j] :
    IsRelativelyVeryAmple (j ≫ f) ((InvertibleSheaf.pullback j).obj L) := by
  obtain ⟨E, _, i, _, rfl, ⟨e⟩⟩ := h
  exact .of_isImmersion (j ≫ i) (Category.assoc _ _ _)
    (((Scheme.Modules.pullbackComp j i).app _).symm ≪≫ (Scheme.Modules.pullback j).mapIso e)

/-- **Relative very ampleness is stable under base change.** Given a pullback square of schemes
with `f' : X' ⟶ S'` the base change of `f : X ⟶ S` along `g : S' ⟶ S` and `g' : X' ⟶ X` the
projection, if `L` is relatively very ample for `f`, then its pullback along `g'` is relatively very
ample for `f'`. The witnessing immersion into `P(g^* E)` is the base change of the immersion
`X ⟶ P(E)` along `P(g^* E) ⟶ P(E)`. -/
theorem IsRelativelyVeryAmple.of_isPullback {X' S' : Scheme.{u}} {g : S' ⟶ S} {f' : X' ⟶ S'}
    {g' : X' ⟶ X} (H : IsPullback g' f' f g) (h : IsRelativelyVeryAmple f L) :
    IsRelativelyVeryAmple f' ((InvertibleSheaf.pullback g').obj L) := by
  obtain ⟨E, hE, i, _, hi, ⟨e⟩⟩ := h
  let F : QuasicoherentSheaf S := ⟨E, hE⟩
  have hP := projectiveBundle.isPullback g F
  -- The morphism `X' ⟶ P(g^* E)` induced by `f'` and `g' ≫ i`.
  let i' : X' ⟶ projectiveBundle S' ((QuasicoherentSheaf.pullback g).obj F).obj :=
    hP.lift f' (g' ≫ i) (by rw [Category.assoc, hi, H.w])
  have hi'₁ : i' ≫ projectiveBundle.projection S' _ = f' := hP.lift_fst _ _ _
  have hi'₂ : i' ≫ projectiveBundle.pullbackHom g F = g' ≫ i := hP.lift_snd _ _ _
  -- The square formed by `i'`, `i` and `P(g^* E) ⟶ P(E)` is cartesian, since pasting it with the
  -- cartesian square of `P(g^* E)` gives the cartesian square of `X'`.
  have hA : IsPullback i' g' (projectiveBundle.pullbackHom g F) i :=
    IsPullback.of_right (by rw [hi'₁, hi]; exact H.flip) hi'₂ hP
  have : IsImmersion i' := MorphismProperty.of_isPullback hA.flip ‹IsImmersion i›
  exact .of_isImmersion i' hi'₁
    ((Scheme.Modules.pullback i').mapIso
        (projectiveBundle.pullbackHomTwistingSheafIso g F 1).symm ≪≫
      (Scheme.Modules.pullbackComp i' _).app _ ≪≫ (Scheme.Modules.pullbackCongr hi'₂).app _ ≪≫
      ((Scheme.Modules.pullbackComp g' i).app _).symm ≪≫ (Scheme.Modules.pullback g').mapIso e)

/-- **For a universally closed morphism, relative very ampleness is witnessed by a closed
immersion.** If `L` is relatively very ample for a universally closed `f : X ⟶ S`, for instance a
proper one, then `L` is the pullback of `𝒪(1)` along a closed immersion of `X` over `S` into a
projective bundle. -/
theorem IsRelativelyVeryAmple.exists_isClosedImmersion [UniversallyClosed f]
    (h : IsRelativelyVeryAmple f L) :
    ∃ (E : S.Modules) (_ : E.IsQuasicoherent) (i : X ⟶ projectiveBundle S E),
      IsClosedImmersion i ∧ i ≫ projectiveBundle.projection S E = f ∧
        Nonempty ((Scheme.Modules.pullback i).obj (projectiveBundle.twistingSheaf S E 1).obj ≅
          L.obj) := by
  obtain ⟨E, _, i, _, rfl, he⟩ := h
  have : UniversallyClosed i := .of_comp_of_isSeparated i (projectiveBundle.projection S E)
  exact ⟨E, inferInstance, i, .of_isPreimmersion i i.isClosedMap.isClosed_range, rfl, he⟩

end TauCeti.AlgebraicGeometry.ProjectiveBundles
