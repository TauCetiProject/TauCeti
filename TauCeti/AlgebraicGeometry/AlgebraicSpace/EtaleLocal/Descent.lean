/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal

/-!
# Fpqc descent of étale-local properties of morphisms of algebraic spaces

Let `P` be a property of morphisms of schemes which is étale local on the source and on the target,
stable under postcomposition with open immersions, and satisfies fpqc descent.
Let `f : F ⟶ h_S` be a morphism from an
algebraic space to a scheme, and `q : S' ⟶ S` a surjective, flat and quasi-compact morphism, for
instance the spectrum of a field extension. Then `f` has `P` étale locally if its base change along
`q` does (`TauCeti.AlgebraicGeometry.Spaces.EtaleLocal.of_isPullback_yoneda_of_fpqc`), and
conversely if `P` is stable under base change.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces.EtaleLocal

open _root_.AlgebraicGeometry

universe u

variable {P : MorphismProperty Scheme.{u}} [P.IsLocalAtSource Scheme.etalePrecoverage]
  [P.IsLocalAtTarget Scheme.etalePrecoverage] [P.RespectsRight @IsOpenImmersion]
  [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]

/-- **Fpqc descent.** Let `f : F ⟶ h_S` be a morphism from an algebraic space to a scheme and
`q : S' ⟶ S` a surjective, flat and quasi-compact morphism. If the base change of `f` along `q` has
`P` étale locally, then so does `f`. -/
theorem of_isPullback_yoneda_of_fpqc {S S' : Scheme.{u}} (q : S' ⟶ S) [Surjective q]
    [Flat q] [QuasiCompact q] {F F' : SchemePresheaf.{u}} {fst : F' ⟶ F} {snd : F' ⟶ yoneda.obj S'}
    {f : F ⟶ yoneda.obj S} (sq : IsPullback fst snd f (yoneda.map q))
    (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) (h : EtaleLocal P snd) :
    EtaleLocal P f := by
  obtain ⟨U, a, ha⟩ := hF
  -- `a ≫ f` is a morphism of schemes `r : U ⟶ S`, and `U ×_S S'` is étale over `F'`.
  let r : U ⟶ S := yoneda.preimage (a ≫ f)
  have hr : yoneda.map r = a ≫ f := yoneda.map_preimage _
  have hU := (IsPullback.of_hasPullback r q).map yoneda
  rw [hr] at hU
  let b : yoneda.obj (pullback r q) ⟶ F' := sq.lift (yoneda.map (pullback.fst r q) ≫ a)
    (yoneda.map (pullback.snd r q)) (by simpa using hU.w)
  have hb : IsPullback (yoneda.map (pullback.fst r q)) b a fst :=
    .of_bot (by simpa [b] using hU) (by simp [b]) sq
  have hP : P (pullback.snd r q) := h.prop (b := 𝟙 _)
    ((relative_isStableUnderBaseChange _).of_isPullback hb ha.etale)
    (EtaleAtlas.of_isIso (𝟙 _)).etale (by simp [b])
  exact iff_exists_square.2 ⟨U, S, a, 𝟙 _, r, ha, (EtaleAtlas.of_isIso _).etale, by simp [hr],
    of_pullback_snd_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ hP⟩

/-- Let `f : F ⟶ h_S` be a morphism from an algebraic space to a scheme and `q : S' ⟶ S` a
surjective, flat and quasi-compact morphism. Then `f` has `P` étale locally exactly when its base
change along `q` does. -/
theorem iff_of_isPullback_yoneda [P.IsStableUnderBaseChange] {S S' : Scheme.{u}} (q : S' ⟶ S)
    [Surjective q] [Flat q] [QuasiCompact q] {F F' : SchemePresheaf.{u}} {fst : F' ⟶ F}
    {snd : F' ⟶ yoneda.obj S'} {f : F ⟶ yoneda.obj S} (sq : IsPullback fst snd f (yoneda.map q))
    (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) :
    EtaleLocal P snd ↔ EtaleLocal P f :=
  ⟨of_isPullback_yoneda_of_fpqc q sq hF, fun h ↦ h.of_isPullback sq ⟨S', 𝟙 _, .of_isIso _⟩⟩

end TauCeti.AlgebraicGeometry.Spaces.EtaleLocal
