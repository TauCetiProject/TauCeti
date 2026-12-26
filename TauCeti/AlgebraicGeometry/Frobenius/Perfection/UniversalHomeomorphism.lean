/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic

import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# The perfection inverts exactly the universal homeomorphisms

Let `p` be a prime. A universal homeomorphism `f : X ⟶ Y` of schemes over `𝔽_p` is in general far
from an isomorphism: the absolute Frobenius of the affine line and the structure morphism
`Spec 𝔽_p[ε]/(ε²) ⟶ Spec 𝔽_p` are examples. This file proves that it is an isomorphism as soon as
`Y` is perfect and `X` is reduced, in particular when both are perfect (Bhatt–Scholze 2017,
Lemma 3.8). No quasi-compactness or finiteness assumption is made. Consequently the perfection of a
morphism `f` of schemes over `𝔽_p` is an isomorphism if and only if `f` is a universal
homeomorphism, so the perfection does not reflect isomorphisms, nor open or closed immersions.

A universal homeomorphism is affine, so the first statement reduces to a ring map `φ : A ⟶ B` with
`A` perfect and `B` reduced. As `Spec B ⟶ Spec A` is a universal homeomorphism, `φ` is `p`-radical,
and a `p`-radical map from a perfect ring to a reduced ring is bijective.

## Main results

* `AlgebraicGeometry.Scheme.IsPerfect.isIso_of_isUniversalHomeomorphism`: a universal homeomorphism
  from a reduced scheme to a perfect scheme is an isomorphism.
* `AlgebraicGeometry.Scheme.Hom.isIso_perfection_iff`: the perfection of a morphism `f` of schemes
  over `𝔽_p` is an isomorphism exactly when `f` is a universal homeomorphism.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.8.
* The Stacks Project, [Tag 0CNF](https://stacks.math.columbia.edu/tag/0CNF), universal
  homeomorphisms of affine schemes in characteristic `p`.
-/

public section

open CategoryTheory MorphismProperty TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]

/-- **A universal homeomorphism from a reduced scheme to a perfect scheme is an isomorphism.** This
applies in particular to a universal homeomorphism of perfect schemes (Bhatt–Scholze 2017,
Lemma 3.8), since a perfect scheme is reduced (`AlgebraicGeometry.Scheme.IsPerfect.isReduced`). The
schemes are not assumed quasi-compact or quasi-separated. -/
theorem IsPerfect.isIso_of_isUniversalHomeomorphism [IsUniversalHomeomorphism f] [IsReduced X]
    [IsPerfect Y p] : IsIso f := by
  wlog hY : IsAffine Y generalizing X Y with H
  · rw [← isomorphisms.iff, IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := isomorphisms Scheme)
      (f := f) _ (iSup_affineOpens_eq_top Y)]
    intro U
    have : IsUniversalHomeomorphism (f ∣_ U) := IsZariskiLocalAtTarget.restrict ‹_› _
    exact H (f ∣_ U) U.property
  have : IsAffine X := isAffine_of_isAffineHom f
  have : IsUniversalHomeomorphism (Spec.map f.appTop) :=
    (arrow_mk_iso_iff @IsUniversalHomeomorphism (arrowIsoSpecΓOfIsAffine f)).1 ‹_›
  have hp : (p : Γ(Y, ⊤)) = 0 := IsPerfect.natCast_eq_zero
  have := IsUniversalHomeomorphism.isPRadical p f.appTop hp
  rw [← isomorphisms.iff, arrow_mk_iso_iff (isomorphisms _) (arrowIsoSpecΓOfIsAffine f),
    isomorphisms.iff, isIso_SpecMap_iff]
  exact IsPRadical.bijective_of_perfectRing f.appTop.hom p hp

namespace Hom

variable (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)

/-- **The perfection carries universal homeomorphisms to isomorphisms**: if `f : X ⟶ Y` is a
universal homeomorphism of schemes over `𝔽_p`, then `f^perf : X^perf ⟶ Y^perf` is an
isomorphism. -/
instance isIso_perfection_of_isUniversalHomeomorphism [IsUniversalHomeomorphism f] :
    IsIso (f.perfection p hX hY) :=
  have := IsPerfect.isReduced (X := X.perfection p hX) p
  IsPerfect.isIso_of_isUniversalHomeomorphism _ p

/-- The perfection of a morphism `f` of schemes over `𝔽_p` is an isomorphism exactly when `f` is a
universal homeomorphism. -/
@[simp]
theorem isIso_perfection_iff :
    IsIso (f.perfection p hX hY) ↔ IsUniversalHomeomorphism f :=
  ⟨fun _ ↦ (f.isUniversalHomeomorphism_perfection_iff p hX hY).1 inferInstance,
    fun _ ↦ inferInstance⟩

end Hom

/-! ### Checks -/

open Polynomial

variable {p}

/-- The perfection of every iterate of the absolute Frobenius is an isomorphism. -/
example (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) :
    IsIso ((X.iterateFrobenius p hX n).perfection p hX hX) :=
  inferInstance

/-- In `isIso_of_isUniversalHomeomorphism` the target has to be perfect: the absolute Frobenius of
the affine line `𝔸¹_{𝔽_p}` is a universal homeomorphism of reduced schemes and not an
isomorphism. -/
example (hX : (p : Γ(Spec (.of (ZMod p)[X]), ⊤)) = 0) :
    IsReduced (Spec (.of (ZMod p)[X])) ∧
      IsUniversalHomeomorphism ((Spec (.of (ZMod p)[X])).frobenius p hX) ∧
      ¬ IsIso ((Spec (.of (ZMod p)[X])).frobenius p hX) :=
  ⟨inferInstance, inferInstance,
    fun h ↦ not_isPerfect_Spec_polynomial (p := p) (ZMod p) ((isPerfect_iff_isIso _).2 h)⟩

/-- The perfection of the structure morphism `Spec 𝔽_p[ε]/(ε²) ⟶ Spec 𝔽_p` of the dual numbers is an
isomorphism, but the morphism itself is not a monomorphism and in particular not an immersion. So
the perfection reflects neither monomorphisms nor immersions, and by `isIso_perfection_iff` the
source in `isIso_of_isUniversalHomeomorphism` has to be reduced. -/
example :
    let f := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom (ZMod p) (ZMod p)))
    ∀ hX hY, IsIso (f.perfection p hX hY) ∧ ¬ Mono f ∧ ¬ IsImmersion f := by
  intro f hX hY
  suffices h : IsIso (f.perfection p hX hY) ∧ ¬ Mono f from ⟨h.1, h.2, fun _ ↦ h.2 inferInstance⟩
  have : IsPRadical (TrivSqZeroExt.inlHom (ZMod p) (ZMod p)) p :=
    ⟨fun y ↦ ⟨1, y.fst ^ p, by ext <;> simp [TrivSqZeroExt.snd_pow]⟩, by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 TrivSqZeroExt.inl_injective]
      exact bot_le⟩
  refine ⟨(f.isIso_perfection_iff p hX hY).2
    (IsUniversalHomeomorphism.SpecMap_of_isPRadical _ p ?_), fun _ ↦ ?_⟩
  · ext <;> simp
  -- The endomorphism `ε ↦ 0` of the dual numbers fixes `𝔽_p` and is not the identity.
  let s := Spec.map (CommRingCat.ofHom
    (TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (ZMod p)).toRingHom)
  have hs : s ≫ f = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
  have hfs : f ≫ s = 𝟙 _ := by simp [← cancel_mono f, hs]
  rw [← Spec.map_comp, ← Spec.map_id] at hfs
  have := congrArg (fun φ ↦ (φ.hom (TrivSqZeroExt.inr 1)).snd) (Spec.map_injective hfs)
  simp at this

end AlgebraicGeometry.Scheme
