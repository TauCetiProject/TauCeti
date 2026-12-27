/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.MaximallyPFinite
public import TauCeti.AlgebraicGeometry.Sites.Alteration.Pullback

/-!
# Maximally `P`-finite morphisms of alterations

Every morphism of alt/S has finite residue field extensions at the component-generic points of
its source, so in alt/S a morphism `f : X ⟶ Y` is maximally `P`-finite
(`AlgebraicGeometry.Scheme.Hom.IsMaximallyPFinite`) exactly when every component-generic point of
`Y` in its image is the image of a component-generic point of `X` of `P`-number generic degree.

When `P` contains no prime, or every prime but at most one, as for `ℓ′ = {ℓ}ᶜ` with `ℓ` prime and
for the degenerate values `ℓ = 1` and `ℓ = ∞`, maximal `P`-finiteness is stable under base change
in alt/S. The fibre product `(X ×_Z Y)^md` of alt/S keeps only the closure of the generic fibre of
the ordinary fibre product, but this contains every point over a component-generic point of `S`.
These points include the points of `P`-number degree supplied by
`AlgebraicGeometry.Scheme.Hom.exists_isPNumber_residueDegree_pullback_snd`, and they are
component-generic points of `(X ×_Z Y)^md` because it is finite over the generic points of `S`.
Base change of the generating proper surjective coverings is what the topology of
`ℓ′`-alterations on alt/S is built from.

## Main results

* `AlgebraicGeometry.Scheme.Alt.isMaximallyPFinite_iff`: maximal `P`-finiteness of a morphism of
  alt/S is the existence of points of `P`-number degree.
* `AlgebraicGeometry.Scheme.Alt.exists_isPNumber_residueDegree_pullbackSnd`: lifting a single
  generic point with degree control through the modified fibre product.
* `AlgebraicGeometry.Scheme.Alt.isMaximallyPFinite_pullbackSnd`: the base change
  `(X ×_Z Y)^md ⟶ Y` of a maximally `P`-finite morphism `X ⟶ Z` is maximally `P`-finite.
* `AlgebraicGeometry.Scheme.Alt.isMaximallyPFinite_of_isPullback`: the same for any fibre product
  square of alt/S.
* `AlgebraicGeometry.Scheme.Alt.exists_isPNumber_residueDegree_pullbackSnd_of_smooth`: points of
  `P`-number residue degree lift along smooth base change in alt/S.

## References

* F. Orgogozo, *Topologies adaptées à l'uniformisation locale*, Exposé II, Lemma 1.2.7, in
  *Travaux de Gabber*, Astérisque **363–364** (2014).
-/

public section

open CategoryTheory CategoryTheory.Limits Set TauCeti

universe u

namespace AlgebraicGeometry.Scheme.Alt

variable {S : Scheme.{u}} {P : Set ℕ}

/-- The residue field extensions of a morphism of alt/S at the component-generic points of its
source are finite. -/
theorem residueDegree_pos {X Y : S.Alt} (f : X ⟶ Y) {x : X.left}
    (hx : x ∈ genericPoints X.left) : 0 < f.hom.left.residueDegree x :=
  (hom_isFiniteOverGenericPoints f).residueDegree_pos
    (f.hom.left.isMaximallyDominating_iff.mp (hom_isMaximallyDominating f) x hx)

/-- A morphism of alt/S is maximally `P`-finite exactly when every component-generic point of its
target in its image is the image of a component-generic point of `P`-number generic degree. -/
theorem isMaximallyPFinite_iff {X Y : S.Alt} (f : X ⟶ Y) :
    f.hom.left.IsMaximallyPFinite P ↔ ∀ y ∈ genericPoints Y.left, y ∈ range f.hom.left →
      ∃ x ∈ genericPoints X.left, f.hom.left x = y ∧ IsPNumber P (f.hom.left.residueDegree x) :=
  ⟨fun h ↦ h.exists_isPNumber_residueDegree, fun h ↦ ⟨fun _ hx ↦ residueDegree_pos f hx, h⟩⟩

variable [IsLocallyNoetherian S] {X Y Z : S.Alt} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- Suppose `S` is locally noetherian and `P` contains no primes or omits at most one.
A lift of allowed degree over the image of a generic point gives a generic lift of
allowed degree in the modified fibre product with both projections prescribed. -/
theorem exists_isPNumber_residueDegree_pullbackSnd
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    {x : X.left} {y : Y.left} (hy : y ∈ genericPoints Y.left)
    (hfx : f.hom.left x = g.hom.left y) (hdx : IsPNumber P (f.hom.left.residueDegree x)) :
    ∃ p ∈ genericPoints (pullbackObj f g).left, (pullbackFst f g).hom.left p = x ∧
      (pullbackSnd f g).hom.left p = y ∧
      IsPNumber P ((pullbackSnd f g).hom.left.residueDegree p) := by
  -- Some point `t` of `X ×_Z Y` over `x` and `y` has `P`-number degree over `y`.
  obtain ⟨t, ht₁, ht₂, hdt⟩ := Scheme.Hom.exists_isPNumber_residueDegree_pullback_snd hfx hP hdx
  -- It lies over the component-generic point `Y.hom y` of `S`, hence in `(X ×_Z Y)^md`, where
  -- it is component-generic since `(X ×_Z Y)^md` is finite over the generic points of `S`.
  have hxS : (pullback.fst _ _ ≫ X.hom) t ∈ genericPoints S := by
    have hbase : pullback.fst f.hom.left g.hom.left ≫ X.hom =
        pullback.snd f.hom.left g.hom.left ≫ Y.hom := by
      rw [← w f, pullback.condition_assoc, w g]
    rw [hbase, Scheme.Hom.comp_apply, ht₂]
    exact Y.hom.isMaximallyDominating_iff.mp Y.isMaximallyDominating y hy
  obtain ⟨p', rfl⟩ : t ∈ range (pullback.fst f.hom.left g.hom.left ≫ X.hom).dominantPartι := by
    rw [Scheme.Hom.range_dominantPartι]
    exact subset_closure hxS
  refine ⟨p', (pullbackObj f g).isFiniteOverGenericPoints.mem_genericPoints ?_,
    by simp [ht₁], by simp [ht₂], ?_⟩
  · simpa [← Scheme.Hom.dominantPartι_comp] using hxS
  · simpa using hdt

/-- **Base change in alt/S.** Suppose that `P` contains no prime, or every prime but at most one.
If `f : X ⟶ Z` is a maximally `P`-finite morphism of alt/S, then so is its base change
`(X ×_Z Y)^md ⟶ Y` along any `g : Y ⟶ Z`. -/
theorem isMaximallyPFinite_pullbackSnd
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    (hf : f.hom.left.IsMaximallyPFinite P) : (pullbackSnd f g).hom.left.IsMaximallyPFinite P := by
  rw [isMaximallyPFinite_iff]
  rintro _ hy ⟨p, rfl⟩
  -- The image `z` of `y` in `Z` is component-generic and lies in the image of `f`.
  have hz := g.hom.left.isMaximallyDominating_iff.mp (hom_isMaximallyDominating g) _ hy
  obtain ⟨x, -, hfx, hdx⟩ := hf.exists_isPNumber_residueDegree _ hz
    ⟨(pullbackFst f g).hom.left p, by
      simpa using congrArg (fun a ↦ a.hom.left p) (isPullback f g).w⟩
  obtain ⟨q, hq, -, hqd⟩ := exists_isPNumber_residueDegree_pullbackSnd f g hP hy hfx hdx
  exact ⟨q, hq, hqd⟩

/-- **Degrees under smooth base change in alt/S.** Suppose that `P` contains no prime, or every
prime but at most one. If `f : X ⟶ Z` is smooth (for instance étale) and `f x = g y` with
`[κ(x) : κ(f x)]` a `P`-number, then some point `t` of `(X ×_Z Y)^md` lies over `x` and `y` with
`[κ(t) : κ(y)]` a `P`-number. -/
theorem exists_isPNumber_residueDegree_pullbackSnd_of_smooth [Smooth f.hom.left] {x : X.left}
    {y : Y.left} (h : f.hom.left x = g.hom.left y)
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    (hx : IsPNumber P (f.hom.left.residueDegree x)) :
    ∃ t, (pullbackFst f g).hom.left t = x ∧ (pullbackSnd f g).hom.left t = y ∧
      IsPNumber P ((pullbackSnd f g).hom.left.residueDegree t) := by
  obtain ⟨t, ht₁, ht₂, hdt⟩ := Scheme.Hom.exists_isPNumber_residueDegree_pullback_snd h hP hx
  obtain ⟨p, rfl⟩ := (pullback.fst f.hom.left g.hom.left ≫ X.hom).dominantPartι.surjective t
  exact ⟨p, by simpa using ht₁, by simpa using ht₂, by simpa using hdt⟩

variable {f g} in
/-- **Fibre product squares in alt/S.** Suppose that `P` contains no prime, or every prime but at
most one. In a fibre product square of alt/S, the side parallel to a maximally `P`-finite
morphism is maximally `P`-finite. -/
theorem isMaximallyPFinite_of_isPullback {W : S.Alt} {fst : W ⟶ X} {snd : W ⟶ Y}
    (h : IsPullback fst snd f g)
    (hP : {q | q.Prime} ∩ P = ∅ ∨ ({q | q.Prime} \ P).Subsingleton)
    (hf : f.hom.left.IsMaximallyPFinite P) : snd.hom.left.IsMaximallyPFinite P := by
  obtain ⟨e, he, he₂⟩ := exists_isIso_comp_pullbackSnd h
  rw [← he₂]
  exact (isMaximallyPFinite_pullbackSnd f g hP hf).comp
    (Scheme.Hom.isMaximallyPFinite_of_isIso _ P)
    (Scheme.Hom.isMaximallyDominating_of_isOpenImmersion _)
    (fun y _ ↦ e.surjective y)

end AlgebraicGeometry.Scheme.Alt
