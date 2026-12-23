/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Tactic.Algebraize

/-!
# Descent of properties of morphisms along open surjections of the source

Let `P` be a property of morphisms of schemes defined by a property `Q` of ring homomorphisms
(`AlgebraicGeometry.HasRingHomProperty P Q`), and let `W` be a class of open morphisms, Zariski
local on the source and on the target, for instance the smooth morphisms, or the flat and
universally open ones. Suppose that `Q φ` follows from `Q (ψ ∘ φ)` whenever `Spec.map ψ` is a
surjection in `W`. Then `P f` follows from `P (u ≫ f)` for every surjection `u : X' ⟶ X` in `W` and
every `f : X ⟶ S` (`AlgebraicGeometry.HasRingHomProperty.of_comp_surjective`). No quasi-compactness
is asked of the cover `u`.

Since `P` is local on the base and on the source, `X = Spec A` and `S = Spec R` may be taken affine.
As `u` is open and `Spec A` is quasi-compact, finitely many affine opens of `X'` already cover `X`,
and their disjoint union is an affine scheme `Spec B` with a surjection to `Spec A` in `W`. This is
the case of the hypothesis on `Q`.

If the morphisms in `W` are flat, the hypothesis on `Q` may be stated for algebras `R → A → B` with
`B` faithfully flat over `A`
(`AlgebraicGeometry.HasRingHomProperty.of_comp_surjective_of_faithfullyFlat`). For `W` the class of
smooth morphisms, `B` is moreover smooth over `A`
(`AlgebraicGeometry.HasRingHomProperty.of_comp_surjective_of_smooth`).

This is how local finite presentation, local finite type and local quasi-finiteness are shown to be
local on the source for the étale topology.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.HasRingHomProperty

variable {P W : MorphismProperty Scheme.{u}}
  {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} [HasRingHomProperty P Q]

/-- The case of `HasRingHomProperty.of_comp_surjective` in which `f` is a morphism of affine
schemes: the images of finitely many affine opens of the source of `u` already cover the target. -/
private theorem of_comp_surjective_of_Spec [IsZariskiLocalAtSource W]
    (hW : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), W f → IsOpenMap f)
    (hQ : ∀ {R A B : CommRingCat.{u}} (φ : R ⟶ A) (ψ : A ⟶ B), W (Spec.map ψ) →
      Surjective (Spec.map ψ) → Q (ψ.hom.comp φ.hom) → Q φ.hom)
    {R A : CommRingCat.{u}} {X' : Scheme.{u}} (u : X' ⟶ Spec A) (f : Spec A ⟶ Spec R) (hu : W u)
    (hu' : Surjective u) (h : P (u ≫ f)) : P f := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  -- `u` is open, so the singleton cover by `u` is quasi-compact.
  let 𝒰 : Scheme.Cover.{0} (Scheme.precoverage ⊤) (Spec A) := u.cover trivial
  have : QuasiCompactCover 𝒰.toPreZeroHypercover := .of_isOpenMap fun _ ↦ hW u hu
  obtain ⟨n, _, V, hV, hVU⟩ := QuasiCompactCover.exists_isAffineOpen_of_isCompact
    𝒰.toPreZeroHypercover (U := ⊤) isCompact_univ
  -- Every component of `𝒰` is `u`.
  let V' (i : Fin n) : X'.Opens := V i
  have (i : Fin n) : IsAffine (V' i) := hV i
  have hVu : ⋃ i, u '' (V' i : Set X') = Set.univ := hVU
  let g (i : Fin n) : (V' i : Scheme) ⟶ Spec A := (V' i).ι ≫ u
  have hg : W (Sigma.desc g) :=
    IsZariskiLocalAtSource.sigmaDesc fun i ↦ IsZariskiLocalAtSource.comp hu (V' i).ι
  have : Surjective (Sigma.desc g) := by
    refine Surjective.sigmaDesc_of_union_range_eq_univ ?_
    simpa [g, Set.range_comp] using hVu
  have hgφ : P (Sigma.desc g ≫ Spec.map φ) := by
    have hdesc : Sigma.desc g ≫ Spec.map φ = Sigma.desc fun i ↦ (V' i).ι ≫ u ≫ Spec.map φ :=
      Sigma.hom_ext _ _ fun _ ↦ by simp [g]
    rw [hdesc]
    exact IsZariskiLocalAtSource.sigmaDesc fun i ↦ IsZariskiLocalAtSource.comp h (V' i).ι
  -- The disjoint union of the `V' i` is the spectrum of a ring `B`, and `Sigma.desc g` is `Spec ψ`.
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective ((∐ fun i ↦ (V' i : Scheme)).isoSpec.inv ≫ Sigma.desc g)
  rw [Spec_iff (P := P)]
  refine hQ φ ψ (hψ ▸ (W.cancel_left_of_respectsIso _ _).2 hg) (hψ ▸ inferInstance) ?_
  rw [← CommRingCat.hom_comp, ← Spec_iff (P := P), Spec.map_comp, hψ, Category.assoc]
  exact (P.cancel_left_of_respectsIso _ _).2 hgφ

/-- **Descent along open surjections of the source.** Let `P` be the property of morphisms of
schemes defined by a property `Q` of ring homomorphisms, and `W` a class of open morphisms,
Zariski local on the source and on the target, such that `Q φ` follows from `Q (ψ ∘ φ)`
whenever `Spec.map ψ` is a surjection in `W`. If `u : X' ⟶ X` is a surjection in `W` and `u ≫ f`
has `P`, then so has `f`. The cover `u` need not be quasi-compact. -/
theorem of_comp_surjective [IsZariskiLocalAtSource W] [IsZariskiLocalAtTarget W]
    (hW : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), W f → IsOpenMap f)
    (hQ : ∀ {R A B : CommRingCat.{u}} (φ : R ⟶ A) (ψ : A ⟶ B), W (Spec.map ψ) →
      Surjective (Spec.map ψ) → Q (ψ.hom.comp φ.hom) → Q φ.hom)
    {X' X S : Scheme.{u}} (u : X' ⟶ X) (f : X ⟶ S) (hu : W u) [Surjective u] (h : P (u ≫ f)) :
    P f := by
  -- Reduce to morphisms between the charts of affine open covers of `S` and of its preimages.
  refine IsZariskiLocalAtTarget.of_openCover S.affineCover fun i ↦
    IsZariskiLocalAtSource.of_openCover (pullback f (S.affineCover.f i)).affineCover fun j ↦ ?_
  let s := S.affineCover.f i
  let c := (pullback f s).affineCover.f j
  have sq := IsPullback.of_hasPullback u (c ≫ pullback.fst f s)
  refine of_comp_surjective_of_Spec hW hQ (pullback.snd u (c ≫ pullback.fst f s))
    (c ≫ pullback.snd f s) (IsZariskiLocalAtTarget.of_isPullback sq hu)
    (MorphismProperty.of_isPullback sq ‹Surjective u›) ?_
  -- Being `P` may be checked after composing with the open immersion `s`.
  have hs : (pullback.snd u (c ≫ pullback.fst f s) ≫ c ≫ pullback.snd f s) ≫ s =
      pullback.fst u (c ≫ pullback.fst f s) ≫ u ≫ f := by
    simp only [Category.assoc, ← pullback.condition, pullback.condition_assoc]
  exact IsZariskiLocalAtTarget.of_isPullback (iY := s) (iX := 𝟙 _)
    (IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩)
    (hs ▸ IsZariskiLocalAtSource.comp h _)

/-- **Descent along flat open surjections of the source**, with the hypothesis on `Q` stated for
algebras: `Q (algebraMap R A)` follows from `Q (algebraMap R B)` for all algebras `R → A → B` with
`B` faithfully flat over `A` and `Spec B ⟶ Spec A` in `W`. -/
theorem of_comp_surjective_of_faithfullyFlat [IsZariskiLocalAtSource W] [IsZariskiLocalAtTarget W]
    (hW : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), W f → IsOpenMap f) (hW' : W ≤ @Flat)
    (hQ : ∀ {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B]
      [Algebra R B] [IsScalarTower R A B] [Module.FaithfullyFlat A B],
      W (Spec.map (CommRingCat.ofHom (algebraMap A B))) → Q (algebraMap R B) → Q (algebraMap R A))
    {X' X S : Scheme.{u}} (u : X' ⟶ X) (f : X ⟶ S) (hu : W u) [Surjective u] (h : P (u ≫ f)) :
    P f := by
  refine of_comp_surjective hW (fun φ ψ hψ hψ' h ↦ ?_) u f hu h
  have hff := (flat_and_surjective_SpecMap_iff ψ).1 ⟨hW' _ hψ, hψ'⟩
  algebraize [φ.hom, ψ.hom, ψ.hom.comp φ.hom]
  exact hQ hψ h

/-- **Descent along smooth surjections of the source.** Let `P` be the property of morphisms of
schemes defined by a property `Q` of ring homomorphisms, such that `Q (algebraMap R A)` follows from
`Q (algebraMap R B)` for all algebras `R → A → B` with `B` smooth and faithfully flat over `A`. If
`u : X' ⟶ X` is a smooth surjection and `u ≫ f` has `P`, then so has `f`. The cover `u` need not be
quasi-compact. -/
theorem of_comp_surjective_of_smooth
    (hQ : ∀ {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B]
      [Algebra R B] [IsScalarTower R A B] [Algebra.Smooth A B] [Module.FaithfullyFlat A B],
      Q (algebraMap R B) → Q (algebraMap R A))
    {X' X S : Scheme.{u}} (u : X' ⟶ X) (f : X ⟶ S) [Smooth u] [Surjective u] (h : P (u ≫ f)) :
    P f := by
  -- Instance search does not find these through `HasRingHomProperty`.
  have : IsZariskiLocalAtSource @Smooth.{u} := instIsZariskiLocalAtSource
  have : IsZariskiLocalAtTarget @Smooth.{u} := instIsZariskiLocalAtTarget _
  refine of_comp_surjective_of_faithfullyFlat (W := @Smooth)
    (fun _ _ f (_ : Smooth f) ↦ f.isOpenMap) (fun _ _ _ (_ : Smooth _) ↦ inferInstance)
    (fun {R A B} _ _ _ _ _ _ _ _ hAB h ↦ ?_) u f ‹_› h
  rw [Spec_iff (P := @Smooth), CommRingCat.hom_ofHom, RingHom.smooth_algebraMap] at hAB
  exact hQ h

end AlgebraicGeometry.HasRingHomProperty
