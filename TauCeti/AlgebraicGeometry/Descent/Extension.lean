/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Faithfully flat descent of extensions to separated schemes

An extension from a quasi-compact schematically dense morphism to a separated target
can be constructed on a faithfully flat effective epimorphism. Schematic density on the double
overlap forces compatibility, so the local extension descends without extra gluing data.

This is the descent argument for the Néron mapping property in Q. Liu and J. Tong,
*Néron models of algebraic curves*, Proposition 2.4(1).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Let `i : U ⟶ Y` be quasi-compact and schematically dominant, and `X` separated over
`S`. An extension of `v : U ⟶ X` over `S` after a faithfully flat effective epimorphism
`p : Y' ⟶ Y` gives a unique extension over `Y`. The square may use any pullback presentation. -/
theorem existsUnique_extension_of_flat_surjective
    {S X Y U Y' U' : Scheme.{u}} (i : U ⟶ Y) [QuasiCompact i] [IsSchemeTheoreticallyDominant i]
    {p : Y' ⟶ Y} [Flat p] [Surjective p] [EffectiveEpi p] {i' : U' ⟶ Y'} {q : U' ⟶ U}
    (sq : IsPullback i' q p i) {s : X ⟶ S} [IsSeparated s] {f : Y ⟶ S}
    {v : U ⟶ X} (w : Y' ⟶ X) (hw : w ≫ s = p ≫ f) (hv : i' ≫ w = q ≫ v) :
    ∃! g : Y ⟶ X, g ≫ s = f ∧ i ≫ g = v := by
  let a := pullback.fst p p
  let b := pullback.snd p p
  have hab : a ≫ p = b ≫ p := pullback.condition
  let d := a ≫ p
  let k := pullback.fst d i
  let l := pullback.snd d i
  have hk : k ≫ d = l ≫ i := pullback.condition
  have agree (t : pullback p p ⟶ Y') (ht : t ≫ p = d) : k ≫ t ≫ w = l ≫ v := by
    have h : (k ≫ t) ≫ p = l ≫ i := by rw [Category.assoc, ht, hk]
    calc
      _ = sq.lift (k ≫ t) l h ≫ i' ≫ w := by rw [sq.lift_fst_assoc, Category.assoc]
      _ = _ := by rw [hv, sq.lift_snd_assoc]
  have compat : a ≫ w = b ≫ w := by
    apply TauCeti.ext_of_isSchemeTheoreticallyDominant k s
    · simp only [Category.assoc, hw, reassoc_of% hab]
    · exact (agree a rfl).trans (agree b hab.symm).symm
  obtain ⟨g, hpg⟩ :=
    IsRegularEpi.exists_of_isKernelPair p (IsKernelPair.of_hasPullback p) w compat
  -- Only cancellation is needed on the pullback, and p need not be quasi-compact.
  have : Flat q := MorphismProperty.of_isPullback sq inferInstance
  have : Surjective q := MorphismProperty.of_isPullback sq inferInstance
  have : Epi q := Flat.epi_of_flat_of_surjective q
  have hs : g ≫ s = f := (cancel_epi p).mp (by rw [← Category.assoc, hpg, hw])
  have hi : i ≫ g = v := by
    rw [← cancel_epi q, ← Category.assoc, ← sq.w, Category.assoc, hpg, hv]
  exact ⟨g, ⟨hs, hi⟩, fun g' h ↦ TauCeti.ext_of_isSchemeTheoreticallyDominant i s
    (h.1.trans hs.symm) (h.2.trans hi.symm)⟩

end AlgebraicGeometry.Scheme.Hom
