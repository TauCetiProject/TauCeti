/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber

import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Cardinality of finite flat fibres

The number of points in a fibre of a finite flat morphism is bounded by its rank
at the base point.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

private lemma card_primeSpectrum_le_finrank (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] : Nat.card (PrimeSpectrum A) ≤ Module.finrank K A := by
  have : IsArtinianRing A := .of_finite K A
  have := Fintype.ofFinite (PrimeSpectrum A)
  rw [Nat.card_eq_fintype_card, IsArtinianRing.finrank_eq_sum_primeSpectrum (R := A) K,
    Fintype.card_eq_sum_ones]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have : Module.Finite K (Localization.AtPrime p.asIdeal) :=
    .of_surjective (Algebra.algHom K A (Localization.AtPrime p.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal))
  exact Module.finrank_pos

private lemma card_le_finrank_of_field {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsFinite f] (s : Spec (.of K)) : Nat.card X ≤ f.finrank s := by
  have : IsAffine X := isAffine_of_isAffineHom f
  let : Algebra K Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.toAlgebra
  have : Module.Finite K Γ(X, ⊤) := f.moduleFinite_appTop rfl
  rw [Nat.card_congr (Scheme.homeoOfIso X.isoSpec).toEquiv, f.finrank_eq_finrank_of_field rfl s]
  exact card_primeSpectrum_le_finrank K Γ(X, ⊤)

/-- A fibre of a finite flat morphism has at most as many points as its rank at the base point. -/
theorem Scheme.Hom.ncard_preimage_singleton_le_finrank {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] (y : Y) : (f ⁻¹' {y}).ncard ≤ f.finrank y := by
  let s := IsLocalRing.closedPoint (Y.residueField y)
  have hFinite : IsFinite (f.fiberToSpecResidueField y) :=
    inferInstanceAs (IsFinite (pullback.snd f (Y.fromSpecResidueField y)))
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (f.fiberHomeo y).toEquiv]
  calc
    Nat.card (f.fiber y) ≤ (f.fiberToSpecResidueField y).finrank s :=
      @card_le_finrank_of_field _ _ _ (f.fiberToSpecResidueField y) hFinite s
    _ = f.finrank y :=
      (finrank_pullback_snd f (Y.fromSpecResidueField y) s).trans
        (congrArg f.finrank (Y.fromSpecResidueField_apply y s))

end AlgebraicGeometry
