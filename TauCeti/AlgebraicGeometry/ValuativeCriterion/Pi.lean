/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.AlgebraicGeometry.PointsPi
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.RingTheory.Localization.Pi

/-!
# Valuative criterion for products of valuation domains

Let `f : X ⟶ Y` be a separated, universally closed morphism of schemes, `{Vᵢ}` a family of
valuation domains, and `L` a localization of `Π i, V i` at a submonoid `M` of non-zero-divisors.
Restriction along `Spec L ⟶ Spec (Π i, V i)` is a bijection from `X`-points over a fixed
`Π i, V i`-point of `Y` to `X`-points over its restriction.

## Main results

* `AlgebraicGeometry.existsUnique_lift_isLocalization_pi`,
  `AlgebraicGeometry.bijective_restrict_isLocalization_pi`: existence, uniqueness, and bijectivity
  of lifts of `X`-points along `Spec L ⟶ Spec (Π i, V i)` over a fixed `Π i, V i`-point of `Y`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem II.4.7.
* The Stacks Project, Tag 01KF, the valuative criterion for universal closedness.
* B. Bhatt and A. Mathew, *The arc-topology*, Duke Math. J. 170 (2021), 1899–1988.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean`
(`New.Variety.PadicTest.bijective_generic_points`).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [UniversallyClosed f]
  {ι : Type u} {V : ι → Type u} [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)]
  [∀ i, ValuationRing (V i)] (M : Submonoid (∀ i, V i)) (hM : M ≤ nonZeroDivisors (∀ i, V i))
  (L : Type u) [CommRing L] [Algebra (∀ i, V i) L] [IsLocalization M L]
  (b : Spec (.of (∀ i, V i)) ⟶ Y)
include hM

/-- **Valuative criterion for products of valuation domains.** Every `L`-point of `X` over a
`Π i, V i`-point `b` of `Y` extends uniquely to a `Π i, V i`-point of `X` over `b`. -/
theorem existsUnique_lift_isLocalization_pi (z : Spec (.of L) ⟶ X)
    (hz : z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (∀ i, V i) L)) ≫ b) :
    ∃! x : Spec (.of (∀ i, V i)) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap (∀ i, V i) L)) ≫ x = z ∧ x ≫ f = b := by
  let R : CommRingCat.{u} := .of (∀ i, V i)
  let ιL : R ⟶ .of L := CommRingCat.ofHom (algebraMap (∀ i, V i) L)
  let π (i : ι) : R ⟶ CommRingCat.of (V i) := CommRingCat.ofHom (Pi.evalRingHom V i)
  let j (i : ι) : CommRingCat.of (V i) ⟶ CommRingCat.of (FractionRing (V i)) :=
    CommRingCat.ofHom (algebraMap (V i) (FractionRing (V i)))
  obtain ⟨φ, hφ_eq, hφ_inj⟩ := IsLocalization.exists_jointly_injective_fractionRing M hM L
  have hsq (i : ι) : CommSq (Spec.map (CommRingCat.ofHom (φ i))) (Spec.map (j i))
      (Spec.map ιL) (Spec.map (π i)) :=
    ⟨by rw [← Spec.map_comp, ← Spec.map_comp]; congr 1; ext r; exact hφ_eq i r⟩
  have hval : ValuativeCriterion.Existence f := by
    have huc : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at huc
    exact huc.1
  have hlift (i : ι) : ∃ l : Spec (CommRingCat.of (V i)) ⟶ X,
      Spec.map (j i) ≫ l = Spec.map (CommRingCat.ofHom (φ i)) ≫ z ∧ l ≫ f = Spec.map (π i) ≫ b := by
    let S : ValuativeCommSq f :=
      { R := V i, K := FractionRing (V i), i₁ := Spec.map (CommRingCat.ofHom (φ i)) ≫ z,
        i₂ := Spec.map (π i) ≫ b, commSq := (hsq i).horiz_comp ⟨hz⟩ }
    obtain ⟨⟨l⟩⟩ := hval S
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  choose l hl_left hl_right using hlift
  have : CompactSpace (pullback f b : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f b)
  have (i : ι) : IsLocalRing (CommRingCat.of (V i)) := ValuationRing.isLocalRing (V i)
  obtain ⟨x', hx'⟩ := pointsPi_surjective (fun i ↦ CommRingCat.of (V i)) (pullback f b)
    (fun i ↦ pullback.lift (l i) (Spec.map (π i)) (hl_right i))
  have hx'_snd : x' ≫ pullback.snd f b = 𝟙 (Spec R) :=
    pointsPi_injective (fun i ↦ CommRingCat.of (V i)) (Spec R) (funext fun i ↦ by
      have hi := congrArg (· ≫ pullback.snd f b) (congrFun hx' i)
      simp only [pointsPi, Category.assoc, pullback.lift_snd] at hi
      exact hi.trans (Category.comp_id _).symm)
  have hx_f : (x' ≫ pullback.fst f b) ≫ f = b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx'_snd, Category.id_comp]
  have hx_z : Spec.map ιL ≫ (x' ≫ pullback.fst f b) = z :=
    ext_of_isSeparated_of_jointly_injective f (by rw [Category.assoc, hx_f, hz])
      (fun i ↦ CommRingCat.ofHom (φ i)) hφ_inj fun i ↦ by
        have hi := congrArg (· ≫ pullback.fst f b) (congrFun hx' i)
        simp only [pointsPi, Category.assoc, pullback.lift_fst] at hi
        rw [(hsq i).w_assoc, hi, hl_left i]
  have := (isSchemeTheoreticallyDominant_SpecMap_iff ιL).mpr (IsLocalization.injective L hM)
  exact ⟨x' ≫ pullback.fst f b, ⟨hx_z, hx_f⟩, fun y ⟨hy_z, hy_f⟩ ↦
    TauCeti.ext_of_isSchemeTheoreticallyDominant (Spec.map ιL) f (hy_f.trans hx_f.symm)
      (hy_z.trans hx_z.symm)⟩

/-- Restriction along `Spec L ⟶ Spec (Π i, V i)` is a bijection from `X`-points over `b` to
`X`-points over the restriction of `b`. -/
theorem bijective_restrict_isLocalization_pi :
    Function.Bijective fun x : { x : Spec (.of (∀ i, V i)) ⟶ X // x ≫ f = b } ↦
      (⟨Spec.map (CommRingCat.ofHom (algebraMap (∀ i, V i) L)) ≫ x.val,
        by rw [Category.assoc, x.property]⟩ : { z : Spec (.of L) ⟶ X //
          z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (∀ i, V i) L)) ≫ b }) := by
  refine (Function.bijective_iff_existsUnique _).mpr fun ⟨z, hz⟩ ↦ ?_
  obtain ⟨x, ⟨hx_z, hx_f⟩, huniq⟩ := existsUnique_lift_isLocalization_pi f M hM L b z hz
  exact ⟨⟨x, hx_f⟩, Subtype.ext hx_z, fun ⟨y, hy_f⟩ hy_z ↦
    Subtype.ext (huniq y ⟨congrArg Subtype.val hy_z, hy_f⟩)⟩

end

end AlgebraicGeometry
