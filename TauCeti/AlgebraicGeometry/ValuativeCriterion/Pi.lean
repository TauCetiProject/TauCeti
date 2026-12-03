/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.AlgebraicGeometry.PointsPi
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Valuative criterion for products of valuation domains

Let `f : X ⟶ Y` be a separated, universally closed morphism of schemes, `{Vᵢ}` a family of
valuation domains, and `L` a localization of `Π i, V i` at a submonoid `M` of non-zero-divisors.
Restriction of `Y`-points along `Spec L ⟶ Spec (Π i, V i)` is bijective.

## Main results

* `ext_of_isSeparated_of_jointly_injective`, `ext_of_isSeparated_of_injective`: affine-source
  rigidity for separated morphisms along a jointly injective family of ring homomorphisms.
* `exists_jointly_injective_fractionRing`: jointly injective maps `L →+* FractionRing (V i)` for a
  localization `L` of a product of domains `Π i, V i` at non-zero-divisors.
* `existsUnique_lift_isLocalization_pi`, `bijective_restrict_isLocalization_pi`: existence,
  uniqueness, and bijectivity of lifts along `Spec L ⟶ Spec (Π i, V i)`.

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

/-- Morphisms `u, v : Spec R ⟶ X` agreeing over a separated `f : X ⟶ Y` are equal if they agree
after a jointly injective family of ring homomorphisms `g i : R ⟶ S i`. -/
theorem ext_of_isSeparated_of_jointly_injective {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f]
    {R : CommRingCat.{u}} {u v : Spec R ⟶ X} (h : u ≫ f = v ≫ f) {ι : Type*}
    {S : ι → CommRingCat.{u}} (g : ∀ i, R ⟶ S i) (hg : ∀ r : R, (∀ i, g i r = 0) → r = 0)
    (huv : ∀ i, Spec.map (g i) ≫ u = Spec.map (g i) ≫ v) : u = v := by
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp (isClosedImmersion_equalizer_ι f h)
  have hI : I = ⊥ := by
    refine le_bot_iff.mp fun r hr ↦ hg r fun i ↦ ?_
    let k := equalizer.lift (Spec.map (g i)) (huv i) ≫ e.hom
    have hk : k ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = Spec.map (g i) := by
      rw [Category.assoc, ← he, equalizer.lift_ι]
    have hpre : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ Spec.preimage k = g i :=
      Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage, hk])
    simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hr] using (congrArg (fun φ : R ⟶ S i ↦ φ r) hpre).symm
  subst hI
  have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal R))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr Ideal.mk_ker, Ideal.Quotient.mk_surjective⟩
  have : IsIso (equalizer.ι u v) := by rw [he]; infer_instance
  rw [← cancel_epi (equalizer.ι u v), equalizer.condition]

/-- Morphisms `u, v : Spec R ⟶ X` agreeing over a separated `f : X ⟶ Y` are equal if they agree
after an injective ring homomorphism `g : R ⟶ S`. -/
theorem ext_of_isSeparated_of_injective {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f]
    {R S : CommRingCat.{u}} {u v : Spec R ⟶ X} (h : u ≫ f = v ≫ f) (g : R ⟶ S)
    (hg : Function.Injective g.hom) (huv : Spec.map g ≫ u = Spec.map g ≫ v) : u = v :=
  ext_of_isSeparated_of_jointly_injective f h (fun _ : Unit ↦ g)
    (fun _ hr ↦ hg ((hr ()).trans (map_zero g.hom).symm)) (fun _ ↦ huv)

/-- For domains `{Vᵢ}` and a localization `L` of `Π i, V i` at a submonoid `M` of non-zero-divisors,
the coordinate projections induce a jointly injective family `L →+* FractionRing (V i)`. -/
theorem exists_jointly_injective_fractionRing {ι : Type*} {V : ι → Type*} [∀ i, CommRing (V i)]
    [∀ i, IsDomain (V i)] (M : Submonoid (∀ i, V i)) (hM : M ≤ nonZeroDivisors (∀ i, V i))
    (L : Type*) [CommRing L] [Algebra (∀ i, V i) L] [IsLocalization M L] :
    ∃ φ : ∀ i, L →+* FractionRing (V i),
      (∀ i r, φ i (algebraMap (∀ k, V k) L r) = algebraMap (V i) (FractionRing (V i)) (r i)) ∧
      (∀ t : L, (∀ i, φ i t = 0) → t = 0) := by
  have hunit (i : ι) (m : M) :
      IsUnit (((algebraMap (V i) (FractionRing (V i))).comp (Pi.evalRingHom V i)) m.val) := by
    classical
    refine IsUnit.mk0 _ ((injective_iff_map_eq_zero _).mp (IsFractionRing.injective (V i) _) _
      |>.mt fun h0 ↦ ?_)
    have hmul : m.val * Pi.single i (1 : V i) = 0 := funext fun k ↦ by
      by_cases hk : k = i
      · subst hk; exact mul_eq_zero_of_left h0 _
      · simp [Pi.single_eq_of_ne hk]
    exact (one_ne_zero : (1 : V i) ≠ 0)
      (by simpa using congrFun (mem_nonZeroDivisors_iff_left.mp (hM m.property) _ hmul) i)
  refine ⟨fun i ↦ IsLocalization.lift (M := M) (hunit i),
    fun i r ↦ IsLocalization.lift_eq (hunit i) r, fun t ht ↦ ?_⟩
  obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj M t
  have hr : r = 0 := funext fun i ↦ by
    have hspec := congrArg (IsLocalization.lift (M := M) (hunit i)) hrm
    rw [map_mul, ht i, zero_mul] at hspec
    exact (injective_iff_map_eq_zero _).mp (IsFractionRing.injective (V i) _) _
      ((IsLocalization.lift_eq (hunit i) r).symm.trans hspec.symm)
  rw [hr, map_zero] at hrm
  exact (IsLocalization.map_units L m).mul_left_eq_zero.mp hrm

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
  obtain ⟨φ, hφ_eq, hφ_inj⟩ := exists_jointly_injective_fractionRing M hM L
  have hsq (i : ι) : CommSq (Spec.map (CommRingCat.ofHom (φ i))) (Spec.map (j i))
      (Spec.map ιL) (Spec.map (π i)) :=
    ⟨by rw [← Spec.map_comp, ← Spec.map_comp]; congr 1; ext r; exact hφ_eq i r⟩
  have hlift (i : ι) : ∃ l : Spec (CommRingCat.of (V i)) ⟶ X,
      Spec.map (j i) ≫ l = Spec.map (CommRingCat.ofHom (φ i)) ≫ z ∧ l ≫ f = Spec.map (π i) ≫ b := by
    let S : ValuativeCommSq f :=
      { R := V i, K := FractionRing (V i), i₁ := Spec.map (CommRingCat.ofHom (φ i)) ≫ z,
        i₂ := Spec.map (π i) ≫ b, commSq := (hsq i).horiz_comp ⟨hz⟩ }
    obtain ⟨⟨l⟩⟩ := And.left (UniversallyClosed.eq_valuativeCriterion.le _ _ _ inferInstance) S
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
  exact ⟨x' ≫ pullback.fst f b, ⟨hx_z, hx_f⟩, fun y ⟨hy_z, hy_f⟩ ↦
    ext_of_isSeparated_of_injective f (hy_f.trans hx_f.symm) ιL (IsLocalization.injective L hM)
      (hy_z.trans hx_z.symm)⟩

/-- Restriction of `Y`-points along `Spec L ⟶ Spec (Π i, V i)` is bijective. -/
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
