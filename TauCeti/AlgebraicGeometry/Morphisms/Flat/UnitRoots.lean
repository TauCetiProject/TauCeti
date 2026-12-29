/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.Algebra.MonoidAlgebra.FaithfullyFlat

/-!
# Compatible systems of roots of a unit

A compatible system of roots of a unit `s` on a scheme is a homomorphism from `ℚ` to the group of
units that sends `1` to `s`. Every unit acquires one on a faithfully flat quasi-compact cover
(`AlgebraicGeometry.Scheme.exists_flat_surjective_ratHom`): a unit on `X` is a morphism from `X` to
`Spec ℤ[ℤ]`, and the cover is the pullback of `Spec ℤ[ℚ]`, which is faithfully flat over
`Spec ℤ[ℤ]`.

For a single `n`-th root, finitely presented covers suffice: see
`AlgebraicGeometry.Scheme.exists_fppf_cover_pow_eq`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

/-- The integers in the universe `u`. -/
private abbrev Z : Type u := ULift.{u} ℤ

/-- The inclusion `ℤ ⊆ ℚ` of character groups. -/
private abbrev intToRat : Multiplicative ℤ →* Multiplicative ℚ :=
  AddMonoidHom.toMultiplicative (Int.castAddHom ℚ)

private lemma intToRat_injective : Function.Injective intToRat := fun _ _ h ↦
  Multiplicative.toAdd.injective (Int.cast_injective (α := ℚ) (congrArg Multiplicative.toAdd h))

/-- The ring homomorphism `ℤ[ℤ] ⟶ A` given by a unit of `A`. -/
private noncomputable def ofUnit {A : Type u} [CommRing A] (s : Aˣ) :
    MonoidAlgebra Z.{u} (Multiplicative ℤ) →+* A :=
  MonoidAlgebra.liftNCRingHom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom)
    ((Units.coeHom A).comp (zpowersHom Aˣ s)) fun _ _ ↦ Commute.all _ _

private lemma ofUnit_of {A : Type u} [CommRing A] (s : Aˣ) :
    ofUnit s (MonoidAlgebra.of _ _ (Multiplicative.ofAdd 1)) = s := by
  simp [ofUnit]

/-- **Units acquire compatible systems of roots fpqc locally.** For a unit `s` on `X` there are a
flat, surjective and quasi-compact morphism `f : Y ⟶ X` and a homomorphism `r` from `ℚ` to the units
on `Y` such that `r(1)` is the pullback of `s`. -/
theorem exists_flat_surjective_ratHom {X : Scheme.{u}} (s : Γ(X, ⊤)ˣ) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_ : Flat f) (_ : Surjective f) (_ : QuasiCompact f)
      (r : ℚ →+ Additive Γ(Y, ⊤)ˣ), (r 1).toMul = Units.map f.appTop.hom.toMonoidHom s := by
  let A := CommRingCat.of (MonoidAlgebra Z.{u} (Multiplicative ℤ))
  let B := CommRingCat.of (MonoidAlgebra Z.{u} (Multiplicative ℚ))
  let π : A ⟶ B := CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom Z intToRat)
  have hπ : Flat (Spec.map π) ∧ Surjective (Spec.map π) :=
    (flat_and_surjective_SpecMap_iff _).2
      (TauCeti.MonoidAlgebra.faithfullyFlat_mapDomainRingHom_of_injective Z intToRat
        intToRat_injective)
  have := hπ.1
  have := hπ.2
  let g : X ⟶ Spec A := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (ofUnit s))
  let ψ : B ⟶ Γ(pullback g (Spec.map π), ⊤) :=
    (ΓSpecIso B).inv ≫ (pullback.snd g (Spec.map π)).appTop
  refine ⟨pullback g (Spec.map π), pullback.fst _ _, inferInstance, inferInstance, inferInstance,
    MonoidHom.toAdditiveRight ((Units.map ψ.hom.toMonoidHom).comp
      (MonoidAlgebra.of Z.{u} (Multiplicative ℚ)).toHomUnits), Units.ext ?_⟩
  have key : π ≫ ψ = CommRingCat.ofHom (ofUnit s) ≫ (pullback.fst g (Spec.map π)).appTop := by
    have h := congrArg Hom.appTop (pullback.condition (f := g) (g := Spec.map π))
    rw [Hom.comp_appTop, Hom.comp_appTop, Hom.comp_appTop, toSpecΓ_appTop] at h
    rw [ΓSpecIso_inv_naturality_assoc, ← h, Category.assoc, ← ΓSpecIso_inv_naturality_assoc,
      Iso.inv_hom_id_assoc]
  -- the generator of `ℤ[ℤ]` goes to `1 ∈ ℚ` in `ℤ[ℚ]`, and to `s` in the functions on `X`
  let x : MonoidAlgebra Z.{u} (Multiplicative ℤ) := MonoidAlgebra.of _ _ (Multiplicative.ofAdd 1)
  have hx : MonoidAlgebra.mapDomainRingHom Z.{u} intToRat x =
      MonoidAlgebra.of _ _ (Multiplicative.ofAdd (1 : ℚ)) := by
    simp [x]
  have h : ψ.hom (MonoidAlgebra.mapDomainRingHom Z.{u} intToRat x) =
      (pullback.fst g (Spec.map π)).appTop.hom (ofUnit s x) := congr($key x)
  rw [hx, ofUnit_of] at h
  exact h

end AlgebraicGeometry.Scheme
