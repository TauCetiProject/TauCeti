/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Biproduct
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient

/-!
# Isogenies from finite products

Abelian varieties are isogenous exactly when they are isomorphic with rational coefficients, and
finite products are biproducts with rational coefficients. So there is an isogeny from a finite
product `∏ᶜ B` to `A` exactly when `A` is isomorphic to the biproduct of the `B i` with rational
coefficients (`AbelianVariety.exists_isIsogeny_piObj_iff_nonempty_iso_biproduct`), and similarly for
an iterated product (`AbelianVariety.exists_isIsogeny_piObj_piObj_iff_nonempty_iso_biproduct`).
These statements translate questions on products of abelian varieties up to isogeny into questions
on biproducts in the additive category `AbelianVariety.WithCoefficients ℚ K`.
-/

public section

open CategoryTheory Limits

universe u w w'

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] {ι : Type w} [Finite ι] {A : AbelianVariety K}

/-- There is an isogeny from the product of a finite family of abelian varieties to `A` exactly
when `A` is isomorphic to the biproduct of the family with rational coefficients. -/
theorem exists_isIsogeny_piObj_iff_nonempty_iso_biproduct {B : ι → AbelianVariety K} :
    (∃ f : ∏ᶜ B ⟶ A, IsIsogeny f) ↔
      Nonempty ((⨁ fun i ↦ (⟨B i⟩ : WithCoefficients ℚ K)) ≅ ⟨A⟩) := by
  classical
  let e := biproduct.uniqueUpToIso _ (WithCoefficients.isBilimitPiBicone ℚ B)
  exact (WithCoefficients.nonempty_iso_iff_exists_isIsogeny (X := ⟨∏ᶜ B⟩) (Y := ⟨A⟩)).symm.trans
    e.isoCongrLeft.nonempty_congr

/-- There is an isogeny from a finite product of finite products of abelian varieties to `A`
exactly when `A` is isomorphic to the biproduct of all the factors with rational coefficients. -/
theorem exists_isIsogeny_piObj_piObj_iff_nonempty_iso_biproduct {α : ι → Type w'}
    [∀ i, Finite (α i)] {B : ∀ i, α i → AbelianVariety K} :
    (∃ f : (∏ᶜ fun i ↦ ∏ᶜ B i) ⟶ A, IsIsogeny f) ↔
      Nonempty ((⨁ fun p : Σ i, α i ↦ (⟨B p.1 p.2⟩ : WithCoefficients ℚ K)) ≅ ⟨A⟩) := by
  rw [← exists_isIsogeny_piObj_iff_nonempty_iso_biproduct]
  let e := piPiIso α B
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨e.inv ≫ f, (isIsogeny_of_isIso _).comp hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨e.hom ≫ f, (isIsogeny_of_isIso _).comp hf⟩⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
