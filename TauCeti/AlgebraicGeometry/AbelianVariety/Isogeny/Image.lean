/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Criteria
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace

/-!
# Isogenies onto images, and rational retracts

A homomorphism `f : A ⟶ B` of abelian varieties factors as the faithfully flat map
`toImage f : A ⟶ image f` followed by the closed immersion `imageι f`. The first factor is an
isogeny exactly when `f` does not lower the dimension. This holds in particular when `f` has a
left inverse up to an isogeny: if `f ≫ g` is an isogeny, then so are `toImage f` and
`imageι f ≫ g`.

Applied to `f ≫ r = [n]` with `[n]` an isogeny, this shows that `B` is isogenous to the abelian
subvariety `image f` of `A`. With rational coefficients, a retract `B` of `A` has integral
homomorphisms `f : B ⟶ A` and `r : A ⟶ B` with `f ≫ r = [n]` for a nonzero integer `n`
(`TauCeti.AlgebraicGeometry.AbelianVariety.nonempty_retract_rat_coefficientFunctor_iff`). Over a
field of characteristic zero every such `[n]` is an isogeny, so a rational retract of `A` is
isogenous to an abelian subvariety of `A`. More generally, the same holds for retracts with
coefficients in a localization of `ℤ` at a submonoid `S` such that `[n]` on `B` is an isogeny for
every `n ∈ S`. In characteristic `p > 0` this covers denominators prime to `p`, such as `ℤ_(p)`,
since `[n]` is an isogeny when `n` is nonzero in the field. For rational retracts in
characteristic `p` the denominator `n` may be divisible by `p`; there the argument needs `[p]` to
be an isogeny.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_toImage_iff`: `toImage f` is an isogeny
  exactly when `image f` has the dimension of the source.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_toImage_of_isIsogeny_comp` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_imageι_comp_of_isIsogeny_comp`: if `f ≫ g`
  is an isogeny, then `toImage f` and `imageι f ≫ g` are isogenies.
* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_isIsogeny_isClosedImmersion_of_isIsogeny_comp`:
  if `f ≫ g` is an isogeny, the source of `f` is isogenous to an abelian subvariety of its target,
  compatibly with `f`.
* `exists_isIsogeny_isClosedImmersion_of_retract_of_isLocalization`, in the namespace
  `TauCeti.AlgebraicGeometry.AbelianVariety`: a retract `B` of `A` with coefficients in a
  localization of `ℤ` at integers `n` for which `[n]` on `B` is an isogeny is isogenous to an
  abelian subvariety of `A`.
* `CategoryTheory.Retract.exists_isIsogeny_isClosedImmersion`: in characteristic zero, the same
  for a retract with rational coefficients.
-/

public section

open CategoryTheory AlgebraicGeometry

open scoped nonZeroDivisors

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

/-- The map from the source of a homomorphism onto its image is an isogeny exactly when the image
has the dimension of the source. -/
theorem isIsogeny_toImage_iff (f : A ⟶ B) : IsIsogeny (toImage f) ↔ A.dim = (image f).dim :=
  ⟨IsIsogeny.dim_eq, isIsogeny_of_surjective_of_dim_eq _⟩

/-- If a composite `f ≫ g` is an isogeny, then `f` is an isogeny onto its image. -/
theorem isIsogeny_toImage_of_isIsogeny_comp (f : A ⟶ B) (g : B ⟶ C) (h : IsIsogeny (f ≫ g)) :
    IsIsogeny (toImage f) := by
  rw [← toImage_imageι_assoc] at h
  exact ((isIsogeny_comp_iff _ _ (dim_le_of_surjective (toImage f))).mp h).1

/-- If a composite `f ≫ g` is an isogeny, then `g` restricted to the image of `f` is an
isogeny. -/
theorem isIsogeny_imageι_comp_of_isIsogeny_comp (f : A ⟶ B) (g : B ⟶ C)
    (h : IsIsogeny (f ≫ g)) : IsIsogeny (imageι f ≫ g) := by
  rw [← toImage_imageι_assoc] at h
  exact ((isIsogeny_comp_iff _ _ (dim_le_of_surjective (toImage f))).mp h).2

/-- If a composite `f ≫ g` is an isogeny, then `f` is an isogeny `u` onto an abelian subvariety
`i : B' ⟶ B` of its target, with `f = u ≫ i`. -/
theorem exists_isIsogeny_isClosedImmersion_of_isIsogeny_comp (f : A ⟶ B) (g : B ⟶ C)
    (h : IsIsogeny (f ≫ g)) :
    ∃ (B' : AbelianVariety K) (u : A ⟶ B') (i : B' ⟶ B),
      IsIsogeny u ∧ IsClosedImmersion (Hom.toSchemeHom i) ∧ u ≫ i = f :=
  ⟨image f, toImage f, imageι f, isIsogeny_toImage_of_isIsogeny_comp f g h, inferInstance,
    toImage_imageι f⟩

/-- Let `R` be the localization of `ℤ` at a submonoid `S` such that multiplication by `n` on `B`
is an isogeny for every `n ∈ S` (for instance, when every element of `S` is nonzero in `K`). A
retract `B` of `A` in the category of abelian varieties with coefficients in `R` is isogenous to
an abelian subvariety of `A`: there are an abelian subvariety `i : B' ⟶ A` and an isogeny
`B ⟶ B'`. -/
theorem exists_isIsogeny_isClosedImmersion_of_retract_of_isLocalization (R : Type*) [CommRing R]
    [Algebra ℤ R] (S : Submonoid ℤ) [IsLocalization S R] (hS : ∀ n ∈ S, IsIsogeny (mulBy B n))
    (ρ : Retract ((coefficientFunctor R).obj B) ((coefficientFunctor R).obj A)) :
    ∃ (B' : AbelianVariety K) (u : B ⟶ B') (i : B' ⟶ A),
      IsIsogeny u ∧ IsClosedImmersion (Hom.toSchemeHom i) := by
  obtain ⟨n, f, r, h⟩ :=
    (nonempty_retract_coefficientFunctor_iff_of_isLocalization R S A B).mp ⟨ρ⟩
  have hiso : IsIsogeny (f ≫ r) := h ▸ hS n n.property
  obtain ⟨B', u, i, hu, hi, -⟩ := exists_isIsogeny_isClosedImmersion_of_isIsogeny_comp f r hiso
  exact ⟨B', u, i, hu, hi⟩

end TauCeti.AlgebraicGeometry.AbelianVariety

namespace CategoryTheory.Retract

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- In characteristic zero, a retract `B` of `A` in the category of abelian varieties with
rational homomorphisms is isogenous to an abelian subvariety of `A`: there are an abelian
subvariety `i : B' ⟶ A` and an isogeny `B ⟶ B'`. -/
theorem exists_isIsogeny_isClosedImmersion [CharZero K]
    (ρ : Retract ((coefficientFunctor ℚ).obj B) ((coefficientFunctor ℚ).obj A)) :
    ∃ (B' : AbelianVariety K) (u : B ⟶ B') (i : B' ⟶ A),
      IsIsogeny u ∧ IsClosedImmersion (Hom.toSchemeHom i) :=
  exists_isIsogeny_isClosedImmersion_of_retract_of_isLocalization ℚ ℤ⁰
    (fun _ hn ↦ isIsogeny_mulBy_of_ne_zero B (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn)))
    ρ

end CategoryTheory.Retract
