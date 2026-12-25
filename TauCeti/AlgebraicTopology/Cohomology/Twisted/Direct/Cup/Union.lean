/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Cup.Excisive

/-!
# Naturality of the relative cup product into the union, with values in local systems

Let `U` and `V` be subsets of a space `X`. The cochains of `X` vanishing on the simplices of `U`
and on those of `V` (`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplex`) contain the
relative cochains of `(X, U ∪ V)`, by a quasi-isomorphism when `U` and `V` form an excisive couple,
for instance when they are open in `U ∪ V`, and the cup product of a relative cochain of `(X, U)`
with one of `(X, V)` lies in them. This gives the relative cup product

`Hᵖ(X, U; L) × H^q(X, V; K) ⟶ Hⁿ(X, U ∪ V; N)`

for a pairing `μ : L ⊗ K ⟶ N` over a commutative ring
(`TauCeti.LocalCoefficientSystem.directRelativeCup`).

This file shows that these constructions are natural in the local systems.

* **Small relative cochains.** A morphism `ζ : N ⟶ N'` of local systems keeps a cochain vanishing
  on the simplices of `U` and of `V`
  (`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplexCoefficientMap`), functorially, and
  the inclusion of the relative cochains of `(X, U ∪ V)` commutes with it
  (`TauCeti.LocalCoefficientSystem.directCochainComplexToSmallRelative_naturality`).
* **The relative cup product.** For morphisms `η`, `θ` and `ζ` of local systems compatible with the
  pairings, `μ ≫ ζ = (η ⊗ θ) ≫ μ'`, the image under `ζ` of `x ⌣ y` is `η x ⌣ θ y`
  (`TauCeti.LocalCoefficientSystem.directRelativeCup_coefficient_naturality`).

## Main definitions

* `TauCeti.LocalCoefficientSystem.smallRelativeCochainComplexCoefficientMap`: change of
  coefficients on the cochains vanishing on the simplices of `U` and of `V`.

## Main results

* `TauCeti.LocalCoefficientSystem.directRelativeCup_coefficient_naturality`: naturality of the
  relative cup product in the coefficients.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.2, the relative cup product
  `Hᵏ(X, A) × Hˡ(X, B) ⟶ Hᵏ⁺ˡ(X, A ∪ B)` for `A` and `B` open, and Section 3.H, local
  coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {X : TopCat.{v}}

section SmallCoefficients

variable {R : Type u} [Ring R] {N N' N'' : LocalCoefficientSystem.{u, v, max v w} R X}
  (U V : Set X)

/-- **Change of coefficients on the cochains vanishing on the simplices of `U` and of `V`**: a
morphism `ζ : N ⟶ N'` of local systems keeps a cochain vanishing on those simplices. -/
def smallRelativeCochainComplexCoefficientMap (ζ : N ⟶ N') :
    smallRelativeCochainComplex N U V ⟶ smallRelativeCochainComplex N' U V :=
  smallRelativeCochainComplexLift
    (smallRelativeCochainComplexι N U V ≫ cochainComplexCoefficientMap ζ) (by
    ext n c : 3
    obtain ⟨hU, hV⟩ := (exists_smallRelativeCochainComplexι_f_apply_eq_iff N U V n
      ((smallRelativeCochainComplexι N U V).f n c)).1 ⟨c, rfl⟩
    -- Restriction to `U` and to `V` commutes with the change of coefficients.
    obtain ⟨c', hc'⟩ := (exists_smallRelativeCochainComplexι_f_apply_eq_iff N' U V n
      ((cochainComplexCoefficientMap ζ).f n ((smallRelativeCochainComplexι N U V).f n c))).2
      ⟨by rw [cochainComplexPullback_coefficient_naturality_f_apply, hU, map_zero],
        by rw [cochainComplexPullback_coefficient_naturality_f_apply, hV, map_zero]⟩
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
      HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply]
    rw [← hc', ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
      smallRelativeCochainComplexι_unionCochainComplexToSmall]
    simp)

/-- Change of coefficients on the cochains vanishing on the simplices of `U` and of `V` is change of
coefficients on the cochains of `X`. -/
@[reassoc (attr := simp)]
lemma smallRelativeCochainComplexCoefficientMap_comp_smallRelativeCochainComplexι (ζ : N ⟶ N') :
    smallRelativeCochainComplexCoefficientMap U V ζ ≫ smallRelativeCochainComplexι N' U V =
      smallRelativeCochainComplexι N U V ≫ cochainComplexCoefficientMap ζ :=
  smallRelativeCochainComplexLift_ι _ _

/-- In each degree, the inclusion into the cochains of `X` commutes with change of coefficients. -/
@[reassoc, elementwise (attr := simp)]
lemma smallRelativeCochainComplexCoefficientMap_f_comp_smallRelativeCochainComplexι_f (ζ : N ⟶ N')
    (n : ℕ) :
    (smallRelativeCochainComplexCoefficientMap U V ζ).f n ≫
        (smallRelativeCochainComplexι N' U V).f n =
      (smallRelativeCochainComplexι N U V).f n ≫ (cochainComplexCoefficientMap ζ).f n :=
  HomologicalComplex.congr_hom
    (smallRelativeCochainComplexCoefficientMap_comp_smallRelativeCochainComplexι U V ζ) n

/-- The identity of a local system induces the identity on the cochains vanishing on the simplices
of `U` and of `V`. -/
@[simp]
lemma smallRelativeCochainComplexCoefficientMap_id
    (N : LocalCoefficientSystem.{u, v, max v w} R X) :
    smallRelativeCochainComplexCoefficientMap U V (𝟙 N) = 𝟙 _ := by
  rw [← cancel_mono (smallRelativeCochainComplexι N U V)]
  simp

/-- Change of coefficients on the cochains vanishing on the simplices of `U` and of `V` is
functorial. -/
@[reassoc]
lemma smallRelativeCochainComplexCoefficientMap_comp (ζ : N ⟶ N') (ζ' : N' ⟶ N'') :
    smallRelativeCochainComplexCoefficientMap U V (ζ ≫ ζ') =
      smallRelativeCochainComplexCoefficientMap U V ζ ≫
        smallRelativeCochainComplexCoefficientMap U V ζ' := by
  rw [← cancel_mono (smallRelativeCochainComplexι N'' U V)]
  simp [cochainComplexCoefficientMap_comp]

/-- The inclusion of the relative cochains of `(X, U ∪ V)` into the cochains vanishing on the
simplices of `U` and of `V` is natural in the local system. -/
@[reassoc]
lemma directCochainComplexToSmallRelative_naturality (ζ : N ⟶ N') :
    directCochainComplexToSmallRelative N U V ≫ smallRelativeCochainComplexCoefficientMap U V ζ =
      (TopPair.ofSubset (U ∪ V)).directCochainComplexCoefficientMap ζ ≫
        directCochainComplexToSmallRelative N' U V := by
  rw [← cancel_mono (smallRelativeCochainComplexι N' U V)]
  simp

end SmallCoefficients

section Coefficients

variable {R : Type (max v w)} [CommRing R]
  {L K L' K' N N' : LocalCoefficientSystem.{max v w, v, max v w} R X} (U V : Set X)
  {μ : L ⊗ K ⟶ N} {μ' : L' ⊗ K' ⟶ N'} {η : L ⟶ L'} {θ : K ⟶ K'} {ζ : N ⟶ N'}

/-- **Naturality of the relative cup product of cochains in the coefficients**: for morphisms `η`,
`θ` and `ζ` of local systems compatible with the pairings, `μ ≫ ζ = (η ⊗ θ) ≫ μ'`, the image under
`ζ` of `a ⌣ b` is `η a ⌣ θ b`. -/
lemma smallRelativeCochainComplexCoefficientMap_f_directRelativeCupCochain
    (hμ : μ ≫ ζ = (η ⊗ₘ θ) ≫ μ') (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset U).directCochainComplex L).X p)
    (b : ((TopPair.ofSubset V).directCochainComplex K).X q) :
    ((smallRelativeCochainComplexCoefficientMap U V ζ).f n).hom
        (directRelativeCupCochain μ U V p q n h a b) =
      directRelativeCupCochain μ' U V p q n h
        (((TopPair.ofSubset U).directCochainComplexCoefficientMap η).f p a)
        (((TopPair.ofSubset V).directCochainComplexCoefficientMap θ).f q b) := by
  refine smallRelativeCochainComplexι_f_injective N' U V n ?_
  simp [cochainComplexCoefficientMap_f_cupCochain hμ]

/-- **Naturality of the relative cup product in the coefficients**: for morphisms `η`, `θ` and `ζ`
of local systems compatible with the pairings, `μ ≫ ζ = (η ⊗ θ) ≫ μ'`, the image under `ζ` of
`x ⌣ y` is `η x ⌣ θ y`. -/
theorem directRelativeCup_coefficient_naturality (hμ : μ ≫ ζ = (η ⊗ₘ θ) ≫ μ')
    {U V : Set X} (hN : QuasiIso (directCochainComplexToSmallRelative.{max v w, v, w} N U V))
    (hN' : QuasiIso (directCochainComplexToSmallRelative.{max v w, v, w} N' U V)) (p q n : ℕ)
    (h : p + q = n) (x : (TopPair.ofSubset U).directCohomology L p)
    (y : (TopPair.ofSubset V).directCohomology K q) :
    ((TopPair.ofSubset (U ∪ V)).directCohomologyCoefficientMap ζ n).hom
        (directRelativeCup μ hN p q n h x y) =
      directRelativeCup μ' hN' p q n h
        (((TopPair.ofSubset U).directCohomologyCoefficientMap η p).hom x)
        (((TopPair.ofSubset V).directCohomologyCoefficientMap θ q).hom y) := by
  refine (ModuleCat.mono_iff_injective
    (homologyMap (directCochainComplexToSmallRelative.{max v w, v, w} N' U V) n)).1
      inferInstance ?_
  -- The inclusion into the cochains vanishing on `U` and on `V` commutes with `ζ` in cohomology.
  have e := homologyMap_comp (directCochainComplexToSmallRelative.{max v w, v, w} N U V)
    (smallRelativeCochainComplexCoefficientMap U V ζ) n
  rw [directCochainComplexToSmallRelative_naturality, homologyMap_comp] at e
  rw [← ModuleCat.comp_apply, TopPair.directCohomologyCoefficientMap, e, ModuleCat.comp_apply,
    homologyMap_directRelativeCup, homologyMap_directRelativeCup]
  exact TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂ _ _ _ _ _ _ _
    (smallRelativeCochainComplexCoefficientMap_f_directRelativeCupCochain U V hμ) p q n h x y

end Coefficients

end TauCeti.LocalCoefficientSystem
