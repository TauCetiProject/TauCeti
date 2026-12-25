/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FilteredSpace
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Constant.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.FilteredSpace.SpectralSequence
import TauCeti.Algebra.Homology.Embedding.ExtendSubobject
import TauCeti.CategoryTheory.Subobject.FactorThru

/-!
# The cohomology spectral sequence of a filtered space for a constant system

Let `M` be a module over a commutative ring `R` and `Y` a space with a family `X q` of subsets. The
isomorphism `TauCeti.LocalCoefficientSystem.cochainComplexConstantIso` between the cochains of `Y`
with values in the constant local system with fibre `M` and the singular cochains
`Hom_R(C_*(Y; R), M)` carries the cochains vanishing on `X q` to the cochains vanishing on `X q`, in
both directions. So it identifies the filtrations `TauCeti.LocalCoefficientSystem.cochainFiltration`
and `TauCeti.singularCochainFiltration`, and, for an increasing family, the spectral sequence with
values in the constant system with the one with constant coefficients `M`
(`TauCeti.LocalCoefficientSystem.cochainFiltrationSpectralSequenceConstantIso`), naturally in the
filtered space.

## Main definitions

* `TauCeti.LocalCoefficientSystem.cochainFiltrationSpectralSequenceConstantIso`: the isomorphism of
  spectral sequences.

## Main results

* `LocalCoefficientSystem.cochainFiltrationSpectralSequenceConstantIso_hom_naturality`: it is
  natural in the filtered space.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 3.1 and 3.H.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 and Chapter 5.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R) {Y Y' : TopCat.{u}} {X : ℤ → Set Y}
  {X' : ℤ → Set Y'}

variable (X) in
/-- On cochains relative to `X q`, the comparison of cochains of `Y` with values in a constant
system and singular cochains is the relative comparison `TopPair.directCochainComplexConstantMap`.
-/
@[reassoc]
lemma cochainFiltrationι_comp_extendMap_cochainComplexConstantIso_hom (q : ℤ) :
    cochainFiltrationι ((constantFunctor Y).obj M) X q ≫
        extendMap (cochainComplexConstantIso Y M).hom ComplexShape.embeddingUpNat =
      extendMap ((TopPair.ofSubset (X q)).directCochainComplexConstantMap M)
          ComplexShape.embeddingUpNat ≫
        singularCochainFiltrationι (ModuleCat.of R R) R M X q := by
  rw [cochainFiltrationι_def, singularCochainFiltrationι_def]
  -- The ambient space of the pair `(Y, X q)` is `Y` only up to definitional unfolding, so the
  -- equations are composed as terms rather than by `rw`.
  exact (extendMap_comp _ _ _).symm.trans <| (congrArg (extendMap · _)
    ((TopPair.ofSubset
      (X q)).directCochainComplexConstantMap_comp_singularCochainComplexShortComplex_f
        M).symm).trans (extendMap_comp _ _ _)

variable (X) in
/-- The comparison with singular cochains carries the cochains with values in the constant system
vanishing on `X q` to singular cochains vanishing on `X q`. -/
lemma factors_singularCochainFiltration_cochainComplexConstantIso_hom (q : ℤ) :
    (singularCochainFiltration (ModuleCat.of R R) R M X q).Factors
      ((cochainFiltration ((constantFunctor Y).obj M) X q).arrow ≫
        extendMap (cochainComplexConstantIso Y M).hom ComplexShape.embeddingUpNat) := by
  rw [← cochainFiltrationIso_hom_comp_cochainFiltrationι, Category.assoc,
    cochainFiltrationι_comp_extendMap_cochainComplexConstantIso_hom,
    (Iso.eq_inv_comp _).2
      (singularCochainFiltrationIso_hom_comp_singularCochainFiltrationι (ModuleCat.of R R) R M X q),
    ← Category.assoc, ← Category.assoc]
  exact Subobject.factors_comp_arrow _

variable (X) in
/-- The inverse of the comparison carries the singular cochains vanishing on `X q` to cochains with
values in the constant system vanishing on `X q`. -/
lemma factors_cochainFiltration_cochainComplexConstantIso_inv (q : ℤ) :
    (cochainFiltration ((constantFunctor Y).obj M) X q).Factors
      ((singularCochainFiltration (ModuleCat.of R R) R M X q).arrow ≫
        extendMap (cochainComplexConstantIso Y M).inv ComplexShape.embeddingUpNat) := by
  have h : singularCochainFiltrationι (ModuleCat.of R R) R M X q ≫
        extendMap (cochainComplexConstantIso Y M).inv ComplexShape.embeddingUpNat =
      inv (extendMap ((TopPair.ofSubset (X q)).directCochainComplexConstantMap M)
          ComplexShape.embeddingUpNat) ≫
        cochainFiltrationι ((constantFunctor Y).obj M) X q := by
    rw [IsIso.eq_inv_comp, ← cochainFiltrationι_comp_extendMap_cochainComplexConstantIso_hom_assoc,
      ← extendMap_comp, Iso.hom_inv_id, extendMap_id, Category.comp_id]
  rw [← singularCochainFiltrationIso_hom_comp_singularCochainFiltrationι, Category.assoc, h,
    ← Category.assoc, cochainFiltration_def]
  exact Subobject.factors_of_factors_right _ (Subobject.mk_factors_self _)

/-- **The spectral sequence for a constant system is the one for constant coefficients.** For an
increasing family `X q` of subsets of `Y` and the constant local system with fibre `M`, the spectral
sequence `TauCeti.LocalCoefficientSystem.cochainFiltrationSpectralSequence` is isomorphic to
`TauCeti.filteredSpaceCohomologySpectralSequence` with coefficients `M`. -/
def cochainFiltrationSpectralSequenceConstantIso (hX : Monotone X) :
    cochainFiltrationSpectralSequence ((constantFunctor Y).obj M) hX ≅
      filteredSpaceCohomologySpectralSequence (ModuleCat.of R R) R M hX where
  hom := CochainComplex.decreasingFiltrationSpectralSequenceMap _ _
    (extendMap (cochainComplexConstantIso Y M).hom ComplexShape.embeddingUpNat)
    fun p ↦ factors_singularCochainFiltration_cochainComplexConstantIso_hom M X (p - 1)
  inv := CochainComplex.decreasingFiltrationSpectralSequenceMap _ _
    (extendMap (cochainComplexConstantIso Y M).inv ComplexShape.embeddingUpNat)
    fun p ↦ factors_cochainFiltration_cochainComplexConstantIso_inv M X (p - 1)
  hom_inv_id := by
    have e : extendMap (cochainComplexConstantIso Y M).hom ComplexShape.embeddingUpNat ≫
        extendMap (cochainComplexConstantIso Y M).inv ComplexShape.embeddingUpNat = 𝟙 _ := by
      rw [← extendMap_comp, Iso.hom_inv_id, extendMap_id]
    rw [← CochainComplex.decreasingFiltrationSpectralSequenceMap_comp _ _ _ _
        (fun p ↦ by rw [e, Category.comp_id]; exact Subobject.factors_self _),
      CochainComplex.decreasingFiltrationSpectralSequenceMap_congr e,
      CochainComplex.decreasingFiltrationSpectralSequenceMap_id]
  inv_hom_id := by
    have e : extendMap (cochainComplexConstantIso Y M).inv ComplexShape.embeddingUpNat ≫
        extendMap (cochainComplexConstantIso Y M).hom ComplexShape.embeddingUpNat = 𝟙 _ := by
      rw [← extendMap_comp, Iso.inv_hom_id, extendMap_id]
    rw [← CochainComplex.decreasingFiltrationSpectralSequenceMap_comp _ _ _ _
        (fun p ↦ by rw [e, Category.comp_id]; exact Subobject.factors_self _),
      CochainComplex.decreasingFiltrationSpectralSequenceMap_congr e,
      CochainComplex.decreasingFiltrationSpectralSequenceMap_id]

/-- The comparison is the morphism of spectral sequences induced by the isomorphism
`TauCeti.LocalCoefficientSystem.cochainComplexConstantIso` of cochain complexes, which respects the
filtrations. -/
lemma cochainFiltrationSpectralSequenceConstantIso_hom (hX : Monotone X) :
    (cochainFiltrationSpectralSequenceConstantIso M hX).hom =
      CochainComplex.decreasingFiltrationSpectralSequenceMap
        (antitone_cochainFiltration_sub_one _ hX)
        (antitone_singularCochainFiltration_sub_one _ _ _ hX)
        (extendMap (cochainComplexConstantIso Y M).hom ComplexShape.embeddingUpNat)
        fun p ↦ factors_singularCochainFiltration_cochainComplexConstantIso_hom M X (p - 1) :=
  (rfl)

/-- **The comparison with constant coefficients is natural in the filtered space.** The morphism of
spectral sequences over `g : Y ⟶ Y'` for the constant systems with fibre `M`, where the pullback of
the constant system on `Y'` is identified with the one on `Y`, corresponds to the morphism for
constant coefficients `M`. -/
@[reassoc]
lemma cochainFiltrationSpectralSequenceConstantIso_hom_naturality (hX : Monotone X)
    (hX' : Monotone X') (g : Y ⟶ Y') (hg : ∀ q, Set.MapsTo g (X q) (X' q)) :
    cochainFiltrationSpectralSequenceMap g hg (pullbackConstantIso g.hom M).hom hX hX' ≫
        (cochainFiltrationSpectralSequenceConstantIso M hX).hom =
      (cochainFiltrationSpectralSequenceConstantIso M hX').hom ≫
        filteredSpaceCohomologySpectralSequenceMap (ModuleCat.of R R) R M g hg hX hX' := by
  -- Both composites are induced by composites of maps of cochains, which respect the filtrations
  -- because each factor does.
  have h₁ : ∀ p, (singularCochainFiltration (ModuleCat.of R R) R M X (p - 1)).Factors
      ((cochainFiltration ((constantFunctor Y').obj M) X' (p - 1)).arrow ≫
        extendMap (cochainComplexPullbackMap g (pullbackConstantIso g.hom M).hom)
            ComplexShape.embeddingUpNat ≫
          extendMap (cochainComplexConstantIso Y M).hom ComplexShape.embeddingUpNat) := fun p ↦
    Subobject.factors_comp_of_factors (factors_cochainFiltration (p - 1) g (hg _) _)
      (factors_singularCochainFiltration_cochainComplexConstantIso_hom M X (p - 1))
  have h₂ : ∀ p, (singularCochainFiltration (ModuleCat.of R R) R M X (p - 1)).Factors
      ((cochainFiltration ((constantFunctor Y').obj M) X' (p - 1)).arrow ≫
        extendMap (cochainComplexConstantIso Y' M).hom ComplexShape.embeddingUpNat ≫
          extendMap (TopCat.singularCochainComplexMap g) ComplexShape.embeddingUpNat) := fun p ↦
    Subobject.factors_comp_of_factors
      (factors_singularCochainFiltration_cochainComplexConstantIso_hom M X' (p - 1))
      (factors_singularCochainFiltration (ModuleCat.of R R) R M g hg (p - 1))
  rw [cochainFiltrationSpectralSequenceMap_def, filteredSpaceCohomologySpectralSequenceMap_def,
    cochainFiltrationSpectralSequenceConstantIso_hom,
    cochainFiltrationSpectralSequenceConstantIso_hom,
    ← CochainComplex.decreasingFiltrationSpectralSequenceMap_comp _ _ _ _ h₁,
    ← CochainComplex.decreasingFiltrationSpectralSequenceMap_comp _ _ _ _ h₂]
  refine CochainComplex.decreasingFiltrationSpectralSequenceMap_congr ?_ _
  rw [← extendMap_comp, ← extendMap_comp, cochainComplexPullbackMap_def, Category.assoc,
    cochainComplexConstantIso_hom_space_naturality]

end TauCeti.LocalCoefficientSystem
