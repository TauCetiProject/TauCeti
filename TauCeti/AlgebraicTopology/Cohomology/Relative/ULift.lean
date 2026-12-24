/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Relative singular cohomology with coefficients `ULift ℤ` read in `ℤ`

Relative classes such as Thom classes are built with chain and value coefficients `ULift ℤ`, while
integral constructions use the coefficients `ℤ`. For a topological pair `P`,
`TopPair.uliftIntCoeffMap` changes both the chain coefficients and the values of `Hⁿ(P; ULift ℤ)`
to `ℤ` along the isomorphism `ULift ℤ ≅ ℤ` (`TauCeti.uliftIntIso`). It is an isomorphism and
commutes with the maps induced by maps of pairs
(`TopPair.singularCohomologyMap_comp_uliftIntCoeffMap`). Followed by the map to absolute
cohomology, it agrees with reading only the values in `ℤ`, once the chains are read back with
coefficients `ULift ℤ`
(`TopPair.uliftIntCoeffMap_comp_singularCohomologyπ_comp_singularCohomologyChainCoefficientMap`).
Its Kronecker pairing with an integral relative homology class is the pairing of the original class
with the same class read with chain coefficients `ULift ℤ`
(`TopPair.singularKronecker_uliftIntCoeffMap_apply`).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TopPair

open TauCeti

section Coefficients

variable (P : TopPair.{0}) (n : ℕ)

/-- **Integral coefficients for a relative class.** The map `Hⁿ(P; ULift ℤ) ⟶ Hⁿ(P; ℤ)` changing
both the chain coefficients and the values of relative singular cohomology along the isomorphism
`ULift ℤ ≅ ℤ` (`TauCeti.uliftIntIso`). It is an isomorphism. -/
def uliftIntCoeffMap :
    P.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ⟶
      P.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n :=
  P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.inv n ≫
    HomologicalComplex.homologyMap
      ((P.singularChainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ uliftIntIso.hom) n

/-- `TopPair.uliftIntCoeffMap` changes the chain coefficients along `ℤ ≅ ULift ℤ`, then the values
along `ULift ℤ ≅ ℤ`. -/
theorem uliftIntCoeffMap_def :
    P.uliftIntCoeffMap n = P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.inv n ≫
      HomologicalComplex.homologyMap
        ((P.singularChainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ uliftIntIso.hom) n :=
  (rfl)

variable {P n} in
/-- The change to integral coefficients commutes with the maps induced by maps of pairs. -/
@[reassoc]
theorem singularCohomologyMap_comp_uliftIntCoeffMap {P' : TopPair.{0}} (g : P ⟶ P') :
    TopPair.singularCohomologyMap g n ≫ P.uliftIntCoeffMap n =
      P'.uliftIntCoeffMap n ≫ TopPair.singularCohomologyMap g n := by
  simp only [TopPair.uliftIntCoeffMap]
  rw [TopPair.singularCohomologyChainCoefficientMap_naturality_assoc,
    TopPair.singularCohomologyMap_comp_homologyMap_linearYonedaObjMap, Category.assoc]
  -- The two sides differ only in writing the coefficients `ℤ` of the last map as
  -- `𝟙_ (ModuleCat ℤ)` or as `ModuleCat.of ℤ ℤ`, which are equal by definition.
  rfl

/-- **Integral coefficients and absolute cohomology.** Changing a class of `Hⁿ(P; ULift ℤ)` to
integral coefficients, forgetting it to absolute cohomology and reading the chains back with
coefficients `ULift ℤ` is forgetting it to absolute cohomology and reading its values in `ℤ`. -/
@[reassoc]
theorem uliftIntCoeffMap_comp_singularCohomologyπ_comp_singularCohomologyChainCoefficientMap :
    P.uliftIntCoeffMap n ≫
        P.singularCohomologyπ (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n ≫
          P.fst.singularCohomologyChainCoefficientMap ℤ (ModuleCat.of ℤ ℤ) uliftIntIso.hom n =
      P.singularCohomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≫
        P.fst.singularCohomologyValueMap ℤ uliftIntIso.hom n := by
  rw [uliftIntCoeffMap_def, Category.assoc]
  -- The coefficients `ℤ` are written `𝟙_ (ModuleCat ℤ)` in the statement and `ModuleCat.of ℤ ℤ` in
  -- the lemma; they are equal by definition, but `rw` does not match one against the other.
  erw [singularCohomologyπ_comp_singularCohomologyChainCoefficientMap P ℤ (ModuleCat.of ℤ ℤ)
    uliftIntIso.hom n]
  rw [homologyMap_linearYonedaObjMap_comp_singularCohomologyChainCoefficientMap_assoc P ℤ
      uliftIntIso.hom uliftIntIso.hom n,
    ← singularCohomologyChainCoefficientMap_comp_assoc, Iso.hom_inv_id,
    singularCohomologyChainCoefficientMap_id, Category.id_comp,
    ← singularCohomologyπ_comp_homologyMap_linearYonedaObjMap]

/-- The change to integral coefficients is an isomorphism, with inverse the change back along
`ℤ ≅ ULift ℤ`. -/
instance : IsIso (P.uliftIntCoeffMap n) := by
  refine ⟨⟨HomologicalComplex.homologyMap
      ((P.singularChainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ uliftIntIso.inv) n ≫
      P.singularCohomologyChainCoefficientMap ℤ _ uliftIntIso.hom n, ?_, ?_⟩⟩
  · simp only [TopPair.uliftIntCoeffMap, Category.assoc]
    rw [← HomologicalComplex.homologyMap_comp_assoc, ← ChainComplex.linearYonedaObjMap_comp,
      Iso.hom_inv_id, ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_id,
      Category.id_comp, ← TopPair.singularCohomologyChainCoefficientMap_comp, Iso.hom_inv_id,
      TopPair.singularCohomologyChainCoefficientMap_id]
  · simp only [TopPair.uliftIntCoeffMap, Category.assoc]
    rw [← TopPair.singularCohomologyChainCoefficientMap_comp_assoc, Iso.inv_hom_id,
      TopPair.singularCohomologyChainCoefficientMap_id, Category.id_comp,
      ← HomologicalComplex.homologyMap_comp, ← ChainComplex.linearYonedaObjMap_comp,
      Iso.inv_hom_id, ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_id]
    -- Both sides are the identity of `Hⁿ(P; ℤ)`, with `ℤ` written as `ModuleCat.of ℤ ℤ` on the
    -- left and as `𝟙_ (ModuleCat ℤ)` on the right; the two are equal by definition.
    rfl

/-- **Kronecker pairings under the change to integral coefficients.** The integral image of a
class `c ∈ Hⁿ(P; ULift ℤ)` pairs with an integral class `z ∈ Hₙ(P; ℤ)` as `c` pairs with `z` read
with chain coefficients `ULift ℤ`. -/
theorem singularKronecker_uliftIntCoeffMap_apply
    (c : P.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (z : (P.singularHomology (𝟙_ (ModuleCat.{0} ℤ)) n : ModuleCat.{0} ℤ)) :
    P.singularKronecker ℤ n (P.uliftIntCoeffMap n c) z =
      (P.singularKronecker ℤ n c (P.singularHomologyCoefficientMap uliftIntIso.inv n z)).down := by
  rw [uliftIntCoeffMap_def, ConcreteCategory.comp_apply]
  -- `erw`: the values `ℤ` are written `𝟙_ (ModuleCat ℤ)` in the statement and `ModuleCat.of ℤ ℤ` in
  -- the change of values; they are equal by definition.
  erw [singularKronecker_coefficient_naturality, ConcreteCategory.comp_apply,
    singularKronecker_singularCohomologyChainCoefficientMap, ConcreteCategory.comp_apply]
  exact uliftIntIso_hom_apply _

end Coefficients

end TopPair
