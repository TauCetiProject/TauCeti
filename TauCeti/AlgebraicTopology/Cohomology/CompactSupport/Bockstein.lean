/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Bockstein
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic

/-!
# Bockstein on singular cohomology with compact supports

The relative map `TopPair.singularCohomologyBockstein` descends through the colimit over compact
supports via `TopCat.compactSupportCohomologyDesc`. The resulting
`TopCat.compactSupportCohomologyBockstein` is natural in the short exact coefficient sequence,
with component maps given by `TopCat.compactSupportCohomologyCoefficientMap`; see
`TopCat.compactSupportCohomologyBockstein_naturality_coefficients`.

For the coefficient connecting homomorphism and compactly supported cohomology, see Sections 3.1
and 3.3 of [Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
  (X : TopCat.{v}) (R : C) (k : Type v) [Ring k] [Linear k C]

/-- A coefficient morphism `f : M ⟶ N` induces a map on degree-`n` singular cohomology
with compact supports. -/
def compactSupportCohomologyCoefficientMap {M N : C} (f : M ⟶ N) (n : ℕ) :
    X.compactSupportCohomology R k M n ⟶ X.compactSupportCohomology R k N n :=
  compactSupportCohomologyDesc
    (fun K ↦ HomologicalComplex.homologyMap
      (((TopPair.ofSubset (K : Set X)ᶜ).singularChainComplex R).linearYonedaObjMap k f) n ≫
        compactSupportCohomologyι n K)
    (fun K L h ↦ by
      let g := TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_compl_compacts h)
      have hc : TopPair.singularCochainComplexMap (R := R) (k := k) (M := M) g ≫
            ((TopPair.ofSubset (L : Set X)ᶜ).singularChainComplex R).linearYonedaObjMap k f =
          ((TopPair.ofSubset (K : Set X)ᶜ).singularChainComplex R).linearYonedaObjMap k f ≫
            TopPair.singularCochainComplexMap (M := N) g :=
        (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
          (TopPair.singularChainComplexMap g R) f).symm
      have hh := congrArg (fun a ↦ HomologicalComplex.homologyMap a n) hc
      rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hh
      rw [← Category.assoc, hh, Category.assoc,
        singularCohomologyMap_comp_compactSupportCohomologyι n h])

variable {X R k}

/-- The supported coefficient map on the `K`-stage is induced by the cochain map for `f` on
`(X, X ∖ K)`. -/
@[reassoc (attr := simp)]
lemma compactSupportCohomologyι_compactSupportCohomologyCoefficientMap {M N : C}
    (f : M ⟶ N) (n : ℕ) (K : Compacts X) :
    compactSupportCohomologyι (R := R) (k := k) (M := M) n K ≫
        X.compactSupportCohomologyCoefficientMap R k f n =
      HomologicalComplex.homologyMap
        (((TopPair.ofSubset (K : Set X)ᶜ).singularChainComplex R).linearYonedaObjMap k f) n ≫
          compactSupportCohomologyι (M := N) n K :=
  compactSupportCohomologyι_desc _ _ K

variable (X R k) [Projective R]

/-- For projective `R` and a short exact sequence `S`, the relative connecting maps induce
the Bockstein `Hⁿ_c(X; S.X₃) ⟶ Hⁿ⁺¹_c(X; S.X₁)`. -/
def compactSupportCohomologyBockstein {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    X.compactSupportCohomology R k S.X₃ n ⟶ X.compactSupportCohomology R k S.X₁ (n + 1) :=
  compactSupportCohomologyDesc
    (fun K ↦ (TopPair.ofSubset (K : Set X)ᶜ).singularCohomologyBockstein R k hS n (n + 1) rfl ≫
      compactSupportCohomologyι (n + 1) K)
    (fun K L h ↦ by
      rw [← TopPair.singularCohomologyBockstein_naturality_assoc R k hS
          (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_compl_compacts h)) n (n + 1) rfl,
        singularCohomologyMap_comp_compactSupportCohomologyι (n + 1) h])

variable {X R k}

/-- On the `K`-stage of cohomology with compact supports, the Bockstein is induced by the
relative Bockstein of `(X, X ∖ K)`. -/
@[reassoc (attr := simp)]
lemma compactSupportCohomologyι_compactSupportCohomologyBockstein {S : ShortComplex C}
    (hS : S.ShortExact) (n : ℕ) (K : Compacts X) :
    compactSupportCohomologyι (R := R) (k := k) (M := S.X₃) n K ≫
        X.compactSupportCohomologyBockstein R k hS n =
      (TopPair.ofSubset (K : Set X)ᶜ).singularCohomologyBockstein R k hS n (n + 1) rfl ≫
        compactSupportCohomologyι (M := S.X₁) (n + 1) K :=
  compactSupportCohomologyι_desc _ _ K

/-- A morphism `φ : S ⟶ S'` of short exact sequences of coefficients commutes with their
Bockstein maps on singular cohomology with compact supports. -/
@[reassoc]
lemma compactSupportCohomologyBockstein_naturality_coefficients {S S' : ShortComplex C}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') (n : ℕ) :
    X.compactSupportCohomologyBockstein R k hS n ≫
        X.compactSupportCohomologyCoefficientMap R k φ.τ₁ (n + 1) =
      X.compactSupportCohomologyCoefficientMap R k φ.τ₃ n ≫
        X.compactSupportCohomologyBockstein R k hS' n := by
  apply compactSupportCohomology_hom_ext
  intro K
  simp only [compactSupportCohomologyι_compactSupportCohomologyBockstein_assoc,
    compactSupportCohomologyι_compactSupportCohomologyCoefficientMap_assoc,
    compactSupportCohomologyι_compactSupportCohomologyCoefficientMap,
    compactSupportCohomologyι_compactSupportCohomologyBockstein]
  exact (TopPair.ofSubset (K : Set X)ᶜ).singularCohomologyBockstein_naturality_coefficients_assoc
    R k hS hS' φ n (n + 1) rfl _

end TopCat
