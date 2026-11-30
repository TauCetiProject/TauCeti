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

The relative map `TopPair.singularCohomologyBockstein` induces
`TopCat.compactSupportCohomologyBockstein` by functoriality of the colimit over compact supports.
It commutes with proper pullback and with morphisms of short exact coefficient sequences.
The exactness laws `TopCat.compactSupportCohomology_exact_coefficient₁` through
`TopCat.compactSupportCohomology_exact_coefficient₃` use exactness of filtered colimits in
`ModuleCat`.

See [Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
Section 3.E for the coefficient Bockstein and Section 3.3 for the compact-support direct limit.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
  (X : TopCat.{v}) (R : C) (k : Type v) [Ring k] [Linear k C] [Projective R]
  {S : ShortComplex C}

/-- The relative Bocksteins form a natural transformation on the diagram of compact supports. -/
def compactSupportCohomologyDiagramBockstein (hS : S.ShortExact) (n m : ℕ)
    (h : n + 1 = m := by lia) :
    X.compactSupportCohomologyDiagram R k S.X₃ n ⟶
      X.compactSupportCohomologyDiagram R k S.X₁ m where
  app K := (TopPair.ofSubset (K : Set X)ᶜ).singularCohomologyBockstein R k hS n m h
  naturality _ _ i := (TopPair.singularCohomologyBockstein_naturality R k hS
    (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_compl_compacts i.le)) n m h).symm

/-- For projective `R` and a short exact sequence `S`, the relative connecting maps induce
the Bockstein `Hⁿ_c(X; S.X₃) ⟶ Hᵐ_c(X; S.X₁)` for `n + 1 = m`. -/
def compactSupportCohomologyBockstein (hS : S.ShortExact) (n m : ℕ) (h : n + 1 = m := by lia) :
    X.compactSupportCohomology R k S.X₃ n ⟶ X.compactSupportCohomology R k S.X₁ m :=
  compactSupportCohomologyMapOfNatTrans (X.compactSupportCohomologyDiagramBockstein R k hS n m h)

variable {X R k}

/-- The Bockstein transformation acts at `K` by the relative Bockstein of `(X, X ∖ K)`. -/
@[simp]
lemma compactSupportCohomologyDiagramBockstein_app (hS : S.ShortExact) (n m : ℕ)
    (K : Compacts X) (h : n + 1 = m := by lia) :
    (X.compactSupportCohomologyDiagramBockstein R k hS n m h).app K =
      (TopPair.ofSubset (K : Set X)ᶜ).singularCohomologyBockstein R k hS n m h :=
  (rfl)

/-- The colimit of the diagram Bockstein is the compact-support Bockstein. -/
@[simp]
lemma compactSupportCohomologyMapOfNatTrans_bockstein (hS : S.ShortExact) (n m : ℕ)
    (h : n + 1 = m := by lia) :
    compactSupportCohomologyMapOfNatTrans
        (X.compactSupportCohomologyDiagramBockstein R k hS n m h) =
      X.compactSupportCohomologyBockstein R k hS n m h :=
  (rfl)

/-- On the `K`-stage of cohomology with compact supports, the Bockstein is induced by the
relative Bockstein of `(X, X ∖ K)`. -/
@[reassoc (attr := simp)]
lemma compactSupportCohomologyι_compactSupportCohomologyBockstein
    (hS : S.ShortExact) (n m : ℕ) (K : Compacts X) (h : n + 1 = m := by lia) :
    compactSupportCohomologyι (R := R) (k := k) (M := S.X₃) n K ≫
        X.compactSupportCohomologyBockstein R k hS n m h =
      (TopPair.ofSubset (K : Set X)ᶜ).singularCohomologyBockstein R k hS n m h ≫
        compactSupportCohomologyι (M := S.X₁) m K :=
  compactSupportCohomologyι_mapOfNatTrans
    (X.compactSupportCohomologyDiagramBockstein R k hS n m h) K

/-- A morphism `φ : S ⟶ S'` of short exact coefficient sequences commutes with their
Bocksteins on singular cohomology with compact supports. -/
@[reassoc]
lemma compactSupportCohomologyBockstein_naturality_coefficients {S' : ShortComplex C}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') (n m : ℕ)
    (h : n + 1 = m := by lia) :
    X.compactSupportCohomologyBockstein R k hS n m h ≫
        X.compactSupportCohomologyCoefficientMap R k φ.τ₁ m =
      X.compactSupportCohomologyCoefficientMap R k φ.τ₃ n ≫
        X.compactSupportCohomologyBockstein R k hS' n m h := by
  have hs : X.compactSupportCohomologyDiagramBockstein R k hS n m h ≫
        X.compactSupportCohomologyDiagramCoefficientMap R k φ.τ₁ m =
      X.compactSupportCohomologyDiagramCoefficientMap R k φ.τ₃ n ≫
        X.compactSupportCohomologyDiagramBockstein R k hS' n m h := by
    refine NatTrans.ext (funext fun K ↦ ?_)
    simp only [NatTrans.comp_app, compactSupportCohomologyDiagramCoefficientMap_app,
      compactSupportCohomologyDiagramBockstein_app]
    exact (TopPair.ofSubset (K : Set X)ᶜ).singularCohomologyBockstein_naturality_coefficients
      R k hS hS' φ n m h
  simpa only [compactSupportCohomologyMapOfNatTrans_comp,
    compactSupportCohomologyMapOfNatTrans_bockstein,
    compactSupportCohomologyMapOfNatTrans_coefficient] using
    congrArg compactSupportCohomologyMapOfNatTrans hs

/-- The compact-support Bockstein commutes with pullback along a proper map `f`. -/
@[reassoc]
lemma compactSupportCohomologyBockstein_naturality {Y : TopCat.{v}} (hS : S.ShortExact)
    (f : X ⟶ Y) (hf : IsProperMap f) (n m : ℕ) (h : n + 1 = m := by lia) :
    Y.compactSupportCohomologyBockstein R k hS n m h ≫ compactSupportCohomologyMap f hf m =
      compactSupportCohomologyMap f hf n ≫ X.compactSupportCohomologyBockstein R k hS n m h := by
  refine compactSupportCohomology_hom_ext fun K ↦ ?_
  simp only [compactSupportCohomologyι_compactSupportCohomologyBockstein_assoc,
    compactSupportCohomologyι_compactSupportCohomologyMap_assoc,
    compactSupportCohomologyι_compactSupportCohomologyBockstein,
    compactSupportCohomologyι_compactSupportCohomologyMap]
  exact TopPair.singularCohomologyBockstein_naturality_assoc R k hS
    (TopPair.ofSubsetMap f (mapsTo_compl_compacts_comap f hf K)) n m h _

/-- Changing coefficients by `S.g` and then taking the compact-support Bockstein gives zero. -/
@[reassoc (attr := simp)]
lemma comp_compactSupportCohomologyBockstein (hS : S.ShortExact) (n m : ℕ)
    (h : n + 1 = m := by lia) :
    X.compactSupportCohomologyCoefficientMap R k S.g n ≫
      X.compactSupportCohomologyBockstein R k hS n m h = 0 := by
  refine compactSupportCohomology_hom_ext fun K ↦ ?_
  simp only [compactSupportCohomologyι_compactSupportCohomologyCoefficientMap_assoc,
    compactSupportCohomologyι_compactSupportCohomologyBockstein,
    TopPair.comp_singularCohomologyBockstein_assoc, zero_comp, comp_zero]

/-- Taking the compact-support Bockstein and then changing coefficients by `S.f` gives zero. -/
@[reassoc (attr := simp)]
lemma compactSupportCohomologyBockstein_comp (hS : S.ShortExact) (n m : ℕ)
    (h : n + 1 = m := by lia) :
    X.compactSupportCohomologyBockstein R k hS n m h ≫
      X.compactSupportCohomologyCoefficientMap R k S.f m = 0 := by
  refine compactSupportCohomology_hom_ext fun K ↦ ?_
  simp only [compactSupportCohomologyι_compactSupportCohomologyBockstein_assoc,
    compactSupportCohomologyι_compactSupportCohomologyCoefficientMap,
    TopPair.singularCohomologyBockstein_comp_assoc, zero_comp, comp_zero]

/-- The compact-support coefficient sequence is exact at `Hᵐ_c(X; S.X₁)` for `n + 1 = m`. -/
lemma compactSupportCohomology_exact_coefficient₁ (hS : S.ShortExact) (n m : ℕ)
    (h : n + 1 = m := by lia) :
    Function.Exact (X.compactSupportCohomologyBockstein R k hS n m h)
      (X.compactSupportCohomologyCoefficientMap R k S.f m) := by
  simpa only [compactSupportCohomologyMapOfNatTrans_bockstein,
    compactSupportCohomologyMapOfNatTrans_coefficient] using
    compactSupportCohomologyMapOfNatTrans_exact
      (X.compactSupportCohomologyDiagramBockstein R k hS n m h)
      (X.compactSupportCohomologyDiagramCoefficientMap R k S.f m) fun K ↦ by
      rw [compactSupportCohomologyDiagramCoefficientMap_app,
        compactSupportCohomologyDiagramBockstein_app hS n m K h]
      exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
          ((TopPair.ofSubset (K : Set X)ᶜ).singularCohomology_exact_coefficient₁ R k hS n m h)

/-- The compact-support coefficient sequence is exact at `Hⁿ_c(X; S.X₂)`. -/
lemma compactSupportCohomology_exact_coefficient₂ (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (X.compactSupportCohomologyCoefficientMap R k S.f n)
      (X.compactSupportCohomologyCoefficientMap R k S.g n) := by
  rw [← compactSupportCohomologyMapOfNatTrans_coefficient,
    ← compactSupportCohomologyMapOfNatTrans_coefficient]
  refine compactSupportCohomologyMapOfNatTrans_exact _ _ fun K ↦ ?_
  rw [compactSupportCohomologyDiagramCoefficientMap_app,
    compactSupportCohomologyDiagramCoefficientMap_app]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((TopPair.ofSubset (K : Set X)ᶜ).singularCohomology_exact_coefficient₂ R k hS n)

/-- The compact-support coefficient sequence is exact at `Hⁿ_c(X; S.X₃)` for `n + 1 = m`. -/
lemma compactSupportCohomology_exact_coefficient₃ (hS : S.ShortExact) (n m : ℕ)
    (h : n + 1 = m := by lia) :
    Function.Exact (X.compactSupportCohomologyCoefficientMap R k S.g n)
      (X.compactSupportCohomologyBockstein R k hS n m h) := by
  simpa only [compactSupportCohomologyMapOfNatTrans_bockstein,
    compactSupportCohomologyMapOfNatTrans_coefficient] using
    compactSupportCohomologyMapOfNatTrans_exact
      (X.compactSupportCohomologyDiagramCoefficientMap R k S.g n)
      (X.compactSupportCohomologyDiagramBockstein R k hS n m h) fun K ↦ by
      rw [compactSupportCohomologyDiagramCoefficientMap_app,
        compactSupportCohomologyDiagramBockstein_app hS n m K h]
      exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
          ((TopPair.ofSubset (K : Set X)ᶜ).singularCohomology_exact_coefficient₃ R k hS n m h)

end TopCat
