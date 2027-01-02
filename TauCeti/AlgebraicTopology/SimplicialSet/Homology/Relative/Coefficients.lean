/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
public import TauCeti.CategoryTheory.Preadditive.FunctorCategory

/-!
# Coefficients of relative simplicial chains

For a pair of simplicial sets `P`, a short exact sequence of coefficients induces a short exact
sequence of relative chain complexes, and coefficients killed by `m` give chains and homology
killed by `m`.

## Main results

* `SSetPair.shortExact_chainComplexCoefficientShortComplex`: the coefficient sequence on the
  relative chains of a pair is short exact.
* `SSetPair.nsmul_id_chainComplex_eq_zero` and `SSetPair.nsmul_id_homology_eq_zero`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace SSetPair

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (P : SSetPair.{w})

/-- The sequence of relative chain complexes `C(P; S.X₁) ⟶ C(P; S.X₂) ⟶ C(P; S.X₃)` induced by a
short complex `S` of coefficients. -/
abbrev chainComplexCoefficientShortComplex (S : ShortComplex C) :
    ShortComplex (ChainComplex C ℕ) :=
  S.map (SSetPair.chainComplexFunctor C ⋙ (evaluation _ _).obj P)

/-- Coefficients killed by `m` give relative chains killed by `m`. -/
lemma nsmul_id_chainComplex_eq_zero {R : C} {m : ℕ} (hR : m • 𝟙 R = 0) :
    m • 𝟙 (P.chainComplex R) = 0 := by
  have h := congrArg ((SSetPair.chainComplexFunctor C ⋙ (evaluation _ _).obj P).map) hR
  rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h

/-- Coefficients killed by `m` give relative homology killed by `m`. -/
lemma nsmul_id_homology_eq_zero [CategoryWithHomology C] {R : C} {m : ℕ} (hR : m • 𝟙 R = 0)
    (n : ℕ) : m • 𝟙 (P.homology R n) = 0 := by
  have h := congrArg (HomologicalComplex.homologyFunctor C (.down ℕ) n).map
    (P.nsmul_id_chainComplex_eq_zero hR)
  rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h

end SSetPair

namespace SSetPair

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [AB4OfSize.{w} C]
  (P : SSetPair.{w})

/-- A short exact sequence of coefficients induces a short exact sequence of relative chain
complexes. -/
lemma shortExact_chainComplexCoefficientShortComplex {S : ShortComplex C} (hS : S.ShortExact) :
    (P.chainComplexCoefficientShortComplex S).ShortExact := by
  let F (X : SSet.{w}) := (SSet.chainComplexFunctor C).flip.obj X
  let i : S.map (F P.left) ⟶ S.map (F P.right) :=
    S.mapNatTrans ((SSet.chainComplexFunctor C).flip.map P.hom)
  let q : F P.right ⟶ SSetPair.chainComplexFunctor C ⋙ (evaluation _ _).obj P :=
    { app R := P.chainComplexπ R
      naturality _ _ φ := congr_app ((SSetPair.chainComplexFunctorπ C).naturality φ) P }
  let π : S.map (F P.right) ⟶ P.chainComplexCoefficientShortComplex S := S.mapNatTrans q
  have hA := hS.map_simplicialChains P.left
  have hX := hS.map_simplicialChains P.right
  have : Epi (S.map (F P.left)).g := hA.epi_g
  have hi : i.τ₃ = SSet.chainComplexMap P.hom S.X₃ := rfl
  have : Mono i.τ₃ := by
    rw [hi]
    infer_instance
  have w (R : C) : SSet.chainComplexMap P.hom R ≫ P.chainComplexπ R = 0 :=
    P.chainComplex_condition R
  exact hX.of_isColimit_cokernelCofork_of_components hA.exact i π (w S.X₁) (w S.X₂) (w S.X₃)
    (P.isColimitCokernelCoforkChainComplex S.X₁) (P.isColimitCokernelCoforkChainComplex S.X₂)
    (P.isColimitCokernelCoforkChainComplex S.X₃)

end SSetPair
