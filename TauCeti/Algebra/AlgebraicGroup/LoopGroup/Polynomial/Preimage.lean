/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Preimage

/-!
# Closed subgroups pulled back to positive polynomial loops

Evaluation at zero pulls back the points of a closed subgroup to a subgroup of positive
polynomial loops. Expansion into power series detects membership in this preimage.
-/

public section

open CategoryTheory WithConv

universe u v w

namespace TauCeti.HopfAlgebra

variable {k : Type u} [CommRing k] (H : _root_.CommHopfAlgCat.{v} k) (J : HopfIdeal k H)

/-- Polynomial and formal evaluation at zero agree on positive polynomial loops. -/
@[simp]
theorem positiveLoopEvalZero_positivePolynomialLoopToPositiveLoop (R : CommAlgCat.{w} k)
    (a : (positivePolynomialLoopGroup k H).obj R) :
    dsimp% positiveLoopEvalZero k H R ((positivePolynomialLoopToPositiveLoop k H).app R a) =
      (positivePolynomialLoopEvalZero k H).app R a := by
  have hcoeff (p : WithConv (H →ₐ[k] Polynomial R)) :
      positiveLoopEvalZero k H R
        (AlgHom.mapValue ((Polynomial.coeToPowerSeries.algHom R).restrictScalars k) p) =
      Cocharacter.evalZeroPoint R p := by
    ext h
    simp only [ofConv_positiveLoopEvalZero_apply, Cocharacter.evalZeroPoint_apply,
      AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, PowerSeries.map_id,
      id_eq, Polynomial.constantCoeff_coe,
      Polynomial.coeff_zero_eq_aeval_zero]
  have hformal := DFunLike.congr_fun (positivePolynomialLoopToPositiveLoop_app_hom k H R) a
  have hpoly := DFunLike.congr_fun (positivePolynomialLoopEvalZero_app_hom k H R) a
  exact (congrArg (positiveLoopEvalZero k H R) hformal).trans ((hcoeff a).trans hpoly.symm)

/-- The subgroup of positive polynomial loops whose evaluation at zero belongs to `B(R)`. -/
noncomputable def positivePolynomialLoopPreimage (R : CommAlgCat.{w} k) :
    Subgroup ((positivePolynomialLoopGroup k H).obj R) :=
  (CommHopfAlgCat.quotientPointsSubgroup H J R).comap
    ((positivePolynomialLoopEvalZero k H).app R).hom

/-- Membership in the preimage subgroup is tested by evaluation at zero. -/
theorem mem_positivePolynomialLoopPreimage_iff (R : CommAlgCat.{w} k)
    (a : (positivePolynomialLoopGroup k H).obj R) :
    a ∈ positivePolynomialLoopPreimage H J R ↔
      (positivePolynomialLoopEvalZero k H).app R a ∈
        CommHopfAlgCat.quotientPointsSubgroup H J R :=
  Iff.rfl

/-- Formal expansion of a positive polynomial loop detects membership in the preimage subgroup. -/
@[simp]
theorem positivePolynomialLoopToPositiveLoop_mem_preimage (R : CommAlgCat.{w} k)
    (a : (positivePolynomialLoopGroup k H).obj R) :
    dsimp% (positivePolynomialLoopToPositiveLoop k H).app R a ∈ positiveLoopPreimage H J R ↔
      a ∈ positivePolynomialLoopPreimage H J R := by
  refine (mem_positiveLoopPreimage (H := H) (I := J) (R := R)).trans ?_
  exact (congrArg (· ∈ CommHopfAlgCat.quotientPointsSubgroup H J R)
    (positiveLoopEvalZero_positivePolynomialLoopToPositiveLoop H R a)).to_iff

end TauCeti.HopfAlgebra
