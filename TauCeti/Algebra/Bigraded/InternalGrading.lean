/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bigraded.Basic
public import TauCeti.Algebra.Module.GradedModule.Internal
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# The Poincaré series of an internal bigrading

A finite-dimensional vector space `M` with an internal `ℤ × ℤ`-grading has only finitely many
nonzero homogeneous pieces, so the dimensions of its pieces form a `TauCeti.Bigraded.Series`. Its
total dimension is the dimension of `M`.

## Main definitions

* `TauCeti.InternalGrading.poincareSeries`: the Poincaré series of an internal bigrading of a
  finite-dimensional vector space.

## Main results

* `TauCeti.InternalGrading.coeff_poincareSeries`: the coefficient in bidegree `g` is the dimension
  of the bidegree-`g` piece.
* `TauCeti.InternalGrading.totalDim_poincareSeries`: the total dimension of the series is the
  dimension of the space.
-/

public section

namespace TauCeti.InternalGrading

variable {K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [Module.Finite K M]

/-- Only finitely many pieces of an internal grading of a finite-dimensional vector space have
nonzero dimension. -/
theorem finite_support_finrank_piece {ι : Type*} [DecidableEq ι] (G : InternalGrading K M ι) :
    (Function.support fun p => Module.finrank K (G.piece p)).Finite :=
  G.finite_piece_ne_bot.subset fun p hp hbot => by
    rw [Function.mem_support, hbot, finrank_bot] at hp
    exact hp rfl

/-- The Poincaré series of an internal bigrading of a finite-dimensional vector space: its
coefficient in bidegree `g` is the dimension of the bidegree-`g` piece. -/
noncomputable def poincareSeries (G : InternalGrading K M (ℤ × ℤ)) : Bigraded.Series :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite _ G.finite_support_finrank_piece

/-- Each coefficient of the Poincaré series is the dimension of the corresponding piece. -/
@[simp]
theorem coeff_poincareSeries (G : InternalGrading K M (ℤ × ℤ)) (g : ℤ × ℤ) :
    G.poincareSeries.coeff g = Module.finrank K (G.piece g) := by
  rw [poincareSeries, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]

/-- The total dimension of the Poincaré series is the dimension of the space. -/
@[simp]
theorem totalDim_poincareSeries (G : InternalGrading K M (ℤ × ℤ)) :
    Bigraded.totalDim G.poincareSeries = Module.finrank K M := by
  rw [Bigraded.totalDim_apply, ← finsum_finrank_eq_finrank_of_isInternal G.isInternal
    G.finite_piece_ne_bot, finsum_eq_sum_of_support_subset _ (s := G.poincareSeries.coeff.support)
    fun g hg => ?_]
  · simp only [Finsupp.sum, coeff_poincareSeries]
  · rwa [Finset.mem_coe, Finsupp.mem_support_iff, coeff_poincareSeries]

end TauCeti.InternalGrading
