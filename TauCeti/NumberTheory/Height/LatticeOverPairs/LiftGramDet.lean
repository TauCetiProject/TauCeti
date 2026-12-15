/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.NumberTheory.Height.LatticeOverPairs.Basic

/-!
# Gram determinants of twisted lifts

The Gram determinant of the image of an orthonormal basis under a lift measures the
squared volume of that lift. For any common basis, the Gram determinants of two lifts
have the same change-of-basis factor. Their ratio therefore compares the lifts without
requiring an orthonormal basis adapted to the arithmetic of the lattice. To use the
arbitrary-basis formulas, rewrite `liftGramDet` via `liftGramDet_eq_normDet_sq` and apply
`LinearMap.det_gram_comp_eq_normDet_sq_mul` or `LinearMap.det_gram_comp_div_det_gram_comp`
from `TauCeti.Analysis.InnerProductSpace.Gram.NormDet`, using the basis's cardinality and,
for the ratio, its linear independence.

The normalization, nonvanishing criterion, and adjoint formula follow
`New.TwistedLattice.volume`, `New.TwistedLattice.volume_ne_zero`, and
`New.TwistedLattice.volume_eq_det_adjoint_comp`, respectively. The common-basis comparison
follows the Gram factorization in `New.TwistedLattice.covolume_add_index_nonneg`. These are in
`grh/src/New/Reduction/Lattices/TwistedLattice.lean` of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

open scoped ComplexOrder

namespace TauCeti.TwistedLattice

variable {T C V : Type*} [One T] [Fintype C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
  (L : TwistedLattice S C V)

/-- The determinant of the Gram matrix of a lift on an orthonormal basis of the source. -/
noncomputable def liftGramDet (t : T) : ℂ :=
  (Matrix.gram ℂ (L.lift t ∘ stdOrthonormalBasis ℂ V)).det

/-- A lifted Gram determinant is the square of the norm determinant of the lift. -/
theorem liftGramDet_eq_normDet_sq (t : T) :
    L.liftGramDet t = ↑((L.lift t).normDet ^ 2) :=
  ((L.lift t).normDet_sq_eq_det_gram (stdOrthonormalBasis ℂ V)).symm

/-- Any orthonormal basis computes the same lifted Gram determinant. -/
theorem liftGramDet_eq_det_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : T) (b : OrthonormalBasis ι ℂ V) :
    L.liftGramDet t = (Matrix.gram ℂ (L.lift t ∘ b)).det :=
  (L.liftGramDet_eq_normDet_sq t).trans ((L.lift t).normDet_sq_eq_det_gram b)

/-- The lifted Gram determinant is nonnegative. -/
theorem liftGramDet_nonneg (t : T) : 0 ≤ L.liftGramDet t := by
  rw [L.liftGramDet_eq_normDet_sq]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- The lifted Gram determinant vanishes exactly for a noninjective lift. -/
@[simp] theorem liftGramDet_eq_zero_iff (t : T) :
    L.liftGramDet t = 0 ↔ ¬ Function.Injective (L.lift t) := by
  rw [L.liftGramDet_eq_normDet_sq, Complex.ofReal_eq_zero, pow_eq_zero_iff two_ne_zero]
  exact (L.lift t).normDet_eq_zero_iff_ker_ne_bot.trans LinearMap.ker_eq_bot.not

/-- The lifted Gram determinant is nonzero exactly for an injective lift. -/
theorem liftGramDet_ne_zero_iff (t : T) :
    L.liftGramDet t ≠ 0 ↔ Function.Injective (L.lift t) :=
  (L.liftGramDet_eq_zero_iff t).not.trans not_not

/-- The lifted Gram determinant is positive exactly for an injective lift. -/
@[simp] theorem liftGramDet_pos_iff (t : T) :
    0 < L.liftGramDet t ↔ Function.Injective (L.lift t) :=
  (L.liftGramDet_nonneg t).lt_iff_ne'.trans (L.liftGramDet_ne_zero_iff t)

/-- For a complete target, the lifted Gram determinant is the determinant of the continuous
adjoint composed with the lift. -/
theorem liftGramDet_eq_det_continuous_adjoint_comp (t : T) [CompleteSpace (S t)] :
    haveI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    let f := (L.lift t).toContinuousLinearMap
    L.liftGramDet t = (f.adjoint ∘L f).det :=
  (L.liftGramDet_eq_normDet_sq t).trans (L.lift t).toContinuousLinearMap.normDet_sq

/-- When the target of the lift is finite-dimensional, the lifted Gram determinant is the
ordinary determinant of the adjoint composed with the lift. -/
theorem liftGramDet_eq_det_adjoint_comp (t : T) [FiniteDimensional ℂ (S t)] :
    L.liftGramDet t = ((L.lift t).adjoint ∘ₗ L.lift t).det :=
  (L.liftGramDet_eq_normDet_sq t).trans (L.lift t).normDet_sq

end TauCeti.TwistedLattice
