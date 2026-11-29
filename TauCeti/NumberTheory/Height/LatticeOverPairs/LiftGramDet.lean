/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.NumberTheory.Height.LatticeOverPairs.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.NormDet

/-!
# Gram determinants of twisted lifts

The Gram determinant of the image of an orthonormal basis under a lift measures the
squared volume of that lift. For any common basis, the Gram determinants of two lifts
have the same change-of-basis factor. Their ratio therefore compares the lifts without
requiring an orthonormal basis adapted to the arithmetic of the lattice.

The normalization is that of `New.TwistedLattice.volume` in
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

/-- On an arbitrary basis, the lifted determinant includes the source Gram determinant. -/
theorem det_gram_lift_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : T) (b : Module.Basis ι ℂ V) :
    (Matrix.gram ℂ (L.lift t ∘ b)).det = L.liftGramDet t * (Matrix.gram ℂ b).det := by
  rw [L.liftGramDet_eq_normDet_sq]
  simpa only [RCLike.ofReal_eq_complex_ofReal] using
    (L.lift t).det_gram_comp_basis_eq_normDet_sq_mul b

/-- Comparing two lifts on the same basis cancels the source Gram determinant. -/
theorem det_gram_lift_basis_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t u : T) (b : Module.Basis ι ℂ V) :
    (Matrix.gram ℂ (L.lift t ∘ b)).det / (Matrix.gram ℂ (L.lift u ∘ b)).det =
      L.liftGramDet t / L.liftGramDet u := by
  simp only [L.liftGramDet_eq_normDet_sq]
  simpa only [RCLike.ofReal_eq_complex_ofReal] using
    (L.lift t).det_gram_comp_basis_div_det_gram_comp_basis (L.lift u) b

/-- The lifted Gram determinant is nonnegative. -/
theorem liftGramDet_nonneg (t : T) : 0 ≤ L.liftGramDet t := by
  rw [L.liftGramDet_eq_normDet_sq]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- The lifted Gram determinant is positive exactly for an injective lift. -/
theorem liftGramDet_pos_iff (t : T) : 0 < L.liftGramDet t ↔ Function.Injective (L.lift t) := by
  rw [L.liftGramDet_eq_normDet_sq, Complex.zero_lt_real, sq_pos_iff]
  exact (L.lift t).normDet_ne_zero_tfae.out 1 5

/-- When the target of the lift is finite-dimensional, the lifted Gram determinant is the
ordinary determinant of the adjoint composed with the lift. -/
theorem liftGramDet_eq_det_adjoint_comp (t : T) [FiniteDimensional ℂ (S t)] :
    L.liftGramDet t = ((L.lift t).adjoint ∘ₗ L.lift t).det :=
  (L.liftGramDet_eq_normDet_sq t).trans (L.lift t).normDet_sq

end TauCeti.TwistedLattice
