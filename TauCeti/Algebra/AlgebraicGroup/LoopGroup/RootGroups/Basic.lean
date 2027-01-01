/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.Preimage
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic

/-!
# Root groups in loop groups

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `k`,
with root groups `x_i : 𝔾ₐ → G` for a root datum `P`, and let `A` be a commutative `k`-algebra. The
loops `x_i(u tⁿ)` with `u ∈ A` form the root group of the affine root `α_i + n δ`. This file
describes how the loops `t^y` of the coweights `y` and the evaluation at `t = 0` act on the
points `x_i(a)` for a Laurent series, a Laurent polynomial, a power series or a polynomial `a`.

* Conjugation by `t^y` multiplies the parameter by `t^⟨α_i, y⟩`, so it sends the root group of
  `α_i + n δ` to that of `α_i + (n + ⟨α_i, y⟩) δ`.
* Evaluation at `t = 0` sends `x_i(f)` to `x_i(f(0))`. So `x_i(f)` lies in the preimage of a closed
  subgroup `B` in `G(A⟦t⟧)` or in `G(A[t])` exactly when `x_i(f(0))` lies in `B`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.loopPoint_mul_rootPoints_single_mul_inv`: the formula
  `t^y x_i(u tⁿ) t^(-y) = x_i(u t^(n + ⟨α_i, y⟩))` for formal loops.
* `TauCeti.SplitMaximalTorus.RootGroups.genericPoint_mul_rootPoints_C_mul_T_mul_inv`: the same
  formula for polynomial loops.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_positiveLoopPreimage_iff` and
  `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_positivePolynomialLoopPreimage_iff`: the
  points of the root groups in the preimage of a closed subgroup.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §§1–2.
-/

public section

open CategoryTheory WithConv TauCeti.Cocharacter TauCeti.HopfAlgebra
open scoped LaurentPolynomial LaurentSeries Polynomial PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u v w w'

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) {A : Type*} [CommRing A] [Algebra k A]

section Conjugation

variable (y : Y) (i : ι)

/-- The torus acts on the root group: `t^y x_i(a) = x_i(t^⟨α_i, y⟩ a) t^y` for a Laurent series
`a`. -/
theorem loopPoint_mul_rootPoints (a : A⸨X⸩) :
    loopPoint A (T.cocharacter P y) * D.rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (HahnSeries.single (P.toLinearMap (P.root i) y) 1 * a)) *
        loopPoint A (T.cocharacter P y) := by
  rw [loopPoint_def, pointsHom_cocharacter_mul_rootPoints, LaurentSeries.val_unitX_zpow]

/-- **Conjugation of a real root element by a coweight loop**, for formal loops:
`t^y x_i(u tⁿ) t^(-y) = x_i(u t^(n + ⟨α_i, y⟩))`. -/
theorem loopPoint_mul_rootPoints_single_mul_inv (n : ℤ) (u : A) :
    loopPoint A (T.cocharacter P y) * D.rootPoints i (.ofAdd (HahnSeries.single n u)) *
        (loopPoint A (T.cocharacter P y))⁻¹ =
      D.rootPoints i (.ofAdd (HahnSeries.single (n + P.toLinearMap (P.root i) y) u)) := by
  rw [loopPoint_mul_rootPoints, mul_inv_cancel_right, HahnSeries.single_mul_single, one_mul,
    add_comm]

/-- The torus acts on the root group: `t^y x_i(a) = x_i(t^⟨α_i, y⟩ a) t^y` for a Laurent polynomial
`a`. Here `t^y` is the generic point of the cocharacter of `y`. -/
theorem genericPoint_mul_rootPoints (a : A[T;T⁻¹]) :
    genericPoint A (T.cocharacter P y) * D.rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (LaurentPolynomial.T (P.toLinearMap (P.root i) y) * a)) *
        genericPoint A (T.cocharacter P y) := by
  rw [genericPoint_eq_pointsHom, pointsHom_cocharacter_mul_rootPoints,
    LaurentPolynomial.genericUnit_zpow_val]

/-- **Conjugation of a real root element by a coweight loop**, for polynomial loops:
`t^y x_i(u tⁿ) t^(-y) = x_i(u t^(n + ⟨α_i, y⟩))`. -/
theorem genericPoint_mul_rootPoints_C_mul_T_mul_inv (n : ℤ) (u : A) :
    genericPoint A (T.cocharacter P y) *
        D.rootPoints i (.ofAdd (LaurentPolynomial.C u * LaurentPolynomial.T n)) *
        (genericPoint A (T.cocharacter P y))⁻¹ =
      D.rootPoints i (.ofAdd (LaurentPolynomial.C u *
        LaurentPolynomial.T (n + P.toLinearMap (P.root i) y))) := by
  rw [genericPoint_mul_rootPoints, mul_inv_cancel_right, add_comm, LaurentPolynomial.T_add,
    mul_left_comm]

end Conjugation

section Evaluation

variable (i : ι)

/-- The value at `t = 0` of the positive loop `x_i(f)` is `x_i(f(0))`. -/
@[simp]
theorem positiveLoopEvalZero_rootPoints (f : A⟦X⟧) :
    positiveLoopEvalZero k H A (D.rootPoints i (.ofAdd f)) =
      D.rootPoints i (.ofAdd (PowerSeries.constantCoeff f)) := by
  refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
  rw [ofConv_positiveLoopEvalZero_apply, ← PowerSeries.constantCoeffAlgHom_apply (A := k),
    ← PowerSeries.constantCoeffAlgHom_apply (A := k), ← mapValue_rootPoints, AlgHom.mapValue_apply,
    ofConv_toConv, AlgHom.comp_apply]

/-- The constant loop at `x_i(a)` is `x_i` of the constant power series `a`. -/
@[simp]
theorem constantPositiveLoop_rootPoints (a : A) :
    constantPositiveLoop k H A (D.rootPoints i (.ofAdd a)) =
      D.rootPoints i (.ofAdd (PowerSeries.C a)) := by
  refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
  rw [ofConv_constantPositiveLoop_apply, ← PowerSeries.algebraMap_eq,
    ← IsScalarTower.coe_toAlgHom' k, ← mapValue_rootPoints, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_apply]

/-- The value at `0` of the point `x_i(f)` with values in polynomials is `x_i(f(0))`. -/
@[simp]
theorem evalZeroPoint_rootPoints (f : A[X]) :
    evalZeroPoint A (D.rootPoints i (.ofAdd f)) = D.rootPoints i (.ofAdd (f.coeff 0)) := by
  rw [evalZeroPoint_def, mapValue_rootPoints, AlgHom.restrictScalars_apply,
    Polynomial.coeff_zero_eq_aeval_zero]

/-- The constant point with values in polynomials at `x_i(a)` is `x_i` of the constant polynomial
`a`. -/
@[simp]
theorem constPolyPoint_rootPoints (a : A) :
    constPolyPoint A (D.rootPoints i (.ofAdd a)) = D.rootPoints i (.ofAdd (Polynomial.C a)) := by
  rw [constPolyPoint_def, mapValue_rootPoints, IsScalarTower.coe_toAlgHom',
    Polynomial.algebraMap_eq]

variable (B : HopfIdeal k H)

/-- For a power series `f`, the positive loop `x_i(f)` lies in the preimage of `B` exactly when
`x_i(f(0))` lies in `B`. -/
theorem rootPoints_mem_positiveLoopPreimage_iff (f : A⟦X⟧) :
    D.rootPoints i (.ofAdd f) ∈ positiveLoopPreimage H B A ↔
      D.rootPoints i (.ofAdd (PowerSeries.constantCoeff f)) ∈
        CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k A) := by
  rw [mem_positiveLoopPreimage, positiveLoopEvalZero_rootPoints]

/-- For a polynomial `f`, the positive polynomial loop `x_i(f)` lies in the preimage of `B` exactly
when `x_i(f(0))` lies in `B`. -/
theorem rootPoints_mem_positivePolynomialLoopPreimage_iff (R : CommAlgCat.{w'} k) (f : R[X]) :
    dsimp% D.rootPoints i (.ofAdd f) ∈ positivePolynomialLoopPreimage H B R ↔
      D.rootPoints i (.ofAdd (f.coeff 0)) ∈ CommHopfAlgCat.quotientPointsSubgroup H B R := by
  rw [← evalZeroPoint_rootPoints, ← positivePolynomialLoopEvalZero_app_hom]
  -- The positive polynomial loops over `R` are by definition the group `WithConv (H →ₐ[k] R[X])`,
  -- where `x_i(f)` lives. Rewriting does not unfold this.
  exact mem_positivePolynomialLoopPreimage_iff H B R _

end Evaluation

end TauCeti.SplitMaximalTorus.RootGroups
