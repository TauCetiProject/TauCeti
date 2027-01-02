/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Conic.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import TauCeti.FieldTheory.FunctionField.Consequences.PlaneModel
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# The invariants of the function field of a conic

Let `K'` be the function field of the conic `x² = a y² + b` over a field `K`
(`TauCeti.IsConicFunctionField`). It has genus zero, without any assumption on the characteristic or
on `a` and `b`. If `2`, `a` and `b` are nonzero in `K`, the conic is smooth. In this case `K'` is a
quadratic extension of `K(y)` and its field of constants is `K`. The conic need not have a rational
point.

## Main results

* `TauCeti.IsConicFunctionField.genus_eq_zero`: the function field of a conic has genus zero.
* `TauCeti.finrank_adjoin_le_two_of_sq_eq`, `TauCeti.finrank_adjoin_eq_two_of_sq_eq`: the degree
  over `K(y)` is at most two, and it is two if the conic is smooth.
* `TauCeti.mem_riemannRochSpace_poles_of_sq_eq`: the poles of `x` are bounded by those of `y`.
* `TauCeti.IsConicFunctionField.isIntegrallyClosedIn`: the field of constants for a smooth conic.
* `TauCeti.IsConicFunctionField.not_isSquare`: in characteristic different from two and for `b ≠ 0`,
  a non-square `a` remains a non-square in the function field of `x² = a y² + b`.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), §45.
-/

public section

open IntermediateField Polynomial

namespace TauCeti

open AlgebraicGeometry

variable {K : Type*} [Field K]

/-- The equation of a smooth conic, as the equation of a hyperelliptic function field: the data to
which the results on `y² = f(x)` with `f` squarefree apply. -/
private theorem squarefree_and_sq_eq [NeZero (2 : K)] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {K' : Type*} [Field K'] [Algebra K K'] [Algebra (RatFunc K) K'] [IsScalarTower K (RatFunc K) K']
    {x : K'} (hxy : x ^ 2 = algebraMap K K' a * algebraMap (RatFunc K) K' RatFunc.X ^ 2 +
      algebraMap K K' b) :
    Squarefree (C a * X ^ 2 + C b : K[X]) ∧ (C a * X ^ 2 + C b : K[X]).natDegree = 2 ∧
      x ^ 2 = algebraMap (RatFunc K) K' (algebraMap K[X] (RatFunc K) (C a * X ^ 2 + C b)) := by
  refine ⟨?_, by compute_degree!, by
    rw [hxy, algebraMap_algebraMap_eq_aeval_algebraMap_X]; simp⟩
  simpa using ((separable_quadratic_iff_discrim_ne_zero (b := 0) (c := b) ha).2
    (by simp [discrim, ha, hb, show (4 : K) = 2 * 2 by norm_num, two_ne_zero])).squarefree

/-- The function field of a smooth conic `x² = a y² + b` is a quadratic extension of `K(y)`. -/
theorem finrank_adjoin_eq_two_of_sq_eq [NeZero (2 : K)] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {K' : Type*} [Field K'] [Algebra K K'] {x y : K'}
    (hxy : x ^ 2 = algebraMap K K' a * y ^ 2 + algebraMap K K' b) (hy : Transcendental K y)
    (hgen : adjoin K {x, y} = ⊤) : Module.finrank K⟮y⟯ K' = 2 := by
  let := ratFuncAlgebraOfTranscendental hy
  have := isScalarTower_ratFuncAlgebraOfTranscendental hy
  have hX := algebraMap_ratFuncAlgebraOfTranscendental_X hy
  obtain ⟨hsq, hdeg, hrel⟩ := squarefree_and_sq_eq (K' := K') ha hb (by rwa [hX])
  rw [← hX, finrank_adjoin_algebraMap_X, finrank_ratFunc_eq_two_of_sq_eq hsq (by omega)
    (adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hy hgen) hrel]

/-- **The function field of a smooth conic has exact constant field.** -/
theorem IsConicFunctionField.isIntegrallyClosedIn [NeZero (2 : K)] {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) {K' : Type*} [Field K'] [Algebra K K'] (h : IsConicFunctionField a b K') :
    IsIntegrallyClosedIn K K' := by
  obtain ⟨x, y, hxy, hy, hgen⟩ := isConicFunctionField_iff.1 h
  let := ratFuncAlgebraOfTranscendental hy
  have := isScalarTower_ratFuncAlgebraOfTranscendental hy
  obtain ⟨hsq, hdeg, hrel⟩ := squarefree_and_sq_eq (K' := K') ha hb
    (by rwa [algebraMap_ratFuncAlgebraOfTranscendental_X hy])
  exact isIntegrallyClosedIn_of_sq_eq two_ne_zero hsq (by omega)
    (adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hy hgen) hrel

/-- The function `x` with `x² = a y² + b` has poles at most at the poles of `y`, counted with
multiplicity. -/
theorem mem_riemannRochSpace_poles_of_sq_eq {a b : K} {K' : Type*} [Field K'] [Algebra K K']
    (hK' : IsFunctionField K K') {x : K'} {y : K'ˣ}
    (hxy : x ^ 2 = algebraMap K K' a * y ^ 2 + algebraMap K K' b) :
    x ∈ riemannRochSpace (Divisor.poles hK' y) := by
  refine mem_riemannRochSpace_of_pow_mem (n := 2) (D := (2 : ℤ) • Divisor.poles hK' y)
    (fun P ↦ ?_) ?_
  · rw [WeilDivisor.coeff_zsmul]
    push_cast
    linarith
  · rw [show x ^ 2 = a • (y : K') ^ 2 + b • (1 : K') ^ 2 by
      rw [hxy, one_pow, Algebra.smul_def, Algebra.smul_def, mul_one]]
    exact add_mem
      (Submodule.smul_mem _ _ (pow_mem_riemannRochSpace_zsmul (mem_riemannRochSpace_poles hK' y) 2))
      (Submodule.smul_mem _ _ (pow_mem_riemannRochSpace_zsmul
        (one_mem_riemannRochSpace_iff.2 (Divisor.poles_nonneg hK' _)) 2))

/-- The function field of a conic has degree at most two over `K(y)`. -/
theorem finrank_adjoin_le_two_of_sq_eq {a b : K} {K' : Type*} [Field K'] [Algebra K K'] {x y : K'}
    (hxy : x ^ 2 = algebraMap K K' a * y ^ 2 + algebraMap K K' b) (hgen : adjoin K {x, y} = ⊤) :
    Module.finrank K⟮y⟯ K' ≤ 2 := by
  have htop : K⟮y⟯⟮x⟯ = ⊤ := by
    refine top_le_iff.1 ((adjoin_eq_top_of_adjoin_eq_top K (E := K⟮y⟯) hgen).ge.trans
      (adjoin_le_iff.2 (Set.pair_subset (mem_adjoin_simple_self _ x) ?_)))
    exact IntermediateField.algebraMap_mem _ (AdjoinSimple.gen K y)
  let c : K⟮y⟯ := algebraMap K K⟮y⟯ a * AdjoinSimple.gen K y ^ 2 + algebraMap K K⟮y⟯ b
  exact IntermediateField.finrank_le_of_adjoin_simple_eq_top_of_pow_mem htop two_ne_zero
    ⟨c, by simp [c, hxy]⟩

/-- **The function field of a conic has genus zero**, in every characteristic and also if the conic
is degenerate. The poles of `x` are bounded by those of `y`, and the degree over `K(y)` is at most
two, so this is a case of `TauCeti.genus_le_finrank_sub_one_mul_finrank_sub_two_div_two`. -/
theorem IsConicFunctionField.genus_eq_zero {a b : K} {K' : Type*} [Field K'] [Algebra K K']
    (h : IsConicFunctionField a b K') : genus K K' = 0 := by
  have hK' := h.isFunctionField
  obtain ⟨x, y, hxy, hy, hgen⟩ := isConicFunctionField_iff.1 h
  lift y to K'ˣ using isUnit_iff_ne_zero.2 hy.ne_zero
  have hle := genus_le_finrank_sub_one_mul_finrank_sub_two_div_two hK'
    (mem_riemannRochSpace_poles_of_sq_eq hK' hxy) (by rwa [Set.pair_comm])
  rw [Nat.sub_eq_zero_of_le (finrank_adjoin_le_two_of_sq_eq hxy hgen), mul_zero,
    Nat.zero_div] at hle
  exact Nat.le_zero.1 hle

/-- **A non-square remains a non-square in the function field of a conic**: in characteristic
different from two and for `b ≠ 0`, if `a` is not a square in `K`, it is not a square in the
function field of `x² = a y² + b`. Indeed `K` is algebraically closed in that function field. -/
theorem IsConicFunctionField.not_isSquare [NeZero (2 : K)] {a b : K} (ha : ¬IsSquare a)
    (hb : b ≠ 0) {K' : Type*} [Field K'] [Algebra K K'] (h : IsConicFunctionField a b K') :
    ¬IsSquare (algebraMap K K' a) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha .zero
  have := h.isIntegrallyClosedIn ha0 hb
  rwa [IsIntegrallyClosedIn.isSquare_algebraMap_iff]

end TauCeti
