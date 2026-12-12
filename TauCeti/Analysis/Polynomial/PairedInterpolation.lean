/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.HermiteInterpolation

/-!
# Integrality from paired evaluations

On a Weierstrass curve, a polynomial function in normal form is `P(x) + y * Q(x)`.
Evaluating it at two points with the same `x` and with `y`-coordinates differing by a
unit recovers the values of both polynomials without dividing by the residue characteristic.
Enough such pairs with distinct `x`-reductions detect integrality of all the coefficients.

This is the interpolation argument of `New.CMLattice.norm_coeff_le_one_of_hasIntegralValues`
in [`Lib/CM/Integrality/IntegralSections.lean` of grh-lean][short-proof]. The coefficient
estimate uses `Polynomial.norm_coeff_le_of_norm_eval_hasseDeriv_mul_pow_le` with all
multiplicities one.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IntegralSections.lean
-/

public section

open scoped NNReal

namespace Polynomial

/-- Coefficients of `P` and `Q` are bounded by `B` exactly when the paired samples of
`P(x) + y * Q(x)` are bounded by `B`, provided there are more nodes than either degree.
All coordinates are in the closed unit ball, different `x`-nodes have unit differences,
and the two `y`-coordinates above each node have unit difference. -/
theorem forall_norm_coeff_le_iff_norm_paired_eval_le {K ι : Type*} [NormedField K]
    [IsUltrametricDist K] [Fintype ι] (P Q : K[X]) {x y z : ι → K}
    (hP : P.degree < Fintype.card ι) (hQ : Q.degree < Fintype.card ι)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hsep : Pairwise fun i j ↦ 1 ≤ ‖x i - x j‖) (hyz : ∀ i, ‖y i - z i‖ = 1)
    (B : ℝ≥0) :
    (∀ n, ‖P.coeff n‖ ≤ B ∧ ‖Q.coeff n‖ ≤ B) ↔
      ∀ i, ‖P.eval (x i) + y i * Q.eval (x i)‖ ≤ B ∧
        ‖P.eval (x i) + z i * Q.eval (x i)‖ ≤ B := by
  constructor
  · intro h i
    have hp := P.norm_eval_le_of_forall_norm_coeff_le (hx i) (fun n ↦ (h n).1)
    have hq := Q.norm_eval_le_of_forall_norm_coeff_le (hx i) (fun n ↦ (h n).2)
    have bound (u : K) (hu : ‖u‖ ≤ 1) : ‖P.eval (x i) + u * Q.eval (x i)‖ ≤ B :=
      (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le hp <|
        (norm_mul_le _ _).trans <| (mul_le_of_le_one_left (norm_nonneg _) hu).trans hq
    have hz : ‖z i‖ ≤ 1 := by
      rw [← sub_sub_cancel (y i) (z i), sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hy i) (by simpa only [norm_neg] using (hyz i).le))
    exact ⟨bound _ (hy i), bound _ hz⟩
  · intro h
    -- Subtracting the samples eliminates `P`; the unit factor does not increase the bound.
    have qBound (i : ι) : ‖Q.eval (x i)‖ ≤ B := by
      let a := P.eval (x i) + y i * Q.eval (x i)
      let b := P.eval (x i) + z i * Q.eval (x i)
      have hab : (y i - z i) * Q.eval (x i) = a - b := by dsimp [a, b]; ring
      calc
        ‖Q.eval (x i)‖ = ‖y i - z i‖ * ‖Q.eval (x i)‖ := by rw [hyz i, one_mul]
        _ = ‖a - b‖ := by rw [← norm_mul, hab]
        _ ≤ B := by
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le (h i).1 (by simpa only [norm_neg] using (h i).2))
    have pBound (i : ι) : ‖P.eval (x i)‖ ≤ B := by
      have he : P.eval (x i) = (P.eval (x i) + y i * Q.eval (x i)) + -(y i * Q.eval (x i)) := by
        ring
      rw [he]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i).1 ?_)
      rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hy i)).trans (qBound i)
    have coeffBound (p : K[X]) (hd : p.degree < Fintype.card ι) (hv : ∀ i, ‖p.eval (x i)‖ ≤ B)
        (n : ℕ) : ‖p.coeff n‖ ≤ B := by
      have hdeg : p.degree < ∑ _ : ι, (1 : ℕ) := by simpa using hd
      simpa using norm_coeff_le_of_norm_eval_hasseDeriv_mul_pow_le
        (m := fun _ ↦ 1) hdeg hx (by norm_num : (0 : ℝ) < 1) le_rfl hsep B.coe_nonneg
        (fun i k hk ↦ by simpa [Nat.lt_one_iff.mp hk, hasseDeriv_zero'] using hv i) n
    exact fun n ↦ ⟨coeffBound P hP pBound n, coeffBound Q hQ qBound n⟩

end Polynomial
