/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Graphic
public import TauCeti.Combinatorics.Matroid.TuttePolynomial
public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic
import TauCeti.Combinatorics.Matroid.Rank.ENat

/-!
# The chromatic polynomial as a Tutte evaluation

For a finite simple graph `G` with `n` vertices, `c` connected components and cycle matroid `M`,
`Matroid.IsGraphicMatroid.chromaticPolynomial_eq_tuttePolynomial` gives
`P_G(q) = (-1)^(n - c) q^c T_M(1 - q, 0)`. Each isolated vertex contributes a factor of `q`
even though it contributes no element to the matroid.

Together with `SimpleGraph.eval_chromaticPolynomial`, this gives the number of proper
colourings with any natural number of colours from a single Tutte evaluation.

## References

* W. T. Tutte, *A contribution to the theory of chromatic polynomials*, Canad. J. Math. 6
  (1954), 80–91.
* J. A. Ellis-Monaghan and C. Merino, *Graph polynomials and their applications I: the Tutte
  polynomial*, arXiv:0803.3079v2, Theorem 12.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, arXiv:1409.2562v2,
  §7.7.2.
-/

public section

open Finset Polynomial SimpleGraph

namespace Matroid.IsGraphicMatroid

/-- If `M` is the cycle matroid of a finite simple graph `G` with `n` vertices and `c` connected
components, then `P_G(X) = (-1)^(n - c) X^c T_M(1 - X, 0)`. -/
theorem chromaticPolynomial_eq_tuttePolynomial
    {V : Type*} [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : Matroid (Sym2 V)} (hM : M.IsGraphicMatroid G) :
    G.chromaticPolynomial =
      (-1) ^ (Nat.card V - numComponents G.edgeSet) *
        X ^ numComponents G.edgeSet *
          MvPolynomial.aeval ![1 - X, 0] M.tuttePolynomial := by
  -- Match the generic integer algebra in the evaluation formula with the one on ℤ[X].
  have heval := M.aeval_tuttePolynomial ![1 - (X : ℤ[X]), 0]
  rw [Subsingleton.elim (Ring.toIntAlgebra ℤ[X]) inferInstance] at heval
  rw [chromaticPolynomial_def, heval, mul_sum]
  have hE := hM.toNat_eRk_add_numComponents hM.ground_eq.subset
  rw [M.eRk_ground, hM.ground_eq] at hE
  -- Compare the scaled Tutte summand with Whitney's summand on the same edge set.
  symm
  refine sum_congr (congrArg powerset (coe_injective ?_)) ?_
  · rw [coe_edgeFinset, Set.Finite.coe_toFinset, hM.ground_eq]
  intro A hA
  simp only [mem_powerset, ← coe_subset, coe_edgeFinset] at hA
  have hr := hM.toNat_eRk_add_numComponents hA
  have hcard := M.toNat_eRk_le_card A
  have hrank := M.toNat_eRk_le_toNat_eRank A
  -- Group the three signs and the two powers of X separately.
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_sub_cancel_left, zero_sub]
  rw [neg_pow (X : ℤ[X]), mul_right_comm _ _ ((-1 : ℤ[X]) ^ _), mul_mul_mul_comm]
  simp only [← pow_add]
  -- The sign exponent is |A| + 2(r(E) - r(A)), and the degree is c(E) + r(E) - r(A) = c(A).
  refine congrArg₂ (· * ·) (neg_one_pow_congr ?_) (congrArg (X ^ ·) ?_)
  · simp only [Nat.even_iff]
    omega
  · omega

end Matroid.IsGraphicMatroid
