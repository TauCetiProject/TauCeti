/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Tutte
public import TauCeti.Combinatorics.Matroid.Graphic
public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Basic
import TauCeti.Combinatorics.Matroid.Rank.ENat

/-!
# The chromatic polynomial as a Tutte evaluation

For a finite simple graph `G` with `n` vertices, `c` connected components and cycle matroid `M`,
`Matroid.IsGraphicMatroid.chromaticPolynomial_eq_characteristicPolynomial` gives
`P_G(q) = q^c χ_M(q)`. Each isolated vertex contributes a factor of `q` even though it
contributes no element to the matroid. Specializing the Tutte polynomial then gives
`P_G(q) = (-1)^(n - c) q^c T_M(1 - q, 0)`.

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

variable {V : Type*} [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {M : Matroid (Sym2 V)}

/-- The chromatic polynomial of a finite graph with `c` connected components is `X^c` times
its cycle matroid's characteristic polynomial. -/
theorem chromaticPolynomial_eq_characteristicPolynomial (hM : M.IsGraphicMatroid G) :
    G.chromaticPolynomial = X ^ numComponents G.edgeSet * M.characteristicPolynomial := by
  rw [chromaticPolynomial_def, characteristicPolynomial_eq_sum, mul_sum]
  have hE := hM.toNat_eRk_add_numComponents hM.ground_eq.subset
  rw [M.eRk_ground, hM.ground_eq] at hE
  -- Compare the two Whitney expansions on the same edge set.
  symm
  refine sum_congr (congrArg powerset (coe_injective ?_)) ?_
  · rw [coe_edgeFinset, Set.Finite.coe_toFinset, hM.ground_eq]
  intro A hA
  simp only [mem_powerset, ← coe_subset, coe_edgeFinset] at hA
  have hr := hM.toNat_eRk_add_numComponents hA
  have hrank := M.toNat_eRk_le_toNat_eRank A
  rw [mul_left_comm, ← pow_add]
  congr 2
  omega

/-- If `M` is the cycle matroid of a finite simple graph `G` with `n` vertices and `c` connected
components, then `P_G(X) = (-1)^(n - c) X^c T_M(1 - X, 0)`. -/
theorem chromaticPolynomial_eq_tuttePolynomial (hM : M.IsGraphicMatroid G) :
    G.chromaticPolynomial =
      (-1) ^ (Nat.card V - numComponents G.edgeSet) *
        X ^ numComponents G.edgeSet *
          MvPolynomial.aeval ![1 - X, 0] M.tuttePolynomial := by
  have hE := hM.toNat_eRk_add_numComponents hM.ground_eq.subset
  rw [M.eRk_ground, hM.ground_eq] at hE
  rw [hM.chromaticPolynomial_eq_characteristicPolynomial,
    characteristicPolynomial_eq_tuttePolynomial, Nat.eq_sub_of_add_eq hE, mul_left_comm, mul_assoc]

end Matroid.IsGraphicMatroid
