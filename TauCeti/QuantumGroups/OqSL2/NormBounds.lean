/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.Star
public import TauCeti.QuantumGroups.OqSL2.Basis
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-!
# Uniform C*-representation bounds for the compact quantum coordinate algebra

For a real nonzero parameter, every star algebra homomorphism from `OqSL2 q` into a
C*-algebra sends the four matrix generators to contractions. Consequently every ordered
monomial is a contraction, and the norm of the image of any element is bounded by the sum
of the absolute values of its monomial coefficients.

The bound depends only on the element, independently of the target algebra and the
homomorphism. In particular, it supplies the finiteness estimate needed to take the supremum
of representation norms in the universal C*-completion of the compact real form. No
restriction on the size of the real nonzero parameter is needed for this estimate.

## References

* T. Timmermann, *An Invitation to Quantum Groups and Duality*, §6.2, for the
  universal C*-presentation of `SU_q(2)` by a unitary fundamental matrix.
-/

public section

open TauCeti TauCeti.OqSL2

namespace StarAlgHom

variable {q : ℂ} [Fact (IsSelfAdjoint q)] [Fact (q ≠ 0)]
  {B : Type*} [CStarAlgebra B]

/-- Every matrix generator of the compact real form is a contraction in every
C*-representation. -/
theorem norm_oqSL2_generator_le_one (φ : OqSL2 q →⋆ₐ[ℂ] B) (g : Generator) :
    ‖φ (generator q g)‖ ≤ 1 := by
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  let ψ : Matrix (Fin 2) (Fin 2) (OqSL2 q) →⋆* Matrix (Fin 2) (Fin 2) B :=
    { φ.toRingHom.mapMatrix.toMonoidHom with
      map_star' := fun M => by ext i j; exact map_star φ (M j i) }
  let u : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.ofMatrixStarAlgEquiv
    ((fundamentalMatrix q).map φ)
  have hu : u ∈ unitary (CStarMatrix (Fin 2) (Fin 2) B) := by
    apply Unitary.map_mem CStarMatrix.ofMatrixStarAlgEquiv
    exact Unitary.map_mem ψ (fundamentalMatrix_mem_unitary q)
  have h (i j : Fin 2) : ‖u i j‖ ≤ 1 :=
    CStarMatrix.norm_entry_le_norm.trans (CStarRing.norm_le_one_of_mem_unitary hu)
  cases g
  · simpa [u, ← CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv, fundamentalMatrix_def,
      a, b, c, d] using h 0 0
  · simpa [u, ← CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv, fundamentalMatrix_def,
      a, b, c, d] using h 0 1
  · simpa [u, ← CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv, fundamentalMatrix_def,
      a, b, c, d] using h 1 0
  · simpa [u, ← CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv, fundamentalMatrix_def,
      a, b, c, d] using h 1 1

/-- Every ordered monomial of the compact real form is a contraction in every
C*-representation. -/
theorem norm_oqSL2_monomial_le_one (φ : OqSL2 q →⋆ₐ[ℂ] B) (x : ℤ × ℕ × ℕ) :
    ‖φ (monomial q x)‖ ≤ 1 := by
  nontriviality B
  have h (g : Generator) (n : ℕ) : ‖φ (generator q g) ^ n‖ ≤ 1 :=
    (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _)
      (norm_oqSL2_generator_le_one φ g))
  simp only [monomial_def, map_mul, map_pow]
  simpa only [one_mul] using norm_mul_le_of_le
    (norm_mul_le_of_le (norm_mul_le_of_le (h .a _) (h .d _)) (h .b _)) (h .c _)

/-- The coefficient sum in the ordered monomial basis bounds every C*-representation
of the compact real form. In particular the set of representation norms of any fixed
algebra element has a finite bound independent of the representation and its target. -/
theorem norm_oqSL2_apply_le_sum_norm_coeff (φ : OqSL2 q →⋆ₐ[ℂ] B) (x : OqSL2 q) :
    ‖φ x‖ ≤ ((monomialBasis q).repr x).sum (fun _ r => ‖r‖) := by
  classical
  conv_lhs => rw [← (monomialBasis q).linearCombination_repr x,
    Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finsupp.sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, monomialBasis_apply]
  exact (mul_le_mul_of_nonneg_left (norm_oqSL2_monomial_le_one φ i)
    (norm_nonneg _)).trans_eq (mul_one _)

end StarAlgHom
