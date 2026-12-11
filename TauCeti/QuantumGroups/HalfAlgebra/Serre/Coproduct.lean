/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Grading
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Augmentation
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Primitive

/-!
# The braided coproduct of the Serre half algebra

The quantum Serre polynomial evaluated at the sum of the two braided tensor inclusions splits
into its two pure terms. This is the primitivity identity for the Serre relations in the free
algebra. In the Serre quotient both pure terms vanish, so the diagonal assignment on generators
defines a coassociative graded algebra map to the braided tensor square, with the augmentation
as its counit. The construction takes a bicharacter on multidegrees whose values on pairs of
simple degrees are the Cartan braiding scalars.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), Lemma 4.23(ii).
-/

public section

noncomputable section

namespace TauCeti

open BraidedTensorProduct

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
variable (D : CartanDatum I X Y) (q : K)

namespace QuantizedEnvelopingAlgebra

/-- In a braided tensor square with the Cartan braiding on generator degrees, a quantum Serre
polynomial in the diagonal family is the sum of the two included Serre polynomials. -/
theorem serreSum_tmul_one_add_one_tmul
    {G A : Type*} [AddMonoid G] [DecidableEq G] [Ring A] [Algebra K A]
    (𝒜 : G → Submodule K A) [GradedAlgebra 𝒜] (χ : AddChar G (AddChar G K))
    {deg : I → G} {x : I → A} (hx : ∀ i, x i ∈ 𝒜 (deg i))
    (hχ : ∀ i j, χ (deg i) (deg j) = cartanBraiding D q i j)
    {i j : I} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    serreSum D q (fun k => tmul 𝒜 𝒜 χ (x k) 1 + tmul 𝒜 𝒜 χ 1 (x k)) i j =
      tmul 𝒜 𝒜 χ (serreSum D q x i j) 1 + tmul 𝒜 𝒜 χ 1 (serreSum D q x i j) := by
  have cross (a b : I) := includeRight_mul_includeLeft_of_mem 𝒜 𝒜 χ (hx b) (hx a)
  simp only [hχ] at cross
  have hadd := serreSum_add D q (x := fun k => includeLeft 𝒜 𝒜 χ (x k))
      (y := fun k => includeRight 𝒜 𝒜 χ (x k)) hij hfac
      (by simpa only [cartanBraiding_self] using cross i i)
      (by simpa only [cartanBraiding_apply] using cross i j)
      (by simpa only [cartanBraiding_symm D q j i, cartanBraiding_apply] using cross j i)
  rw [← includeLeft_apply, ← includeRight_apply, map_serreSum, map_serreSum]
  simpa only [includeLeft_apply, includeRight_apply] using hadd

end QuantizedEnvelopingAlgebra

section Coproduct

variable [DecidableEq I]
variable (χ : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) K))
variable (hχ : ∀ i j, χ (Finsupp.single i 1) (Finsupp.single j 1) = cartanBraiding D q i j)
variable (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

local notation "ℋ" => halfSerreGradedPiece D q

/-- The braided coproduct on the Serre half algebra sends each simple generator to the sum of its
two tensor inclusions and preserves the total multidegree. -/
def halfSerreComul : ℋ →ₐᵍ[K] BraidedTensorProduct.grading ℋ ℋ χ :=
  GradedAlgHom.ofAdjoinRangeEqTop
    (halfSerreLift D q
      (fun i => tmul ℋ ℋ χ (halfSerreGenerator D q i) 1 + tmul ℋ ℋ χ 1 (halfSerreGenerator D q i))
      (fun i j hij => by
        rw [QuantizedEnvelopingAlgebra.serreSum_tmul_one_add_one_tmul D q ℋ χ
          (halfSerreGenerator_mem_halfSerreGradedPiece D q) hχ hij (hfac i j hij),
          serreSum_halfSerreGenerator D q hij]
        simp))
    (adjoin_range_halfSerreGenerator D q) (halfSerreGenerator_mem_halfSerreGradedPiece D q)
    fun i => by
      rw [halfSerreLift_generator]
      have hi := halfSerreGenerator_mem_halfSerreGradedPiece D q i
      have hl := tmul_mem_grading ℋ ℋ χ hi (SetLike.one_mem_graded ℋ)
      have hr := tmul_mem_grading ℋ ℋ χ (SetLike.one_mem_graded ℋ) hi
      exact add_mem (by simpa only [add_zero] using hl) (by simpa only [zero_add] using hr)

/-- On a free-algebra representative, the coproduct evaluates using the diagonal
images of the simple generators. -/
@[simp]
theorem halfSerreComul_halfSerreMk (x : FreeAlgebra K I) :
    halfSerreComul D q χ hχ hfac (halfSerreMk D q x) =
      FreeAlgebra.lift K
        (fun i => tmul ℋ ℋ χ (halfSerreGenerator D q i) 1 +
          tmul ℋ ℋ χ 1 (halfSerreGenerator D q i)) x := by
  rw [halfSerreComul, GradedAlgHom.coe_ofAdjoinRangeEqTop, halfSerreLift_halfSerreMk]

@[simp]
theorem halfSerreComul_generator (i : I) :
    halfSerreComul D q χ hχ hfac (halfSerreGenerator D q i) =
      tmul ℋ ℋ χ (halfSerreGenerator D q i) 1 + tmul ℋ ℋ χ 1 (halfSerreGenerator D q i) := by
  rw [← halfSerreMk_ι, halfSerreComul_halfSerreMk, FreeAlgebra.lift_ι_apply, halfSerreMk_ι]

/-- The two iterates of the coproduct agree after reassociating the braided tensor factors. -/
theorem halfSerreComul_coassoc :
    ((assocGraded ℋ ℋ ℋ χ).comp
        (mapGraded χ (halfSerreComul D q χ hχ hfac) (.id K ℋ))).comp
        (halfSerreComul D q χ hχ hfac) =
      (mapGraded χ (.id K ℋ) (halfSerreComul D q χ hχ hfac)).comp
        (halfSerreComul D q χ hχ hfac) :=
  coassoc_of_primitive (adjoin_range_halfSerreGenerator D q)
    (halfSerreComul_generator D q χ hχ hfac)

/-- The left counit identity for the Serre coproduct. -/
@[simp]
theorem augmentLeft_comp_halfSerreComul :
    (augmentLeft ℋ ℋ χ (halfSerreAugmentation D q)
        (fun _ _ hν hx => halfSerreAugmentation_eq_zero_of_mem D q hν hx)).comp
        (halfSerreComul D q χ hχ hfac).toAlgHom =
      AlgHom.id K (HalfSerre D q) :=
  augmentLeft_comp_eq_id_of_primitive (adjoin_range_halfSerreGenerator D q)
    (halfSerreComul_generator D q χ hχ hfac)
    (fun _ _ hν hx => halfSerreAugmentation_eq_zero_of_mem D q hν hx) (by simp)

/-- The right counit identity for the Serre coproduct. -/
@[simp]
theorem augmentRight_comp_halfSerreComul :
    (augmentRight ℋ ℋ χ (halfSerreAugmentation D q)
        (fun _ _ hν hx => halfSerreAugmentation_eq_zero_of_mem D q hν hx)).comp
        (halfSerreComul D q χ hχ hfac).toAlgHom =
      AlgHom.id K (HalfSerre D q) :=
  augmentRight_comp_eq_id_of_primitive (adjoin_range_halfSerreGenerator D q)
    (halfSerreComul_generator D q χ hχ hfac)
    (fun _ _ hν hx => halfSerreAugmentation_eq_zero_of_mem D q hν hx) (by simp)

end Coproduct

end TauCeti
