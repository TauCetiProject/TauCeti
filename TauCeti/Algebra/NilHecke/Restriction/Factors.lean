/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Restriction.Grading
public import TauCeti.Algebra.NilHecke.Restriction.GradedHead

/-!
# The composition factors of last-strand nilHecke restriction

Over a field, every layer of the last-dot filtration of the coinvariant module on `n + 1`
strands is the outer tensor product of the coinvariant modules on `n` and on one strand.
The equivalence is linear for both nilHecke blocks. Before normalization it lowers polynomial
degree by `2t` on the layer `xₙᵗ L / xₙᵗ⁺¹ L`.

For the normalized modules, this identifies that layer with `(L(n) ⊠ L(1))⟨2t - n⟩`.
Thus the composition series, read from socle to head, has factors with shifts
`n, n - 2, …, -n`. This completes the graded identification of the factors in the last-strand
case of Kato's restriction theorem, using the existing last-dot composition series.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant
open scoped TensorProduct TauCeti.Algebra.TensorProduct.External

variable {K : Type*} [Field K] {n : ℕ}

/-- The radical of last-strand restriction is the image of the last dot. -/
theorem jacobson_lastStrand_eq_lastDotPowSubmodule :
    Module.jacobson (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K 1)
      (PolynomialCoinvariant K (Fin (n + 1))) = lastDotPowSubmodule K n 1 := by
  have h : IsCoatom (lastDotPowSubmodule K n 1) := by
    rw [← covBy_top_iff]
    simpa only [lastDotPowSubmodule_zero] using
      (lastDotPowSubmodule_covBy (F := K) (n := n) (t := 0) (by omega))
  exact (h.le_iff_eq isCoatom_jacobson_tensorProduct.1).mp
    (le_jacobson_tensorProduct_iff.mpr h.1)

private def lastDotHeadMap : lastDotPowSubmodule K n 0 →ₗ[
    NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K 1]
      PolynomialCoinvariant K (Fin n) ⊗[K] PolynomialCoinvariant K (Fin 1) :=
  (splitBlocksLinearMap K n 1).comp (lastDotPowSubmodule K n 0).subtype

private theorem ker_lastDotHeadMap : LinearMap.ker (lastDotHeadMap (K := K) (n := n)) =
    (lastDotPowSubmodule K n 1).comap (lastDotPowSubmodule K n 0).subtype := by
  rw [lastDotHeadMap, LinearMap.ker_comp, ker_splitBlocksLinearMap,
    jacobson_lastStrand_eq_lastDotPowSubmodule]

private theorem lastDotHeadMap_surjective :
    Function.Surjective (lastDotHeadMap (K := K) (n := n)) := by
  intro q
  obtain ⟨p, hp⟩ := splitBlocks_surjective (R := K) (n := n) (m := 1) q
  refine ⟨⟨p, by simp⟩, ?_⟩
  simpa only [lastDotHeadMap, LinearMap.comp_apply, coe_splitBlocksLinearMap,
    Submodule.subtype_apply] using hp

/-- The zeroth composition layer of last-strand restriction is the outer tensor product,
by splitting off the final strand. -/
private def lastDotHeadEquivTensorProduct (K : Type*) [Field K] (n : ℕ) :
    LastDotLayer K n 0 ≃ₗ[NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K 1]
      PolynomialCoinvariant K (Fin n) ⊗[K] PolynomialCoinvariant K (Fin 1) :=
  (Submodule.quotEquivOfEq _ _ ker_lastDotHeadMap.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ lastDotHeadMap_surjective)

/-- The head-layer equivalence splits a representative into the two blocks. -/
@[simp]
private theorem lastDotHeadEquivTensorProduct_mk (q : lastDotPowSubmodule K n 0) :
    lastDotHeadEquivTensorProduct K n (Submodule.Quotient.mk q) = splitBlocks K n 1 q.val := by
  rw [lastDotHeadEquivTensorProduct, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, lastDotHeadMap, LinearMap.comp_apply,
    coe_splitBlocksLinearMap, Submodule.subtype_apply]

/-- The head-layer identification preserves polynomial degree. -/
private theorem isHomogeneous_lastDotHeadEquivTensorProduct :
    LinearMap.IsHomogeneous (lastDotHeadEquivTensorProduct K n).toLinearMap
      (lastDotLayerGrading K n 0).piece
      ((coinvariantGrading K n).tensorProduct (coinvariantGrading K 1)).piece 0 := by
  apply LinearMap.isHomogeneous_def.mpr
  intro d q hq
  obtain ⟨p, hp, rfl⟩ := mem_lastDotLayerGrading_piece_iff.mp hq
  simpa using splitBlocks_mem_tensorProduct_piece hp

/-- Every nonzero composition layer of last-strand restriction is the outer tensor product.
Multiplication by `xₙᵗ` gives the inverse comparison from the head layer. -/
def lastDotLayerEquivTensorProduct (K : Type*) [Field K] (n t : ℕ) (ht : t ≤ n) :
    LastDotLayer K n t ≃ₗ[NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K 1]
      PolynomialCoinvariant K (Fin n) ⊗[K] PolynomialCoinvariant K (Fin 1) :=
  (lastDotLayerEquiv K n t ht).symm.trans (lastDotHeadEquivTensorProduct K n)

/-- The factor identification on the image of a head-layer representative is block splitting. -/
private theorem lastDotLayerEquivTensorProduct_quotientMap (t : ℕ) (ht : t ≤ n)
    (q : LastDotLayer K n 0) :
    lastDotLayerEquivTensorProduct K n t ht (lastDotLayerQuotientMap K n t q) =
      lastDotHeadEquivTensorProduct K n q := by
  simpa only [lastDotLayerEquivTensorProduct, LinearEquiv.trans_apply,
    lastDotLayerEquiv_apply] using
    (lastDotHeadEquivTensorProduct K n).congr_arg
      ((lastDotLayerEquiv K n t ht).symm_apply_apply q)

/-- On representatives obtained by multiplication by `xₙᵗ`, the factor identification
splits the original head-layer representative into its two blocks. -/
@[simp]
theorem lastDotLayerEquivTensorProduct_mk (t : ℕ) (ht : t ≤ n)
    (q : lastDotPowSubmodule K n 0) :
    lastDotLayerEquivTensorProduct K n t ht
        (Submodule.Quotient.mk
          (⟨mk K (Fin (n + 1)) (X (Fin.last n)) ^ t * q.val,
            mem_lastDotPowSubmodule.mpr
              (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))⟩ :
            lastDotPowSubmodule K n t)) = splitBlocks K n 1 q.val := by
  rw [← lastDotLayerQuotientMap_mk, lastDotLayerEquivTensorProduct_quotientMap,
    lastDotHeadEquivTensorProduct_mk]

/-- The inverse factor identification lifts a split representative by multiplication
by `xₙᵗ`, followed by projection to the `t`-th composition layer. -/
@[simp]
theorem lastDotLayerEquivTensorProduct_symm_splitBlocks (t : ℕ) (ht : t ≤ n)
    (q : lastDotPowSubmodule K n 0) :
    (lastDotLayerEquivTensorProduct K n t ht).symm (splitBlocks K n 1 q.val) =
      lastDotLayerQuotientMap K n t (Submodule.Quotient.mk q) := by
  rw [LinearEquiv.symm_apply_eq, lastDotLayerEquivTensorProduct_quotientMap,
    lastDotHeadEquivTensorProduct_mk]

/-- The `t`-th layer identification lowers polynomial degree by `2t`. -/
@[simp]
theorem lastDotLayerEquivTensorProduct_mem_piece_iff (t : ℕ) (ht : t ≤ n) (d : ℤ)
    (q : LastDotLayer K n t) :
    lastDotLayerEquivTensorProduct K n t ht q ∈
        ((coinvariantGrading K n).tensorProduct (coinvariantGrading K 1)).piece d ↔
      q ∈ (lastDotLayerGrading K n t).piece (d + 2 * (t : ℤ)) := by
  obtain ⟨p, rfl⟩ := lastDotLayerQuotientMap_surjective t q
  rw [lastDotLayerEquivTensorProduct_quotientMap,
    isHomogeneous_lastDotHeadEquivTensorProduct.linearEquiv_mem_piece_iff,
    lastDotLayerQuotientMap_mem_piece_iff ht]

/-- **The graded composition factors of last-strand restriction.** In the restriction of
`L(n + 1)`, the layer `xₙᵗ L / xₙᵗ⁺¹ L` is `(L(n) ⊠ L(1))⟨2t - n⟩`.
Internal grading shifts have the opposite sign to module shifts. -/
theorem lastDotLayerEquivTensorProduct_mem_normalized_piece_iff
    (t : ℕ) (ht : t ≤ n) (d : ℤ) (q : LastDotLayer K n t) :
    lastDotLayerEquivTensorProduct K n t ht q ∈
        (((normalizedCoinvariantModule K n).grading.tensorProduct
          (normalizedCoinvariantModule K 1).grading).shift ((n : ℤ) - 2 * t)).piece d ↔
      q ∈ ((lastDotLayerGrading K n t).shift ((n + 1).choose 2 : ℤ)).piece d := by
  rw [normalizedCoinvariantModule_grading, normalizedCoinvariantModule_grading]
  simp only [InternalGrading.shift_tensorProduct_shift_piece, InternalGrading.shift_piece,
    Nat.choose_eq_zero_of_lt (by omega : 1 < 2), Nat.cast_zero, add_zero]
  rw [lastDotLayerEquivTensorProduct_mem_piece_iff t ht]
  have hc : ((n + 1).choose 2 : ℤ) = (n.choose 2 : ℤ) + n := by
    exact_mod_cast (by simpa using Nat.add_choose_two n 1 :
      (n + 1).choose 2 = n.choose 2 + n)
  have hd : d + (n - 2 * (t : ℤ)) + n.choose 2 + 2 * t =
      d + ((n + 1).choose 2 : ℤ) := by
    rw [hc]
    ring
  rw [hd]

end TauCeti.NilHeckeAlgebra
