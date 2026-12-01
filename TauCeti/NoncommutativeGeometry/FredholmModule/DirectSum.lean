/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
public import TauCeti.NoncommutativeGeometry.FredholmModule.IndexPairing

/-!
# Direct sums and degenerate Fredholm modules

Fredholm modules over a `*`-algebra `A` add: for Fredholm modules `(H, π, F)` and
`(H', π', F')` over `A`, the representation `π ⊕ π'` and the block operator `F ⊕ F'` on the
Hilbert direct sum `H ⊕ H'` form again a Fredholm module (`FredholmModule.prod`), because the
commutators and defects of `F ⊕ F'` are the block sums of those of `F` and `F'`. For even modules
the grading is `γ ⊕ γ'` (`EvenFredholmModule.prod`).

The index pairings are additive under this sum. The compressions of `F ⊕ F'` defining the
pairings are the block sums of the compressions of `F` and `F'`, and the Fredholm index adds
under block sums, so `⟨[e], M ⊕ M'⟩ = ⟨[e], M⟩ + ⟨[e], M'⟩` for every idempotent `e`
(`EvenFredholmModule.indexPairing_prod`) and `⟨[u], M ⊕ M'⟩ = ⟨[u], M⟩ + ⟨[u], M'⟩` for every unit
`u` (`FredholmModule.oddIndexPairing_prod`).

A module is *degenerate* when `F` commutes exactly with the representation and `F² = 1` on its
range. Degenerate modules pair trivially with K-theory: the compressions of `F` are then
invertible, so their indices vanish (`EvenFredholmModule.indexPairing_eq_zero_of_commute`,
`FredholmModule.oddIndexPairing_eq_zero_of_commute`). Only the idempotent or unit being paired is
involved, so the statements assume the commutation at that element alone.

## Main definitions

* `TauCeti.FredholmModule.prod`: the direct sum `(H ⊕ H', π ⊕ π', F ⊕ F')`.
* `TauCeti.EvenFredholmModule.prod`: the direct sum of even modules, with grading `γ ⊕ γ'`.

## Main results

* `TauCeti.EvenFredholmModule.indexPairing_prod`, `TauCeti.FredholmModule.oddIndexPairing_prod`:
  additivity of the index pairings.
* `TauCeti.EvenFredholmModule.indexPairing_eq_zero_of_commute`,
  `TauCeti.FredholmModule.oddIndexPairing_eq_zero_of_commute`: degenerate modules pair to zero.

## References

* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter IV, §1.
* N. Higson, J. Roe, *Analytic K-Homology*, Oxford Mathematical Monographs (2000), §8.2.
-/

public section

noncomputable section

namespace TauCeti

open ContinuousLinearMap

variable {A H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-! ### Direct sums of Fredholm modules -/

namespace FredholmModule

section Prod

variable [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  (M : FredholmModule A H) (M' : FredholmModule A H')

/-- The direct sum `π ⊕ π'` of the representations of two Fredholm modules, acting on the Hilbert
direct sum `H ⊕ H'`. -/
def prodRep : A →⋆ₙₐ[ℂ] WithLp 2 (H × H') →L[ℂ] WithLp 2 (H × H') :=
  withLpProdMapStarAlgHom.toNonUnitalStarAlgHom.comp (M.rep.prod M'.rep)

@[simp]
theorem prodRep_apply (a : A) : M.prodRep M' a = (M.rep a).withLpProdMap 2 (M'.rep a) := by
  simp [prodRep]

/-- **The direct sum of Fredholm modules**: the Fredholm module on `H ⊕ H'` with representation
`π ⊕ π'` and operator `F ⊕ F'`. -/
def prod : FredholmModule A (WithLp 2 (H × H')) where
  rep := M.prodRep M'
  operator := M.operator.withLpProdMap 2 M'.operator
  isSelfAdjoint_operator :=
    (isSelfAdjoint_withLpProdMap_iff _ _).2 ⟨M.isSelfAdjoint_operator, M'.isSelfAdjoint_operator⟩
  isCompactOperator_commutator a := by
    rw [prodRep_apply, ← withLpProdMap_mul, ← withLpProdMap_mul, ← withLpProdMap_sub]
    exact (M.isCompactOperator_commutator a).withLpProdMap (M'.isCompactOperator_commutator a)
  isCompactOperator_mul_self_sub_one_mul a := by
    rw [prodRep_apply, ← withLpProdMap_mul, ← withLpProdMap_one, ← withLpProdMap_sub,
      ← withLpProdMap_mul]
    exact (M.isCompactOperator_mul_self_sub_one_mul a).withLpProdMap
      (M'.isCompactOperator_mul_self_sub_one_mul a)

@[simp]
theorem prod_rep_apply (a : A) : (M.prod M').rep a = (M.rep a).withLpProdMap 2 (M'.rep a) :=
  M.prodRep_apply M' a

@[simp]
theorem prod_operator : (M.prod M').operator = M.operator.withLpProdMap 2 M'.operator :=
  (rfl)

end Prod

end FredholmModule

namespace EvenFredholmModule

section Prod

variable [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  (M : EvenFredholmModule A H) (M' : EvenFredholmModule A H')

/-- **The direct sum of even Fredholm modules**: the even Fredholm module on `H ⊕ H'` with
representation `π ⊕ π'`, operator `F ⊕ F'` and grading `γ ⊕ γ'`. -/
def prod : EvenFredholmModule A (WithLp 2 (H × H')) where
  toFredholmModule := M.toFredholmModule.prod M'.toFredholmModule
  grading := M.grading.withLpProdMap 2 M'.grading
  isSelfAdjoint_grading :=
    (isSelfAdjoint_withLpProdMap_iff _ _).2 ⟨M.isSelfAdjoint_grading, M'.isSelfAdjoint_grading⟩
  grading_mul_grading := by
    rw [← withLpProdMap_mul, M.grading_mul_grading, M'.grading_mul_grading, withLpProdMap_one]
  commute_grading_rep a := by
    rw [FredholmModule.prod_rep_apply, commute_iff_eq, ← withLpProdMap_mul, ← withLpProdMap_mul,
      (M.commute_grading_rep a).eq, (M'.commute_grading_rep a).eq]
  grading_mul_operator := by
    rw [FredholmModule.prod_operator, ← withLpProdMap_mul, ← withLpProdMap_mul,
      ← withLpProdMap_neg, M.grading_mul_operator, M'.grading_mul_operator]

@[simp]
theorem prod_toFredholmModule :
    (M.prod M').toFredholmModule = M.toFredholmModule.prod M'.toFredholmModule :=
  (rfl)

@[simp]
theorem prod_grading : (M.prod M').grading = M.grading.withLpProdMap 2 M'.grading :=
  (rfl)

/-- **Additivity of the even index pairing.** The index pairing of a direct sum of even Fredholm
modules with an idempotent is the sum of the index pairings of the summands. -/
theorem indexPairing_prod {e : A} (he : IsIdempotentElem e) :
    (M.prod M').indexPairing e = M.indexPairing e + M'.indexPairing e := by
  have h := M.isFredholm_indexCompression he
  have h' := M'.isFredholm_indexCompression he
  rw [indexCompression_eq_compress] at h h'
  rw [indexPairing_eq_index, indexCompression_eq_compress, prod_grading, prod_toFredholmModule,
    FredholmModule.prod_rep_apply, FredholmModule.prod_operator, ← withLpProdMap_neg,
    halfOneAdd_withLpProdMap, halfOneAdd_withLpProdMap, ← withLpProdMap_mul, ← withLpProdMap_mul,
    index_compress_withLpProdMap 2 h h', indexPairing_eq_index, indexPairing_eq_index,
    indexCompression_eq_compress, indexCompression_eq_compress]

end Prod

end EvenFredholmModule

namespace FredholmModule

variable [Semiring A] [Module ℂ A] [Star A] (M : FredholmModule A H) (M' : FredholmModule A H')

/-- The unitized representation of a direct sum is the block sum of the unitized
representations. -/
theorem prod_unitizedRep (a : A) :
    (M.prod M').unitizedRep a = (M.unitizedRep a).withLpProdMap 2 (M'.unitizedRep a) := by
  rw [unitizedRep_apply, unitizedRep_apply, unitizedRep_apply, prod_rep_apply, prod_rep_apply,
    ← withLpProdMap_one, ← withLpProdMap_sub, ← withLpProdMap_add]

/-- **Additivity of the odd index pairing.** For Fredholm modules whose operators square to `1`,
the odd index pairing of their direct sum with a unit is the sum of their index pairings. -/
theorem oddIndexPairing_prod (hF : M.operator * M.operator = 1)
    (hF' : M'.operator * M'.operator = 1) (u : Aˣ) :
    (M.prod M').oddIndexPairing u = M.oddIndexPairing u + M'.oddIndexPairing u := by
  have h := M.isFredholm_oddIndexCompression hF u
  have h' := M'.isFredholm_oddIndexCompression hF' u
  rw [oddIndexCompression_eq_compress] at h h'
  rw [oddIndexPairing_eq_index, oddIndexCompression_eq_compress, prod_unitizedRep, prod_operator,
    halfOneAdd_withLpProdMap, index_compress_withLpProdMap 2 h h', oddIndexPairing_eq_index,
    oddIndexPairing_eq_index, oddIndexCompression_eq_compress, oddIndexCompression_eq_compress]

end FredholmModule

/-! ### Degenerate Fredholm modules -/

/-- Let `E` and `P` be commuting idempotents and let `F` commute with `E`, with `F² E = E`. If `F`
carries the range of `P` to that of `Q`, in the form `F Q = P F`, then `F (E Q) F (E P) = E P`. -/
private theorem mul_mul_mul_mul_eq {R : Type*} [Ring R] {E F P Q : R} (hE : IsIdempotentElem E)
    (hP : IsIdempotentElem P) (hEP : Commute E P) (hFE : Commute F E) (hFF : F * F * E = E)
    (hFQ : F * Q = P * F) : F * (E * Q) * F * (E * P) = E * P :=
  calc F * (E * Q) * F * (E * P) = E * (F * Q) * F * E * P := by
        rw [← mul_assoc F E Q, hFE.eq]
        simp only [mul_assoc]
    _ = E * P * (F * F * E) * P := by
        rw [hFQ]
        simp only [mul_assoc]
    _ = E * P := by
        rw [hFF, mul_assoc E P E, ← hEP.eq, ← mul_assoc, hE.eq, mul_assoc, hP.eq]

namespace EvenFredholmModule

variable [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A] (M : EvenFredholmModule A H)

/-- **Degenerate even modules pair to zero.** If the operator `F` of an even Fredholm module
commutes with `π(e)` and `F² π(e) = π(e)`, then the compression
`π(e) F π(e) : π(e) H⁺ → π(e) H⁻` is invertible, so the index pairing with the idempotent `e`
vanishes. -/
theorem indexPairing_eq_zero_of_commute {e : A} (he : IsIdempotentElem e)
    (hc : Commute M.operator (M.rep e)) (hF : M.operator * M.operator * M.rep e = M.rep e) :
    M.indexPairing e = 0 := by
  have hE := he.map M.rep
  rw [indexPairing_eq_index, indexCompression_eq_compress]
  exact index_compress_eq_zero (S := M.operator) (M.isIdempotentElem_rep_mul_halfOneAdd_grading he)
    (M.isIdempotentElem_rep_mul_halfOneAdd_neg_grading he)
    (mul_mul_mul_mul_eq hE (isIdempotentElem_halfOneAdd ℂ M.grading_mul_grading)
      (commute_halfOneAdd ℂ (M.commute_grading_rep e)).symm hc hF
      M.operator_mul_halfOneAdd_neg_grading)
    (mul_mul_mul_mul_eq hE (isIdempotentElem_halfOneAdd_neg ℂ M.grading_mul_grading)
      (commute_halfOneAdd ℂ (M.commute_grading_rep e).neg_left).symm hc hF
      M.operator_mul_halfOneAdd_grading)

end EvenFredholmModule

namespace FredholmModule

variable [Semiring A] [Module ℂ A] [Star A] (M : FredholmModule A H)

/-- **Degenerate modules pair to zero.** If the operator `F` of a Fredholm module squares to `1`
and commutes with `π(u)` and with `π(1)`, then the compression `P (π(u) + 1 - π(1)) P` is
invertible, so the odd index pairing with the unit `u` vanishes. -/
theorem oddIndexPairing_eq_zero_of_commute (hF : M.operator * M.operator = 1) {u : Aˣ}
    (hu : Commute M.operator (M.rep u)) (h₁ : Commute M.operator (M.rep 1)) :
    M.oddIndexPairing u = 0 := by
  have hP : IsIdempotentElem (halfOneAdd ℂ M.operator) := isIdempotentElem_halfOneAdd ℂ hF
  -- `P = (1 + F) / 2` commutes with `U = π(u) + 1 - π(1)`, hence with its inverse.
  have hPU : Commute (halfOneAdd ℂ M.operator) (M.unitizedRep u) := by
    refine commute_halfOneAdd ℂ ?_
    rw [unitizedRep_apply]
    exact hu.add_right ((Commute.one_right _).sub_right h₁)
  have hPV : Commute (halfOneAdd ℂ M.operator) (M.unitizedRep ↑u⁻¹) := by
    simpa using Commute.units_inv_right (u := Units.map M.unitizedRep u) hPU
  rw [oddIndexPairing_eq_index, oddIndexCompression_eq_compress]
  refine index_compress_eq_zero (S := M.unitizedRep ↑u⁻¹) hP hP ?_ ?_
  · rw [mul_assoc _ _ (M.unitizedRep u), hPU.eq, ← mul_assoc, ← map_mul, Units.inv_mul,
      map_one, one_mul, hP.eq]
  · rw [mul_assoc _ _ (M.unitizedRep ↑u⁻¹), hPV.eq, ← mul_assoc, ← map_mul, Units.mul_inv,
      map_one, one_mul, hP.eq]

end FredholmModule

end TauCeti
