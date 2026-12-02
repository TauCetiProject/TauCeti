/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
public import TauCeti.NoncommutativeGeometry.FredholmModule.IndexPairing

/-!
# Direct sums of Fredholm modules

Fredholm modules over a `*`-algebra `A` add: for Fredholm modules `(H, π, F)` and
`(H', π', F')` over `A`, the representation `π ⊕ π'` and the block operator `F ⊕ F'` on the
Hilbert direct sum `H ⊕ H'` form again a Fredholm module (`FredholmModule.prod`), because the
commutators and defects of `F ⊕ F'` are the block sums of those of `F` and `F'`. For even modules
the grading is `γ ⊕ γ'` (`EvenFredholmModule.prod`).

The index pairings are additive under this sum. The compressions of `F ⊕ F'` defining the
pairings are the block sums of the compressions of `F` and `F'`, and the Fredholm index adds
under block sums, so `⟨[e], M ⊕ M'⟩ = ⟨[e], M⟩ + ⟨[e], M'⟩` for every idempotent `e`
(`EvenFredholmModule.indexPairing_prod`) and, when `F² = 1` and `F'² = 1`,
`⟨[u], M ⊕ M'⟩ = ⟨[u], M⟩ + ⟨[u], M'⟩` for every unit `u` (`FredholmModule.oddIndexPairing_prod`).

## Main definitions

* `TauCeti.FredholmModule.prod`: the direct sum `(H ⊕ H', π ⊕ π', F ⊕ F')`.
* `TauCeti.EvenFredholmModule.prod`: the direct sum of even modules, with grading `γ ⊕ γ'`.

## Main results

* `TauCeti.EvenFredholmModule.prod_rep_mul_halfOneAdd_grading`,
  `TauCeti.EvenFredholmModule.prod_rep_mul_halfOneAdd_neg_grading`: the projections cutting out
  the even compression of a direct sum are the block sums of those of the summands.
* `TauCeti.EvenFredholmModule.indexPairing_prod`, `TauCeti.FredholmModule.oddIndexPairing_prod`:
  additivity of the index pairings.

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

/-- The projection `π(e) (1 + γ) / 2` of a direct sum, the domain of its even compression, is the
block sum of those of the summands. -/
theorem prod_rep_mul_halfOneAdd_grading (e : A) :
    (M.prod M').rep e * halfOneAdd ℂ (M.prod M').grading =
      (M.rep e * halfOneAdd ℂ M.grading).withLpProdMap 2 (M'.rep e * halfOneAdd ℂ M'.grading) := by
  rw [prod_toFredholmModule, FredholmModule.prod_rep_apply, prod_grading, halfOneAdd_withLpProdMap,
    withLpProdMap_mul]

/-- The projection `π(e) (1 - γ) / 2` of a direct sum, the codomain of its even compression, is
the block sum of those of the summands. -/
theorem prod_rep_mul_halfOneAdd_neg_grading (e : A) :
    (M.prod M').rep e * halfOneAdd ℂ (-(M.prod M').grading) =
      (M.rep e * halfOneAdd ℂ (-M.grading)).withLpProdMap 2
        (M'.rep e * halfOneAdd ℂ (-M'.grading)) := by
  rw [prod_toFredholmModule, FredholmModule.prod_rep_apply, prod_grading, ← withLpProdMap_neg,
    halfOneAdd_withLpProdMap, withLpProdMap_mul]

/-- **Additivity of the even index pairing.** The index pairing of a direct sum of even Fredholm
modules with an idempotent is the sum of the index pairings of the summands. -/
theorem indexPairing_prod {e : A} (he : IsIdempotentElem e) :
    (M.prod M').indexPairing e = M.indexPairing e + M'.indexPairing e := by
  have h := M.isFredholm_indexCompression he
  have h' := M'.isFredholm_indexCompression he
  simp only [indexPairing_eq_index, indexCompression_eq_compress] at h h' ⊢
  rw [prod_rep_mul_halfOneAdd_grading, prod_rep_mul_halfOneAdd_neg_grading, prod_toFredholmModule,
    FredholmModule.prod_operator]
  exact index_compress_withLpProdMap 2 h h'

end Prod

end EvenFredholmModule

namespace FredholmModule

variable [Semiring A] [Module ℂ A] [Star A] (M : FredholmModule A H) (M' : FredholmModule A H')

/-- The unitized representation of a direct sum is the block sum of the unitized
representations. -/
theorem prod_unitizedRep_apply (a : A) :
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
  simp only [oddIndexPairing_eq_index, oddIndexCompression_eq_compress] at h h' ⊢
  rw [prod_unitizedRep_apply, prod_operator, halfOneAdd_withLpProdMap]
  exact index_compress_withLpProdMap 2 h h'

end FredholmModule

end TauCeti
