/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.AdaptedBasis.Mutation
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# The extended exchange matrix of an adapted basis

The Fomin–Zelevinsky column indexed by a mutable vector `eₖ` records the values
of `p₁*(eₖ)` on the weighted basis of the dual sublattice. This transposes the
mutable rows of the full lattice matrix, so the symmetrizer is proportional
to the reciprocals of the mutable weights. Signed basis mutation induces
ordinary column mutation on this extended matrix.

See Gross–Hacking–Keel, *Birational geometry of cluster algebras*, §2, and
Fomin–Zelevinsky, *Cluster algebras IV: Coefficients*, §2.
-/

public section

noncomputable section

namespace TauCeti.SkewLatticeDatum.AdaptedBasis

variable {N I : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  {d : SkewLatticeDatum N} (B : d.AdaptedBasis I)

/-- The least common multiple of the mutable weights, equal to one in rank zero. -/
def unfrozenWeightLcm : ℕ :=
  letI := B.finite_index
  (Set.toFinite B.unfrozenIndex).toFinset.lcm B.weight

theorem unfrozenWeightLcm_def :
    letI := B.finite_index
    B.unfrozenWeightLcm = (Set.toFinite B.unfrozenIndex).toFinset.lcm B.weight := (rfl)

/-- Every mutable weight divides the common multiple. -/
theorem weight_dvd_unfrozenWeightLcm (k : B.unfrozenIndex) :
    B.weight k ∣ B.unfrozenWeightLcm := by
  rw [unfrozenWeightLcm_def]
  exact Finset.dvd_lcm (by simp)

/-- Positivity also holds when the mutable index set is empty. -/
theorem unfrozenWeightLcm_pos : 0 < B.unfrozenWeightLcm := by
  rw [unfrozenWeightLcm_def]
  exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (B.weight_pos i).ne')

private theorem isSkewSymmetrizer_skewMap :
    (Matrix.of fun i j : B.unfrozenIndex ↦
      d.skewMap (B.unfrozenBasis j) (B.dualSublatticeBasis i)).IsSkewSymmetrizer
        (fun i ↦ ((B.unfrozenWeightLcm / B.weight i : ℕ) : ℤ)) where
  pos i := Int.natCast_pos.mpr (Nat.div_pos
    (Nat.le_of_dvd B.unfrozenWeightLcm_pos (B.weight_dvd_unfrozenWeightLcm i)) (B.weight_pos i))
  mul_apply i j := by
    have h (k : B.unfrozenIndex) :
        ((B.unfrozenWeightLcm / B.weight k : ℕ) : ℚ) * B.weight k = B.unfrozenWeightLcm := by
      exact_mod_cast Nat.div_mul_cancel (B.weight_dvd_unfrozenWeightLcm k)
    apply Int.cast_injective (α := ℚ)
    simp only [Matrix.of_apply, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
      intCast_skewMap_apply, unfrozenBasis_apply, form_basis_dualSublatticeBasis,
      exchangeMatrix_apply]
    rw [d.form_skew (B.basis j)]
    linear_combination d.form (B.basis i) (B.basis j) * (h j - h i)

/-- The extended exchange matrix of an adapted basis in Fomin–Zelevinsky convention.
Its mutable rows are indexed by the inclusion of the unfrozen index set. -/
def latticeToFZ : ExchangeMatrix (Function.Embedding.subtype (· ∈ B.unfrozenIndex)) where
  matrix := Matrix.of fun i k ↦ d.skewMap (B.unfrozenBasis k) (B.dualSublatticeBasis i)
  symmetrizer k := ↑(B.unfrozenWeightLcm / B.weight k)
  isSkewSymmetrizer := B.isSkewSymmetrizer_skewMap

/-- Column `k` consists of the coordinates of the character `p₁*(eₖ)`. -/
theorem latticeToFZ_matrix (i : I) (k : B.unfrozenIndex) :
    B.latticeToFZ.matrix i k = d.skewMap (B.unfrozenBasis k) (B.dualSublatticeBasis i) := (rfl)

/-- The symmetrizer is obtained by dividing the common multiple by each mutable weight. -/
@[simp]
theorem latticeToFZ_symmetrizer (k : B.unfrozenIndex) :
    B.latticeToFZ.symmetrizer k = ↑(B.unfrozenWeightLcm / B.weight k) := (rfl)

/-- The extended matrix is the transpose of the mutable rows of the lattice matrix. -/
@[simp]
theorem intCast_latticeToFZ_matrix (i : I) (k : B.unfrozenIndex) :
    (B.latticeToFZ.matrix i k : ℚ) = B.exchangeMatrix k i := by
  rw [latticeToFZ_matrix, intCast_skewMap_apply, unfrozenBasis_apply,
    form_basis_dualSublatticeBasis]

variable [DecidableEq I] (k : B.unfrozenIndex) (σ : ℤˣ)

@[simp]
theorem unfrozenWeightLcm_mutation :
    (B.mutation k σ).unfrozenWeightLcm = B.unfrozenWeightLcm := by
  simp [unfrozenWeightLcm_def]

/-- Either sign of lattice mutation induces ordinary mutation of the extended
exchange matrix, with the same symmetrizer. -/
@[simp]
theorem latticeToFZ_mutation :
    (B.mutation k σ).latticeToFZ = B.latticeToFZ.mutation k := by
  refine ExchangeMatrix.ext (Matrix.ext fun i j ↦ ?_) (by funext i; simp)
  apply Int.cast_injective (α := ℚ)
  rw [intCast_latticeToFZ_matrix, exchangeMatrix_mutation, ExchangeMatrix.mutation_matrix]
  refine Eq.trans ?_ (congrFun₂ (matrixMutation_map (row := Function.Embedding.subtype
    (· ∈ B.unfrozenIndex)) (Int.castRingHom ℚ) Int.cast_mono B.latticeToFZ.matrix k) i j)
  simp [matrixMutation_apply, Subtype.val_injective.eq_iff, or_comm, mul_comm]

end TauCeti.SkewLatticeDatum.AdaptedBasis
