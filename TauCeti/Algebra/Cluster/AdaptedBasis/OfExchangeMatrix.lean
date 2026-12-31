/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.AdaptedBasis.ExchangeMatrix
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Symmetrizer
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.OfBasis

import TauCeti.Algebra.Cluster.IceQuiver.Weighted
import TauCeti.Algebra.GCDMonoid.Finset
import TauCeti.Logic.Equiv.Set

/-!
# The adapted basis of an extended exchange matrix

Let `I` and `K` be finite. An extended exchange matrix `B` along `row : K ↪ I`, with symmetrizer
`s`, determines a skew lattice datum on `I → ℤ` for which the standard basis `(eᵢ)` is adapted. With
`L = lcm (s k : k ∈ K)`, the weights are `d (row k) = L / s k` at the mutable indices and `1` at
the frozen ones, and the form is given by `{e (row k), eᵢ} = B i k / d i`, with
`{eᵢ, eⱼ} = 0` for frozen `i` and `j`.

This construction `TauCeti.ExchangeMatrix.fzToLattice` is a section of
`TauCeti.SkewLatticeDatum.AdaptedBasis.latticeToFZ` on matrices: the extended matrix of the
adapted basis is `B` (`TauCeti.ExchangeMatrix.latticeToFZ_fzToLattice_matrix`). The chosen
symmetrizer is only recovered up to a common factor. For nonempty `K` the mutable weights have
greatest common divisor one, so the symmetrizer read off from them is `s` divided by its greatest
common divisor (`TauCeti.ExchangeMatrix.latticeToFZ_fzToLattice_symmetrizer`). Hence `B` is
recovered together with `s` exactly when `K` is empty or the entries of `s` have greatest common
divisor one (`TauCeti.ExchangeMatrix.latticeToFZ_fzToLattice_eq_reindex_iff`).

A vector lies in the unfrozen sublattice exactly when its frozen coordinates vanish
(`TauCeti.ExchangeMatrix.mem_fzToLatticeDatum_unfrozen_iff`), and in the dual sublattice exactly
when each coordinate is divisible by its weight
(`TauCeti.ExchangeMatrix.mem_fzToLatticeDatum_dualSublattice_iff`).

Relabelling the rows and columns of `B` gives an isomorphic skew lattice datum
(`TauCeti.ExchangeMatrix.fzToLatticeDatumReindex`).

## References

* M. Gross, P. Hacking and S. Keel, *Birational geometry of cluster algebras*, §2.
* M. Gross, P. Hacking, S. Keel and M. Kontsevich, *Canonical bases for cluster
  algebras*, §1.3 and Appendix A.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §2.
* The dependence of the round trip on the greatest common divisor of the symmetrizer was
  observed by ericastor in the unmerged Tau Ceti pull request
  [#58004](https://github.com/TauCetiProject/TauCeti/pull/58004).
-/

public section

noncomputable section

namespace TauCeti.ExchangeMatrix

variable {I K : Type*} {row : K ↪ I} (B : ExchangeMatrix row)

/-! ### The weights -/

section Finite

variable [Finite K]

/-- The weights of the lattice basis attached to an exchange matrix: `L / s k` at the mutable
index `row k`, where `L` is the least common multiple of the symmetrizer `s`, and `1` at every
frozen index. -/
def fzToLatticeWeight : I → ℕ :=
  Function.extend row (fun k ↦ B.symmetrizerLcm / (B.symmetrizer k).natAbs) 1

@[simp]
theorem fzToLatticeWeight_row (k : K) :
    B.fzToLatticeWeight (row k) = B.symmetrizerLcm / (B.symmetrizer k).natAbs :=
  row.injective.extend_apply _ _ k

@[simp]
theorem fzToLatticeWeight_of_notMem_range {i : I} (hi : i ∉ Set.range row) :
    B.fzToLatticeWeight i = 1 :=
  Function.extend_apply' _ _ i hi

/-- At a mutable index the weight times the symmetrizer is the least common multiple. -/
theorem natCast_fzToLatticeWeight_row_mul_symmetrizer (k : K) :
    (B.fzToLatticeWeight (row k) : ℤ) * B.symmetrizer k = B.symmetrizerLcm := by
  rw [fzToLatticeWeight_row]
  nth_rw 2 [← Int.natAbs_of_nonneg (B.symmetrizer_pos k).le]
  rw [← Nat.cast_mul, Nat.div_mul_cancel (B.natAbs_symmetrizer_dvd_symmetrizerLcm k)]

theorem fzToLatticeWeight_pos (i : I) : 0 < B.fzToLatticeWeight i := by
  by_cases hi : i ∈ Set.range row
  · obtain ⟨k, rfl⟩ := hi
    rw [fzToLatticeWeight_row]
    exact Nat.div_pos (Nat.le_of_dvd B.symmetrizerLcm_pos
      (B.natAbs_symmetrizer_dvd_symmetrizerLcm k)) (Int.natAbs_pos.mpr (B.symmetrizer_pos k).ne')
  · rw [B.fzToLatticeWeight_of_notMem_range hi]
    exact one_pos

end Finite

/-- When there is a mutable index, the mutable weights have greatest common divisor one. -/
theorem gcd_fzToLatticeWeight_row [Fintype K] [Nonempty K] :
    Finset.univ.gcd (fun k ↦ B.fzToLatticeWeight (row k)) = 1 := by
  simp only [fzToLatticeWeight_row]
  rw [Finset.gcd_div_eq_div_lcm Finset.univ_nonempty
    fun k _ ↦ B.natAbs_symmetrizer_dvd_symmetrizerLcm k, ← symmetrizerLcm_eq_lcm_univ,
    Nat.div_self B.symmetrizerLcm_pos]

/-! ### The skew lattice datum -/

section Finite

variable [Finite K]

/-- The full matrix of the lattice basis comes from the weighted ice quiver with the given
exchange matrix, constant frozen weights `L` and no arrows between frozen vertices. -/
private def latticeQuiver : WeightedIceQuiver row where
  toExchangeMatrix := B
  frozenWeight _ := B.symmetrizerLcm
  frozenWeight_pos _ := Int.natCast_pos.mpr B.symmetrizerLcm_pos
  frozenBlock := 0
  frozenWeight_mul_frozenBlock _ _ := by simp
  symmetrizer_dvd _ k := dvd_mul_of_dvd_left
    (Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr (B.natAbs_symmetrizer_dvd_symmetrizerLcm k))) _

private theorem weight_mul_latticeQuiver_weight (i : I) :
    (B.fzToLatticeWeight i : ℚ) * B.latticeQuiver.weight i = B.symmetrizerLcm := by
  by_cases hi : i ∈ Set.range row
  · obtain ⟨k, rfl⟩ := hi
    rw [B.latticeQuiver.weight_row, ← Int.cast_natCast, ← Int.cast_mul]
    exact congrArg Int.cast (B.natCast_fzToLatticeWeight_row_mul_symmetrizer k)
  · rw [B.fzToLatticeWeight_of_notMem_range hi, B.latticeQuiver.weight_frozen ⟨i, hi⟩]
    simp [latticeQuiver]

/-- The values of the form on the standard basis. -/
private def latticeForm (i j : I) : ℚ :=
  B.latticeQuiver.fullMatrix j i / B.fzToLatticeWeight j

private theorem latticeForm_mul_weight (i j : I) :
    B.latticeForm i j * B.fzToLatticeWeight j = B.latticeQuiver.fullMatrix j i :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (B.fzToLatticeWeight_pos j).ne')

private theorem latticeForm_skew (i j : I) : B.latticeForm i j = -B.latticeForm j i := by
  have h := B.latticeQuiver.isSkewSymmetrizer_fullMatrix.transpose_of_mul_eq
    (s := fun i ↦ (B.fzToLatticeWeight i : ℚ))
    (fun i ↦ Nat.cast_pos.mpr (B.fzToLatticeWeight_pos i))
    (fun i j _ ↦ by simp only [weight_mul_latticeQuiver_weight])
  rw [latticeForm, latticeForm, ← neg_div, div_eq_div_iff (h.pos j).ne' (h.pos i).ne']
  simpa [mul_comm] using h.mul_apply i j

private theorem latticeForm_mul_weight_den_eq_one (i j : I)
    (h : i ∈ Set.range row ∨ j ∈ Set.range row) :
    (B.latticeForm i j * B.fzToLatticeWeight j).den = 1 := by
  rw [latticeForm_mul_weight]
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := h
  · obtain ⟨n, hn⟩ := B.latticeQuiver.exists_intCast_eq_fullMatrix_col j k
    rw [← hn, Rat.den_intCast]
  · obtain ⟨n, hn⟩ := B.latticeQuiver.exists_intCast_eq_fullMatrix_row k i
    rw [← hn, Rat.den_intCast]

variable [Finite I]

/-- The skew lattice datum on `I → ℤ` of an extended exchange matrix. The mutable standard basis
vectors span the unfrozen sublattice, and the standard basis vectors multiplied by
`fzToLatticeWeight` span the dual sublattice. The form satisfies
`{e (row k), e i} = B i k / d i` and vanishes on pairs of frozen basis vectors. -/
def fzToLatticeDatum : SkewLatticeDatum (I → ℤ) :=
  SkewLatticeDatum.ofBasis (Pi.basisFun ℤ I) (Set.range row) B.fzToLatticeWeight B.latticeForm
    B.fzToLatticeWeight_pos B.latticeForm_skew B.latticeForm_mul_weight_den_eq_one

/-- The standard basis of `I → ℤ`, adapted to the skew lattice datum of an extended exchange
matrix. -/
def fzToLattice : B.fzToLatticeDatum.AdaptedBasis I :=
  SkewLatticeDatum.AdaptedBasis.ofBasis _ _ _ _ _ _ _

@[simp]
theorem fzToLattice_basis : B.fzToLattice.basis = Pi.basisFun ℤ I :=
  SkewLatticeDatum.AdaptedBasis.ofBasis_basis ..

@[simp]
theorem fzToLattice_unfrozenIndex : B.fzToLattice.unfrozenIndex = Set.range row :=
  SkewLatticeDatum.AdaptedBasis.ofBasis_unfrozenIndex ..

@[simp]
theorem fzToLattice_weight : B.fzToLattice.weight = B.fzToLatticeWeight :=
  SkewLatticeDatum.AdaptedBasis.ofBasis_weight ..

/-- A vector lies in the unfrozen sublattice exactly when its frozen coordinates vanish. -/
theorem mem_fzToLatticeDatum_unfrozen_iff {x : I → ℤ} :
    x ∈ B.fzToLatticeDatum.unfrozen ↔ ∀ i ∉ Set.range row, x i = 0 := by
  rw [B.fzToLattice.mem_unfrozen_iff, fzToLattice_basis, fzToLattice_unfrozenIndex]
  simp only [Pi.basisFun_repr, ne_eq, not_imp_comm]

/-- A vector lies in the dual sublattice exactly when each coordinate is divisible by its
weight. -/
theorem mem_fzToLatticeDatum_dualSublattice_iff {x : I → ℤ} :
    x ∈ B.fzToLatticeDatum.dualSublattice ↔ ∀ i, (B.fzToLatticeWeight i : ℤ) ∣ x i := by
  rw [B.fzToLattice.mem_dualSublattice_iff, fzToLattice_basis, fzToLattice_weight]
  simp only [Pi.basisFun_repr]

private theorem fzToLatticeDatum_form (i j : I) :
    B.fzToLatticeDatum.form (Pi.basisFun ℤ I i) (Pi.basisFun ℤ I j) = B.latticeForm i j :=
  SkewLatticeDatum.ofBasis_form_basis ..

private theorem fzToLatticeDatum_form_basisFun_row (k : K) (i : I) :
    B.fzToLatticeDatum.form (Pi.basisFun ℤ I (row k)) (Pi.basisFun ℤ I i) =
      B.matrix i k / B.fzToLatticeWeight i := by
  rw [fzToLatticeDatum_form, latticeForm, B.latticeQuiver.fullMatrix_apply_col i k, latticeQuiver]

private theorem fzToLatticeDatum_form_basisFun_of_notMem_range {i j : I}
    (hi : i ∉ Set.range row) (hj : j ∉ Set.range row) :
    B.fzToLatticeDatum.form (Pi.basisFun ℤ I i) (Pi.basisFun ℤ I j) = 0 := by
  rw [fzToLatticeDatum_form, latticeForm,
    B.latticeQuiver.fullMatrix_apply_frozen ⟨j, hj⟩ ⟨i, hi⟩]
  simp [latticeQuiver]

/-- Pairing a mutable basis vector with any basis vector gives the entry of the exchange matrix
divided by the weight. -/
@[simp]
theorem fzToLatticeDatum_form_single_row [DecidableEq I] (k : K) (i : I) :
    B.fzToLatticeDatum.form (Pi.single (row k) 1) (Pi.single i 1) =
      B.matrix i k / B.fzToLatticeWeight i := by
  simpa only [Pi.basisFun_apply] using B.fzToLatticeDatum_form_basisFun_row k i

/-- Pairing a frozen basis vector with a mutable one gives the negated entry of the exchange
matrix. -/
@[simp]
theorem fzToLatticeDatum_form_single_of_notMem_range_row [DecidableEq I] {i : I}
    (hi : i ∉ Set.range row) (k : K) :
    B.fzToLatticeDatum.form (Pi.single i 1) (Pi.single (row k) 1) = -(B.matrix i k : ℚ) := by
  rw [SkewLatticeDatum.form_skew, fzToLatticeDatum_form_single_row,
    B.fzToLatticeWeight_of_notMem_range hi, Nat.cast_one, div_one]

/-- The form vanishes on pairs of frozen basis vectors. -/
@[simp]
theorem fzToLatticeDatum_form_single_of_notMem_range [DecidableEq I] {i j : I}
    (hi : i ∉ Set.range row) (hj : j ∉ Set.range row) :
    B.fzToLatticeDatum.form (Pi.single i 1) (Pi.single j 1) = 0 := by
  simpa only [Pi.basisFun_apply] using B.fzToLatticeDatum_form_basisFun_of_notMem_range hi hj

/-- A mutable row of the lattice matrix is the corresponding column of the exchange matrix. -/
@[simp]
theorem exchangeMatrix_fzToLattice_row (k : K) (i : I) :
    B.fzToLattice.exchangeMatrix (row k) i = B.matrix i k := by
  rw [SkewLatticeDatum.AdaptedBasis.exchangeMatrix_apply, fzToLattice_basis, fzToLattice_weight,
    fzToLatticeDatum_form_basisFun_row,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (B.fzToLatticeWeight_pos i).ne')]

/-- In a frozen row and a mutable column, the lattice matrix is the negated entry of the exchange
matrix multiplied by the mutable weight. -/
@[simp]
theorem exchangeMatrix_fzToLattice_apply_col_of_notMem_range {i : I}
    (hi : i ∉ Set.range row) (k : K) :
    B.fzToLattice.exchangeMatrix i (row k) = -(B.fzToLatticeWeight (row k) * B.matrix i k) := by
  simpa [B.fzToLatticeWeight_of_notMem_range hi] using
    B.fzToLattice.isSkewSymmetrizer_exchangeMatrix.mul_apply i (row k)

/-- The lattice matrix vanishes on pairs of frozen indices. -/
@[simp]
theorem exchangeMatrix_fzToLattice_of_notMem_range {i j : I} (hi : i ∉ Set.range row)
    (hj : j ∉ Set.range row) : B.fzToLattice.exchangeMatrix i j = 0 := by
  rw [SkewLatticeDatum.AdaptedBasis.exchangeMatrix_apply, fzToLattice_basis,
    B.fzToLatticeDatum_form_basisFun_of_notMem_range hi hj, zero_mul]

/-! ### Recovering the exchange matrix -/

/-- The mutable indices of an exchange matrix are the unfrozen indices of its lattice basis. -/
def unfrozenIndexEquiv : K ≃ B.fzToLattice.unfrozenIndex :=
  (Equiv.ofInjective row row.injective).trans (Set.equivOfEq B.fzToLattice_unfrozenIndex.symm)

/-- The mutable index `k` corresponds to the unfrozen index `row k`. -/
@[simp]
theorem coe_unfrozenIndexEquiv (k : K) : (B.unfrozenIndexEquiv k : I) = row k := (rfl)

/-- The extended matrix of `fzToLattice` is the original matrix. -/
@[simp↓]
theorem latticeToFZ_fzToLattice_matrix (i : I) (k : K) :
    B.fzToLattice.latticeToFZ.matrix i (B.unfrozenIndexEquiv k) = B.matrix i k := by
  apply Int.cast_injective (α := ℚ)
  rw [SkewLatticeDatum.AdaptedBasis.intCast_latticeToFZ_matrix, coe_unfrozenIndexEquiv,
    exchangeMatrix_fzToLattice_row]

end Finite

section Fintype

variable [Finite I]

/-- When `K` is nonempty, the least common multiple of the mutable weights of `fzToLattice` is the
least common multiple of the symmetrizer divided by its greatest common divisor. -/
theorem unfrozenWeightLcm_fzToLattice [Fintype K] [Nonempty K] :
    B.fzToLattice.unfrozenWeightLcm =
      B.symmetrizerLcm / Finset.univ.gcd fun k ↦ (B.symmetrizer k).natAbs := by
  rw [← Finset.lcm_div_eq_div_gcd Finset.univ_nonempty
    fun k _ ↦ B.natAbs_symmetrizer_dvd_symmetrizerLcm k]
  refine Nat.dvd_right_iff_eq.mp fun n ↦ ?_
  rw [SkewLatticeDatum.AdaptedBasis.unfrozenWeightLcm_dvd_iff, Finset.lcm_dvd_iff,
    ← B.unfrozenIndexEquiv.forall_congr_right]
  simp

/-- The symmetrizer of the exchange matrix of `fzToLattice` is the original one divided by its
greatest common divisor. -/
@[simp↓]
theorem latticeToFZ_fzToLattice_symmetrizer [Fintype K] (k : K) :
    B.fzToLattice.latticeToFZ.symmetrizer (B.unfrozenIndexEquiv k) =
      B.symmetrizer k / Finset.univ.gcd B.symmetrizer := by
  have : Nonempty K := ⟨k⟩
  have hs (k : K) : ((B.symmetrizer k).natAbs : ℤ) = B.symmetrizer k :=
    Int.natAbs_of_nonneg (B.symmetrizer_pos k).le
  have hk := B.natAbs_symmetrizer_dvd_symmetrizerLcm k
  have h : B.symmetrizerLcm / (Finset.univ.gcd fun k ↦ (B.symmetrizer k).natAbs) /
      (B.symmetrizerLcm / (B.symmetrizer k).natAbs) =
        (B.symmetrizer k).natAbs / Finset.univ.gcd fun k ↦ (B.symmetrizer k).natAbs := by
    rw [Nat.div_right_comm, Nat.div_div_self hk B.symmetrizerLcm_pos.ne']
  rw [SkewLatticeDatum.AdaptedBasis.latticeToFZ_symmetrizer, unfrozenWeightLcm_fzToLattice,
    fzToLattice_weight, coe_unfrozenIndexEquiv, fzToLatticeWeight_row, h, Int.natCast_ediv,
    Finset.natCast_gcd]
  simp only [hs]

/-- The exchange matrix of `fzToLattice` is the original one, with the same symmetrizer, exactly
when there are no mutable indices or the symmetrizer has greatest common divisor one. -/
theorem latticeToFZ_fzToLattice_eq_reindex_iff [Fintype K] :
    B.fzToLattice.latticeToFZ =
        reindex (.refl I) B.unfrozenIndexEquiv (fun k ↦ by simp) B ↔
      IsEmpty K ∨ Finset.univ.gcd B.symmetrizer = 1 := by
  constructor
  · intro h
    refine (isEmpty_or_nonempty K).imp_right fun ⟨k⟩ ↦ ?_
    have hk := B.latticeToFZ_fzToLattice_symmetrizer k
    rw [h, reindex_symmetrizer, Function.comp_apply, Equiv.symm_apply_apply] at hk
    have hmul := Int.mul_ediv_cancel' (Finset.gcd_dvd (f := B.symmetrizer) (Finset.mem_univ k))
    rw [← hk] at hmul
    exact mul_right_cancel₀ (B.symmetrizer_pos k).ne' (hmul.trans (one_mul _).symm)
  · intro h
    ext i j
    · obtain ⟨k, rfl⟩ := B.unfrozenIndexEquiv.surjective j
      simp
    · obtain ⟨k, rfl⟩ := B.unfrozenIndexEquiv.surjective i
      rcases h with h | h
      · exact h.elim k
      · simp [h]

end Fintype

/-! ### Relabelling -/

section Reindex

variable [Finite I] [Finite K] {I' K' : Type*} [Finite I'] [Finite K'] {row' : K' ↪ I'}
  (eI : I ≃ I') (eK : K ≃ K') (h : ∀ k, eI (row k) = row' (eK k))

omit [Finite I] [Finite I'] in
/-- The weights of a relabelled exchange matrix are the relabelled weights. -/
@[simp]
theorem fzToLatticeWeight_reindex (i : I) :
    (reindex eI eK h B).fzToLatticeWeight (eI i) = B.fzToLatticeWeight i := by
  by_cases hi : i ∈ Set.range row
  · obtain ⟨k, rfl⟩ := hi
    simp [h]
  · rw [B.fzToLatticeWeight_of_notMem_range hi, fzToLatticeWeight_of_notMem_range]
    rwa [eI.apply_mem_range_iff_of_comm eK h]

private theorem fzToLatticeDatum_form_reindex_row (k : K) (i : I) :
    (reindex eI eK h B).fzToLatticeDatum.form (Pi.basisFun ℤ I' (eI (row k)))
        (Pi.basisFun ℤ I' (eI i)) =
      B.fzToLatticeDatum.form (Pi.basisFun ℤ I (row k)) (Pi.basisFun ℤ I i) := by
  rw [h, fzToLatticeDatum_form_basisFun_row, fzToLatticeDatum_form_basisFun_row,
    fzToLatticeWeight_reindex]
  simp

private theorem fzToLatticeDatum_form_reindex (i j : I) :
    (reindex eI eK h B).fzToLatticeDatum.form (Pi.basisFun ℤ I' (eI i))
        (Pi.basisFun ℤ I' (eI j)) =
      B.fzToLatticeDatum.form (Pi.basisFun ℤ I i) (Pi.basisFun ℤ I j) := by
  by_cases hi : i ∈ Set.range row
  · obtain ⟨k, rfl⟩ := hi
    exact B.fzToLatticeDatum_form_reindex_row eI eK h k j
  by_cases hj : j ∈ Set.range row
  · obtain ⟨k, rfl⟩ := hj
    rw [SkewLatticeDatum.form_skew, SkewLatticeDatum.form_skew _ (Pi.basisFun ℤ I i),
      B.fzToLatticeDatum_form_reindex_row eI eK h k i]
  · rw [B.fzToLatticeDatum_form_basisFun_of_notMem_range hi hj,
      fzToLatticeDatum_form_basisFun_of_notMem_range] <;>
      rwa [eI.apply_mem_range_iff_of_comm eK h]

/-- Relabelling the rows and columns of an exchange matrix gives an isomorphic skew lattice
datum, by the linear equivalence relabelling the standard basis. -/
def fzToLatticeDatumReindex :
    B.fzToLatticeDatum.Equiv (reindex eI eK h B).fzToLatticeDatum :=
  B.fzToLattice.datumEquiv (reindex eI eK h B).fzToLattice eI
    (fun i ↦ by simpa using eI.apply_mem_range_iff_of_comm eK h i) (fun i ↦ by simp)
    (fun i j ↦ by simpa only [fzToLattice_basis] using B.fzToLatticeDatum_form_reindex eI eK h i j)

/-- The relabelling isomorphism relabels coordinates. -/
@[simp]
theorem fzToLatticeDatumReindex_apply (x : I → ℤ) (i : I) :
    B.fzToLatticeDatumReindex eI eK h x (eI i) = x i := by
  rw [fzToLatticeDatumReindex]
  simpa using B.fzToLattice.repr_datumEquiv_apply (reindex eI eK h B).fzToLattice eI _ _ _ x i

end Reindex

end TauCeti.ExchangeMatrix
