/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.Algebra.Cluster.AdaptedBasis.ExchangeMatrix

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.GCDMonoid.Finset
import TauCeti.LinearAlgebra.Basis.SMul

/-!
# Adapted lattice bases from extended exchange matrices

An extended exchange matrix `B` with rows indexed by a finite type `I`, mutable columns
indexed by a set `U ⊆ I` and a symmetrizer `(s_k)` determines a skew lattice datum on the free
lattice `ℤ^I` together with an adapted basis, the standard one. With `L = lcm(s_k)`, the weights
are `d_k = L / s_k` at mutable indices and `d_j = 1` at frozen ones, the unfrozen sublattice is
spanned by the mutable basis vectors, the dual sublattice by the `d_i e_i`, and the skew form is
determined by `{e_k, e_i} = B_ik / d_i` for mutable `k`, skew-symmetry, and the vanishing of the
form between frozen basis vectors.

This construction, `TauCeti.ExchangeMatrix.fzToLattice`, is a right inverse of
`TauCeti.SkewLatticeDatum.AdaptedBasis.latticeToFZ` on matrices. The symmetrizer of
`latticeToFZ` is always the least common multiple of the mutable weights divided by `d_k`, so it
has greatest common divisor one; accordingly the round trip divides `(s_k)` by its greatest
common divisor, and it is the identity exactly when this divisor is one (for a nonempty mutable
set). When there is a mutable index, the mutable weights of `fzToLattice` are coprime.

The frozen–frozen block of the form and the frozen weights are not functions of `B`; this
construction chooses the zero form and unit weights there.

## Main definitions

* `TauCeti.ExchangeMatrix.symmetrizerLcm`: the least common multiple of the symmetrizer.
* `TauCeti.ExchangeMatrix.latticeWeight`: the weights `d_i`.
* `TauCeti.ExchangeMatrix.latticeForm`: the Gram matrix `{e_i, e_j}` of the skew form.
* `TauCeti.ExchangeMatrix.latticeDatum`: the skew lattice datum on `ℤ^I`.
* `TauCeti.ExchangeMatrix.fzToLattice`: the standard basis of `ℤ^I` as an adapted basis.

## Main results

* `TauCeti.ExchangeMatrix.fzToLattice_exchangeMatrix_of_mem`: the mutable rows of the lattice
  exchange matrix `ε_ij = {e_i, e_j} d_j` form the transpose of `B`.
* `TauCeti.ExchangeMatrix.gcd_latticeWeight_eq_one`: a nonempty family of mutable weights is
  coprime.
* `TauCeti.ExchangeMatrix.latticeToFZ_fzToLattice_matrix`,
  `TauCeti.ExchangeMatrix.latticeToFZ_fzToLattice_symmetrizer`: the round trip keeps the matrix
  and divides the symmetrizer by its greatest common divisor.
* `TauCeti.ExchangeMatrix.latticeToFZ_fzToLattice`,
  `TauCeti.ExchangeMatrix.latticeToFZ_fzToLattice_eq_self_iff`: `latticeToFZ ∘ fzToLattice` is
  the identity on exchange matrices whose symmetrizer has greatest common divisor one.

## References

* M. Gross, P. Hacking and S. Keel, *Birational geometry of cluster algebras*,
  Algebraic Geometry 2 (2015), §2.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §2.
-/

public section

noncomputable section

namespace TauCeti.ExchangeMatrix

section Lcm

variable {I K : Type*} {row : K ↪ I} (B : ExchangeMatrix row) [Fintype K]

/-- The least common multiple of the (positive) symmetrizer of an exchange matrix, equal to one
when there are no mutable indices. -/
def symmetrizerLcm : ℕ :=
  Finset.univ.lcm fun k ↦ (B.symmetrizer k).toNat

/-- Unfolding lemma for `symmetrizerLcm`. -/
theorem symmetrizerLcm_def :
    B.symmetrizerLcm = Finset.univ.lcm fun k ↦ (B.symmetrizer k).toNat := (rfl)

/-- The least common multiple divides exactly the common multiples of the symmetrizer. -/
theorem symmetrizerLcm_dvd_iff {n : ℕ} :
    B.symmetrizerLcm ∣ n ↔ ∀ k, B.symmetrizer k ∣ n := by
  simp only [symmetrizerLcm_def, Finset.lcm_dvd_iff, Finset.mem_univ, true_implies]
  refine forall_congr' fun k ↦ ?_
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (B.symmetrizer_pos k).le]

/-- Every entry of the symmetrizer divides its least common multiple. -/
theorem symmetrizer_dvd_symmetrizerLcm (k : K) : B.symmetrizer k ∣ B.symmetrizerLcm :=
  B.symmetrizerLcm_dvd_iff.mp dvd_rfl k

/-- With no mutable indices the least common multiple of the symmetrizer is one. -/
@[simp]
theorem symmetrizerLcm_eq_one_of_isEmpty [IsEmpty K] : B.symmetrizerLcm = 1 := by
  simp [symmetrizerLcm_def]

/-- The least common multiple of the symmetrizer is positive. -/
theorem symmetrizerLcm_pos : 0 < B.symmetrizerLcm :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun k _ ↦
    Int.toNat_eq_zero.not.mpr (B.symmetrizer_pos k).not_ge)

/-- The greatest common divisor of the symmetrizer, computed in `ℕ`. -/
private theorem gcd_symmetrizer_eq_natCast :
    Finset.univ.gcd B.symmetrizer =
      ((Finset.univ.gcd fun k ↦ (B.symmetrizer k).toNat : ℕ) : ℤ) := by
  rw [Finset.natCast_gcd]
  exact congrArg _ (funext fun k ↦ (Int.toNat_of_nonneg (B.symmetrizer_pos k).le).symm)

end Lcm

variable {I : Type*} [Fintype I] {U : Set I} [DecidablePred (· ∈ U)]
  (B : ExchangeMatrix (Function.Embedding.subtype (· ∈ U)))

/-- The weights of the lattice presentation of an extended exchange matrix: `L / s_k` at a
mutable index `k`, where `L` is the least common multiple of the symmetrizer `(s_k)`, and `1` at
a frozen index. -/
def latticeWeight (i : I) : ℕ :=
  if h : i ∈ U then B.symmetrizerLcm / (B.symmetrizer ⟨i, h⟩).toNat else 1

/-- At a mutable index `k` the weight is `L / s_k`. -/
theorem latticeWeight_of_mem {i : I} (hi : i ∈ U) :
    B.latticeWeight i = B.symmetrizerLcm / (B.symmetrizer ⟨i, hi⟩).toNat := by
  simp [latticeWeight, hi]

/-- At a frozen index the weight is one. -/
@[simp]
theorem latticeWeight_of_notMem {i : I} (hi : i ∉ U) : B.latticeWeight i = 1 := by
  simp [latticeWeight, hi]

private theorem latticeWeight_mul_toNat_symmetrizer (k : {i // i ∈ U}) :
    B.latticeWeight k * (B.symmetrizer k).toNat = B.symmetrizerLcm := by
  rw [B.latticeWeight_of_mem k.property, Nat.div_mul_cancel]
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (B.symmetrizer_pos k).le]
  exact B.symmetrizer_dvd_symmetrizerLcm k

/-- At a mutable index the weight times the symmetrizer is the least common multiple. -/
theorem natCast_latticeWeight_mul_symmetrizer (k : {i // i ∈ U}) :
    (B.latticeWeight k : ℤ) * B.symmetrizer k = B.symmetrizerLcm := by
  rw [← B.latticeWeight_mul_toNat_symmetrizer k, Nat.cast_mul,
    Int.toNat_of_nonneg (B.symmetrizer_pos k).le]

/-- The weights of the lattice presentation are positive. -/
theorem latticeWeight_pos (i : I) : 0 < B.latticeWeight i := by
  by_cases hi : i ∈ U
  · refine Nat.pos_of_ne_zero fun h ↦ B.symmetrizerLcm_pos.ne' ?_
    rw [← B.latticeWeight_mul_toNat_symmetrizer ⟨i, hi⟩, h, zero_mul]
  · simp [hi]

/-- The mutable weights, as the cofactors `L / s_k` of the symmetrizer in its least common
multiple. -/
private theorem latticeWeight_comp_coe :
    (fun k : {i // i ∈ U} ↦ B.latticeWeight k) =
      fun k ↦ (Finset.univ.lcm fun l ↦ (B.symmetrizer l).toNat) / (B.symmetrizer k).toNat :=
  funext fun k ↦ by rw [B.latticeWeight_of_mem k.property, symmetrizerLcm_def]

/-- When there is a mutable index, the mutable weights of the lattice presentation are
coprime. -/
theorem gcd_latticeWeight_eq_one (hU : U.Nonempty) :
    (Finset.univ : Finset {i // i ∈ U}).gcd (fun k ↦ B.latticeWeight k) = 1 := by
  rw [latticeWeight_comp_coe]
  exact Finset.gcd_lcm_div_eq_one (Finset.univ_nonempty_iff.mpr hU.to_subtype)
    fun k _ ↦ Int.toNat_eq_zero.not.mpr (B.symmetrizer_pos k).not_ge

/-- The Gram matrix `{e_i, e_j}` of the skew form of the lattice presentation: `B_ji / d_j` for
mutable `i`, `-B_ij / d_i` for frozen `i` and mutable `j`, and zero between frozen indices. -/
def latticeForm : Matrix I I ℚ :=
  Matrix.of fun i j ↦
    if hi : i ∈ U then (B.matrix j ⟨i, hi⟩ : ℚ) / B.latticeWeight j
    else if hj : j ∈ U then -((B.matrix i ⟨j, hj⟩ : ℚ) / B.latticeWeight i) else 0

/-- A mutable row of the Gram matrix: `{e_i, e_j} = B_ji / d_j`. -/
@[simp]
theorem latticeForm_apply_of_mem {i : I} (hi : i ∈ U) (j : I) :
    B.latticeForm i j = (B.matrix j ⟨i, hi⟩ : ℚ) / B.latticeWeight j := by
  simp [latticeForm, hi]

/-- A frozen row of the Gram matrix at a mutable column: `{e_i, e_j} = -B_ij`. -/
@[simp]
theorem latticeForm_apply_of_notMem_of_mem {i j : I} (hi : i ∉ U) (hj : j ∈ U) :
    B.latticeForm i j = -(B.matrix i ⟨j, hj⟩ : ℚ) := by
  simp [latticeForm, hi, hj]

/-- The Gram matrix vanishes between frozen indices. -/
@[simp]
theorem latticeForm_apply_of_notMem_of_notMem {i j : I} (hi : i ∉ U) (hj : j ∉ U) :
    B.latticeForm i j = 0 := by
  simp [latticeForm, hi, hj]

/-- The Gram matrix of the lattice presentation is skew-symmetric. -/
theorem latticeForm_apply_eq_neg (i j : I) : B.latticeForm i j = -B.latticeForm j i := by
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
  · rw [B.latticeForm_apply_of_mem hi, B.latticeForm_apply_of_mem hj]
    have hdi := B.natCast_latticeWeight_mul_symmetrizer ⟨i, hi⟩
    have hdj := B.natCast_latticeWeight_mul_symmetrizer ⟨j, hj⟩
    have hs := B.symmetrizer_mul_matrix ⟨i, hi⟩ ⟨j, hj⟩
    have hsi := (B.symmetrizer_pos ⟨i, hi⟩).ne'
    have hsj := (B.symmetrizer_pos ⟨j, hj⟩).ne'
    simp only [Function.Embedding.subtype_apply] at hs
    have hdi' : (B.latticeWeight i : ℚ) * B.symmetrizer ⟨i, hi⟩ = B.symmetrizerLcm := by
      exact_mod_cast hdi
    have hdj' : (B.latticeWeight j : ℚ) * B.symmetrizer ⟨j, hj⟩ = B.symmetrizerLcm := by
      exact_mod_cast hdj
    have hs' : (B.symmetrizer ⟨i, hi⟩ : ℚ) * B.matrix i ⟨j, hj⟩ =
        -((B.symmetrizer ⟨j, hj⟩ : ℚ) * B.matrix j ⟨i, hi⟩) := by
      exact_mod_cast hs
    -- Both sides have the common denominator `L = d_i s_i = d_j s_j`.
    rw [← mul_div_mul_right _ _ (Int.cast_ne_zero.mpr hsj), hdj',
      ← mul_div_mul_right _ (B.latticeWeight i : ℚ) (Int.cast_ne_zero.mpr hsi), hdi', ← neg_div]
    congr 1
    linear_combination hs'
  · rw [B.latticeForm_apply_of_mem hi, B.latticeForm_apply_of_notMem_of_mem hj hi,
      B.latticeWeight_of_notMem hj]
    simp
  · rw [B.latticeForm_apply_of_mem hj, B.latticeForm_apply_of_notMem_of_mem hi hj,
      B.latticeWeight_of_notMem hi]
    simp
  · simp [hi, hj]

/-- Multiplying a column of the Gram matrix at a mutable index by its weight gives an
integer. -/
private theorem exists_latticeForm_mul_latticeWeight_eq (i : I) {j : I} (hj : j ∈ U) :
    ∃ n : ℤ, B.latticeForm i j * B.latticeWeight j = n := by
  by_cases hi : i ∈ U
  · refine ⟨B.matrix j ⟨i, hi⟩, ?_⟩
    rw [B.latticeForm_apply_of_mem hi, div_mul_cancel₀]
    exact_mod_cast (B.latticeWeight_pos j).ne'
  · exact ⟨-(B.matrix i ⟨j, hj⟩ * B.latticeWeight j), by
      rw [B.latticeForm_apply_of_notMem_of_mem hi hj]
      push_cast
      ring⟩

variable [DecidableEq I]

/-- The bilinear form of the Gram matrix takes an integer value on a pair of integer vectors
when every term of its double sum is an integer. -/
private theorem den_toLinearMap₂'_latticeForm_eq_one (x y : I → ℤ)
    (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → ∃ n : ℤ, (x i * y j : ℤ) * B.latticeForm i j = n) :
    (Matrix.toLinearMap₂' ℤ B.latticeForm x y).den = 1 := by
  suffices hmem : Matrix.toLinearMap₂' ℤ B.latticeForm x y ∈ (Int.castAddHom ℚ).range by
    obtain ⟨n, hn⟩ := hmem
    rw [← hn, Int.coe_castAddHom, Rat.den_intCast]
  rw [Matrix.toLinearMap₂'_apply]
  refine AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.sum_mem _ fun j _ ↦ ?_
  by_cases hx : x i = 0
  · simp [hx]
  by_cases hy : y j = 0
  · simp [hy]
  obtain ⟨n, hn⟩ := h i j hx hy
  refine ⟨n, ?_⟩
  rw [Int.coe_castAddHom, ← hn, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc]
  push_cast
  ring

/-- The bilinear form of the Gram matrix is skew-symmetric. -/
private theorem toLinearMap₂'_latticeForm_skew (x y : I → ℤ) :
    Matrix.toLinearMap₂' ℤ B.latticeForm x y = -Matrix.toLinearMap₂' ℤ B.latticeForm y x := by
  simp only [Matrix.toLinearMap₂'_apply, zsmul_eq_mul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [B.latticeForm_apply_eq_neg j i]
  ring

/-- Integrality of the form on the span of the mutable basis vectors against the span of the
weighted basis vectors. -/
private theorem den_toLinearMap₂'_latticeForm_eq_one_of_mem {x y : I → ℤ}
    (hx : x ∈ Submodule.span ℤ (Pi.basisFun ℤ I '' U))
    (hy : y ∈ Submodule.span ℤ (Set.range fun i ↦ B.latticeWeight i • Pi.basisFun ℤ I i)) :
    (Matrix.toLinearMap₂' ℤ B.latticeForm x y).den = 1 :=
  B.den_toLinearMap₂'_latticeForm_eq_one x y fun i j hxi _ ↦ by
    have hi := (Pi.basisFun ℤ I).mem_span_image.mp hx (by simpa using hxi)
    obtain ⟨t, ht⟩ : (B.latticeWeight j : ℤ) ∣ y j := by
      simpa using (Pi.basisFun ℤ I).dvd_repr_of_mem_span_smul (fun i ↦ (B.latticeWeight i : ℤ))
        (by simpa only [natCast_zsmul] using hy) j
    refine ⟨x i * t * B.matrix j ⟨i, hi⟩, ?_⟩
    rw [B.latticeForm_apply_of_mem hi, ht]
    have hw : (B.latticeWeight j : ℚ) ≠ 0 := by exact_mod_cast (B.latticeWeight_pos j).ne'
    push_cast
    field_simp

/-- Integrality of the form on all of `ℤ^I` against vectors in both spans. -/
private theorem den_toLinearMap₂'_latticeForm_eq_one_of_mem_inf (x : I → ℤ) {y : I → ℤ}
    (hy : y ∈ Submodule.span ℤ (Pi.basisFun ℤ I '' U) ⊓
      Submodule.span ℤ (Set.range fun i ↦ B.latticeWeight i • Pi.basisFun ℤ I i)) :
    (Matrix.toLinearMap₂' ℤ B.latticeForm x y).den = 1 :=
  B.den_toLinearMap₂'_latticeForm_eq_one x y fun i j _ hyj ↦ by
    have hj := (Pi.basisFun ℤ I).mem_span_image.mp hy.1 (by simpa using hyj)
    obtain ⟨t, ht⟩ : (B.latticeWeight j : ℤ) ∣ y j := by
      simpa using (Pi.basisFun ℤ I).dvd_repr_of_mem_span_smul (fun i ↦ (B.latticeWeight i : ℤ))
        (by simpa only [natCast_zsmul] using (Submodule.mem_inf.mp hy).2) j
    obtain ⟨n, hn⟩ := B.exists_latticeForm_mul_latticeWeight_eq i hj
    refine ⟨x i * t * n, ?_⟩
    rw [ht]
    push_cast
    rw [← hn]
    ring

/-- The skew lattice datum on `ℤ^I` of an extended exchange matrix: the unfrozen sublattice is
spanned by the mutable standard basis vectors, the dual sublattice by the weighted standard basis
vectors `d_i e_i`, and the skew form has Gram matrix `latticeForm`. -/
def latticeDatum : SkewLatticeDatum (I → ℤ) where
  unfrozen := Submodule.span ℤ (Pi.basisFun ℤ I '' U)
  unfrozen_saturated := Submodule.isClosed_saturation_iff.mpr fun r hr x hrx ↦ by
    rw [Module.Basis.mem_span_image] at hrx ⊢
    intro i hi
    refine hrx ?_
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, map_smul, smul_apply,
      Pi.basisFun_repr, smul_eq_mul] at hi ⊢
    exact mul_ne_zero (nonZeroDivisors.ne_zero hr) hi
  dualSublattice := Submodule.span ℤ (Set.range fun i ↦ B.latticeWeight i • Pi.basisFun ℤ I i)
  dualSublattice_finiteIndex := by
    simpa only [natCast_zsmul] using (Pi.basisFun ℤ I).finiteIndex_span_smul
      (w := fun i ↦ (B.latticeWeight i : ℤ)) fun i ↦ by simpa using (B.latticeWeight_pos i).ne'
  form := Matrix.toLinearMap₂' ℤ B.latticeForm
  form_skew := B.toLinearMap₂'_latticeForm_skew
  form_unfrozen_dualSublattice_den_eq_one := B.den_toLinearMap₂'_latticeForm_eq_one_of_mem
  form_unfrozen_inf_dualSublattice_den_eq_one := B.den_toLinearMap₂'_latticeForm_eq_one_of_mem_inf

/-- The unfrozen sublattice of `latticeDatum` is spanned by the mutable standard basis
vectors. -/
theorem latticeDatum_unfrozen :
    B.latticeDatum.unfrozen = Submodule.span ℤ (Pi.basisFun ℤ I '' U) := (rfl)

/-- The dual sublattice of `latticeDatum` is spanned by the weighted standard basis vectors. -/
theorem latticeDatum_dualSublattice :
    B.latticeDatum.dualSublattice =
      Submodule.span ℤ (Set.range fun i ↦ B.latticeWeight i • Pi.basisFun ℤ I i) := (rfl)

/-- A vector lies in the unfrozen sublattice of `latticeDatum` exactly when its frozen
coordinates vanish. -/
theorem mem_latticeDatum_unfrozen_iff {x : I → ℤ} :
    x ∈ B.latticeDatum.unfrozen ↔ ∀ i ∉ U, x i = 0 := by
  rw [latticeDatum_unfrozen, Module.Basis.mem_span_image]
  simp [Set.subset_def, not_imp_comm]

/-- A vector lies in the dual sublattice of `latticeDatum` exactly when each coordinate `x_i` is
divisible by the weight `d_i`. -/
theorem mem_latticeDatum_dualSublattice_iff {x : I → ℤ} :
    x ∈ B.latticeDatum.dualSublattice ↔ ∀ i, (B.latticeWeight i : ℤ) ∣ x i := by
  rw [latticeDatum_dualSublattice]
  simpa only [natCast_zsmul, Pi.basisFun_repr] using
    (Pi.basisFun ℤ I).mem_span_smul_iff (fun i ↦ (B.latticeWeight i : ℤ)) (x := x)

/-- The skew form of `latticeDatum` is the bilinear form of the Gram matrix `latticeForm`. -/
theorem latticeDatum_form : B.latticeDatum.form = Matrix.toLinearMap₂' ℤ B.latticeForm := (rfl)

/-- The lattice presentation of an extended exchange matrix: the standard basis of `ℤ^I`, with
mutable indices `U` and weights `latticeWeight`, as an adapted basis of `latticeDatum`.

The body is exposed so that the mutable index set is definitionally `U`: the round trip
`B.fzToLattice.latticeToFZ` is then an exchange matrix of the same type as `B`. -/
@[expose, implicit_reducible]
def fzToLattice : B.latticeDatum.AdaptedBasis I where
  basis := Pi.basisFun ℤ I
  unfrozenIndex := U
  span_unfrozen := B.latticeDatum_unfrozen.symm
  weight := B.latticeWeight
  weight_pos := B.latticeWeight_pos
  span_dualSublattice := B.latticeDatum_dualSublattice.symm

@[simp]
theorem fzToLattice_basis : B.fzToLattice.basis = Pi.basisFun ℤ I := (rfl)

@[simp]
theorem fzToLattice_unfrozenIndex : B.fzToLattice.unfrozenIndex = U := (rfl)

@[simp]
theorem fzToLattice_weight : B.fzToLattice.weight = B.latticeWeight := (rfl)

/-- The skew form of `latticeDatum` on two standard basis vectors is the corresponding entry of
`latticeForm`. -/
@[simp]
theorem latticeDatum_form_single (i j : I) :
    B.latticeDatum.form (Pi.single i 1) (Pi.single j 1) = B.latticeForm i j := by
  simp [latticeDatum_form, Matrix.toLinearMap₂'_apply, Pi.single_apply]

/-- The lattice exchange matrix of the lattice presentation is `ε_ij = {e_i, e_j} d_j`. -/
theorem fzToLattice_exchangeMatrix_apply (i j : I) :
    B.fzToLattice.exchangeMatrix i j = B.latticeForm i j * B.latticeWeight j := by
  rw [SkewLatticeDatum.AdaptedBasis.exchangeMatrix_apply, fzToLattice_basis,
    Pi.basisFun_apply, Pi.basisFun_apply, latticeDatum_form_single, fzToLattice_weight]

/-- The mutable rows of the lattice exchange matrix `ε_ij = {e_i, e_j} d_j` form the transpose
of the extended exchange matrix. -/
@[simp]
theorem fzToLattice_exchangeMatrix_of_mem {i : I} (hi : i ∈ U) (j : I) :
    B.fzToLattice.exchangeMatrix i j = B.matrix j ⟨i, hi⟩ := by
  rw [fzToLattice_exchangeMatrix_apply, B.latticeForm_apply_of_mem hi, div_mul_cancel₀]
  exact_mod_cast (B.latticeWeight_pos j).ne'

/-- A frozen row of the lattice exchange matrix at a mutable column `j` is the negative of
the corresponding entry of the extended exchange matrix times the weight `d_j`. -/
@[simp]
theorem fzToLattice_exchangeMatrix_of_notMem_of_mem {i j : I} (hi : i ∉ U) (hj : j ∈ U) :
    B.fzToLattice.exchangeMatrix i j = -(B.matrix i ⟨j, hj⟩ * B.latticeWeight j : ℚ) := by
  rw [fzToLattice_exchangeMatrix_apply, B.latticeForm_apply_of_notMem_of_mem hi hj, neg_mul]

/-- The lattice exchange matrix vanishes between frozen indices. -/
@[simp]
theorem fzToLattice_exchangeMatrix_of_notMem_of_notMem {i j : I} (hi : i ∉ U) (hj : j ∉ U) :
    B.fzToLattice.exchangeMatrix i j = 0 := by
  rw [fzToLattice_exchangeMatrix_apply, B.latticeForm_apply_of_notMem_of_notMem hi hj, zero_mul]

/-- The round trip through the lattice presentation recovers the matrix of the extended exchange
matrix; its symmetrizer is recovered only up to division by its greatest common divisor
(`latticeToFZ_fzToLattice_symmetrizer`). -/
@[simp]
theorem latticeToFZ_fzToLattice_matrix : B.fzToLattice.latticeToFZ.matrix = B.matrix := by
  ext i k
  apply Int.cast_injective (α := ℚ)
  rw [SkewLatticeDatum.AdaptedBasis.intCast_latticeToFZ_matrix,
    B.fzToLattice_exchangeMatrix_of_mem k.property, Subtype.coe_eta]

/-- With a nonempty mutable set, the least common multiple of the mutable weights of the lattice
presentation is `L / gcd(s)`, the least common multiple of the symmetrizer divided by its greatest
common divisor. -/
@[simp]
theorem unfrozenWeightLcm_fzToLattice (hU : U.Nonempty) :
    B.fzToLattice.unfrozenWeightLcm =
      B.symmetrizerLcm / (Finset.univ.gcd B.symmetrizer).toNat := by
  rw [gcd_symmetrizer_eq_natCast, Int.toNat_natCast, symmetrizerLcm_def,
    ← Finset.lcm_lcm_div_eq_lcm_div_gcd (Finset.univ_nonempty_iff.mpr hU.to_subtype),
    ← B.latticeWeight_comp_coe]
  exact Nat.dvd_antisymm
    (B.fzToLattice.unfrozenWeightLcm_dvd_iff.mpr fun (l : {i // i ∈ U}) ↦
      Finset.dvd_lcm (Finset.mem_univ l))
    (Finset.lcm_dvd fun l _ ↦ B.fzToLattice.weight_dvd_unfrozenWeightLcm l)

/-- The round trip through the lattice presentation divides the symmetrizer by its greatest
common divisor. It is a `simp↓` lemma so that it fires before the general
`SkewLatticeDatum.AdaptedBasis.latticeToFZ_symmetrizer`. -/
@[simp↓]
theorem latticeToFZ_fzToLattice_symmetrizer (k : {i // i ∈ U}) :
    B.fzToLattice.latticeToFZ.symmetrizer k =
      B.symmetrizer k / Finset.univ.gcd B.symmetrizer := by
  set f : {i // i ∈ U} → ℕ := fun l ↦ (B.symmetrizer l).toNat
  have hf (l : {i // i ∈ U}) : (f l : ℤ) = B.symmetrizer l :=
    Int.toNat_of_nonneg (B.symmetrizer_pos l).le
  set G := Finset.univ.gcd f
  have hG : Finset.univ.gcd B.symmetrizer = (G : ℤ) := B.gcd_symmetrizer_eq_natCast
  -- The least common multiple of the mutable weights `L / s_l` is `L / G`.
  have hM : B.fzToLattice.unfrozenWeightLcm = Finset.univ.lcm f / G := by
    rw [B.unfrozenWeightLcm_fzToLattice ⟨k, k.property⟩, hG, Int.toNat_natCast, symmetrizerLcm_def]
  rw [SkewLatticeDatum.AdaptedBasis.latticeToFZ_symmetrizer, fzToLattice_weight, hM, hG, ← hf k,
    ← Int.natCast_div]
  congr 1
  -- With `L = d_k s_k` and `s_k = G u`, both sides are `u`.
  obtain ⟨u, hu⟩ : G ∣ f k := Finset.gcd_dvd (Finset.mem_univ k)
  have hG0 : 0 < G := Nat.pos_of_ne_zero fun h0 ↦
    (B.symmetrizer_pos k).ne' (by rw [← hf k, hu, h0, zero_mul, Nat.cast_zero])
  have hw : B.latticeWeight k = Finset.univ.lcm f / f k := congrFun B.latticeWeight_comp_coe k
  have hd0 := B.latticeWeight_pos k
  rw [hw] at hd0 ⊢
  generalize hd : Finset.univ.lcm f / f k = d at hd0
  have hL : Finset.univ.lcm f = d * f k := by
    rw [← hd, Nat.div_mul_cancel (Finset.dvd_lcm (Finset.mem_univ k))]
  rw [hL, hu, mul_left_comm, Nat.mul_div_cancel_left _ hG0, Nat.mul_div_cancel_left _ hd0,
    Nat.mul_div_cancel_left _ hG0]

/-- `latticeToFZ ∘ fzToLattice` is the identity on extended exchange matrices whose symmetrizer
has greatest common divisor one. -/
theorem latticeToFZ_fzToLattice (h : Finset.univ.gcd B.symmetrizer = 1) :
    B.fzToLattice.latticeToFZ = B :=
  ExchangeMatrix.ext B.latticeToFZ_fzToLattice_matrix
    (funext fun k ↦ by simp [h])

/-- With a nonempty mutable set, the round trip through the lattice presentation is the identity
exactly when the symmetrizer has greatest common divisor one. -/
theorem latticeToFZ_fzToLattice_eq_self_iff (hU : U.Nonempty) :
    B.fzToLattice.latticeToFZ = B ↔ Finset.univ.gcd B.symmetrizer = 1 := by
  refine ⟨fun h ↦ ?_, B.latticeToFZ_fzToLattice⟩
  obtain ⟨i, hi⟩ := hU
  have hk := congrFun (congrArg ExchangeMatrix.symmetrizer h) ⟨i, hi⟩
  rw [B.latticeToFZ_fzToLattice_symmetrizer] at hk
  obtain ⟨u, hu⟩ := Finset.gcd_dvd (f := B.symmetrizer) (Finset.mem_univ ⟨i, hi⟩)
  have hs := (B.symmetrizer_pos ⟨i, hi⟩).ne'
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact hs hu
  have hG0 : Finset.univ.gcd B.symmetrizer ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hu
    exact hs hu
  rw [hu, Int.mul_ediv_cancel_left _ hG0] at hk
  exact mul_right_cancel₀ hu0 (by rw [one_mul]; exact hk.symm)

end TauCeti.ExchangeMatrix
