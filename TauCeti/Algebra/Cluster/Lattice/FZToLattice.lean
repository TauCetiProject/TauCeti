/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Lattice.MatrixTransport

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.GCDMonoid.Finset
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Reconstructing adapted lattice bases from extended FZ exchange matrices

An extended exchange matrix `M : ExchangeMatrix row` on a finite row type `I` yields a skew
lattice datum `M.fzToLatticeDatum` on `I → ℤ` and an adapted basis `M.fzToLattice` with mutable
weights `d_k = L / |s_k|` (with `L = lcm(|s_k| : k ∈ K)` and gcd `1` when `K` is nonempty),
frozen weights `1`, and zero frozen–frozen form, satisfying `latticeToFZ ∘ fzToLattice = id`
when the symmetrizers have gcd `1` or `K` is empty (`reindex_latticeToFZ_fzToLattice`).
Relabelling rows and columns of `M` induces an equivalence of fixed lattice data
(`fzToLatticeDatumEquiv`) intertwining `fzToLattice` (`map_reindex_fzToLattice`).

## References

* M. Gross, P. Hacking, and S. Keel, *Birational geometry of cluster algebras*,
  Algebraic Geometry 2 (2015), §2.
* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1 and Appendix B.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.ExchangeMatrix

section Weights

variable {I K : Type*} [Finite I] {row : K ↪ I}

/-- The least common multiple `L = lcm(|s_k| : k ∈ K)` of the symmetrizer entries (`1` when `K`
is empty). -/
def symmetrizerLcm (M : ExchangeMatrix row) : ℕ :=
  have : Finite K := Finite.of_injective row row.injective
  letI := Fintype.ofFinite K
  Finset.univ.lcm fun k : K ↦ (M.symmetrizer k).natAbs

theorem symmetrizerLcm_pos (M : ExchangeMatrix row) : 0 < M.symmetrizerLcm := by
  have : Finite K := Finite.of_injective row row.injective
  let := Fintype.ofFinite K
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  rw [symmetrizerLcm, Finset.lcm_eq_zero_iff] at h
  obtain ⟨k, -, hk⟩ := h
  exact (M.symmetrizer_pos k).ne' (Int.natAbs_eq_zero.mp hk)

theorem natAbs_symmetrizer_dvd_symmetrizerLcm (M : ExchangeMatrix row) (k : K) :
    (M.symmetrizer k).natAbs ∣ M.symmetrizerLcm := by
  have : Finite K := Finite.of_injective row row.injective
  let := Fintype.ofFinite K
  exact Finset.dvd_lcm (Finset.mem_univ k)

@[simp]
theorem symmetrizerLcm_of_isEmpty [IsEmpty K] (M : ExchangeMatrix row) : M.symmetrizerLcm = 1 := by
  have : Finite K := Finite.of_injective row row.injective
  let := Fintype.ofFinite K
  simp [symmetrizerLcm]

/-- The symmetrizer lcm `M.symmetrizerLcm` computed over `Finset.univ` when `K` is a `Fintype`. -/
theorem symmetrizerLcm_eq_lcm [Fintype K] (M : ExchangeMatrix row) :
    M.symmetrizerLcm = Finset.univ.lcm fun k : K ↦ (M.symmetrizer k).natAbs := by
  simp only [symmetrizerLcm]
  congr
  exact Subsingleton.elim _ _

omit [Finite I] in
private theorem gcd_natAbs_symmetrizer_pos [Fintype K] [Nonempty K] (M : ExchangeMatrix row) :
    0 < Finset.univ.gcd fun k : K ↦ (M.symmetrizer k).natAbs := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  obtain ⟨k⟩ := ‹Nonempty K›
  exact (M.symmetrizer_pos k).ne'
    (Int.natAbs_eq_zero.mp ((Finset.gcd_eq_zero_iff.mp h) k (Finset.mem_univ k)))

private theorem gcd_natAbs_symmetrizer_dvd_symmetrizerLcm [Fintype K] [Nonempty K]
    (M : ExchangeMatrix row) :
    (Finset.univ.gcd fun k : K ↦ (M.symmetrizer k).natAbs) ∣ M.symmetrizerLcm := by
  obtain ⟨k⟩ := ‹Nonempty K›
  exact (Finset.gcd_dvd (Finset.mem_univ k)).trans (M.natAbs_symmetrizer_dvd_symmetrizerLcm k)

private theorem mem_range_iff_of_reindex {I I' K K' : Type*} {row : K ↪ I} {row' : K' ↪ I'}
    (eI : I ≃ I') (eK : K ≃ K') (h : ∀ k, eI (row k) = row' (eK k)) (i : I) :
    eI i ∈ Set.range row' ↔ i ∈ Set.range row := by
  constructor
  · rintro ⟨k', hk'⟩
    exact ⟨eK.symm k', eI.injective (by rw [h, eK.apply_symm_apply, hk'])⟩
  · rintro ⟨k, rfl⟩
    exact ⟨eK k, (h k).symm⟩

private theorem symm_mem_range_iff_of_reindex {I I' K K' : Type*} {row : K ↪ I} {row' : K' ↪ I'}
    (eI : I ≃ I') (eK : K ≃ K') (h : ∀ k, eI (row k) = row' (eK k)) (i' : I') :
    eI.symm i' ∈ Set.range row ↔ i' ∈ Set.range row' := by
  simpa only [eI.apply_symm_apply] using (mem_range_iff_of_reindex eI eK h (eI.symm i')).symm

/-- The weights `d_k = L / s_k` on mutable indices and `d_j = 1` on frozen indices. -/
def fzToLatticeWeight (M : ExchangeMatrix row) (i : I) : ℕ :=
  open scoped Classical in
  if h : i ∈ Set.range row then
    M.symmetrizerLcm /
      (M.symmetrizer ((_root_.Equiv.ofInjective row row.injective).symm ⟨i, h⟩)).natAbs
  else 1

@[simp]
theorem fzToLatticeWeight_row (M : ExchangeMatrix row) (k : K) :
    M.fzToLatticeWeight (row k) = M.symmetrizerLcm / (M.symmetrizer k).natAbs := by
  classical
  have h : row k ∈ Set.range row := ⟨k, rfl⟩
  rw [fzToLatticeWeight, dite_eq_left h, _root_.Equiv.ofInjective_symm_apply]

@[simp]
theorem fzToLatticeWeight_of_notMem_range (M : ExchangeMatrix row) {i : I}
    (hi : i ∉ Set.range row) :
    M.fzToLatticeWeight i = 1 := by
  classical
  rw [fzToLatticeWeight, dite_eq_right hi]

theorem fzToLatticeWeight_pos (M : ExchangeMatrix row) (i : I) :
    0 < M.fzToLatticeWeight i := by
  by_cases hi : i ∈ Set.range row
  · obtain ⟨k, rfl⟩ := hi
    rw [fzToLatticeWeight_row]
    exact Nat.div_pos
      (Nat.le_of_dvd M.symmetrizerLcm_pos (M.natAbs_symmetrizer_dvd_symmetrizerLcm k))
      (Int.natAbs_pos.mpr (M.symmetrizer_pos k).ne')
  · rw [fzToLatticeWeight_of_notMem_range M hi]
    exact zero_lt_one

theorem fzToLatticeWeight_dvd_symmetrizerLcm (M : ExchangeMatrix row) (i : I) :
    M.fzToLatticeWeight i ∣ M.symmetrizerLcm := by
  by_cases hi : i ∈ Set.range row
  · obtain ⟨k, rfl⟩ := hi
    rw [fzToLatticeWeight_row]
    exact Nat.div_dvd_of_dvd (M.natAbs_symmetrizer_dvd_symmetrizerLcm k)
  · rw [fzToLatticeWeight_of_notMem_range M hi]
    exact one_dvd _

/-- When `K` is nonempty, the mutable weights `d_k = L / s_k` have greatest common divisor `1`. -/
theorem gcd_fzToLatticeWeight_row [Fintype K] [Nonempty K] (M : ExchangeMatrix row) :
    Finset.univ.gcd (fun k : K ↦ M.fzToLatticeWeight (row k)) = 1 := by
  have hpos : ∀ k ∈ (Finset.univ : Finset K), (M.symmetrizer k).natAbs ≠ 0 := fun k _ ↦
    Int.natAbs_ne_zero.mpr (M.symmetrizer_pos k).ne'
  simpa only [fzToLatticeWeight_row, M.symmetrizerLcm_eq_lcm] using
    Finset.gcd_lcm_div (Finset.univ_nonempty (α := K)) hpos

private def fzToLatticeFormEntry (M : ExchangeMatrix row) (i j : I) : ℚ :=
  open scoped Classical in
  if hi : i ∈ Set.range row then
    (M.matrix j ((_root_.Equiv.ofInjective row row.injective).symm ⟨i, hi⟩) : ℚ) /
      (M.fzToLatticeWeight j : ℚ)
  else if hj : j ∈ Set.range row then
    -(M.matrix i ((_root_.Equiv.ofInjective row row.injective).symm ⟨j, hj⟩) : ℚ)
  else 0

private theorem fzToLatticeFormEntry_row_left (M : ExchangeMatrix row) (k : K) (i : I) :
    M.fzToLatticeFormEntry (row k) i = (M.matrix i k : ℚ) / (M.fzToLatticeWeight i : ℚ) := by
  classical
  have h : row k ∈ Set.range row := ⟨k, rfl⟩
  rw [fzToLatticeFormEntry, dite_eq_left h, _root_.Equiv.ofInjective_symm_apply]

private theorem fzToLatticeFormEntry_of_notMem_range_left_row_right (M : ExchangeMatrix row)
    {i : I} (hi : i ∉ Set.range row) (k : K) :
    M.fzToLatticeFormEntry i (row k) = -(M.matrix i k : ℚ) := by
  classical
  have hk : row k ∈ Set.range row := ⟨k, rfl⟩
  rw [fzToLatticeFormEntry, dite_eq_right hi, dite_eq_left hk, _root_.Equiv.ofInjective_symm_apply]

private theorem fzToLatticeWeight_mul_symmetrizer (M : ExchangeMatrix row) (k : K) :
    (M.fzToLatticeWeight (row k) : ℤ) * M.symmetrizer k = (M.symmetrizerLcm : ℤ) := by
  rw [fzToLatticeWeight_row]
  have hmul : ((M.symmetrizerLcm / (M.symmetrizer k).natAbs : ℕ) : ℤ) *
      ((M.symmetrizer k).natAbs : ℤ) = (M.symmetrizerLcm : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (M.natAbs_symmetrizer_dvd_symmetrizerLcm k)
  have habs : ((M.symmetrizer k).natAbs : ℤ) = M.symmetrizer k :=
    Int.natAbs_of_nonneg (M.symmetrizer_pos k).le
  rwa [habs] at hmul

private theorem fzToLatticeFormEntry_skew (M : ExchangeMatrix row) (i j : I) :
    M.fzToLatticeFormEntry i j = -M.fzToLatticeFormEntry j i := by
  classical
  by_cases hi : i ∈ Set.range row <;> by_cases hj : j ∈ Set.range row
  · obtain ⟨k, rfl⟩ := hi
    obtain ⟨l, rfl⟩ := hj
    rw [M.fzToLatticeFormEntry_row_left, M.fzToLatticeFormEntry_row_left]
    have hL : (M.symmetrizerLcm : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.symmetrizerLcm_pos.ne'
    have hsl : (M.symmetrizer l : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (M.symmetrizer_pos l).ne'
    have hsk : (M.symmetrizer k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (M.symmetrizer_pos k).ne'
    have hwl : (M.fzToLatticeWeight (row l) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (M.fzToLatticeWeight_pos (row l)).ne'
    have hwk : (M.fzToLatticeWeight (row k) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (M.fzToLatticeWeight_pos (row k)).ne'
    have hdl : (M.fzToLatticeWeight (row l) : ℚ) =
        (M.symmetrizerLcm : ℚ) / (M.symmetrizer l : ℚ) := by
      rw [eq_div_iff hsl]
      exact_mod_cast M.fzToLatticeWeight_mul_symmetrizer l
    have hdk : (M.fzToLatticeWeight (row k) : ℚ) =
        (M.symmetrizerLcm : ℚ) / (M.symmetrizer k : ℚ) := by
      rw [eq_div_iff hsk]
      exact_mod_cast M.fzToLatticeWeight_mul_symmetrizer k
    have hskew : (M.symmetrizer l : ℚ) * (M.matrix (row l) k : ℚ) =
        -((M.symmetrizer k : ℚ) * (M.matrix (row k) l : ℚ)) := by
      exact_mod_cast M.symmetrizer_mul_matrix l k
    rw [hdl, hdk]
    field_simp [hL, hsl, hsk, hwl, hwk]
    linear_combination hskew
  · obtain ⟨k, rfl⟩ := hi
    rw [M.fzToLatticeFormEntry_row_left, M.fzToLatticeWeight_of_notMem_range hj, Nat.cast_one,
      div_one, M.fzToLatticeFormEntry_of_notMem_range_left_row_right hj k, neg_neg]
  · obtain ⟨l, rfl⟩ := hj
    rw [M.fzToLatticeFormEntry_row_left, M.fzToLatticeWeight_of_notMem_range hi, Nat.cast_one,
      div_one, M.fzToLatticeFormEntry_of_notMem_range_left_row_right hi l]
  · simp [fzToLatticeFormEntry, hi, hj]

section

variable {I' K' : Type*} [Finite I'] {row' : K' ↪ I'}

@[simp]
theorem symmetrizerLcm_reindex (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (M : ExchangeMatrix row) :
    (reindex eI eK h M).symmetrizerLcm = M.symmetrizerLcm := by
  classical
  have : Finite K := Finite.of_injective row row.injective
  let := Fintype.ofFinite K
  have : Finite K' := Finite.of_injective row' row'.injective
  let := Fintype.ofFinite K'
  rw [symmetrizerLcm_eq_lcm, symmetrizerLcm_eq_lcm, ← Finset.image_univ_equiv eK, Finset.lcm_image]
  refine Finset.lcm_congr rfl fun k _ ↦ ?_
  simp

theorem fzToLatticeWeight_reindex (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (M : ExchangeMatrix row) (i : I') :
    (reindex eI eK h M).fzToLatticeWeight i = M.fzToLatticeWeight (eI.symm i) := by
  by_cases hi : eI.symm i ∈ Set.range row
  · obtain ⟨k, hk⟩ := hi
    have hi' : i = row' (eK k) := by rw [← h, hk, eI.apply_symm_apply]
    rw [hi', fzToLatticeWeight_row, ← h, eI.symm_apply_apply, fzToLatticeWeight_row,
      M.symmetrizerLcm_reindex eI eK h]
    simp
  · have hi' : i ∉ Set.range row' := mt (symm_mem_range_iff_of_reindex eI eK h i).mpr hi
    rw [fzToLatticeWeight_of_notMem_range _ hi', fzToLatticeWeight_of_notMem_range _ hi]

private theorem fzToLatticeFormEntry_reindex (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (M : ExchangeMatrix row) (i' j' : I') :
    (reindex eI eK h M).fzToLatticeFormEntry i' j' =
      M.fzToLatticeFormEntry (eI.symm i') (eI.symm j') := by
  classical
  by_cases hi : eI.symm i' ∈ Set.range row
  · obtain ⟨k, hk⟩ := hi
    have hi' : i' = row' (eK k) := by rw [← h, hk, eI.apply_symm_apply]
    rw [hi', fzToLatticeFormEntry_row_left, fzToLatticeWeight_reindex,
      ← h, eI.symm_apply_apply, fzToLatticeFormEntry_row_left]
    simp
  · have hi' : i' ∉ Set.range row' := mt (symm_mem_range_iff_of_reindex eI eK h i').mpr hi
    by_cases hj : eI.symm j' ∈ Set.range row
    · obtain ⟨l, hl⟩ := hj
      have hj' : j' = row' (eK l) := by rw [← h, hl, eI.apply_symm_apply]
      rw [hj', fzToLatticeFormEntry_of_notMem_range_left_row_right _ hi' (eK l),
        ← h, eI.symm_apply_apply, fzToLatticeFormEntry_of_notMem_range_left_row_right _ hi l]
      simp
    · have hj' : j' ∉ Set.range row' := mt (symm_mem_range_iff_of_reindex eI eK h j').mpr hj
      simp [fzToLatticeFormEntry, hi, hi', hj, hj']

end

end Weights

section FZToLattice

variable {I K : Type*} [Fintype I] {row : K ↪ I}

open scoped Classical in
private theorem fzToLatticeForm_skew (M : ExchangeMatrix row) (x y : I → ℤ) :
    Matrix.toLinearMap₂' ℤ (Matrix.of M.fzToLatticeFormEntry) x y =
      -Matrix.toLinearMap₂' ℤ (Matrix.of M.fzToLatticeFormEntry) y x := by
  rw [Matrix.toLinearMap₂'_apply, Matrix.toLinearMap₂'_apply, ← Finset.sum_neg_distrib,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.of_apply, zsmul_eq_mul, M.fzToLatticeFormEntry_skew i j]
  ring

open scoped Classical in
private theorem fzToLatticeForm_den_eq_one_of_unfrozen (M : ExchangeMatrix row) {x y : I → ℤ}
    (hx : x ∈ Submodule.span ℤ (Pi.basisFun ℤ I '' Set.range row))
    (hy : y ∈ Submodule.span ℤ (Set.range fun i ↦ M.fzToLatticeWeight i • Pi.basisFun ℤ I i)) :
    (Matrix.toLinearMap₂' ℤ (Matrix.of M.fzToLatticeFormEntry) x y).den = 1 := by
  have hmem : Matrix.toLinearMap₂' ℤ (Matrix.of M.fzToLatticeFormEntry) x y ∈
      LinearMap.range (Algebra.linearMap ℤ ℚ) := by
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (LinearMap.range (Algebra.linearMap ℤ ℚ)) _ _ _ ?_ x y hx hy
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩ _ ⟨j, rfl⟩
    refine ⟨M.matrix j k, ?_⟩
    rw [map_nsmul, Pi.basisFun_apply, Pi.basisFun_apply, Matrix.toLinearMap₂'_single',
      Matrix.of_apply, M.fzToLatticeFormEntry_row_left, nsmul_eq_mul, Algebra.linearMap_apply,
      eq_intCast]
    exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (M.fzToLatticeWeight_pos j).ne')).symm
  obtain ⟨z, hz⟩ := hmem
  rw [← hz, Algebra.linearMap_apply, eq_intCast, Rat.den_intCast]

open scoped Classical in
private theorem fzToLatticeForm_den_eq_one_of_unfrozen_inf_dual (M : ExchangeMatrix row)
    (x : I → ℤ) {y : I → ℤ}
    (hy : y ∈ Submodule.span ℤ (Pi.basisFun ℤ I '' Set.range row) ⊓
      Submodule.span ℤ (Set.range fun i ↦ M.fzToLatticeWeight i • Pi.basisFun ℤ I i)) :
    (Matrix.toLinearMap₂' ℤ (Matrix.of M.fzToLatticeFormEntry) x y).den = 1 := by
  have hx : x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℤ I)) := by
    rw [(Pi.basisFun ℤ I).span_eq]
    trivial
  have hy_span : y ∈ Submodule.span ℤ
      (Set.range fun k : K ↦ M.fzToLatticeWeight (row k) • Pi.basisFun ℤ I (row k)) := by
    have hy1 := (Pi.basisFun ℤ I).mem_span_image_iff_repr_eq_zero.mp hy.1
    have hy2 : ∀ i, (M.fzToLatticeWeight i : ℤ) ∣ (Pi.basisFun ℤ I).repr y i := by
      have h := hy.2
      simp_rw [← natCast_zsmul] at h
      exact ((Pi.basisFun ℤ I).mem_span_range_smul_iff _).mp h
    simp_rw [← natCast_zsmul]
    exact ((Pi.basisFun ℤ I).mem_span_range_smul_comp_iff row
      fun k ↦ (M.fzToLatticeWeight (row k) : ℤ)).mpr ⟨fun k ↦ hy2 (row k), hy1⟩
  have hmem : Matrix.toLinearMap₂' ℤ (Matrix.of M.fzToLatticeFormEntry) x y ∈
      LinearMap.range (Algebra.linearMap ℤ ℚ) := by
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (LinearMap.range (Algebra.linearMap ℤ ℚ)) _ _ _ ?_ x y hx hy_span
    rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
    by_cases hi : i ∈ Set.range row
    · obtain ⟨l, rfl⟩ := hi
      refine ⟨M.matrix (row k) l, ?_⟩
      rw [map_nsmul, Pi.basisFun_apply, Pi.basisFun_apply, Matrix.toLinearMap₂'_single',
        Matrix.of_apply, M.fzToLatticeFormEntry_row_left, nsmul_eq_mul, Algebra.linearMap_apply,
        eq_intCast]
      exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (M.fzToLatticeWeight_pos (row k)).ne')).symm
    · refine ⟨-((M.fzToLatticeWeight (row k) : ℤ) * M.matrix i k), ?_⟩
      rw [map_nsmul, Pi.basisFun_apply, Pi.basisFun_apply, Matrix.toLinearMap₂'_single',
        Matrix.of_apply, M.fzToLatticeFormEntry_skew i (row k), M.fzToLatticeFormEntry_row_left,
        M.fzToLatticeWeight_of_notMem_range hi, Nat.cast_one, div_one, nsmul_eq_mul, mul_neg,
        Algebra.linearMap_apply, eq_intCast]
      push_cast
      rfl
  obtain ⟨z, hz⟩ := hmem
  rw [← hz, Algebra.linearMap_apply, eq_intCast, Rat.den_intCast]

/-- The canonical skew lattice datum on `I → ℤ` associated to an extended exchange matrix
`M : ExchangeMatrix row`, with unfrozen sublattice spanned by `(e_{row k})`, dual sublattice
with weights `d_k = L / s_k` and `d_j = 1`, and zero frozen–frozen form. -/
def fzToLatticeDatum (M : ExchangeMatrix row) : SkewLatticeDatum (I → ℤ) where
  unfrozen := Submodule.span ℤ (Pi.basisFun ℤ I '' Set.range row)
  unfrozen_saturated := by
    rw [Submodule.isClosed_saturation_iff]
    intro c hc x hcx
    rw [(Pi.basisFun ℤ I).mem_span_image_iff_repr_eq_zero] at hcx ⊢
    simp only [Pi.basisFun_repr] at hcx ⊢
    intro i hi
    exact (mul_eq_zero.mp (hcx i hi)).resolve_left (nonZeroDivisors.ne_zero hc)
  dualSublattice := Submodule.span ℤ (Set.range fun i ↦ M.fzToLatticeWeight i • Pi.basisFun ℤ I i)
  dualSublattice_finiteIndex :=
    (Pi.basisFun ℤ I).finiteIndex_span_range_nsmul M.fzToLatticeWeight
      fun i ↦ (M.fzToLatticeWeight_pos i).ne'
  form := open scoped Classical in Matrix.toLinearMap₂' ℤ (Matrix.of M.fzToLatticeFormEntry)
  form_skew := M.fzToLatticeForm_skew
  form_unfrozen_dualSublattice_den_eq_one hx hy := M.fzToLatticeForm_den_eq_one_of_unfrozen hx hy
  form_unfrozen_inf_dualSublattice_den_eq_one x {y} hy :=
    M.fzToLatticeForm_den_eq_one_of_unfrozen_inf_dual x hy

@[simp]
theorem fzToLatticeDatum_unfrozen (M : ExchangeMatrix row) :
    M.fzToLatticeDatum.unfrozen = Submodule.span ℤ (Pi.basisFun ℤ I '' Set.range row) :=
  (rfl)

@[simp]
theorem fzToLatticeDatum_dualSublattice (M : ExchangeMatrix row) :
    M.fzToLatticeDatum.dualSublattice =
      Submodule.span ℤ (Set.range fun i ↦ M.fzToLatticeWeight i • Pi.basisFun ℤ I i) :=
  (rfl)

private theorem fzToLatticeDatum_form (M : ExchangeMatrix row) (x y : I → ℤ) :
    open scoped Classical in
    M.fzToLatticeDatum.form x y =
      Matrix.toLinearMap₂' ℤ (Matrix.of M.fzToLatticeFormEntry) x y :=
  (rfl)

/-- The canonical adapted basis on `I → ℤ` associated to an extended exchange matrix `M`. -/
def fzToLattice (M : ExchangeMatrix row) : M.fzToLatticeDatum.AdaptedBasis I where
  basis := Pi.basisFun ℤ I
  unfrozenIndex := Set.range row
  span_unfrozen := (rfl)
  weight := M.fzToLatticeWeight
  weight_pos := M.fzToLatticeWeight_pos
  span_dualSublattice := (rfl)

@[simp]
theorem fzToLattice_basis (M : ExchangeMatrix row) :
    M.fzToLattice.basis = Pi.basisFun ℤ I :=
  (rfl)

@[simp]
theorem fzToLattice_unfrozenIndex (M : ExchangeMatrix row) :
    M.fzToLattice.unfrozenIndex = Set.range row :=
  (rfl)

@[simp]
theorem fzToLattice_weight (M : ExchangeMatrix row) (i : I) :
    M.fzToLattice.weight i = M.fzToLatticeWeight i :=
  (rfl)

/-- A vector `x : I → ℤ` lies in `M.fzToLatticeDatum.dualSublattice` if and only if each
coordinate `x i` is divisible by `M.fzToLatticeWeight i`. -/
theorem mem_fzToLatticeDatum_dualSublattice_iff (M : ExchangeMatrix row) {x : I → ℤ} :
    x ∈ M.fzToLatticeDatum.dualSublattice ↔ ∀ i, (M.fzToLatticeWeight i : ℤ) ∣ x i := by
  simpa [fzToLattice_basis, fzToLattice_weight] using
    M.fzToLattice.mem_dualSublattice_iff (n := x)

@[simp]
theorem fzToLatticeDatum_form_basis_row_left (M : ExchangeMatrix row) (k : K) (i : I) :
    M.fzToLatticeDatum.form (Pi.basisFun ℤ I (row k)) (Pi.basisFun ℤ I i) =
      (M.matrix i k : ℚ) / (M.fzToLatticeWeight i : ℚ) := by
  open scoped Classical in
  rw [fzToLatticeDatum_form, Pi.basisFun_apply, Pi.basisFun_apply, Matrix.toLinearMap₂'_single',
    Matrix.of_apply, M.fzToLatticeFormEntry_row_left]

theorem fzToLatticeDatum_form_basis_frozen (M : ExchangeMatrix row) {i j : I}
    (hi : i ∉ Set.range row) (hj : j ∉ Set.range row) :
    M.fzToLatticeDatum.form (Pi.basisFun ℤ I i) (Pi.basisFun ℤ I j) = 0 := by
  open scoped Classical in
  rw [fzToLatticeDatum_form, Pi.basisFun_apply, Pi.basisFun_apply, Matrix.toLinearMap₂'_single',
    Matrix.of_apply]
  simp [fzToLatticeFormEntry, hi, hj]

@[simp]
theorem exchangeEntry_fzToLattice_row (M : ExchangeMatrix row) (k : K) (i : I) :
    M.fzToLattice.exchangeEntry (row k) i = (M.matrix i k : ℚ) := by
  rw [SkewLatticeDatum.AdaptedBasis.exchangeEntry_def, fzToLattice_basis, fzToLattice_weight,
    fzToLatticeDatum_form_basis_row_left,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (M.fzToLatticeWeight_pos i).ne')]

@[simp]
theorem exchangeEntryInt_fzToLattice_row (M : ExchangeMatrix row) (k : K) (i : I)
    (h : row k ∈ M.fzToLattice.unfrozenIndex ∨ i ∈ M.fzToLattice.unfrozenIndex) :
    M.fzToLattice.exchangeEntryInt (row k) i h = M.matrix i k := by
  apply Int.cast_injective (α := ℚ)
  simp

theorem exchangeEntry_fzToLattice_frozen (M : ExchangeMatrix row) {i j : I}
    (hi : i ∉ Set.range row) (hj : j ∉ Set.range row) :
    M.fzToLattice.exchangeEntry i j = 0 := by
  rw [SkewLatticeDatum.AdaptedBasis.exchangeEntry_def, fzToLattice_basis,
    M.fzToLatticeDatum_form_basis_frozen hi hj, zero_mul]

theorem latticeToFZ_fzToLattice_matrix (M : ExchangeMatrix row) (i : I) (k : K) :
    M.fzToLattice.latticeToFZ.matrix i ⟨row k, by simp⟩ = M.matrix i k := by
  simp

/-- Canonical equivalence between `K` and the unfrozen index set of `M.fzToLattice`. -/
def fzToLatticeUnfrozenEquiv (M : ExchangeMatrix row) : K ≃ M.fzToLattice.unfrozenIndex :=
  (_root_.Equiv.ofInjective row row.injective).trans
    (Set.equivOfEq M.fzToLattice_unfrozenIndex.symm)

@[simp]
theorem fzToLatticeUnfrozenEquiv_apply (M : ExchangeMatrix row) (k : K) :
    M.fzToLatticeUnfrozenEquiv k = ⟨row k, by simp⟩ :=
  Subtype.ext rfl

@[simp]
theorem row_fzToLatticeUnfrozenEquiv_symm (M : ExchangeMatrix row)
    (k : M.fzToLattice.unfrozenIndex) :
    row (M.fzToLatticeUnfrozenEquiv.symm k) = k.val := by
  simp only [fzToLatticeUnfrozenEquiv, _root_.Equiv.symm_trans_apply, Set.equivOfEq_symm_apply]
  exact _root_.Equiv.apply_ofInjective_symm row.injective _

/-- Compatibility of `M.fzToLatticeUnfrozenEquiv.symm` with the row embeddings. -/
theorem fzToLatticeUnfrozenEquiv_symm_compat (M : ExchangeMatrix row)
    (k : M.fzToLattice.unfrozenIndex) :
    (_root_.Equiv.refl I)
        ((Function.Embedding.subtype (· ∈ M.fzToLattice.unfrozenIndex)) k) =
      row (M.fzToLatticeUnfrozenEquiv.symm k) := by
  simp

/-- Unconditional matrix recovery `latticeToFZ(fzToLattice M) = M` on underlying extended
matrices after identifying `M.fzToLattice.unfrozenIndex` with `K`. -/
theorem reindex_latticeToFZ_fzToLattice_matrix (M : ExchangeMatrix row) :
    (ExchangeMatrix.reindex (row' := row) (_root_.Equiv.refl I)
        M.fzToLatticeUnfrozenEquiv.symm M.fzToLatticeUnfrozenEquiv_symm_compat
        M.fzToLattice.latticeToFZ).matrix =
      M.matrix := by
  ext i k
  simp [Matrix.submatrix_apply]

private theorem weightLcm_fzToLattice_of_nonempty [Fintype K] [Nonempty K]
    (M : ExchangeMatrix row) :
    M.fzToLattice.weightLcm =
      M.symmetrizerLcm / Finset.univ.gcd (fun k : K ↦ (M.symmetrizer k).natAbs) := by
  rw [M.fzToLattice.weightLcm_eq_lcm_equiv M.fzToLatticeUnfrozenEquiv]
  have hcongr :
      (Finset.univ.lcm fun k : K ↦ M.fzToLattice.weight (M.fzToLatticeUnfrozenEquiv k).val) =
        Finset.univ.lcm fun k : K ↦ M.symmetrizerLcm / (M.symmetrizer k).natAbs :=
    Finset.lcm_congr rfl fun k _ ↦ by simp
  have hL := M.symmetrizerLcm_eq_lcm
  rw [hcongr, hL, Finset.lcm_lcm_div (Finset.univ_nonempty (α := K)), ← hL]

/-- In general, `fzToLattice` divides the symmetrizer of `M` by the gcd of all symmetrizers. -/
theorem latticeToFZ_fzToLattice_symmetrizer [Fintype K] (M : ExchangeMatrix row) (k : K) :
    M.fzToLattice.latticeToFZ.symmetrizer ⟨row k, by simp⟩ =
      M.symmetrizer k /
        ((Finset.univ.gcd (fun j : K ↦ (M.symmetrizer j).natAbs) : ℕ) : ℤ) := by
  have : Nonempty K := ⟨k⟩
  let g := Finset.univ.gcd fun j : K ↦ (M.symmetrizer j).natAbs
  have hg_pos : 0 < g := M.gcd_natAbs_symmetrizer_pos
  have hg_dvd : g ∣ (M.symmetrizer k).natAbs := Finset.gcd_dvd (Finset.mem_univ k)
  have hgL : g ∣ M.symmetrizerLcm := M.gcd_natAbs_symmetrizer_dvd_symmetrizerLcm
  rw [SkewLatticeDatum.AdaptedBasis.latticeToFZ_symmetrizer, M.weightLcm_fzToLattice_of_nonempty,
    fzToLattice_weight, fzToLatticeWeight_row]
  have hmul : (M.symmetrizerLcm / (M.symmetrizer k).natAbs) * ((M.symmetrizer k).natAbs / g) =
      M.symmetrizerLcm / g := by
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    rw [Nat.div_mul_cancel hgL, mul_assoc, Nat.div_mul_cancel hg_dvd,
      Nat.div_mul_cancel (M.natAbs_symmetrizer_dvd_symmetrizerLcm k)]
  have hdiv : (M.symmetrizerLcm / g) / (M.symmetrizerLcm / (M.symmetrizer k).natAbs) =
      (M.symmetrizer k).natAbs / g := by
    have hpos : 0 < M.symmetrizerLcm / (M.symmetrizer k).natAbs := by
      simpa only [fzToLatticeWeight_row] using M.fzToLatticeWeight_pos (row k)
    rw [← hmul, Nat.mul_div_cancel_left _ hpos]
  rw [hdiv]
  have habs : ((M.symmetrizer k).natAbs : ℤ) = M.symmetrizer k :=
    Int.natAbs_of_nonneg (M.symmetrizer_pos k).le
  conv_rhs => rw [← habs]
  exact (Int.natCast_ediv ((M.symmetrizer k).natAbs) g).symm

/-- Round-trip identity `latticeToFZ ∘ fzToLattice = id` when the symmetrizers have gcd `1`
(including rank zero). -/
theorem reindex_latticeToFZ_fzToLattice [Fintype K] (M : ExchangeMatrix row)
    (hgcd : IsEmpty K ∨ Finset.univ.gcd (fun k : K ↦ (M.symmetrizer k).natAbs) = 1) :
    ExchangeMatrix.reindex (row' := row) (_root_.Equiv.refl I)
        M.fzToLatticeUnfrozenEquiv.symm M.fzToLatticeUnfrozenEquiv_symm_compat
        M.fzToLattice.latticeToFZ =
      M := by
  ext : 1
  · exact M.reindex_latticeToFZ_fzToLattice_matrix
  · ext k
    rcases hgcd with hempty | h1
    · exact isEmptyElim k
    · have hsym := M.latticeToFZ_fzToLattice_symmetrizer k
      simp only [h1, Nat.cast_one, Int.ediv_one] at hsym
      simpa using hsym

section Reindex

variable {I' K' : Type*} {row' : K' ↪ I'}

/-- The skew lattice datum equivalence induced by relabelling the rows and columns of an
extended exchange matrix. -/
def fzToLatticeDatumEquiv [Fintype I'] (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (M : ExchangeMatrix row) :
    M.fzToLatticeDatum.Equiv (reindex eI eK h M).fzToLatticeDatum where
  toLinearEquiv := LinearEquiv.piCongrLeft' ℤ (fun _ ↦ ℤ) eI
  map_unfrozen_iff x := by
    rw [fzToLatticeDatum_unfrozen, fzToLatticeDatum_unfrozen,
      (Pi.basisFun ℤ I).mem_span_image_iff_repr_eq_zero,
      (Pi.basisFun ℤ I').mem_span_image_iff_repr_eq_zero]
    simp only [Pi.basisFun_repr]
    constructor
    · intro hx i hi
      have hnot : eI i ∉ Set.range row' := mt (mem_range_iff_of_reindex eI eK h i).mp hi
      simpa using hx (eI i) hnot
    · intro hx i' hi'
      have hnot : eI.symm i' ∉ Set.range row := mt (symm_mem_range_iff_of_reindex eI eK h i').mp hi'
      simpa using hx (eI.symm i') hnot
  map_dualSublattice_iff x := by
    rw [mem_fzToLatticeDatum_dualSublattice_iff, mem_fzToLatticeDatum_dualSublattice_iff]
    constructor
    · intro hx i; simpa [fzToLatticeWeight_reindex] using hx (eI i)
    · intro hx i'; simpa [fzToLatticeWeight_reindex] using hx (eI.symm i')
  map_form x y := by
    open scoped Classical in
    rw [fzToLatticeDatum_form, fzToLatticeDatum_form, Matrix.toLinearMap₂'_apply,
      Matrix.toLinearMap₂'_apply]
    refine Fintype.sum_equiv eI.symm _ _ fun i' ↦ Fintype.sum_equiv eI.symm _ _ fun j' ↦ ?_
    simp [fzToLatticeFormEntry_reindex]

@[simp]
theorem fzToLatticeDatumEquiv_apply [Fintype I'] (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (M : ExchangeMatrix row) (x : I → ℤ) (i' : I') :
    M.fzToLatticeDatumEquiv eI eK h x i' = x (eI.symm i') :=
  (rfl)

/-- Relabelling `M.fzToLattice` along `eI` and transporting by `fzToLatticeDatumEquiv` yields
`(reindex eI eK h M).fzToLattice`. -/
theorem map_reindex_fzToLattice [Fintype I'] (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (M : ExchangeMatrix row) :
    (M.fzToLattice.reindex eI).map (M.fzToLatticeDatumEquiv eI eK h) =
      (reindex eI eK h M).fzToLattice := by
  classical
  ext i' j'
  simp [Pi.single_apply, eI.symm.injective.eq_iff]

end Reindex

end FZToLattice

end TauCeti.ExchangeMatrix
