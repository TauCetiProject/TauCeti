/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Lattice.MatrixTransport

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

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

private theorem univ_lcm_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℕ) :
    (Finset.univ : Finset β).lcm f = (Finset.univ : Finset α).lcm (f ∘ e) := by
  simp only [← Finset.map_univ_equiv e, Finset.lcm_def, Finset.map_val, Multiset.map_map,
    Function.comp_apply, Equiv.coe_toEmbedding]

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

/-- The weights `d_k = L / s_k` on mutable indices and `d_j = 1` on frozen indices. -/
def fzToLatticeWeight (M : ExchangeMatrix row) (i : I) : ℕ :=
  open scoped Classical in
  if h : i ∈ Set.range row then M.symmetrizerLcm / (M.symmetrizer h.choose).natAbs else 1

@[simp]
theorem fzToLatticeWeight_row (M : ExchangeMatrix row) (k : K) :
    M.fzToLatticeWeight (row k) = M.symmetrizerLcm / (M.symmetrizer k).natAbs := by
  classical
  have h : row k ∈ Set.range row := ⟨k, rfl⟩
  rw [fzToLatticeWeight, dite_eq_left_of_eq_true (eq_true h), row.injective h.choose_spec]

@[simp]
theorem fzToLatticeWeight_of_notMem_range (M : ExchangeMatrix row) {i : I}
    (hi : i ∉ Set.range row) :
    M.fzToLatticeWeight i = 1 := by
  classical
  rw [fzToLatticeWeight, dite_eq_right_of_eq_false (eq_false hi)]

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
  let g := Finset.univ.gcd fun k : K ↦ M.fzToLatticeWeight (row k)
  refine Nat.dvd_one.mp ?_
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    obtain ⟨k⟩ := ‹Nonempty K›
    exact (M.fzToLatticeWeight_pos (row k)).ne'
      ((Finset.gcd_eq_zero_iff.mp h) k (Finset.mem_univ k))
  have hdvd : ∀ k : K, (M.symmetrizer k).natAbs ∣ M.symmetrizerLcm / g := fun k ↦ by
    have hk_dvd : g ∣ M.symmetrizerLcm / (M.symmetrizer k).natAbs := by
      have hg : g ∣ M.fzToLatticeWeight (row k) :=
        Finset.gcd_dvd (f := fun j : K ↦ M.fzToLatticeWeight (row j)) (Finset.mem_univ k)
      simpa only [fzToLatticeWeight_row] using hg
    have hmul : g * (M.symmetrizer k).natAbs ∣ M.symmetrizerLcm :=
      (Nat.mul_dvd_mul_right hk_dvd (M.symmetrizer k).natAbs).trans
        (Nat.div_mul_cancel (M.natAbs_symmetrizer_dvd_symmetrizerLcm k)).dvd
    obtain ⟨q, hq⟩ := hmul
    refine ⟨q, Nat.eq_of_mul_eq_mul_left hg_pos ?_⟩
    have hgL : g ∣ M.symmetrizerLcm :=
      (Finset.gcd_dvd (f := fun j : K ↦ M.fzToLatticeWeight (row j)) (Finset.mem_univ k)).trans
        (M.fzToLatticeWeight_dvd_symmetrizerLcm (row k))
    linarith [Nat.mul_div_cancel' hgL]
  have hL : M.symmetrizerLcm ∣ M.symmetrizerLcm / g := by
    have hfin : (Finset.univ.lcm fun k : K ↦ (M.symmetrizer k).natAbs) = M.symmetrizerLcm := by
      simp only [symmetrizerLcm]; congr; exact Subsingleton.elim _ _
    conv_lhs => rw [← hfin]
    exact Finset.lcm_dvd fun k _ ↦ hdvd k
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hgL : g ∣ M.symmetrizerLcm :=
    (Finset.gcd_dvd (f := fun j : K ↦ M.fzToLatticeWeight (row j)) (Finset.mem_univ k₀)).trans
      (M.fzToLatticeWeight_dvd_symmetrizerLcm (row k₀))
  have hmul : M.symmetrizerLcm * g ∣ M.symmetrizerLcm * 1 :=
    (Nat.mul_dvd_mul_right hL g).trans (by rw [Nat.div_mul_cancel hgL, mul_one])
  exact Nat.dvd_of_mul_dvd_mul_left M.symmetrizerLcm_pos hmul

private def fzToLatticeFormEntry (M : ExchangeMatrix row) (i j : I) : ℚ :=
  open scoped Classical in
  if hi : i ∈ Set.range row then (M.matrix j hi.choose : ℚ) / (M.fzToLatticeWeight j : ℚ)
  else if hj : j ∈ Set.range row then -(M.matrix i hj.choose : ℚ)
  else 0

private theorem fzToLatticeFormEntry_row_left (M : ExchangeMatrix row) (k : K) (i : I) :
    M.fzToLatticeFormEntry (row k) i = (M.matrix i k : ℚ) / (M.fzToLatticeWeight i : ℚ) := by
  classical
  have h : row k ∈ Set.range row := ⟨k, rfl⟩
  rw [fzToLatticeFormEntry, dite_eq_left_of_eq_true (eq_true h), row.injective h.choose_spec]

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
    have h' : row k ∈ Set.range row := ⟨k, rfl⟩
    rw [M.fzToLatticeFormEntry_row_left, M.fzToLatticeWeight_of_notMem_range hj, Nat.cast_one,
      div_one, fzToLatticeFormEntry, dite_eq_right_of_eq_false (eq_false hj),
      dite_eq_left_of_eq_true (eq_true h'), row.injective h'.choose_spec, neg_neg]
  · obtain ⟨l, rfl⟩ := hj
    have h' : row l ∈ Set.range row := ⟨l, rfl⟩
    rw [M.fzToLatticeFormEntry_row_left, M.fzToLatticeWeight_of_notMem_range hi, Nat.cast_one,
      div_one, fzToLatticeFormEntry, dite_eq_right_of_eq_false (eq_false hi),
      dite_eq_left_of_eq_true (eq_true h'), row.injective h'.choose_spec]
  · simp [fzToLatticeFormEntry, hi, hj]

private theorem mem_span_pi_basisFun_image_iff (s : Set I) (x : I → ℤ) :
    x ∈ Submodule.span ℤ (Pi.basisFun ℤ I '' s) ↔ ∀ i, x i ≠ 0 → i ∈ s := by
  classical
  let := Fintype.ofFinite I
  rw [(Pi.basisFun ℤ I).mem_span_image]
  simp only [Finsupp.support_subset_iff, ne_eq, Pi.basisFun_repr]
  exact ⟨fun h i hi ↦ not_not.mp fun his ↦ hi (h i his),
    fun h i his ↦ not_not.mp fun hxi ↦ his (h i hxi)⟩

private theorem mem_span_weight_smul_pi_basisFun_iff (M : ExchangeMatrix row) (x : I → ℤ) :
    x ∈ Submodule.span ℤ (Set.range fun i ↦ M.fzToLatticeWeight i • Pi.basisFun ℤ I i) ↔
      ∀ i, (M.fzToLatticeWeight i : ℤ) ∣ x i := by
  classical
  let := Fintype.ofFinite I
  constructor
  · intro hx i
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨j, rfl⟩ := hy
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    | zero => simp
    | add _ _ _ _ ha hb => exact dvd_add ha hb
    | smul c _ _ ha => exact dvd_mul_of_dvd_right ha c
  · intro hdvd
    choose q hq using hdvd
    rw [← (Pi.basisFun ℤ I).sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    simp only [Pi.basisFun_repr, hq i, mul_comm, ← smul_smul, Nat.cast_smul_eq_nsmul ℤ]
    exact Submodule.smul_mem _ (q i) (Submodule.subset_span ⟨i, rfl⟩)

private theorem fzToLattice_dualSublattice_finiteIndex (M : ExchangeMatrix row) :
    (Submodule.span ℤ (Set.range fun i ↦
      M.fzToLatticeWeight i • Pi.basisFun ℤ I i)).toAddSubgroup.FiniteIndex := by
  have : NeZero M.symmetrizerLcm := ⟨M.symmetrizerLcm_pos.ne'⟩
  let f : (I → ℤ) →+ (I → ZMod M.symmetrizerLcm) :=
    { toFun x i := (x i : ZMod M.symmetrizerLcm)
      map_zero' := by ext i; simp
      map_add' x y := by ext i; simp }
  have hle : f.ker ≤ (Submodule.span ℤ (Set.range fun i ↦
      M.fzToLatticeWeight i • Pi.basisFun ℤ I i)).toAddSubgroup := by
    intro x hx
    change x ∈ Submodule.span ℤ (Set.range fun i ↦ M.fzToLatticeWeight i • Pi.basisFun ℤ I i)
    rw [M.mem_span_weight_smul_pi_basisFun_iff]
    intro i
    have hi : (x i : ZMod M.symmetrizerLcm) = 0 := congrFun hx i
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
    exact (Int.natCast_dvd_natCast.mpr (M.fzToLatticeWeight_dvd_symmetrizerLcm i)).trans hi
  exact AddSubgroup.finiteIndex_of_le hle

section

variable {I' K' : Type*} [Finite I'] {row' : K' ↪ I'}

theorem fzToLatticeWeight_reindex (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (M : ExchangeMatrix row) (i : I') :
    (reindex eI eK h M).fzToLatticeWeight i = M.fzToLatticeWeight (eI.symm i) := by
  have hL : (reindex eI eK h M).symmetrizerLcm = M.symmetrizerLcm := by
    have : Finite K := Finite.of_injective row row.injective
    let := Fintype.ofFinite K
    have : Finite K' := Finite.of_injective row' row'.injective
    let := Fintype.ofFinite K'
    simp only [symmetrizerLcm, reindex_symmetrizer, Function.comp_apply]
    exact (univ_lcm_equiv eK.symm (fun k ↦ (M.symmetrizer k).natAbs)).symm
  by_cases hi : eI.symm i ∈ Set.range row
  · obtain ⟨k, hk⟩ := hi
    have hi' : i = row' (eK k) := by rw [← h, hk, eI.apply_symm_apply]
    rw [hi', fzToLatticeWeight_row, ← h, eI.symm_apply_apply, fzToLatticeWeight_row, hL]
    simp
  · have hi' : i ∉ Set.range row' := by
      rintro ⟨k', rfl⟩
      refine hi ⟨eK.symm k', ?_⟩
      exact eI.injective (by rw [eI.apply_symm_apply, h, eK.apply_symm_apply])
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
  · have hi' : i' ∉ Set.range row' := by
      rintro ⟨k', rfl⟩
      exact hi ⟨eK.symm k', eI.injective (by rw [eI.apply_symm_apply, h, eK.apply_symm_apply])⟩
    by_cases hj : eI.symm j' ∈ Set.range row
    · obtain ⟨l, hl⟩ := hj
      have hj' : j' = row' (eK l) := by rw [← h, hl, eI.apply_symm_apply]
      have h'1 : j' ∈ Set.range row' := ⟨eK l, hj'.symm⟩
      have h'2 : eI.symm j' ∈ Set.range row := ⟨l, hl⟩
      rw [fzToLatticeFormEntry, dite_eq_right_of_eq_false (eq_false hi'),
        dite_eq_left_of_eq_true (eq_true h'1), fzToLatticeFormEntry,
        dite_eq_right_of_eq_false (eq_false hi), dite_eq_left_of_eq_true (eq_true h'2),
        row'.injective (h'1.choose_spec.trans hj'), row.injective (h'2.choose_spec.trans hl.symm)]
      simp
    · have hj' : j' ∉ Set.range row' := by
        rintro ⟨l', rfl⟩
        exact hj ⟨eK.symm l', eI.injective (by rw [eI.apply_symm_apply, h, eK.apply_symm_apply])⟩
      simp [fzToLatticeFormEntry, hi, hi', hj, hj']

end

private theorem dvd_symmetrizerLcm_div_gcd_of_dvd_lcm [Fintype K]
    (M : ExchangeMatrix row)
    (hg_pos : 0 < Finset.univ.gcd fun k : K ↦ (M.symmetrizer k).natAbs)
    (hgL : (Finset.univ.gcd fun k : K ↦ (M.symmetrizer k).natAbs) ∣ M.symmetrizerLcm)
    (hL : Finset.univ.lcm (fun k : K ↦ M.fzToLatticeWeight (row k)) ∣ M.symmetrizerLcm) :
    M.symmetrizerLcm / (Finset.univ.gcd fun k : K ↦ (M.symmetrizer k).natAbs) ∣
      Finset.univ.lcm (fun k : K ↦ M.fzToLatticeWeight (row k)) := by
  set M' := Finset.univ.lcm fun k : K ↦ M.fzToLatticeWeight (row k)
  set g := Finset.univ.gcd fun k : K ↦ (M.symmetrizer k).natAbs
  have hM'_pos : 0 < M' := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    rw [Finset.lcm_eq_zero_iff] at h
    obtain ⟨k, -, hk⟩ := h
    exact (M.fzToLatticeWeight_pos (row k)).ne' hk
  obtain ⟨c, hc⟩ := hL
  have hcg : c ∣ g := by
    refine Finset.dvd_gcd fun k _ ↦ ?_
    have hk_dvd : M.fzToLatticeWeight (row k) ∣ M' := Finset.dvd_lcm (Finset.mem_univ k)
    have hL_dvd : M' * c ∣ M' * (M.symmetrizer k).natAbs := by
      calc
        M' * c = M.symmetrizerLcm := hc.symm
        _ = M.fzToLatticeWeight (row k) * (M.symmetrizer k).natAbs := by
          rw [fzToLatticeWeight_row, Nat.div_mul_cancel (M.natAbs_symmetrizer_dvd_symmetrizerLcm k)]
        _ ∣ M' * (M.symmetrizer k).natAbs := Nat.mul_dvd_mul_right hk_dvd (M.symmetrizer k).natAbs
    exact Nat.dvd_of_mul_dvd_mul_left hM'_pos hL_dvd
  rw [Nat.div_dvd_iff_dvd_mul hgL hg_pos, hc, mul_comm g M']
  exact Nat.mul_dvd_mul_left M' hcg

end Weights

section FZToLattice

variable {I K : Type*} [Fintype I] {row : K ↪ I}

private def fzToLatticeForm (M : ExchangeMatrix row) : (I → ℤ) →ₗ[ℤ] (I → ℤ) →ₗ[ℤ] ℚ :=
  (Pi.basisFun ℤ I).constr ℤ fun i ↦
    (Pi.basisFun ℤ I).constr ℤ fun j ↦ M.fzToLatticeFormEntry i j

private theorem fzToLatticeForm_basis (M : ExchangeMatrix row) (i j : I) :
    M.fzToLatticeForm (Pi.basisFun ℤ I i) (Pi.basisFun ℤ I j) = M.fzToLatticeFormEntry i j := by
  simp only [fzToLatticeForm, Module.Basis.constr_basis]

private theorem fzToLatticeForm_apply (M : ExchangeMatrix row) (x y : I → ℤ) :
    M.fzToLatticeForm x y =
      ∑ i, ∑ j, (x i : ℚ) * (y j : ℚ) * M.fzToLatticeFormEntry i j := by
  have h1 : ∀ j, M.fzToLatticeForm x (Pi.basisFun ℤ I j) =
      ∑ i, (x i : ℚ) * M.fzToLatticeFormEntry i j := by
    intro j
    conv_lhs => rw [← (Pi.basisFun ℤ I).sum_repr x]
    simp only [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply,
      fzToLatticeForm_basis, Pi.basisFun_repr]
    rfl
  conv_lhs => rw [← (Pi.basisFun ℤ I).sum_repr y]
  simp only [map_sum, map_zsmul, Pi.basisFun_repr]
  simp only [h1, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem fzToLatticeForm_skew (M : ExchangeMatrix row) (x y : I → ℤ) :
    M.fzToLatticeForm x y = -M.fzToLatticeForm y x := by
  rw [fzToLatticeForm_apply, fzToLatticeForm_apply, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [M.fzToLatticeFormEntry_skew i j]
  ring

private theorem rat_sum_den_eq_one {α : Type*} [Fintype α] (f : α → ℚ)
    (hf : ∀ a, ∃ z : ℤ, f a = z) : (∑ a, f a).den = 1 := by
  choose z hz using hf
  have hsum : ∑ a, f a = ∑ a, (z a : ℚ) := Finset.sum_congr rfl fun a _ ↦ hz a
  rw [hsum, ← Int.cast_sum]
  exact Rat.den_intCast _

private theorem fzToLatticeForm_den_eq_one_of_unfrozen (M : ExchangeMatrix row) {x y : I → ℤ}
    (hx : ∀ i, x i ≠ 0 → i ∈ Set.range row) (hy : ∀ j, (M.fzToLatticeWeight j : ℤ) ∣ y j) :
    (M.fzToLatticeForm x y).den = 1 := by
  rw [fzToLatticeForm_apply]
  refine rat_sum_den_eq_one _ fun i ↦ ?_
  have hinner : ∀ j, ∃ z : ℤ, (x i : ℚ) * (y j : ℚ) * M.fzToLatticeFormEntry i j = z := fun j ↦ by
    by_cases hxi : x i = 0
    · exact ⟨0, by simp [hxi]⟩
    · obtain ⟨k, rfl⟩ := hx i hxi
      obtain ⟨q, hq⟩ := hy j
      refine ⟨x (row k) * q * M.matrix j k, ?_⟩
      rw [M.fzToLatticeFormEntry_row_left, hq]
      have hw : (M.fzToLatticeWeight j : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (M.fzToLatticeWeight_pos j).ne'
      push_cast
      field_simp [hw]
  choose z hz using hinner
  exact ⟨∑ j : I, z j, by push_cast; exact Finset.sum_congr rfl fun j _ ↦ hz j⟩

private theorem fzToLatticeForm_den_eq_one_of_unfrozen_inf_dual (M : ExchangeMatrix row)
    (x : I → ℤ) {y : I → ℤ} (hy1 : ∀ j, y j ≠ 0 → j ∈ Set.range row)
    (hy2 : ∀ j, (M.fzToLatticeWeight j : ℤ) ∣ y j) :
    (M.fzToLatticeForm x y).den = 1 := by
  classical
  rw [M.fzToLatticeForm_skew, Rat.neg_den, fzToLatticeForm_apply]
  refine rat_sum_den_eq_one _ fun j ↦ ?_
  have hinner : ∀ i, ∃ z : ℤ, (y j : ℚ) * (x i : ℚ) * M.fzToLatticeFormEntry j i = z := fun i ↦ by
    by_cases hyj : y j = 0
    · exact ⟨0, by simp [hyj]⟩
    · obtain ⟨k, rfl⟩ := hy1 j hyj
      obtain ⟨q, hq⟩ := hy2 (row k)
      by_cases hi : i ∈ Set.range row
      · obtain ⟨l, rfl⟩ := hi
        refine ⟨-(q * x (row l) * M.matrix (row k) l), ?_⟩
        rw [M.fzToLatticeFormEntry_row_left, hq]
        have hwl_ne : (M.fzToLatticeWeight (row l) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (M.fzToLatticeWeight_pos (row l)).ne'
        have hsk_ne : (M.symmetrizer k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (M.symmetrizer_pos k).ne'
        have hwkq : ((M.fzToLatticeWeight (row k) : ℚ)) * (M.symmetrizer k : ℚ) =
            (M.symmetrizerLcm : ℚ) := by exact_mod_cast M.fzToLatticeWeight_mul_symmetrizer k
        have hwlq : ((M.fzToLatticeWeight (row l) : ℚ)) * (M.symmetrizer l : ℚ) =
            (M.symmetrizerLcm : ℚ) := by exact_mod_cast M.fzToLatticeWeight_mul_symmetrizer l
        have hskewq : (M.symmetrizer l : ℚ) * (M.matrix (row l) k : ℚ) =
            -((M.symmetrizer k : ℚ) * (M.matrix (row k) l : ℚ)) := by
          exact_mod_cast M.symmetrizer_mul_matrix l k
        push_cast
        field_simp [hwl_ne]
        apply mul_right_cancel₀ hsk_ne
        linear_combination
          (q : ℚ) * (x (row l) : ℚ) * (M.matrix (row l) k : ℚ) * (hwkq - hwlq) +
            (q : ℚ) * (x (row l) : ℚ) * (M.fzToLatticeWeight (row l) : ℚ) * hskewq
      · refine ⟨y (row k) * x i * M.matrix i k, ?_⟩
        rw [M.fzToLatticeFormEntry_row_left, M.fzToLatticeWeight_of_notMem_range hi]
        push_cast
        simp
  choose z hz using hinner
  exact ⟨∑ i : I, z i, by push_cast; exact Finset.sum_congr rfl fun i _ ↦ hz i⟩

/-- The canonical skew lattice datum on `I → ℤ` associated to an extended exchange matrix
`M : ExchangeMatrix row`, with unfrozen sublattice spanned by `(e_{row k})`, dual sublattice
with weights `d_k = L / s_k` and `d_j = 1`, and zero frozen–frozen form. -/
def fzToLatticeDatum (M : ExchangeMatrix row) : SkewLatticeDatum (I → ℤ) where
  unfrozen := Submodule.span ℤ (Pi.basisFun ℤ I '' Set.range row)
  unfrozen_saturated := by
    rw [Submodule.isClosed_saturation_iff]
    intro c hc x hcx
    rw [mem_span_pi_basisFun_image_iff] at hcx ⊢
    intro i hi
    exact hcx i (mul_ne_zero (nonZeroDivisors.ne_zero hc) hi)
  dualSublattice := Submodule.span ℤ (Set.range fun i ↦ M.fzToLatticeWeight i • Pi.basisFun ℤ I i)
  dualSublattice_finiteIndex := M.fzToLattice_dualSublattice_finiteIndex
  form := M.fzToLatticeForm
  form_skew := M.fzToLatticeForm_skew
  form_unfrozen_dualSublattice_den_eq_one {x y} hx hy := by
    rw [mem_span_pi_basisFun_image_iff] at hx
    rw [M.mem_span_weight_smul_pi_basisFun_iff] at hy
    exact M.fzToLatticeForm_den_eq_one_of_unfrozen hx hy
  form_unfrozen_inf_dualSublattice_den_eq_one x {y} hy :=
    M.fzToLatticeForm_den_eq_one_of_unfrozen_inf_dual x
      ((mem_span_pi_basisFun_image_iff (Set.range row) y).mp hy.1)
      ((M.mem_span_weight_smul_pi_basisFun_iff y).mp hy.2)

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
    M.fzToLatticeDatum.form x y = M.fzToLatticeForm x y :=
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

@[simp]
theorem fzToLatticeDatum_form_basis_row_left (M : ExchangeMatrix row) (k : K) (i : I) :
    M.fzToLatticeDatum.form (Pi.basisFun ℤ I (row k)) (Pi.basisFun ℤ I i) =
      (M.matrix i k : ℚ) / (M.fzToLatticeWeight i : ℚ) := by
  rw [fzToLatticeDatum_form, M.fzToLatticeForm_basis, M.fzToLatticeFormEntry_row_left]

theorem fzToLatticeDatum_form_basis_frozen (M : ExchangeMatrix row) {i j : I}
    (hi : i ∉ Set.range row) (hj : j ∉ Set.range row) :
    M.fzToLatticeDatum.form (Pi.basisFun ℤ I i) (Pi.basisFun ℤ I j) = 0 := by
  classical
  rw [fzToLatticeDatum_form, M.fzToLatticeForm_basis]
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

/-- Unconditional matrix recovery `latticeToFZ(fzToLattice M) = M` on underlying extended
matrices after identifying `M.fzToLattice.unfrozenIndex` with `K`. -/
theorem reindex_latticeToFZ_fzToLattice_matrix (M : ExchangeMatrix row) :
    (ExchangeMatrix.reindex (row' := row) (_root_.Equiv.refl I)
        ((_root_.Equiv.ofInjective row row.injective).trans
          (Set.equivOfEq M.fzToLattice_unfrozenIndex.symm)).symm
        (fun k ↦ by
          simp only [_root_.Equiv.refl_apply, Function.Embedding.subtype_apply,
            _root_.Equiv.symm_trans_apply, Set.equivOfEq_symm_apply]
          exact (_root_.Equiv.apply_ofInjective_symm row.injective _).symm)
        M.fzToLattice.latticeToFZ).matrix =
      M.matrix := by
  ext i k
  simp [Matrix.submatrix_apply]

private theorem weightLcm_fzToLattice_of_nonempty [Fintype K] [Nonempty K]
    (M : ExchangeMatrix row) :
    M.fzToLattice.weightLcm =
      M.symmetrizerLcm / Finset.univ.gcd (fun k : K ↦ (M.symmetrizer k).natAbs) := by
  classical
  let g := Finset.univ.gcd fun k : K ↦ (M.symmetrizer k).natAbs
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    obtain ⟨k⟩ := ‹Nonempty K›
    exact (M.symmetrizer_pos k).ne' (Int.natAbs_eq_zero.mp ((Finset.gcd_eq_zero_iff.mp h) k
      (Finset.mem_univ k)))
  have hg_dvd : ∀ k : K, g ∣ (M.symmetrizer k).natAbs := fun k ↦
    Finset.gcd_dvd (Finset.mem_univ k)
  have hgL : g ∣ M.symmetrizerLcm := by
    obtain ⟨k⟩ := ‹Nonempty K›
    exact (hg_dvd k).trans (M.natAbs_symmetrizer_dvd_symmetrizerLcm k)
  have hweightLcm : M.fzToLattice.weightLcm =
      Finset.univ.lcm fun k : K ↦ M.fzToLatticeWeight (row k) := by
    let := Fintype.ofFinite M.fzToLattice.unfrozenIndex
    rw [M.fzToLattice.weightLcm_eq_lcm]
    exact univ_lcm_equiv
      ((_root_.Equiv.ofInjective row row.injective).trans
        (Set.equivOfEq M.fzToLattice_unfrozenIndex.symm))
      fun k ↦ M.fzToLattice.weight k.val
  rw [hweightLcm]
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun k _ ↦ ?_) (dvd_symmetrizerLcm_div_gcd_of_dvd_lcm
    M hg_pos hgL (Finset.lcm_dvd fun k _ ↦ M.fzToLatticeWeight_dvd_symmetrizerLcm (row k)))
  rw [fzToLatticeWeight_row]
  refine ⟨(M.symmetrizer k).natAbs / g, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hg_pos
  rw [Nat.div_mul_cancel hgL]
  calc
    M.symmetrizerLcm = (M.symmetrizerLcm / (M.symmetrizer k).natAbs) * (M.symmetrizer k).natAbs :=
      (Nat.div_mul_cancel (M.natAbs_symmetrizer_dvd_symmetrizerLcm k)).symm
    _ = (M.symmetrizerLcm / (M.symmetrizer k).natAbs) * (((M.symmetrizer k).natAbs / g) * g) := by
      rw [Nat.div_mul_cancel (hg_dvd k)]
    _ = (M.symmetrizerLcm / (M.symmetrizer k).natAbs) * ((M.symmetrizer k).natAbs / g) * g := by
      ring

/-- In general, `fzToLattice` divides the symmetrizer of `M` by the gcd of all symmetrizers. -/
theorem latticeToFZ_fzToLattice_symmetrizer [Fintype K] (M : ExchangeMatrix row) (k : K) :
    M.fzToLattice.latticeToFZ.symmetrizer ⟨row k, by simp⟩ =
      M.symmetrizer k /
        ((Finset.univ.gcd (fun j : K ↦ (M.symmetrizer j).natAbs) : ℕ) : ℤ) := by
  have : Nonempty K := ⟨k⟩
  let g := Finset.univ.gcd fun j : K ↦ (M.symmetrizer j).natAbs
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    exact (M.symmetrizer_pos k).ne' (Int.natAbs_eq_zero.mp ((Finset.gcd_eq_zero_iff.mp h) k
      (Finset.mem_univ k)))
  have hg_dvd : g ∣ (M.symmetrizer k).natAbs := Finset.gcd_dvd (Finset.mem_univ k)
  have hgL : g ∣ M.symmetrizerLcm :=
    hg_dvd.trans (M.natAbs_symmetrizer_dvd_symmetrizerLcm k)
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
        ((_root_.Equiv.ofInjective row row.injective).trans
          (Set.equivOfEq M.fzToLattice_unfrozenIndex.symm)).symm
        (fun k ↦ by
          simp only [_root_.Equiv.refl_apply, Function.Embedding.subtype_apply,
            _root_.Equiv.symm_trans_apply, Set.equivOfEq_symm_apply]
          exact (_root_.Equiv.apply_ofInjective_symm row.injective _).symm)
        M.fzToLattice.latticeToFZ =
      M := by
  ext : 1
  · exact M.reindex_latticeToFZ_fzToLattice_matrix
  · ext k
    rcases hgcd with hempty | h1
    · exact isEmptyElim k
    · rw [reindex_symmetrizer, Function.comp_apply, _root_.Equiv.symm_symm]
      have hk : ((_root_.Equiv.ofInjective row row.injective).trans
          (Set.equivOfEq M.fzToLattice_unfrozenIndex.symm)) k = ⟨row k, by simp⟩ :=
        Subtype.ext rfl
      rw [hk]
      have hsym := M.latticeToFZ_fzToLattice_symmetrizer k
      simp only [h1, Nat.cast_one, Int.ediv_one] at hsym
      exact hsym

section Reindex

variable {I' K' : Type*} {row' : K' ↪ I'}

/-- The skew lattice datum equivalence induced by relabelling the rows and columns of an
extended exchange matrix. -/
def fzToLatticeDatumEquiv [Fintype I'] (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (M : ExchangeMatrix row) :
    M.fzToLatticeDatum.Equiv (reindex eI eK h M).fzToLatticeDatum where
  toLinearEquiv := LinearEquiv.piCongrLeft' ℤ (fun _ ↦ ℤ) eI
  map_unfrozen_iff x := by
    rw [fzToLatticeDatum_unfrozen, fzToLatticeDatum_unfrozen, mem_span_pi_basisFun_image_iff,
      mem_span_pi_basisFun_image_iff]
    constructor
    · intro hx i hxi
      obtain ⟨k', hk'⟩ := hx (eI i) (by simpa using hxi)
      exact ⟨eK.symm k', eI.injective (by rw [h, eK.apply_symm_apply, hk'])⟩
    · intro hx i' hi'
      obtain ⟨k, hk⟩ := hx (eI.symm i') (by simpa using hi')
      exact ⟨eK k, by rw [← h, hk, eI.apply_symm_apply]⟩
  map_dualSublattice_iff x := by
    rw [fzToLatticeDatum_dualSublattice, fzToLatticeDatum_dualSublattice,
      mem_span_weight_smul_pi_basisFun_iff, mem_span_weight_smul_pi_basisFun_iff]
    constructor
    · intro hx i; simpa [fzToLatticeWeight_reindex] using hx (eI i)
    · intro hx i'; simpa [fzToLatticeWeight_reindex] using hx (eI.symm i')
  map_form x y := by
    rw [fzToLatticeDatum_form, fzToLatticeDatum_form, fzToLatticeForm_apply,
      fzToLatticeForm_apply]
    refine (Fintype.sum_equiv eI.symm _ _ fun i' ↦ ?_).trans rfl
    refine Fintype.sum_equiv eI.symm _ _ fun j' ↦ ?_
    simp [fzToLatticeFormEntry_reindex]

/-- Relabelling `M.fzToLattice` along `eI` and transporting by `fzToLatticeDatumEquiv` yields
`(reindex eI eK h M).fzToLattice`. -/
theorem map_reindex_fzToLattice [Fintype I'] (eI : I ≃ I') (eK : K ≃ K')
    (h : ∀ k, eI (row k) = row' (eK k)) (M : ExchangeMatrix row) :
    (M.fzToLattice.reindex eI).map (M.fzToLatticeDatumEquiv eI eK h) =
      (reindex eI eK h M).fzToLattice := by
  classical
  ext i' j'
  simp [fzToLatticeDatumEquiv, Pi.single_apply, eI.symm.injective.eq_iff]

end Reindex

end FZToLattice

end TauCeti.ExchangeMatrix

section Examples

open TauCeti

private def fin2AltForm (c : ℚ) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℚ :=
  (Pi.basisFun ℤ (Fin 2)).constr ℤ fun i ↦
    (Pi.basisFun ℤ (Fin 2)).constr ℤ fun j ↦
      if i = 0 ∧ j = 1 then c else if i = 1 ∧ j = 0 then -c else 0

private theorem fin2AltForm_skew (c : ℚ) (x y : Fin 2 → ℤ) :
    fin2AltForm c x y = -fin2AltForm c y x := by
  conv_lhs => rw [← (Pi.basisFun ℤ (Fin 2)).sum_repr x, ← (Pi.basisFun ℤ (Fin 2)).sum_repr y]
  conv_rhs => rw [← (Pi.basisFun ℤ (Fin 2)).sum_repr y, ← (Pi.basisFun ℤ (Fin 2)).sum_repr x]
  simp only [fin2AltForm, map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply,
    Module.Basis.constr_basis, Pi.basisFun_repr]
  simp only [zsmul_eq_mul, Fin.sum_univ_two]
  norm_num
  ring

private def fin2UnitDetDatum : SkewLatticeDatum (Fin 2 → ℤ) where
  unfrozen := ⊤
  unfrozen_saturated := by simp [Submodule.isClosed_saturation_iff]
  dualSublattice := ⊤
  dualSublattice_finiteIndex := by
    rw [Submodule.top_toAddSubgroup]
    infer_instance
  form := fin2AltForm 1
  form_skew := fin2AltForm_skew 1
  form_unfrozen_dualSublattice_den_eq_one {x y} _ _ := by
    conv_lhs => rw [← (Pi.basisFun ℤ (Fin 2)).sum_repr x, ← (Pi.basisFun ℤ (Fin 2)).sum_repr y]
    simp only [fin2AltForm, map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply,
      Module.Basis.constr_basis, Pi.basisFun_repr]
    simp only [zsmul_eq_mul, Fin.sum_univ_two]
    norm_num
    norm_cast
  form_unfrozen_inf_dualSublattice_den_eq_one x {y} _ := by
    conv_lhs => rw [← (Pi.basisFun ℤ (Fin 2)).sum_repr x, ← (Pi.basisFun ℤ (Fin 2)).sum_repr y]
    simp only [fin2AltForm, map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply,
      Module.Basis.constr_basis, Pi.basisFun_repr]
    simp only [zsmul_eq_mul, Fin.sum_univ_two]
    norm_num
    norm_cast

-- Signed mutation check on `Fin 2 → ℤ` with the determinant form and unit weights: positive
-- mutation at `0` fixes `e₁`, and a second positive mutation at `0` sends `e₁` to `e₁ - e₀`.
example :
    let B : fin2UnitDetDatum.AdaptedBasis (Fin 2) :=
      { basis := Pi.basisFun ℤ (Fin 2)
        unfrozenIndex := Set.univ
        span_unfrozen := by rw [Set.image_univ, (Pi.basisFun ℤ (Fin 2)).span_eq]; rfl
        weight := fun _ ↦ 1
        weight_pos _ := zero_lt_one
        span_dualSublattice := by
          rw [show fin2UnitDetDatum.dualSublattice = ⊤ from rfl]
          simpa only [one_smul] using (Pi.basisFun ℤ (Fin 2)).span_eq }
    (B.mutate 0 (Set.mem_univ 0) 1).basis 1 = Pi.basisFun ℤ (Fin 2) 1 ∧
      ((B.mutate 0 (Set.mem_univ 0) 1).mutate 0 (by simp [B]) 1).basis 1 =
        Pi.basisFun ℤ (Fin 2) 1 - Pi.basisFun ℤ (Fin 2) 0 := by
  intro B
  have h10 : B.exchangeEntryInt 1 0 (Or.inr (Set.mem_univ 0)) = -1 := by
    apply Int.cast_injective (α := ℚ)
    simp [SkewLatticeDatum.AdaptedBasis.exchangeEntry_def, B, fin2UnitDetDatum, fin2AltForm]
  refine ⟨?_, ?_⟩
  · rw [B.mutate_basis_of_ne 0 (Set.mem_univ 0) 1 (by decide : (1 : Fin 2) ≠ 0), h10]
    simp [B]
  · rw [(B.mutate 0 (Set.mem_univ 0) 1).mutate_basis_of_ne 0 (by simp [B]) 1
        (by decide : (1 : Fin 2) ≠ 0),
      B.mutate_basis_of_ne 0 (Set.mem_univ 0) 1 (by decide : (1 : Fin 2) ≠ 0),
      B.exchangeEntryInt_mutate_self_right 0 (Set.mem_univ 0) 1 1 _,
      B.mutate_basis_self, h10]
    simp [B, sub_eq_add_neg]

-- Rank-2 nonsymmetric transport check: `B = !![0, 1; -2, 0]` with symmetrizer `![2, 1]` yields
-- weights `![1, 2]`, exchange entries `Bᵀ`, and `latticeToFZ` recovers `B`.
example :
    let B : ExchangeMatrix (Function.Embedding.refl (Fin 2)) :=
      { matrix := !![0, 1; -2, 0]
        symmetrizer := ![2, 1]
        isSkewSymmetrizer := ⟨by decide, by decide⟩ }
    B.fzToLattice.weight 0 = 1 ∧ B.fzToLattice.weight 1 = 2 ∧
      B.fzToLattice.exchangeEntry 0 1 = -2 ∧ B.fzToLattice.exchangeEntry 1 0 = 1 ∧
      ExchangeMatrix.reindex (row' := Function.Embedding.refl (Fin 2)) (_root_.Equiv.refl (Fin 2))
        ((_root_.Equiv.ofInjective (Function.Embedding.refl (Fin 2))
          (Function.Embedding.refl (Fin 2)).injective).trans
          (Set.equivOfEq B.fzToLattice_unfrozenIndex.symm)).symm
        (fun k ↦ by
          simp only [_root_.Equiv.refl_apply, Function.Embedding.subtype_apply,
            _root_.Equiv.symm_trans_apply, Set.equivOfEq_symm_apply]
          exact (_root_.Equiv.apply_ofInjective_symm
            (Function.Embedding.refl (Fin 2)).injective _).symm)
        B.fzToLattice.latticeToFZ = B := by
  intro B
  have hlcm : B.symmetrizerLcm = 2 := by
    have hdef : B.symmetrizerLcm = Finset.univ.lcm fun k : Fin 2 ↦ (B.symmetrizer k).natAbs := by
      simp only [ExchangeMatrix.symmetrizerLcm]; congr; exact Subsingleton.elim _ _
    rw [hdef]
    decide
  have hgcd : Finset.univ.gcd (fun k : Fin 2 ↦ (B.symmetrizer k).natAbs) = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, B.reindex_latticeToFZ_fzToLattice (Or.inr hgcd)⟩
  · rw [ExchangeMatrix.fzToLattice_weight,
      show (0 : Fin 2) = Function.Embedding.refl (Fin 2) 0 from rfl,
      B.fzToLatticeWeight_row, hlcm]
    simp [B]
  · rw [ExchangeMatrix.fzToLattice_weight,
      show (1 : Fin 2) = Function.Embedding.refl (Fin 2) 1 from rfl,
      B.fzToLatticeWeight_row, hlcm]
    simp [B]
  · simpa [B] using B.exchangeEntry_fzToLattice_row 0 1
  · simpa [B] using B.exchangeEntry_fzToLattice_row 1 0

-- Weight-gcd normalization check: on `Fin 1 → ℤ`, `N° = 2ℤe`, `d = 2`, zero form, `g = 2`
-- sends `d' = 1`, `N°_2 = ⊤`, and maps `e*/2` to `e*`.
example :
    let d : SkewLatticeDatum (Fin 1 → ℤ) :=
      { unfrozen := ⊤
        unfrozen_saturated := by simp [Submodule.isClosed_saturation_iff]
        dualSublattice := Submodule.span ℤ (Set.range fun i : Fin 1 ↦ 2 • Pi.basisFun ℤ (Fin 1) i)
        dualSublattice_finiteIndex := by
          let f : (Fin 1 → ℤ) →+ (Fin 1 → ZMod 2) :=
            { toFun x i := (x i : ZMod 2)
              map_zero' := by ext i; simp
              map_add' x y := by ext i; simp }
          refine AddSubgroup.finiteIndex_of_le (H := f.ker) fun x hx ↦ ?_
          have h2 : (2 : ℤ) ∣ x 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hx 0)
          obtain ⟨q, hq⟩ := h2
          change x ∈ Submodule.span ℤ (Set.range fun i : Fin 1 ↦ 2 • Pi.basisFun ℤ (Fin 1) i)
          rw [← (Pi.basisFun ℤ (Fin 1)).sum_repr x, Finset.univ_unique]
          simp only [Fin.default_eq_zero, Finset.sum_singleton, Pi.basisFun_repr, hq, mul_comm,
            ← smul_smul]
          exact Submodule.smul_mem _ q (Submodule.subset_span ⟨0, rfl⟩)
        form := 0
        form_skew _ _ := by simp
        form_unfrozen_dualSublattice_den_eq_one _ _ := by simp
        form_unfrozen_inf_dualSublattice_den_eq_one _ _ := by simp }
    let B : d.AdaptedBasis (Fin 1) :=
      { basis := Pi.basisFun ℤ (Fin 1)
        unfrozenIndex := Set.univ
        span_unfrozen := by rw [Set.image_univ, (Pi.basisFun ℤ (Fin 1)).span_eq]
        weight := fun _ ↦ 2
        weight_pos _ := by decide
        span_dualSublattice := rfl }
    have hdvd : ∀ i : Fin 1, 2 ∣ B.weight i := fun _ ↦ dvd_refl 2
    (B.divDualSublattice 2 (by decide) hdvd).weight 0 = 1 ∧
      (d.divDualSublattice 2).dualSublattice = ⊤ ∧
      d.divDualLatticeEquiv 2 (by decide) (B.exists_nsmul_eq_of_dvd_weight hdvd)
        (B.dualSublatticeBasis.dualBasis 0) =
        (B.divDualSublattice 2 (by decide) hdvd).dualSublatticeBasis.dualBasis 0 := by
  intro d B hdvd
  refine ⟨?_, ?_, B.divDualLatticeEquiv_dualBasis 2 (by decide) hdvd 0⟩
  · rw [SkewLatticeDatum.AdaptedBasis.divDualSublattice_weight]; simp [B]
  rw [eq_top_iff]
  intro x _
  rw [SkewLatticeDatum.mem_divDualSublattice_dualSublattice_iff]
  change (2 : ℤ) • x ∈ Submodule.span ℤ (Set.range fun i : Fin 1 ↦ 2 • Pi.basisFun ℤ (Fin 1) i)
  rw [← (Pi.basisFun ℤ (Fin 1)).sum_repr x, Finset.univ_unique, Finset.sum_singleton,
    Fin.default_eq_zero, smul_smul, mul_comm, ← smul_smul]
  exact Submodule.smul_mem _ (x 0) (Submodule.subset_span ⟨0, rfl⟩)

-- Rank zero (`K = Empty`) has `lcm ∅ = 1` and `latticeToFZ ∘ fzToLattice = id`.
example (row : Empty ↪ Fin 1) (M : ExchangeMatrix row) :
    M.symmetrizerLcm = 1 ∧
      ExchangeMatrix.reindex (row' := row) (_root_.Equiv.refl (Fin 1))
        ((_root_.Equiv.ofInjective row row.injective).trans
          (Set.equivOfEq M.fzToLattice_unfrozenIndex.symm)).symm
        (fun k ↦ by
          simp only [_root_.Equiv.refl_apply, Function.Embedding.subtype_apply,
            _root_.Equiv.symm_trans_apply, Set.equivOfEq_symm_apply]
          exact (_root_.Equiv.apply_ofInjective_symm row.injective _).symm)
        M.fzToLattice.latticeToFZ = M :=
  ⟨M.symmetrizerLcm_of_isEmpty, M.reindex_latticeToFZ_fzToLattice (Or.inl inferInstance)⟩

-- Frozen–frozen form and frozen weights are lost under `latticeToFZ`: two adapted bases on
-- `Fin 2 → ℤ` with no mutable indices can differ in frozen weights and frozen–frozen form.
example :
    ∃ (d₁ d₂ : SkewLatticeDatum (Fin 2 → ℤ))
      (B₁ : d₁.AdaptedBasis (Fin 2)) (B₂ : d₂.AdaptedBasis (Fin 2)),
      B₁.unfrozenIndex = ∅ ∧ B₂.unfrozenIndex = ∅ ∧
        B₁.weight 0 ≠ B₂.weight 0 ∧
        d₁.form (B₁.basis 0) (B₁.basis 1) ≠ d₂.form (B₂.basis 0) (B₂.basis 1) := by
  let M₀ : ExchangeMatrix (⟨isEmptyElim, fun x ↦ isEmptyElim x⟩ : Empty ↪ Fin 2) :=
    { matrix := Matrix.of fun _ (k : Empty) ↦ isEmptyElim k
      symmetrizer := isEmptyElim
      isSkewSymmetrizer := ⟨isEmptyElim, isEmptyElim⟩ }
  let d₂ : SkewLatticeDatum (Fin 2 → ℤ) :=
    { unfrozen := ⊥
      unfrozen_saturated := by
        rw [Submodule.isClosed_saturation_iff]
        intro r hr x hrx
        ext i
        exact (mul_eq_zero.mp (congrFun hrx i)).resolve_left (nonZeroDivisors.ne_zero hr)
      dualSublattice := Submodule.span ℤ (Set.range fun i : Fin 2 ↦ 2 • Pi.basisFun ℤ (Fin 2) i)
      dualSublattice_finiteIndex := by
        let f : (Fin 2 → ℤ) →+ (Fin 2 → ZMod 2) :=
          { toFun x i := (x i : ZMod 2)
            map_zero' := by ext i; simp
            map_add' x y := by ext i; simp }
        refine AddSubgroup.finiteIndex_of_le (H := f.ker) fun x hx ↦ ?_
        choose q hq using fun i ↦
          (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) 2).mp (congrFun hx i)
        change x ∈ Submodule.span ℤ (Set.range fun i : Fin 2 ↦ 2 • Pi.basisFun ℤ (Fin 2) i)
        rw [← (Pi.basisFun ℤ (Fin 2)).sum_repr x]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        simp only [Pi.basisFun_repr, hq i, mul_comm, ← smul_smul, Nat.cast_smul_eq_nsmul ℤ]
        exact Submodule.smul_mem _ (q i) (Submodule.subset_span ⟨i, rfl⟩)
      form := fin2AltForm (1 / 2)
      form_skew := fin2AltForm_skew (1 / 2)
      form_unfrozen_dualSublattice_den_eq_one {x _} hx _ := by
        rw [Submodule.mem_bot] at hx
        simp [hx]
      form_unfrozen_inf_dualSublattice_den_eq_one _ {y} hy := by
        have hy1 : y ∈ (⊥ : Submodule ℤ (Fin 2 → ℤ)) := hy.1
        rw [Submodule.mem_bot] at hy1
        simp [hy1] }
  let B₂ : d₂.AdaptedBasis (Fin 2) :=
    { basis := Pi.basisFun ℤ (Fin 2)
      unfrozenIndex := ∅
      span_unfrozen := by simp [d₂]
      weight := fun _ ↦ 2
      weight_pos _ := by decide
      span_dualSublattice := rfl }
  have h0 : M₀.fzToLatticeDatum.form (M₀.fzToLattice.basis 0) (M₀.fzToLattice.basis 1) = 0 :=
    M₀.fzToLatticeDatum_form_basis_frozen (by simp) (by simp)
  refine ⟨_, d₂, M₀.fzToLattice, B₂, by ext i; simp, rfl, by simp [B₂], ?_⟩
  rw [h0]
  simp [d₂, B₂, fin2AltForm]

end Examples
