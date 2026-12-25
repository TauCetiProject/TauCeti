/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Monomial
import TauCeti.GroupTheory.DoubleCoset.Generation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Subgroups of `SL₂` containing the diagonal torus

Let `k` be a field with more than two elements in which every element is a square, for instance an
algebraically closed field, and let `T` be the group of diagonal matrices in `SL₂(k)`. This file
proves that `T` lies in exactly these subgroups: `T` itself, the group of monomial matrices, the
upper-triangular subgroup `B`, the lower-triangular subgroup, and `SL₂(k)`. The monomial group is
the normalizer of `T`, by
`Matrix.SpecialLinearGroup.normalizer_diagonalTorus_eq_comap_monomialGL`.

The main step is that a subgroup `H` containing `T` and one matrix whose first row has two nonzero
entries contains `B`. Multiplying a matrix by diagonal matrices on both sides preserves the product
`P` of its diagonal entries, and because every element of `k` is a square, any two matrices with
no zero in the first row and the same `P` are related in this way. For `P = 1` this produces `B`.
For the other values a suitable quotient of two such matrices again has no zero in its first row
and has a new value of `P`: from `P = 0` one reaches `P = 1`, from a value other than `0`, `1` and
`1/2` one reaches `P = 0`, and from `P = 1/2` one first reaches another value. If neither `B` nor
the lower-triangular subgroup is contained in `H`, then every row of every matrix in `H` has a zero
entry, so `H` consists of monomial matrices.

Both hypotheses on `k` are used. Over the field with two elements `T` is trivial, so the subgroup
of order three also contains it. Over a field with nonsquares there can be further subgroups: over
the field with three elements `T` is the centre `{1, -1}`, which also lies in cyclic subgroups of
order four that are not monomial.

## Main declarations

* `Matrix.SpecialLinearGroup.diagonalTorus_two_le_iff`: the classification of the subgroups of
  `SL₂(k)` containing the diagonal torus.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §28.3: the rank-one Bruhat decomposition, by
  which `B` is a maximal proper subgroup.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Lemma VI.11.2, p. 237, which uses the corresponding statement for connected closed subgroups.
-/

public section

open Matrix TauCeti
open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

section Field

variable {k : Type*} [Field k] {H : Subgroup SL(2, k)}

/-- If every element of `k` is a square, a subgroup containing the torus and a matrix with no zero
in its first row contains every matrix with no zero in its first row and the same product of
diagonal entries. -/
private theorem mem_of_mul_eq (hsq : ∀ x : k, IsSquare x) (hT : diagonalTorus k 2 ≤ H)
    {g h : SL(2, k)} (hg : g ∈ H) (hg0 : g 0 0 ≠ 0) (hg1 : g 0 1 ≠ 0)
    (hh0 : h 0 0 ≠ 0) (hh1 : h 0 1 ≠ 0) (hgh : h 0 0 * h 1 1 = g 0 0 * g 1 1) : h ∈ H := by
  -- Rescale `g` by diagonal matrices on both sides.
  obtain ⟨u, hu⟩ := hsq (h 0 0 * h 0 1 / (g 0 0 * g 0 1))
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp_all
  have hv0 : h 0 0 / (u * g 0 0) ≠ 0 := div_ne_zero hh0 (mul_ne_zero hu0 hg0)
  have hdiag (x : kˣ) : diag2nUnit (zero_ne_one' (Fin 2)) x ∈ H :=
    hT <| by rw [mem_diagonalTorus_iff, diag2nUnit_coe]; exact isDiag_diagonal _
  have hdg := fin_two_mul_sub_mul_eq_one g
  have hdh := fin_two_mul_sub_mul_eq_one h
  convert H.mul_mem (H.mul_mem (hdiag (Units.mk0 u hu0)) hg) (hdiag (Units.mk0 _ hv0)) using 1
  rw [div_eq_iff (mul_ne_zero hg0 hg1)] at hu
  -- The lower-left entry is determined by the others, because both determinants are one.
  have h10 : h 1 0 * h 0 1 = g 1 0 * g 0 1 := by linear_combination hgh + hdg - hdh
  ext i j
  fin_cases i <;> fin_cases j
  · suffices h 0 0 = u * g 0 0 * (h 0 0 / (u * g 0 0)) by
      simpa [-diag2nUnit_mk0, Matrix.mul_apply, diagonal_apply]
    field_simp
  · suffices h 0 1 = u * g 0 1 * (u * g 0 0 / h 0 0) by
      simpa [-diag2nUnit_mk0, Matrix.mul_apply, diagonal_apply]
    rw [← mul_div_assoc, eq_div_iff hh0]
    linear_combination hu
  · suffices h 1 0 = u⁻¹ * g 1 0 * (h 0 0 / (u * g 0 0)) by
      simpa [-diag2nUnit_mk0, Matrix.mul_apply, diagonal_apply]
    field_simp
    refine mul_right_cancel₀ hh1 (mul_right_cancel₀ hg1 ?_)
    linear_combination (-h 1 0 * h 0 1) * hu + h 0 0 * h 0 1 * h10
  · suffices h 1 1 = u⁻¹ * g 1 1 * (u * g 0 0 / h 0 0) by
      simpa [-diag2nUnit_mk0, Matrix.mul_apply, diagonal_apply]
    field_simp
    linear_combination hgh

/-- If a subgroup contains every matrix with no zero in its first row whose diagonal entries
multiply to `P`, then for all nonzero `x` and `y` it contains a matrix with first row
`(x P / y + 1 - P, y - x)` and lower-right entry `1 - P + P y / x`, a quotient of two of them. -/
private theorem exists_mem_of_forall_mem {P : k}
    (hP : ∀ h : SL(2, k), h 0 0 ≠ 0 → h 0 1 ≠ 0 → h 0 0 * h 1 1 = P → h ∈ H) {x y : k}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g ∈ H, g 0 0 = x * P / y + 1 - P ∧ g 0 1 = y - x ∧ g 1 1 = 1 - P + P * y / x := by
  have hmem {z : k} (hz : z ≠ 0) :
      ∃ h ∈ H, (h : Matrix (Fin 2) (Fin 2) k) = !![z, 1; P - 1, P / z] :=
    ⟨⟨!![z, 1; P - 1, P / z], by rw [det_fin_two_of, mul_div_cancel₀ _ hz]; ring⟩,
      hP _ (by simpa) (by simp) (by simp [mul_div_cancel₀, hz]), rfl⟩
  obtain ⟨h, hh, hhx⟩ := hmem hx
  obtain ⟨h', hh', hhy⟩ := hmem hy
  refine ⟨_, H.mul_mem hh (H.inv_mem hh'), ?_, ?_, ?_⟩ <;>
    rw [coe_mul, coe_inv, hhx, hhy, adjugate_fin_two_of] <;> simp <;> ring

section BorelLe

variable (hsq : ∀ x : k, IsSquare x) (hT : diagonalTorus k 2 ≤ H) {g : SL(2, k)} (hg : g ∈ H)
  (hg0 : g 0 0 ≠ 0) (hg1 : g 0 1 ≠ 0)
include hsq hT hg hg0 hg1

/-- A subgroup containing the torus and a matrix with no zero in its first row whose diagonal
entries multiply to `1` contains the standard Borel subgroup. -/
private theorem SL2Borel_le_of_mul_eq_one (hP : g 0 0 * g 1 1 = 1) : SL2Borel k ≤ H := by
  intro h hh
  rw [SL2Borel.mem_iff] at hh
  have hdet : h 0 0 * h 1 1 = 1 := by
    simpa [hh] using fin_two_mul_sub_mul_eq_one h
  by_cases hh1 : h 0 1 = 0
  · exact hT (mem_diagonalTorus_two_iff.mpr ⟨hh1, hh⟩)
  · -- A nondiagonal element of the Borel subgroup is a rescaling of `g`.
    exact mem_of_mul_eq hsq hT hg hg0 hg1 (left_ne_zero_of_mul_eq_one hdet) hh1
      (hdet.trans hP.symm)

variable [Nontrivial kˣ]

/-- A subgroup containing the torus and a matrix with no zero in its first row whose lower-right
entry vanishes contains the standard Borel subgroup. -/
private theorem SL2Borel_le_of_apply_eq_zero (hP : g 1 1 = 0) : SL2Borel k ≤ H := by
  -- Some quotient of two rescalings of `g` is a nontrivial upper transvection.
  obtain ⟨u, hu⟩ := exists_ne (1 : kˣ)
  obtain ⟨g', hg', h0, h1, h2⟩ := exists_mem_of_forall_mem
    (fun _ ↦ mem_of_mul_eq hsq hT hg hg0 hg1) one_ne_zero u.ne_zero
  simp only [hP, mul_zero, zero_div, zero_mul, zero_add, sub_zero, add_zero] at h0 h2
  exact SL2Borel_le_of_mul_eq_one hsq hT hg' (by simp [h0])
    (by simpa [h1, sub_eq_zero] using hu) (by simp [h0, h2])

/-- A subgroup containing the torus and a matrix with no zero in its first row whose diagonal
entries do not multiply to `1/2` contains the standard Borel subgroup. -/
private theorem SL2Borel_le_of_two_mul_ne_one (hP : 2 * (g 0 0 * g 1 1) ≠ 1) :
    SL2Borel k ≤ H := by
  by_cases h11 : g 1 1 = 0
  · exact SL2Borel_le_of_apply_eq_zero hsq hT hg hg0 hg1 h11
  by_cases hP1 : g 0 0 * g 1 1 = 1
  · exact SL2Borel_le_of_mul_eq_one hsq hT hg hg0 hg1 hP1
  -- Otherwise some quotient of two rescalings of `g` has lower-right entry zero.
  have hP0 := mul_ne_zero hg0 h11
  have hP1' := sub_ne_zero.mpr hP1
  obtain ⟨g', hg', h0, h1, h2⟩ := exists_mem_of_forall_mem
    (fun _ ↦ mem_of_mul_eq hsq hT hg hg0 hg1) hP0 hP1'
  generalize g 0 0 * g 1 1 = P at *
  refine SL2Borel_le_of_apply_eq_zero hsq hT hg' ?_ (by simp [h1]) (by rw [h2]; field_simp; ring)
  rw [h0, div_add' _ _ _ hP1', div_sub' hP1']
  exact div_ne_zero (fun h ↦ hP (by linear_combination h)) hP1'

/-- A subgroup containing the torus and one matrix with no zero in its first row contains the
standard Borel subgroup. -/
private theorem SL2Borel_le_of_mem : SL2Borel k ≤ H := by
  by_cases hP : 2 * (g 0 0 * g 1 1) = 1
  · -- Some quotient of two rescalings of `g` has another product of diagonal entries.
    obtain ⟨i, hi⟩ := hsq (-1)
    obtain ⟨r, hr⟩ := hsq i
    have h2 : (2 : k) ≠ 0 := left_ne_zero_of_mul_eq_one hP
    have hr4 : r ^ 4 = -1 := by rw [hi, hr]; ring
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr4
    obtain ⟨g', hg', h00, h01, h11⟩ := exists_mem_of_forall_mem
      (fun _ ↦ mem_of_mul_eq hsq hT hg hg0 hg1) one_ne_zero hr0
    generalize g 0 0 * g 1 1 = P at *
    obtain rfl : P = 1 / 2 := by rw [eq_div_iff h2, mul_comm, hP]
    have h10 : r + 1 ≠ 0 := fun h ↦ h2 (by
      rw [eq_neg_of_add_eq_zero_left h] at hr4; linear_combination hr4)
    have h00' : g' 0 0 = (r + 1) / (2 * r) := by rw [h00]; field_simp; ring
    have h11' : g' 1 1 = (r + 1) / 2 := by rw [h11]; field_simp; ring
    refine SL2Borel_le_of_two_mul_ne_one hsq hT hg' ?_ ?_ fun h ↦ h2 ?_
    · rw [h00']
      exact div_ne_zero h10 (mul_ne_zero h2 hr0)
    · rw [h01, sub_ne_zero]
      rintro rfl
      exact h2 (by linear_combination hr4)
    · -- The new product is `1/2` only if `r ^ 2 = -1`, contradicting `r ^ 4 = -1`.
      rw [h00', h11'] at h
      field_simp at h
      linear_combination hr4 - (r ^ 2 - 1) * h
  · exact SL2Borel_le_of_two_mul_ne_one hsq hT hg hg0 hg1 hP

end BorelLe

/-- A subgroup of the monomial group containing the diagonal torus is the torus or the whole
monomial group: any two antidiagonal matrices differ by a diagonal one. -/
private theorem eq_of_le_comap_monomialGL (hT : diagonalTorus k 2 ≤ H)
    (hH : H ≤ (monomialGL k 2).comap toGL) :
    H = diagonalTorus k 2 ∨ H = (monomialGL k 2).comap toGL := by
  refine or_iff_not_imp_left.mpr fun hne ↦ le_antisymm hH fun g hg ↦ ?_
  obtain ⟨w, hw, hwT⟩ := Set.not_subset.mp fun hle ↦ hne (le_antisymm hle hT)
  have hw' := (toGL_mem_monomialGL_two_iff.mp (hH hw)).resolve_left fun h ↦
    hwT (mem_diagonalTorus_two_iff.mpr h)
  rcases toGL_mem_monomialGL_two_iff.mp hg with h | h
  · exact hT (mem_diagonalTorus_two_iff.mpr h)
  · refine (H.mul_mem_cancel_right (H.inv_mem hw)).mp (hT (mem_diagonalTorus_two_iff.mpr ?_))
    rw [coe_mul, coe_inv, adjugate_fin_two]
    simp [Matrix.mul_apply, h, hw']

/-- **Subgroups of `SL₂` containing the diagonal torus.** Let `k` be a field with more than two
elements in which every element is a square, for instance an algebraically closed field. A subgroup
of `SL₂(k)` contains the diagonal torus exactly when it is the torus, the group of
monomial matrices, the upper-triangular subgroup, the lower-triangular subgroup, or `SL₂(k)`. -/
theorem diagonalTorus_two_le_iff [Nontrivial kˣ] (hsq : ∀ x : k, IsSquare x) :
    diagonalTorus k 2 ≤ H ↔
      H = diagonalTorus k 2 ∨ H = (monomialGL k 2).comap toGL ∨ H = SL2Borel k ∨
        H = (SL2Borel k).map
          (MulAut.conj ((ModularGroup.S : SL(2, ℤ)) : SL(2, k))).toMonoidHom ∨ H = ⊤ := by
  let c := MulAut.conj ((ModularGroup.S : SL(2, ℤ)) : SL(2, k))
  constructor
  · intro hT
    have hS := comap_monomialGL_le_normalizer_diagonalTorus (Subgroup.mem_comap.mpr <|
      toGL_mem_monomialGL_two_iff.mpr <| .inr (by simp :
        ((ModularGroup.S : SL(2, ℤ)) : SL(2, k)) 0 0 = 0 ∧
          ((ModularGroup.S : SL(2, ℤ)) : SL(2, k)) 1 1 = 0))
    have hT' : diagonalTorus k 2 ≤ H.comap c.toMonoidHom := fun t ht ↦
      hT ((Subgroup.mem_normalizer_iff.mp hS t).mp ht)
    have hB {P : Subgroup SL(2, k)} (hP : SL2Borel k ≤ P) : P = SL2Borel k ∨ P = ⊤ :=
      Subgroup.eq_or_eq_top_of_le_of_notMem_imp_mem_doubleCoset (SL2Borel k) P _
        SL2Borel.mem_doubleCoset_modularGroup_S_of_notMem hP
    by_cases hle : SL2Borel k ≤ H
    · rcases hB hle with h | h <;> simp [h]
    by_cases hle' : SL2Borel k ≤ H.comap c.toMonoidHom
    · have hH := Subgroup.map_comap_eq_self_of_surjective (f := c.toMonoidHom) c.surjective H
      rcases hB hle' with h | h
      · exact .inr (.inr (.inr (.inl (by rw [← hH, h]))))
      · rw [h, Subgroup.map_top_of_surjective _ c.surjective] at hH
        simp [← hH]
    -- Otherwise neither row of a matrix in `H` has two nonzero entries.
    refine (eq_of_le_comap_monomialGL hT fun g hg ↦ toGL_mem_monomialGL_two_iff.mpr ?_).imp_right
      .inl
    have h₁ : g 0 0 = 0 ∨ g 0 1 = 0 := by
      by_contra! h
      exact hle (SL2Borel_le_of_mem hsq hT hg h.1 h.2)
    have h₂ : g 1 1 = 0 ∨ g 1 0 = 0 := by
      by_contra! h
      have hg' : c.symm g ∈ H.comap c.toMonoidHom := by simpa
      refine hle' (SL2Borel_le_of_mem hsq hT' hg' ?_ ?_) <;>
        rw [MulAut.conj_symm_apply, coe_S_inv_mul_mul_S, coe_inv, adjugate_fin_two] <;>
        simp [h]
    have hdet := fin_two_mul_sub_mul_eq_one g
    grind
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact le_rfl
    · exact fun t ht ↦ toGL_mem_monomialGL_two_iff.mpr (.inl (mem_diagonalTorus_two_iff.mp ht))
    · exact fun t ht ↦ SL2Borel.mem_iff.mpr (mem_diagonalTorus_two_iff.mp ht).2
    · exact fun t ht ↦ SL2Borel.mem_map_conj_modularGroup_S_iff.mpr
        (mem_diagonalTorus_two_iff.mp ht).1
    · exact le_top

end Field

end Matrix.SpecialLinearGroup
