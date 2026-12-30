/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell
public import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation

/-!
# Double cosets of the upper unitriangular subgroup of `GLₙ`

Let `N` be the group of upper unitriangular matrices in `GLₙ(k)`, for a field `k`. By the Bruhat
decomposition every `g ∈ GLₙ(k)` has the form `u P_w D u'` with `u, u' ∈ N`, a permutation matrix
`P_w` and an invertible diagonal matrix `D`. The permutation `w` is determined by the ranks of the
lower left corners of `g`; see `TauCeti.perm_eq_of_cornerRank_eq`. Once `w` is known, `D` can be
read off from `g` as well: the leading principal minors of `P_w⁻¹ g` are the partial products of the
diagonal entries of `D`.

## Main results

* `TauCeti.exists_eq_mul_permutationGL_mul_diagonal_mul`: the normal form `g = u P_w D u'`.
* `TauCeti.principalMinor_permutationGL_inv_mul`: the leading principal minors of
  `P_w⁻¹ (u P_w D u')` are the products of the leading entries of `D`.
-/

public section

open Finset Matrix

namespace TauCeti

section CommRing

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R]

/-- For `u, u'` upper unitriangular and `D = diag(d)`, the leading principal minors of
`P_w⁻¹ (u P_w D u')` are the products of the leading entries of `d`. -/
theorem principalMinor_permutationGL_inv_mul [LocallyFiniteOrderBot ι] (w : Equiv.Perm ι)
    (d : ι → Rˣ) {u u' : GL ι R} (hu : u ∈ upperUnitriangularGroup ι R)
    (hu' : u' ∈ upperUnitriangularGroup ι R) (j : ι) :
    (((permutationGL w)⁻¹ * (u * (permutationGL w * GeneralLinearGroup.diagonal d) * u') :
      GL ι R) : Matrix ι ι R).principalMinor (Iic j) = ∏ i ∈ Iic j, (d i : R) := by
  rw [← SetLike.mem_coe,
    ← coe_unitriangularInversionGroup_mul_coe_unitriangularStabilizerGroup w] at hu
  obtain ⟨a, ha, b, hb, rfl⟩ := hu
  obtain ⟨haU, ha'⟩ := mem_unitriangularInversionGroup_iff.1 ha
  obtain ⟨hbU, hb'⟩ := mem_unitriangularStabilizerGroup_iff.1 hb
  let P := permutationGL (k := R) w
  -- `P⁻¹ a P` is lower unitriangular and `P⁻¹ b P` is upper unitriangular
  let L : Matrix ι ι R := ((P⁻¹ * a * P : GL ι R) : Matrix ι ι R)
  let U : Matrix ι ι R := ((P⁻¹ * b * P : GL ι R) : Matrix ι ι R)
  have hL (i l : ι) : L i l = (a : Matrix ι ι R) (w i) (w l) :=
    coe_permutationGL_inv_mul_mul_permutationGL_apply w a i l
  have hU (i l : ι) : U i l = (b : Matrix ι ι R) (w i) (w l) :=
    coe_permutationGL_inv_mul_mul_permutationGL_apply w b i l
  have hL₀ {i l : ι} (h : i < l) : L i l = 0 := by
    rw [hL]
    rcases (w.injective.ne h.ne).lt_or_gt with h' | h'
    · exact ha' _ _ h' (by simpa using h)
    · exact haU.isUpperTriangular h'
  have hLt : Lᵀ.IsUpperTriangular := fun i l h ↦ hL₀ h
  have hU₀ : U.IsUpperTriangular := fun i l (h : l < i) ↦ by
    rw [hU]
    rcases (w.injective.ne h.ne').lt_or_gt with h' | h'
    · exact hb' _ _ h' (by simpa using h)
    · exact hbU.isUpperTriangular h'
  have hu'U := UpperUnitriangularGroup.mem_iff.1 hu'
  have key {A B : Matrix ι ι R} (hB : B.IsUpperTriangular) :
      (A * B).principalMinor (Iic j) = A.principalMinor (Iic j) * B.principalMinor (Iic j) :=
    principalMinor_mul_of_apply_eq_zero_right A B fun i hi l hl ↦
      hB ((mem_Iic.1 hl).trans_lt (not_le.1 fun h ↦ hi (mem_Iic.2 h)))
  have hD : (diagonal fun i ↦ (d i : R)).IsUpperTriangular := blockTriangular_diagonal _
  have : ((P⁻¹ * (a * b * (P * GeneralLinearGroup.diagonal d) * u') : GL ι R) : Matrix ι ι R) =
      L * (U * diagonal (fun i ↦ (d i : R)) * (u' : Matrix ι ι R)) := by
    rw [← GeneralLinearGroup.coe_diagonal_apply]
    simp only [L, U, ← Units.val_mul]
    congr 1
    group
  rw [this, principalMinor_mul_of_apply_eq_zero_left _ _ fun i hi l hl ↦
      hL₀ ((mem_Iic.1 hi).trans_lt (not_le.1 fun h ↦ hl (mem_Iic.2 h))),
    key hu'U.isUpperTriangular, key hD, principalMinor_diagonal,
    ← principalMinor_transpose L, hLt.principalMinor_eq_prod_diag Function.injective_id,
    hU₀.principalMinor_eq_prod_diag Function.injective_id,
    hu'U.isUpperTriangular.principalMinor_eq_prod_diag Function.injective_id]
  simp [hL, hU, haU.apply_diag, hbU.apply_diag, hu'U.apply_diag]

end CommRing

section Field

variable {k : Type*} [Field k] {n : ℕ}

/-- **Bruhat normal form.** Every invertible matrix over a field is a product `u P_w D u'` with `u`
and `u'` upper unitriangular, `P_w` a permutation matrix and `D` diagonal. -/
theorem exists_eq_mul_permutationGL_mul_diagonal_mul (g : GL (Fin n) k) :
    ∃ (w : Equiv.Perm (Fin n)) (d : Fin n → kˣ), ∃ u ∈ upperUnitriangularGroup (Fin n) k,
      ∃ u' ∈ upperUnitriangularGroup (Fin n) k,
        g = u * (permutationGL w * GeneralLinearGroup.diagonal d) * u' := by
  obtain ⟨w, hw⟩ := exists_mem_doubleCoset_permutationGL g
  obtain ⟨u, hu, b, hb, rfl⟩ := (mem_doubleCoset_permutationGL_iff w).1 hw
  let t := UpperTriangularGroup.diag ⟨b, hb⟩
  refine ⟨w, t, u, unitriangularInversionGroup_le_upperUnitriangularGroup w hu,
    (GeneralLinearGroup.diagonal t)⁻¹ * b, ?_, by group⟩
  have := (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff ⟨b, hb⟩ t).mpr rfl
  have := (Subgroup.mem_normalizer_iff.1
    (inv_mem (UpperUnitriangularGroup.diagGL_mem_normalizer t)) _).1 this
  simpa [mul_assoc] using this

end Field

end TauCeti
