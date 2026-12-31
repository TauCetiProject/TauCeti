/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ColumnReduction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell
public import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.Algebra.Order.BigOperators.Group.LocallyFinite
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.CornerRank
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation

/-!
# Double cosets of the upper unitriangular subgroup of `GLₙ`

Let `N` be the group of upper unitriangular matrices in `GLₙ(k)`, for a field `k`. By the Bruhat
decomposition every `g ∈ GLₙ(k)` has the form `u P_w D u'` with `u, u' ∈ N`, a permutation matrix
`P_w` and an invertible diagonal matrix `D`. This file shows how to read off `w` and `D` from `g`:

* `w = Matrix.GeneralLinearGroup.bruhatPerm g` is determined by the ranks of the lower-left blocks
  of `g`, that is, by `Matrix.cornerRank g`;
* once `w` is known, the leading principal minors of `P_w⁻¹ g` are the partial products of the
  diagonal entries of `D`.

So the corner ranks of `g` and these minors together separate the double cosets of `N`.

## Main definitions

* `Matrix.GeneralLinearGroup.bruhatPerm g`: the permutation `w` with `g ∈ N P_w D N`.

## Main results

* `Matrix.GeneralLinearGroup.exists_eq_mul_permutationGL_mul_diagGL_mul`: the normal form
  `g = u P_w D u'`.
* `TauCeti.principalMinor_permutationGL_inv_mul`: the leading principal minors of
  `P_w⁻¹ (u P_w D u')` are the products of the leading entries of `D`.
* `Matrix.GeneralLinearGroup.bruhatPerm_eq_iff`: `bruhatPerm g = w` if and only if `g` lies
  in the Bruhat double coset of `P_w`.
* `Matrix.GeneralLinearGroup.bruhatPerm_eq_of_cornerRank_eq`: the corner ranks determine `w`.
* `Matrix.GeneralLinearGroup.bruhatPerm_mul_mul`: `bruhatPerm` is constant on the double
  cosets of the group of invertible upper triangular matrices.
* `Matrix.GeneralLinearGroup.bruhatPerm_mul_permutationGL_mul_diagGL_mul`: its value on a normal
  form.
* `Matrix.GeneralLinearGroup.exists_eq_mul_mul_of_cornerRank_eq_of_principalMinor_eq`: corner
  ranks and leading principal minors separate the double cosets of `N`.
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
  have hL₀ : L.IsLowerTriangular :=
    (isLowerTriangular_permutationGL_inv_mul_mul_iff haU.isUpperTriangular).2 ha'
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
      hL₀ (OrderDual.toDual_lt_toDual.2
        ((mem_Iic.1 hi).trans_lt (not_le.1 fun h ↦ hl (mem_Iic.2 h)))),
    key hu'U.isUpperTriangular, key hD, principalMinor_diagonal,
    hL₀.principalMinor_eq_prod_diag OrderDual.toDual.injective,
    hU₀.principalMinor_eq_prod_diag Function.injective_id,
    hu'U.isUpperTriangular.principalMinor_eq_prod_diag Function.injective_id]
  simp [hL, hU, haU.apply_diag, hbU.apply_diag, hu'U.apply_diag]

end CommRing

end TauCeti

namespace Matrix.GeneralLinearGroup

open TauCeti

section Field

variable {k : Type*} [Field k] {n : ℕ}

/-- **Bruhat normal form.** Every invertible matrix over a field is a product `u P_w D u'` with `u`
and `u'` upper unitriangular, `P_w` a permutation matrix and `D` diagonal. -/
theorem exists_eq_mul_permutationGL_mul_diagGL_mul (g : GL (Fin n) k) :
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

/-- The permutation `w` in the Bruhat normal form `g = u P_w D u'`. It is unique; see
`Matrix.GeneralLinearGroup.bruhatPerm_eq_iff`. -/
noncomputable def bruhatPerm (g : GL (Fin n) k) : Equiv.Perm (Fin n) :=
  (exists_eq_mul_permutationGL_mul_diagGL_mul g).choose

/-- The Bruhat normal form of `g`, with the permutation `bruhatPerm g`. -/
theorem bruhatPerm_spec (g : GL (Fin n) k) :
    ∃ d : Fin n → kˣ, ∃ u ∈ upperUnitriangularGroup (Fin n) k,
      ∃ u' ∈ upperUnitriangularGroup (Fin n) k,
        g = u * (permutationGL (bruhatPerm g) * GeneralLinearGroup.diagonal d) * u' :=
  (exists_eq_mul_permutationGL_mul_diagGL_mul g).choose_spec

/-- `bruhatPerm g` is the permutation `w` for which `g` lies in the double coset of `P_w` modulo the
upper triangular group. -/
theorem bruhatPerm_eq_iff {g : GL (Fin n) k} {w : Equiv.Perm (Fin n)} :
    bruhatPerm g = w ↔ g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) w)
      (upperTriangularGroup (Fin n) k) (upperTriangularGroup (Fin n) k) := by
  have hNB := UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
    (m := Fin n) (R := k)
  have hg : g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) (bruhatPerm g))
      (upperTriangularGroup (Fin n) k) (upperTriangularGroup (Fin n) k) := by
    obtain ⟨d, u, hu, u', hu', hg⟩ := bruhatPerm_spec g
    exact DoubleCoset.mem_doubleCoset.2 ⟨u, hNB hu, GeneralLinearGroup.diagonal d * u',
      mul_mem (diagGL_mem_upperTriangularGroup d) (hNB hu'), hg.trans (by simp only [mul_assoc])⟩
  exact ⟨fun h ↦ h ▸ hg, fun h ↦ eq_of_mem_doubleCoset_permutationGL hg h⟩

/-- The permutation in the Bruhat normal form depends only on the corner ranks. -/
theorem bruhatPerm_eq_of_cornerRank_eq {g h : GL (Fin n) k}
    (hgh : ∀ i j : Fin (n + 1), (g : Matrix (Fin n) (Fin n) k).cornerRank i j =
      (h : Matrix (Fin n) (Fin n) k).cornerRank i j) : bruhatPerm g = bruhatPerm h := by
  obtain ⟨b, hb, c, hc, hg⟩ := DoubleCoset.mem_doubleCoset.1 (bruhatPerm_eq_iff.1 (Eq.refl
    (bruhatPerm g)))
  obtain ⟨b', hb', c', hc', hh⟩ := DoubleCoset.mem_doubleCoset.1 (bruhatPerm_eq_iff.1 (Eq.refl
    (bruhatPerm h)))
  refine perm_eq_of_cornerRank_eq hb hc hb' hc' fun i j ↦ ?_
  rw [← hg, ← hh, hgh]

/-- The permutation in the Bruhat normal form is constant on the double cosets of the group of
invertible upper triangular matrices. -/
theorem bruhatPerm_mul_mul {b b' : GL (Fin n) k} (hb : b ∈ upperTriangularGroup (Fin n) k)
    (hb' : b' ∈ upperTriangularGroup (Fin n) k) (g : GL (Fin n) k) :
    bruhatPerm (b * g * b') = bruhatPerm g :=
  bruhatPerm_eq_of_cornerRank_eq fun i j ↦ cornerRank_mul_mul hb hb' g i j

/-- A permutation matrix `P_w` has the permutation `w` in its Bruhat normal form. -/
@[simp]
theorem bruhatPerm_permutationGL (w : Equiv.Perm (Fin n)) :
    bruhatPerm (permutationGL (k := k) w) = w :=
  bruhatPerm_eq_iff.2 (DoubleCoset.mem_doubleCoset_self _ _ _)

/-- If `g = b P_w D b'` with `b` and `b'` upper triangular and `D` diagonal, then `w` is the
permutation in the Bruhat normal form of `g`. In particular this holds if `b` and `b'` are upper
unitriangular. -/
theorem bruhatPerm_mul_permutationGL_mul_diagGL_mul {b b' : GL (Fin n) k}
    (hb : b ∈ upperTriangularGroup (Fin n) k) (hb' : b' ∈ upperTriangularGroup (Fin n) k)
    (w : Equiv.Perm (Fin n)) (d : Fin n → kˣ) :
    bruhatPerm (b * (permutationGL w * GeneralLinearGroup.diagonal d) * b') = w := by
  rw [← mul_assoc, mul_assoc _ _ b',
    bruhatPerm_mul_mul hb (mul_mem (diagGL_mem_upperTriangularGroup d) hb'),
    bruhatPerm_permutationGL]

/-- For `w = bruhatPerm g`, the leading principal minors of `P_w⁻¹ g` do not change if `g` is
multiplied by upper unitriangular matrices on both sides. -/
theorem principalMinor_bruhatPerm_inv_mul_mul_mul {u u' : GL (Fin n) k}
    (hu : u ∈ upperUnitriangularGroup (Fin n) k) (hu' : u' ∈ upperUnitriangularGroup (Fin n) k)
    (g : GL (Fin n) k) (j : Fin n) :
    (((permutationGL (bruhatPerm g))⁻¹ * (u * g * u') : GL (Fin n) k) :
      Matrix (Fin n) (Fin n) k).principalMinor (Iic j) =
        (((permutationGL (bruhatPerm g))⁻¹ * g : GL (Fin n) k) :
          Matrix (Fin n) (Fin n) k).principalMinor (Iic j) := by
  obtain ⟨d, v, hv, v', hv', hg⟩ := bruhatPerm_spec g
  generalize bruhatPerm g = w at hg
  have h : u * g * u' =
      u * v * (permutationGL w * GeneralLinearGroup.diagonal d) * (v' * u') := by
    simp only [hg, mul_assoc]
  rw [h, principalMinor_permutationGL_inv_mul w d (mul_mem hu hv) (mul_mem hv' hu'), hg,
    principalMinor_permutationGL_inv_mul w d hv hv']

/-- **Separation of the double cosets of the upper unitriangular group.** If `g` and `h` have the
same corner ranks, and `P_w⁻¹ g` and `P_w⁻¹ h` have the same leading principal minors for
`w = bruhatPerm g`, then `h = u g u'` with `u` and `u'` upper unitriangular. -/
theorem exists_eq_mul_mul_of_cornerRank_eq_of_principalMinor_eq {g h : GL (Fin n) k}
    (hc : ∀ i j : Fin (n + 1), (g : Matrix (Fin n) (Fin n) k).cornerRank i j =
      (h : Matrix (Fin n) (Fin n) k).cornerRank i j)
    (hm : ∀ j, (((permutationGL (bruhatPerm g))⁻¹ * g : GL (Fin n) k) :
        Matrix (Fin n) (Fin n) k).principalMinor (Iic j) =
      (((permutationGL (bruhatPerm g))⁻¹ * h : GL (Fin n) k) :
        Matrix (Fin n) (Fin n) k).principalMinor (Iic j)) :
    ∃ u ∈ upperUnitriangularGroup (Fin n) k, ∃ u' ∈ upperUnitriangularGroup (Fin n) k,
      h = u * g * u' := by
  obtain ⟨d, u, hu, u', hu', hg⟩ := bruhatPerm_spec g
  obtain ⟨e, v, hv, v', hv', hh⟩ := bruhatPerm_spec h
  rw [← bruhatPerm_eq_of_cornerRank_eq hc] at hh
  generalize bruhatPerm g = w at hg hh hm
  have hde : d = e := eq_of_forall_prod_Iic_eq fun j ↦ Units.ext <| by
    have := hm j
    rw [hg, hh, principalMinor_permutationGL_inv_mul w d hu hu',
      principalMinor_permutationGL_inv_mul w e hv hv'] at this
    simpa using this
  refine ⟨v * u⁻¹, mul_mem hv (inv_mem hu), u'⁻¹ * v', mul_mem (inv_mem hu') hv', ?_⟩
  rw [hh, hg, hde]
  group

end Field

end Matrix.GeneralLinearGroup
