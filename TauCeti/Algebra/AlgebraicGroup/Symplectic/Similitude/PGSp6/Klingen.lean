/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.PGSp6.Jordan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Antidiagonal
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# The parabolic `P₁` of `PGSp₆` and its Levi coordinate `GSp₄`

The similitude group `GSp₆` of the symplectic form `e = x₁₆ + x₂₅ + x₃₄` acts on the Jordan model
`∧²F⁶ ⊗ ν⁻¹` of `PGSp₆` by `(h, r) • x = r⁻¹ (h x hᵀ)` (`TauCeti.PGSp6.jordanRep`), through its
quotient `PGSp₆` by the central pairs `(z, z²)`. This file sets up the maximal parabolic `P₁`,
the stabilizer of the standard isotropic line `⟨e₁⟩` (the Klingen parabolic), and identifies its
Levi subgroup `M₁` modulo the central pairs with `GSp₄` through the action on the vectors
`x₁₂, x₁₃, x₁₄, x₁₅` spanning `e₁ ∧ ⟨e₂, e₃, e₄, e₅⟩`, as Gan and Savin do. The four-dimensional
symplectic form is the antidiagonal form `TauCeti.JAntidiag 2` on `⟨e₂, e₃, e₄, e₅⟩`, the
restriction of `e`.

* A similitude `(h, r)` stabilizing `⟨e₁⟩` also stabilizes the orthogonal hyperplane
  `⟨e₁, …, e₅⟩` (`TauCeti.PGSp6.apply_five_eq_zero_of_mem_klingenParabolic`). If `h` acts on `e₁`
  by `t` (`TauCeti.PGSp6.klingenCharacter`), then it acts on `e₆` modulo `⟨e₁, …, e₅⟩` by `r / t`
  (`TauCeti.PGSp6.klingenCharacter_mul_apply_five_five`), and on `⟨e₁, …, e₅⟩ / ⟨e₁⟩ ≅ ⟨e₂, …, e₅⟩`
  by a matrix `g` with `g J gᵀ = r J` for `J = JAntidiag 2`.
* The element `(h, r)` then maps `e₁ ∧ ⟨e₂, …, e₅⟩` to itself in the Jordan model, acting by the
  matrix `(t / r) g` in the basis `x₁₂, x₁₃, x₁₄, x₁₅` (`TauCeti.PGSp6.jordanRep_klingenVector`).
  This matrix is a similitude of `J` with multiplier `t² / r`, which gives the Levi coordinate
  `TauCeti.PGSp6.klingenCoord : P₁ →* GSp₄`.
* The Levi subgroup `M₁` consists of the similitudes stabilizing both `⟨e₁⟩` and `⟨e₆⟩`. The Levi
  coordinate is surjective on `M₁`, since the block diagonal similitude `(diag(μ, g, 1), μ)` has
  coordinate `(g, μ)`, and its kernel there is the group of central pairs `(z, z²)`; hence
  `M₁ / {(z, z²)} ≅ GSp₄` (`TauCeti.PGSp6.klingenLeviEquiv`).

## Main declarations

* `TauCeti.PGSp6.standardIsotropicLine`, `TauCeti.PGSp6.oppositeIsotropicLine`: the lines `⟨e₁⟩`
  and `⟨e₆⟩`.
* `TauCeti.PGSp6.klingenParabolic`, `TauCeti.PGSp6.klingenLevi`: the parabolic `P₁` and its Levi
  subgroup `M₁`, with the matrix forms `TauCeti.PGSp6.mem_klingenParabolic_iff` and
  `TauCeti.PGSp6.mem_klingenLevi_iff`.
* `TauCeti.PGSp6.klingenCharacter`: the character of `P₁` by which it acts on `⟨e₁⟩`.
* `TauCeti.PGSp6.klingenCoord`, `TauCeti.PGSp6.klingenLeviCoord`: the Levi coordinate on `P₁` and
  on `M₁`, with values in the similitude group `GSp₄` of `JAntidiag 2`.
* `TauCeti.PGSp6.klingenLeviEquiv`: the identification `M₁ / {(z, z²)} ≃* GSp₄`.

## Main results

* `TauCeti.PGSp6.jordanRep_klingenVector`: the Levi coordinate is the action on
  `x₁₂, x₁₃, x₁₄, x₁₅`.
* `TauCeti.PGSp6.klingenLeviCoord_surjective` and `TauCeti.PGSp6.ker_klingenLeviCoord`: the Levi
  coordinate maps `M₁` onto `GSp₄` with kernel the central pairs `(z, z²)`.

## References

* W. T. Gan and G. Savin, *Howe duality and dichotomy for exceptional theta correspondences*,
  arXiv:2102.00372v1, §9 (the maximal parabolic `P₁` of `PGSp₆` and its Levi subgroup
  `M₁ ≅ GSp₄`, acting on `x₁₂, x₁₃, x₁₄, x₁₅`).
-/

public section

namespace TauCeti.PGSp6

open Matrix

open scoped Pointwise

variable {R : Type*} [CommRing R]

/-! ### Coordinates on `F⁶` adapted to `⟨e₁⟩ ⊂ ⟨e₁, …, e₅⟩` -/

/-- Every index of `F⁶` is `e₁` (index `0`), `e₆` (index `5`), or one of `e₂, …, e₅`, the
indices `k.castSucc.succ` for `k : Fin 4`. -/
private theorem fin_six_cases (i : Fin 6) :
    i = 0 ∨ (∃ k : Fin 4, i = k.castSucc.succ) ∨ i = 5 := by
  revert i
  decide

private theorem castSucc_succ_ne_five (k : Fin 4) : (k.castSucc.succ : Fin 6) ≠ 5 := by
  fin_cases k <;> decide

/-- The entries of `g J gᵀ`, for the symplectic form `J = JAntidiag 2` on `⟨e₂, …, e₅⟩`. -/
private theorem mul_JAntidiag_two_mul_transpose_apply {m : Type*} (g : Matrix m (Fin 4) R)
    (a b : m) :
    (g * JAntidiag 2 R * gᵀ) a b =
      (g a 0 * g b 3 - g a 3 * g b 0) + (g a 1 * g b 2 - g a 2 * g b 1) := by
  rw [mul_mul_apply, transpose_transpose, ← toBilin'_apply']
  refine (toBilin'_JAntidiag_apply (m := 2) (g a) (g b)).trans ?_
  simp [Fin.sum_univ_two, Fin.rev]
  ring

/-- The columns `e₂, …, e₅` of a matrix with six columns. -/
private abbrev midCols {m : Type*} (h : Matrix m (Fin 6) R) : Matrix m (Fin 4) R :=
  h.submatrix id fun k ↦ k.castSucc.succ

/-- The entries of `h e hᵀ`, for the symplectic form `e = x₁₆ + x₂₅ + x₃₄`: the pair `e₁, e₆`
contributes a hyperbolic plane, and the columns `e₂, …, e₅` contribute the form `JAntidiag 2`. -/
private theorem mul_JAntidiag_three_mul_transpose_apply (h : Matrix (Fin 6) (Fin 6) R)
    (a b : Fin 6) :
    (h * JAntidiag 3 R * hᵀ) a b = h a 0 * h b 5 - h a 5 * h b 0 +
      (midCols h * JAntidiag 2 R * (midCols h)ᵀ) a b := by
  rw [mul_JAntidiag_two_mul_transpose_apply, mul_mul_apply, transpose_transpose,
    ← toBilin'_apply']
  refine (toBilin'_JAntidiag_apply (m := 3) (h a) (h b)).trans ?_
  simp [Fin.sum_univ_three, Fin.rev]
  ring

/-- The form `e` restricts to `JAntidiag 2` on `⟨e₂, …, e₅⟩`. -/
private theorem JAntidiag_three_castSucc_succ (a b : Fin 4) :
    JAntidiag 3 R a.castSucc.succ b.castSucc.succ = JAntidiag 2 R a b := by
  rw [← jordanDiagonal_one_one_one, jordanDiagonal_def, JAntidiag_two]
  fin_cases a <;> fin_cases b <;> rfl

/-! ### The standard isotropic line and the parabolic `P₁` -/

variable (R) in
/-- **The standard isotropic line** `⟨e₁⟩`: the vectors of `F⁶` whose coordinates other than the
first vanish. -/
def standardIsotropicLine : Submodule R (Fin 6 → R) :=
  Submodule.pi {i | i ≠ 0} fun _ ↦ ⊥

variable (R) in
/-- **The opposite isotropic line** `⟨e₆⟩`: the vectors of `F⁶` whose coordinates other than the
last vanish. -/
def oppositeIsotropicLine : Submodule R (Fin 6 → R) :=
  Submodule.pi {i | i ≠ 5} fun _ ↦ ⊥

/-- Membership in the standard isotropic line: the coordinates other than the first vanish. -/
theorem mem_standardIsotropicLine_iff {v : Fin 6 → R} :
    v ∈ standardIsotropicLine R ↔ ∀ i, i ≠ 0 → v i = 0 := by
  simp [standardIsotropicLine, Submodule.mem_pi]

/-- Membership in the opposite isotropic line: the coordinates other than the last vanish. -/
theorem mem_oppositeIsotropicLine_iff {v : Fin 6 → R} :
    v ∈ oppositeIsotropicLine R ↔ ∀ i, i ≠ 5 → v i = 0 := by
  simp [oppositeIsotropicLine, Submodule.mem_pi]

/-- An invertible matrix stabilizes the standard isotropic line exactly when its first column
vanishes off the diagonal. -/
theorem mem_stabilizer_standardIsotropicLine_iff {g : GL (Fin 6) R} :
    g ∈ MulAction.stabilizer (GL (Fin 6) R) (standardIsotropicLine R) ↔
      ∀ i, i ≠ 0 → (g : Matrix (Fin 6) (Fin 6) R) i 0 = 0 := by
  rw [standardIsotropicLine]
  simpa using GeneralLinearGroup.mem_stabilizer_pi_iff (g := g) (s := {i | i ≠ 0}) (I := ⊥)

/-- An invertible matrix stabilizes the opposite isotropic line exactly when its last column
vanishes off the diagonal. -/
theorem mem_stabilizer_oppositeIsotropicLine_iff {g : GL (Fin 6) R} :
    g ∈ MulAction.stabilizer (GL (Fin 6) R) (oppositeIsotropicLine R) ↔
      ∀ i, i ≠ 5 → (g : Matrix (Fin 6) (Fin 6) R) i 5 = 0 := by
  rw [oppositeIsotropicLine]
  simpa using GeneralLinearGroup.mem_stabilizer_pi_iff (g := g) (s := {i | i ≠ 5}) (I := ⊥)

variable (R) in
/-- **The Klingen parabolic** `P₁` of the similitude group `GSp₆` of `e`: the similitudes
`(h, r)` whose matrix `h` stabilizes the standard isotropic line `⟨e₁⟩`. -/
def klingenParabolic : Subgroup (GL (Fin 6) R × Rˣ) :=
  ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ⊓
    (MulAction.stabilizer (GL (Fin 6) R) (standardIsotropicLine R)).comap (MonoidHom.fst _ _)

/-- Membership in the Klingen parabolic: a similitude of `e` whose first column vanishes off the
diagonal. -/
theorem mem_klingenParabolic_iff {p : GL (Fin 6) R × Rˣ} :
    p ∈ klingenParabolic R ↔ p ∈ ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ∧
      ∀ i, i ≠ 0 → (p.1 : Matrix (Fin 6) (Fin 6) R) i 0 = 0 := by
  rw [klingenParabolic, Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.coe_fst,
    mem_stabilizer_standardIsotropicLine_iff]

variable (R) in
/-- **The Klingen Levi subgroup** `M₁` of `GSp₆`: the similitudes of `e` stabilizing both the
standard isotropic line `⟨e₁⟩` and the opposite isotropic line `⟨e₆⟩`. -/
def klingenLevi : Subgroup (GL (Fin 6) R × Rˣ) :=
  klingenParabolic R ⊓
    (MulAction.stabilizer (GL (Fin 6) R) (oppositeIsotropicLine R)).comap (MonoidHom.fst _ _)

/-- Membership in the Klingen Levi subgroup: a similitude of `e` whose first and last columns
vanish off the diagonal. -/
theorem mem_klingenLevi_iff {p : GL (Fin 6) R × Rˣ} :
    p ∈ klingenLevi R ↔ p ∈ ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ∧
      (∀ i, i ≠ 0 → (p.1 : Matrix (Fin 6) (Fin 6) R) i 0 = 0) ∧
      ∀ i, i ≠ 5 → (p.1 : Matrix (Fin 6) (Fin 6) R) i 5 = 0 := by
  rw [klingenLevi, Subgroup.mem_inf, mem_klingenParabolic_iff, Subgroup.mem_comap,
    MonoidHom.coe_fst, mem_stabilizer_oppositeIsotropicLine_iff, and_assoc]

/-- The Klingen Levi subgroup lies in the Klingen parabolic. -/
theorem klingenLevi_le_klingenParabolic : klingenLevi R ≤ klingenParabolic R :=
  inf_le_left

/-! ### The character on `⟨e₁⟩` -/

variable (R) in
/-- **The character of `P₁` on the line `⟨e₁⟩`**: the element `(h, r)` acts on `e₁` by the unit
`t = h₁₁`. -/
def klingenCharacter : klingenParabolic R →* Rˣ :=
  MonoidHom.toHomUnits
    { toFun p := (p.val.1 : Matrix (Fin 6) (Fin 6) R) 0 0
      map_one' := by simp
      map_mul' p q := by
        have hq := (mem_klingenParabolic_iff.mp q.property).2
        simp only [Subgroup.coe_mul, Prod.fst_mul, Units.val_mul]
        rw [Matrix.mul_apply, Finset.sum_eq_single 0
          (fun k _ hk ↦ by rw [hq k hk, mul_zero]) (by simp)] }

@[simp]
theorem coe_klingenCharacter (p : klingenParabolic R) :
    (klingenCharacter R p : R) = (p.val.1 : Matrix (Fin 6) (Fin 6) R) 0 0 :=
  (rfl)

/-! ### Rows of the elements of `P₁` and `M₁` -/

/-- **The Klingen parabolic stabilizes the hyperplane `⟨e₁, …, e₅⟩`**, the orthogonal of `⟨e₁⟩`
for `e`: the last row of an element of `P₁` vanishes off the diagonal. -/
theorem apply_five_eq_zero_of_mem_klingenParabolic {p : GL (Fin 6) R × Rˣ}
    (hp : p ∈ klingenParabolic R) {j : Fin 6} (hj : j ≠ 5) :
    (p.1 : Matrix (Fin 6) (Fin 6) R) 5 j = 0 := by
  obtain ⟨hsim, hcol⟩ := mem_klingenParabolic_iff.mp hp
  -- the row index `5` is `Fin.rev 0`
  exact ConstantFormSimilitude.apply_rev_eq_zero_of_forall_apply_eq_zero (m := 3) hsim
    (a := 0) (b := 0) hcol hj

/-- **An element of `P₁` acts on `e₆` modulo `⟨e₁, …, e₅⟩` by `r / t`**: if `(h, r)` acts on `e₁`
by `t`, then `t h₆₆ = r`. -/
theorem klingenCharacter_mul_apply_five_five (p : klingenParabolic R) :
    (klingenCharacter R p : R) * (p.val.1 : Matrix (Fin 6) (Fin 6) R) 5 5 = p.val.2 := by
  obtain ⟨hsim, -⟩ := mem_klingenParabolic_iff.mp p.property
  have hrow (j : Fin 6) (hj : j ≠ 5) := apply_five_eq_zero_of_mem_klingenParabolic p.property hj
  have H := congrFun (congrFun (mem_pointsSubgroup_JAntidiag_three_iff.mp hsim) 0) 5
  rw [mul_JAntidiag_three_mul_transpose_apply, mul_JAntidiag_two_mul_transpose_apply,
    Matrix.smul_apply, smul_eq_mul, ← jordanDiagonal_one_one_one] at H
  simpa [jordanDiagonal_def, hrow, castSucc_succ_ne_five] using H

/-- The first row of an element of the Klingen Levi subgroup vanishes off the diagonal: `M₁`
stabilizes the hyperplane `⟨e₂, …, e₆⟩`, the orthogonal of `⟨e₆⟩` for `e`. -/
theorem apply_zero_eq_zero_of_mem_klingenLevi {p : GL (Fin 6) R × Rˣ}
    (hp : p ∈ klingenLevi R) {j : Fin 6} (hj : j ≠ 0) :
    (p.1 : Matrix (Fin 6) (Fin 6) R) 0 j = 0 := by
  obtain ⟨hsim, -, hcol⟩ := mem_klingenLevi_iff.mp hp
  -- the row index `0` is `Fin.rev 5`
  exact ConstantFormSimilitude.apply_rev_eq_zero_of_forall_apply_eq_zero (m := 3) hsim
    (a := 5) (b := 5) hcol hj

/-! ### The Levi coordinate -/

/-- The block of a matrix on `⟨e₂, …, e₅⟩`. -/
private abbrev midBlock (h : Matrix (Fin 6) (Fin 6) R) : Matrix (Fin 4) (Fin 4) R :=
  h.submatrix (fun k ↦ k.castSucc.succ) (fun k ↦ k.castSucc.succ)

/-- The matrix part of the Levi coordinate, `(h, r) ↦ (t / r) g`, as a monoid homomorphism. -/
private def klingenMatrixHom : klingenParabolic R →* Matrix (Fin 4) (Fin 4) R where
  toFun p :=
    (((p.val.2⁻¹ : Rˣ) : R) * (klingenCharacter R p : R)) • midBlock (p.val.1 : Matrix _ _ R)
  map_one' := by
    ext a b
    simp [Matrix.one_apply]
  map_mul' p q := by
    have hp := (mem_klingenParabolic_iff.mp p.property).2
    have hq (j : Fin 6) (hj : j ≠ 5) := apply_five_eq_zero_of_mem_klingenParabolic q.property hj
    have hmid : midBlock ((p * q).val.1 : Matrix (Fin 6) (Fin 6) R) =
        midBlock (p.val.1 : Matrix (Fin 6) (Fin 6) R) * midBlock (q.val.1 : Matrix _ _ R) := by
      ext a b
      simp only [Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, submatrix_apply,
        Matrix.mul_apply]
      rw [Fin.sum_univ_castSucc_succ, show Fin.last (4 + 1) = 5 from rfl,
        hp _ (Fin.succ_ne_zero _), hq _ (castSucc_succ_ne_five b), zero_mul, mul_zero, zero_add,
        add_zero]
    rw [hmid, map_mul, smul_mul_smul_comm]
    simp only [Subgroup.coe_mul, Prod.snd_mul, mul_inv, Units.val_mul]
    ring_nf

private theorem klingenMatrixHom_apply (p : klingenParabolic R) :
    klingenMatrixHom p =
      (((p.val.2⁻¹ : Rˣ) : R) * (klingenCharacter R p : R)) • midBlock (p.val.1 : Matrix _ _ R) :=
  (rfl)

/-- The matrix part of the Levi coordinate scales `JAntidiag 2` by `t² / r`. -/
private theorem klingenMatrixHom_mem (p : klingenParabolic R) :
    klingenMatrixHom p * JAntidiag 2 R * (klingenMatrixHom p)ᵀ =
      ((klingenCharacter R p ^ 2 * p.val.2⁻¹ : Rˣ) : R) • JAntidiag 2 R := by
  obtain ⟨hsim, hcol⟩ := mem_klingenParabolic_iff.mp p.property
  have H := mem_pointsSubgroup_JAntidiag_three_iff.mp hsim
  set h := (p.val.1 : Matrix (Fin 6) (Fin 6) R)
  set c := ((p.val.2⁻¹ : Rˣ) : R) * (klingenCharacter R p : R)
  -- the block `g` of `h` on `⟨e₂, …, e₅⟩` scales `JAntidiag 2` by `r`
  have hg : midBlock h * JAntidiag 2 R * (midBlock h)ᵀ = (p.val.2 : R) • JAntidiag 2 R := by
    ext a b
    have Hab := congrFun (congrFun H a.castSucc.succ) b.castSucc.succ
    rw [mul_JAntidiag_three_mul_transpose_apply, hcol _ (Fin.succ_ne_zero _),
      hcol _ (Fin.succ_ne_zero _), zero_mul, mul_zero, sub_zero, zero_add, Matrix.smul_apply,
      JAntidiag_three_castSucc_succ] at Hab
    rw [Matrix.smul_apply, ← Hab, mul_JAntidiag_two_mul_transpose_apply,
      mul_JAntidiag_two_mul_transpose_apply]
    simp only [submatrix_apply, id_eq]
  have hc : c ^ 2 * (p.val.2 : R) = ((klingenCharacter R p ^ 2 * p.val.2⁻¹ : Rˣ) : R) := by
    have hr : ((p.val.2⁻¹ : Rˣ) : R) * p.val.2 = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp only [c, Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination ((p.val.2⁻¹ : Rˣ) : R) * (klingenCharacter R p : R) ^ 2 * hr
  rw [klingenMatrixHom_apply, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hg,
    smul_smul, smul_smul, ← sq, hc]

variable (R) in
/-- **The Levi coordinate of the Klingen parabolic**: the element `(h, r)` of `P₁`, acting on
`e₁` by `t` and on `⟨e₁, …, e₅⟩ / ⟨e₁⟩ ≅ ⟨e₂, …, e₅⟩` by the matrix `g`, goes to the similitude
`(t / r) g` of `JAntidiag 2`, with multiplier `t² / r`. This is the matrix of the action of
`(h, r)` on the vectors `x₁₂, x₁₃, x₁₄, x₁₅` of the Jordan model `∧²F⁶ ⊗ ν⁻¹`
(`TauCeti.PGSp6.jordanRep_klingenVector`). -/
def klingenCoord :
    klingenParabolic R →* ConstantFormSimilitude.pointsSubgroup R 4 (JAntidiag 2 R) R :=
  ((MonoidHom.toHomUnits klingenMatrixHom).prod
    ((powMonoidHom 2).comp (klingenCharacter R) *
      ((MonoidHom.snd _ _).comp (klingenParabolic R).subtype)⁻¹)).codRestrict _ fun p ↦ by
    simpa [ConstantFormSimilitude.mem_pointsSubgroup_iff] using klingenMatrixHom_mem p

@[simp]
theorem coe_klingenCoord_fst (p : klingenParabolic R) :
    ((klingenCoord R p).val.1 : Matrix (Fin 4) (Fin 4) R) =
      (((p.val.2⁻¹ : Rˣ) : R) * (p.val.1 : Matrix (Fin 6) (Fin 6) R) 0 0) •
        (p.val.1 : Matrix (Fin 6) (Fin 6) R).submatrix (fun k ↦ k.castSucc.succ)
          (fun k ↦ k.castSucc.succ) :=
  (rfl)

@[simp]
theorem klingenCoord_snd (p : klingenParabolic R) :
    (klingenCoord R p).val.2 = klingenCharacter R p ^ 2 * p.val.2⁻¹ :=
  (rfl)

variable (R) in
/-- The vectors `x₁₂, x₁₃, x₁₄, x₁₅` spanning `e₁ ∧ ⟨e₂, …, e₅⟩` inside `∧²F⁶`, as alternating
`6 × 6` matrices: `x₁ⱼ` has entry `1` at `(1, j)` and `-1` at `(j, 1)`. -/
def klingenVector (k : Fin 4) : Matrix (Fin 6) (Fin 6) R :=
  single 0 k.castSucc.succ 1 - single k.castSucc.succ 0 1

theorem klingenVector_def (k : Fin 4) :
    klingenVector R k = single 0 k.castSucc.succ 1 - single k.castSucc.succ 0 1 :=
  (rfl)

/-- The vectors `x₁₂, x₁₃, x₁₄, x₁₅` lie in the Jordan model. -/
theorem klingenVector_mem_jordanSubrep (k : Fin 4) : klingenVector R k ∈ jordanSubrep := by
  refine mem_jordanSubrep_iff.mpr ⟨transpose_single_sub_single _ _ 1, fun a ↦ ?_⟩
  by_cases ha : a = 0
  · simp [klingenVector, ha]
  · simp [klingenVector, Ne.symm ha]

/-- **The Levi coordinate is the action on `x₁₂, x₁₃, x₁₄, x₁₅`**: an element `p` of the Klingen
parabolic maps `e₁ ∧ ⟨e₂, …, e₅⟩` to itself in the Jordan model, by the matrix of
`klingenCoord p` in the basis `x₁₂, x₁₃, x₁₄, x₁₅`. -/
theorem jordanRep_klingenVector (p : klingenParabolic R) (l : Fin 4) :
    jordanRep p.val (klingenVector R l) =
      ∑ k, ((klingenCoord R p).val.1 : Matrix (Fin 4) (Fin 4) R) k l • klingenVector R k := by
  have hcol := (mem_klingenParabolic_iff.mp p.property).2
  have hrow (j : Fin 6) (hj : j ≠ 5) := apply_five_eq_zero_of_mem_klingenParabolic p.property hj
  have h0 (k : Fin 4) : (0 : Fin 6) ≠ k.castSucc.succ := (Fin.succ_ne_zero _).symm
  ext a b
  rw [jordanRep_apply, Matrix.smul_apply, klingenVector, mul_single_sub_single_mul_transpose_apply,
    Matrix.sum_apply]
  rcases fin_six_cases a with rfl | ⟨a, rfl⟩ | rfl <;>
    rcases fin_six_cases b with rfl | ⟨b, rfl⟩ | rfl <;>
    simp [klingenVector, single_apply, h0, hcol, hrow, castSucc_succ_ne_five] <;>
    ring

/-! ### The Levi subgroup -/

/-- The reindexing of `F⁶` as `⟨e₁, e₆⟩ ⊕ ⟨e₂, …, e₅⟩`. -/
private def leviIndexEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6 where
  toFun := Sum.elim ![0, 5] fun k ↦ k.castSucc.succ
  invFun := ![.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inl 1]
  left_inv := by decide
  right_inv := by decide

private theorem leviIndexEquiv_symm_zero : leviIndexEquiv.symm 0 = .inl 0 :=
  leviIndexEquiv.symm_apply_eq.mpr (rfl)

private theorem leviIndexEquiv_symm_five : leviIndexEquiv.symm 5 = .inl 1 :=
  leviIndexEquiv.symm_apply_eq.mpr (rfl)

private theorem leviIndexEquiv_symm_castSucc_succ (k : Fin 4) :
    leviIndexEquiv.symm k.castSucc.succ = .inr k :=
  leviIndexEquiv.symm_apply_eq.mpr (rfl)

/-- The form `e` is the orthogonal sum of the hyperbolic plane `JAntidiag 1` on `⟨e₁, e₆⟩` and the
form `JAntidiag 2` on `⟨e₂, …, e₅⟩`. -/
private theorem JAntidiag_three_eq_fromBlocks :
    JAntidiag 3 R = (fromBlocks (JAntidiag 1 R) 0 0 (JAntidiag 2 R)).submatrix
      leviIndexEquiv.symm leviIndexEquiv.symm := by
  rw [← jordanDiagonal_one_one_one, jordanDiagonal_def, JAntidiag_one, JAntidiag_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leviIndexEquiv]

/-- A section of the Levi coordinate: the similitude `(g, μ)` of `JAntidiag 2` goes to the block
diagonal similitude `(diag(μ, g, 1), μ)` of `e`. -/
private def leviSection (q : GL (Fin 4) R × Rˣ) : GL (Fin 6) R × Rˣ :=
  (leviIndexEquiv.reindexGL R
    (fromBlocksGL (Matrix.GeneralLinearGroup.diagonal ![q.2, 1], q.1)), q.2)

private theorem coe_leviSection_fst (q : GL (Fin 4) R × Rˣ) :
    ((leviSection q).1 : Matrix (Fin 6) (Fin 6) R) =
      (fromBlocks (diagonal ![(q.2 : R), 1]) 0 0 (q.1 : Matrix (Fin 4) (Fin 4) R)).submatrix
        leviIndexEquiv.symm leviIndexEquiv.symm := by
  have hd : (fun k ↦ ((![q.2, 1] : Fin 2 → Rˣ) k : R)) = ![(q.2 : R), 1] := by
    ext k
    fin_cases k <;> simp
  simp [leviSection, coe_fromBlocksGL, hd]

private theorem leviSection_zero_zero (q : GL (Fin 4) R × Rˣ) :
    ((leviSection q).1 : Matrix (Fin 6) (Fin 6) R) 0 0 = q.2 := by
  simp [coe_leviSection_fst, leviIndexEquiv_symm_zero]

private theorem leviSection_castSucc_succ (q : GL (Fin 4) R × Rˣ) (a b : Fin 4) :
    ((leviSection q).1 : Matrix (Fin 6) (Fin 6) R) a.castSucc.succ b.castSucc.succ =
      (q.1 : Matrix (Fin 4) (Fin 4) R) a b := by
  rw [coe_leviSection_fst, submatrix_apply, leviIndexEquiv_symm_castSucc_succ,
    leviIndexEquiv_symm_castSucc_succ, fromBlocks_apply₂₂]

/-- The columns of `leviSection q` through `e₁` and `e₆` vanish off the diagonal. -/
private theorem leviSection_apply_eq_zero (q : GL (Fin 4) R × Rˣ) {k : Fin 2} {i j : Fin 6}
    (hj : leviIndexEquiv.symm j = .inl k) (hi : i ≠ j) :
    ((leviSection q).1 : Matrix (Fin 6) (Fin 6) R) i j = 0 := by
  have hij := leviIndexEquiv.symm.injective.ne hi
  rw [coe_leviSection_fst, submatrix_apply]
  rw [hj] at hij ⊢
  generalize leviIndexEquiv.symm i = x at hij ⊢
  rcases x with l | l
  · rw [fromBlocks_apply₁₁, diagonal_apply_ne _ (ne_of_apply_ne Sum.inl hij)]
  · rw [fromBlocks_apply₂₁, Matrix.zero_apply]

private theorem leviSection_snd (q : GL (Fin 4) R × Rˣ) : (leviSection q).2 = q.2 :=
  (rfl)

private theorem leviSection_mem (q : ConstantFormSimilitude.pointsSubgroup R 4 (JAntidiag 2 R) R) :
    leviSection q.val ∈ klingenLevi R := by
  have H : (q.val.1 : Matrix (Fin 4) (Fin 4) R) * JAntidiag 2 R * (q.val.1 : Matrix _ _ R)ᵀ =
      (q.val.2 : R) • JAntidiag 2 R := by
    have H := q.property
    rw [ConstantFormSimilitude.mem_pointsSubgroup_iff] at H
    simpa using H
  -- on the hyperbolic plane `⟨e₁, e₆⟩`, `diag(μ, 1)` is a similitude with multiplier `μ`
  have H1 : diagonal ![(q.val.2 : R), 1] * JAntidiag 1 R * (diagonal ![(q.val.2 : R), 1])ᵀ =
      (q.val.2 : R) • JAntidiag 1 R :=
    diagonal_mul_JAntidiag_mul_transpose_eq_smul_iff.mpr (fun i ↦ by fin_cases i; exact mul_one _)
  refine mem_klingenLevi_iff.mpr ⟨?_,
    fun i ↦ leviSection_apply_eq_zero _ leviIndexEquiv_symm_zero,
    fun i ↦ leviSection_apply_eq_zero _ leviIndexEquiv_symm_five⟩
  rw [mem_pointsSubgroup_JAntidiag_three_iff, leviSection_snd, coe_leviSection_fst,
    JAntidiag_three_eq_fromBlocks, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, transpose_zero, add_zero, zero_add, H1, H]
  refine Eq.trans ?_ (congrFun₂ (submatrix_smul (q.val.2 : R) _) _ _)
  rw [fromBlocks_smul, smul_zero, smul_zero]

variable (R) in
/-- **The Levi coordinate** `M₁ → GSp₄`: the restriction of `TauCeti.PGSp6.klingenCoord` to the
Klingen Levi subgroup. It is surjective (`TauCeti.PGSp6.klingenLeviCoord_surjective`) with kernel
the central pairs `(z, z²)` (`TauCeti.PGSp6.ker_klingenLeviCoord`), so it identifies the image
`M₁ / {(z, z²)}` of `M₁` in `PGSp₆` with `GSp₄`. -/
def klingenLeviCoord :
    klingenLevi R →* ConstantFormSimilitude.pointsSubgroup R 4 (JAntidiag 2 R) R :=
  (klingenCoord R).comp (Subgroup.inclusion klingenLevi_le_klingenParabolic)

@[simp]
theorem klingenLeviCoord_apply (p : klingenLevi R) :
    klingenLeviCoord R p = klingenCoord R (Subgroup.inclusion klingenLevi_le_klingenParabolic p) :=
  (rfl)

/-- **The Levi coordinate is surjective**: every similitude of `JAntidiag 2` is the action on
`x₁₂, x₁₃, x₁₄, x₁₅` of an element of the Klingen Levi subgroup. -/
theorem klingenLeviCoord_surjective : Function.Surjective (klingenLeviCoord R) := by
  intro q
  have ht := leviSection_zero_zero q.val
  refine ⟨⟨leviSection q.val, leviSection_mem q⟩, Subtype.ext (Prod.ext (Units.ext ?_) ?_)⟩
  · ext a b
    simp only [klingenLeviCoord_apply, coe_klingenCoord_fst, Subgroup.coe_inclusion, ht,
      leviSection_snd, Matrix.smul_apply, submatrix_apply, smul_eq_mul]
    rw [leviSection_castSucc_succ, Units.inv_mul, one_mul]
  · refine Units.ext ?_
    simp only [klingenLeviCoord_apply, klingenCoord_snd, Units.val_mul, Units.val_pow_eq_pow_val,
      coe_klingenCharacter, Subgroup.coe_inclusion, ht, leviSection_snd]
    rw [sq, mul_assoc, Units.mul_inv, mul_one]

/-- An element of the Klingen Levi subgroup with trivial Levi coordinate is the central pair
`(t, t²)`, where `t` is its eigenvalue on `e₁`. -/
private theorem eq_scalar_of_klingenLeviCoord_eq_one {p : klingenLevi R}
    (h1 : klingenLeviCoord R p = 1) :
    p.val = (Matrix.GeneralLinearGroup.scalar (Fin 6)
      (klingenCharacter R (Subgroup.inclusion klingenLevi_le_klingenParabolic p)),
      klingenCharacter R (Subgroup.inclusion klingenLevi_le_klingenParabolic p) ^ 2) := by
  set q : klingenParabolic R := Subgroup.inclusion klingenLevi_le_klingenParabolic p
  set t : Rˣ := klingenCharacter R q
  obtain ⟨-, hcol0, hcol5⟩ := mem_klingenLevi_iff.mp p.property
  have hrow0 (j : Fin 6) (hj : j ≠ 0) := apply_zero_eq_zero_of_mem_klingenLevi p.property hj
  have hrow5 (j : Fin 6) (hj : j ≠ 5) : (p.val.1 : Matrix (Fin 6) (Fin 6) R) 5 j = 0 :=
    apply_five_eq_zero_of_mem_klingenParabolic q.property hj
  -- the multiplier of the coordinate is `t² / r`, so `r = t²`
  have hr : p.val.2 = t ^ 2 := by
    have := congrArg (fun u ↦ u.val.2) h1
    simp only [klingenLeviCoord_apply, klingenCoord_snd, OneMemClass.coe_one, Prod.snd_one] at this
    exact (mul_inv_eq_one.mp this).symm
  have htt : (t : R) = (p.val.1 : Matrix (Fin 6) (Fin 6) R) 0 0 := (rfl)
  -- the coordinate is `(t / r) g = t⁻¹ g`, so the block `g` on `⟨e₂, …, e₅⟩` is `t`
  have hg (a b : Fin 4) : (p.val.1 : Matrix (Fin 6) (Fin 6) R) a.castSucc.succ b.castSucc.succ =
      if a = b then (t : R) else 0 := by
    have := congrFun (congrFun (congrArg (fun u ↦ (u.val.1 : Matrix (Fin 4) (Fin 4) R)) h1) a) b
    simp only [klingenLeviCoord_apply, coe_klingenCoord_fst, Subgroup.coe_inclusion,
      OneMemClass.coe_one, Prod.fst_one, Units.val_one, Matrix.smul_apply, submatrix_apply,
      smul_eq_mul, Matrix.one_apply, hr] at this
    rw [← htt] at this
    have ht1 : ((t ^ 2)⁻¹ : Rˣ) * (t : R) * t = 1 := by
      rw [mul_assoc, ← Units.val_mul, ← sq, Units.inv_mul]
    split_ifs at this ⊢ with hab
    · linear_combination (t : R) * this -
        (p.val.1 : Matrix (Fin 6) (Fin 6) R) a.castSucc.succ b.castSucc.succ * ht1
    · linear_combination (t : R) * this -
        (p.val.1 : Matrix (Fin 6) (Fin 6) R) a.castSucc.succ b.castSucc.succ * ht1
  -- the eigenvalue `r / t` on `e₆` is `t`
  have h55 : (p.val.1 : Matrix (Fin 6) (Fin 6) R) 5 5 = t := by
    have := klingenCharacter_mul_apply_five_five q
    rw [Subgroup.coe_inclusion, hr, Units.val_pow_eq_pow_val, sq] at this
    exact t.isUnit.mul_left_cancel this
  refine Prod.ext (Units.ext ?_) hr
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, diagonal_apply]
  rcases fin_six_cases i with rfl | ⟨a, rfl⟩ | rfl <;>
    rcases fin_six_cases j with rfl | ⟨b, rfl⟩ | rfl
  · simp [htt]
  · simp [hrow0, (Fin.succ_ne_zero _).symm]
  · simp [hrow0]
  · simp [hcol0, Fin.succ_ne_zero]
  · simp [hg]
  · simp [hcol5, castSucc_succ_ne_five]
  · simp [hrow5]
  · simp [hrow5, castSucc_succ_ne_five, (castSucc_succ_ne_five _).symm]
  · simp [h55]

/-- **The kernel of the Levi coordinate**: an element of the Klingen Levi subgroup acts trivially
on `x₁₂, x₁₃, x₁₄, x₁₅` exactly when it is a central pair `(z, z²)`. -/
theorem klingenLeviCoord_eq_one_iff {p : klingenLevi R} :
    klingenLeviCoord R p = 1 ↔
      ∃ z : Rˣ, p.val = (Matrix.GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) := by
  refine ⟨fun h1 ↦ ⟨_, eq_scalar_of_klingenLeviCoord_eq_one h1⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  have ht : klingenCharacter R (Subgroup.inclusion klingenLevi_le_klingenParabolic p) = z :=
    Units.ext (by simp [hz, Matrix.GeneralLinearGroup.coe_scalar])
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · ext a b
    simp only [klingenLeviCoord_apply, coe_klingenCoord_fst, Subgroup.coe_inclusion, hz,
      OneMemClass.coe_one, Prod.fst_one, Units.val_one]
    have hz1 : ((z⁻¹ : Rˣ) : R) ^ 2 * z * z = 1 := by
      rw [mul_assoc, ← sq, ← mul_pow, Units.inv_mul, one_pow]
    by_cases hab : a = b <;>
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.one_apply, hab, hz1]
  · simp [hz, ← ht]

/-- **The kernel of the Levi coordinate** is the group of central pairs `(z, z²)`. Hence the Levi
coordinate identifies `M₁ / {(z, z²)}`, the image of the Klingen Levi subgroup in `PGSp₆`, with
`GSp₄` (`TauCeti.PGSp6.klingenLeviEquiv`). -/
theorem ker_klingenLeviCoord :
    (klingenLeviCoord R).ker =
      ((Matrix.GeneralLinearGroup.scalar (Fin 6)).prod (powMonoidHom 2)).range.subgroupOf
        (klingenLevi R) := by
  ext p
  rw [MonoidHom.mem_ker, klingenLeviCoord_eq_one_iff, Subgroup.mem_subgroupOf,
    MonoidHom.mem_range]
  exact exists_congr fun z ↦ eq_comm

variable (R) in
/-- **The Klingen Levi subgroup modulo the central pairs is `GSp₄`**: the Levi coordinate
identifies `M₁ / {(z, z²)}`, the image of the Klingen Levi subgroup in `PGSp₆`, with the
similitude group `GSp₄` of `JAntidiag 2` (`TauCeti.PGSp6.ker_klingenLeviCoord`). -/
noncomputable def klingenLeviEquiv :
    klingenLevi R ⧸ (klingenLeviCoord R).ker ≃*
      ConstantFormSimilitude.pointsSubgroup R 4 (JAntidiag 2 R) R :=
  QuotientGroup.quotientKerEquivOfSurjective _ klingenLeviCoord_surjective

@[simp]
theorem klingenLeviEquiv_mk (p : klingenLevi R) :
    klingenLeviEquiv R (p : klingenLevi R ⧸ (klingenLeviCoord R).ker) = klingenLeviCoord R p :=
  (rfl)

end TauCeti.PGSp6
