/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Antidiagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence

/-!
# The fifteen-dimensional Jordan model of `PGSp₆`

Let `V = F⁶` with basis `e₁, …, e₆`. The exterior square `∧²V` is fifteen-dimensional, and its
elements are the alternating `6 × 6` matrices, with `xᵢⱼ = eᵢ ∧ eⱼ` the matrix with entry `1` at
`(i, j)` and `-1` at `(j, i)`. The Pfaffian is a cubic form on `∧²V`, and with the unit
`e = x₁₆ + x₂₅ + x₃₄` Gan and Savin use `∧²V` as a model of the cubic Jordan algebra of `3 × 3`
hermitian matrices over the split quaternions, through which `PGSp₆` sits inside the exceptional
group of type `E₇` attached to that Jordan algebra. This file sets up the Jordan model and
identifies the stabilizer of the unit among the isometries of the Pfaffian.

The unit is the antidiagonal symplectic form `TauCeti.JAntidiag 3`
(`TauCeti.PGSp6.jordanDiagonal_one_one_one`). The Pfaffian is normalized at the unit, `Pf e = 1`
(`TauCeti.PGSp6.pfaffian_JAntidiag_three`), and more generally `Pf (a x₁₆ + b x₂₅ + c x₃₄) = a b c`
(`TauCeti.PGSp6.pfaffian_jordanDiagonal`); for instance the diagonal element with coordinates
`(1, 2, 3)` has Pfaffian `6`.

The group `GL₆ × 𝔾_m` acts on `6 × 6` matrices by the twisted exterior-square action
`(h, r) • x = r⁻¹ (h x hᵀ)` (`TauCeti.PGSp6.jordanRep`), preserving the alternating ones, which
form the subrepresentation `∧²V ⊗ ν⁻¹` (`TauCeti.PGSp6.jordanSubrep`) for the character
`ν (h, r) = r`. Since `Pf (B A Bᵀ) = det B Pf A` (`Matrix.pfaffian_mul_mul_transpose`), the action
of `(h, r)` multiplies the Pfaffian by `r⁻³ det h` (`TauCeti.PGSp6.pfaffian_jordanRep`). Hence:

* the pairs whose action preserves the Pfaffian are those with `det h = r³`, the subgroup
  `TauCeti.PGSp6.jordanStructureGroup`; its elements `(h, 1)` are the matrices of determinant
  one (`TauCeti.PGSp6.mk_one_mem_jordanStructureGroup_iff`), and `-1` acts trivially, so `SL₆`
  acts through `SL₆ / μ₂`, the reduced structure group of the cubic form;
* the pairs fixing the unit `e` are the similitudes `h e hᵀ = r e` of the symplectic form `e`,
  which pairs `e₁, e₂, e₃` with `e₆, e₅, e₄` (`TauCeti.PGSp6.jordanRep_JAntidiag_three_eq_iff`);
  they satisfy `det h = r³` (`TauCeti.PGSp6.det_eq_pow_three_of_mem_pointsSubgroup`), so they lie
  in the structure group (`TauCeti.PGSp6.pointsSubgroup_le_jordanStructureGroup`);
* the twist makes the central pairs `(z, z²)` act trivially (`TauCeti.PGSp6.jordanRep_scalar`), and
  they form the kernel of the action on `∧²V ⊗ ν⁻¹`
  (`TauCeti.PGSp6.ker_toRepresentation_jordanSubrep`), so the similitude group `GSp₆` acts on
  `∧²V` through its quotient by the central pairs, and faithfully on that quotient: this is the
  action of `PGSp₆`.

The similitude group is `TauCeti.ConstantFormSimilitude.pointsSubgroup` for the form `e`.

## Main declarations

* `TauCeti.PGSp6.jordanDiagonal`: the diagonal elements; the unit is `TauCeti.JAntidiag 3`.
* `TauCeti.PGSp6.jordanRep`: the twisted exterior-square action of `GL₆ × 𝔾_m` on matrices, and
  `TauCeti.PGSp6.jordanSubrep`: its subrepresentation `∧²F⁶ ⊗ ν⁻¹` on alternating matrices.
* `TauCeti.PGSp6.jordanStructureGroup`: the pairs with `det h = r³`, characterized by
  `TauCeti.PGSp6.mem_jordanStructureGroup_iff_forall_pfaffian` as the pairs preserving the
  Pfaffian.

## Main results

* `TauCeti.PGSp6.pfaffian_jordanRep`: the action of `(h, r)` multiplies the Pfaffian by
  `r⁻³ det h`.
* `TauCeti.PGSp6.jordanRep_JAntidiag_three_eq_iff`: the stabilizer of the unit is the similitude
  group of `e`, which lies in the structure group
  (`TauCeti.PGSp6.pointsSubgroup_le_jordanStructureGroup`).
* `TauCeti.PGSp6.ker_toRepresentation_jordanSubrep`: the kernel of the action on `∧²F⁶ ⊗ ν⁻¹` is
  the group of central pairs `(z, z²)`.

## References

* W. T. Gan and G. Savin, *Howe duality and dichotomy for exceptional theta correspondences*,
  arXiv:2102.00372v1, §9 (the Jordan algebra `∧²F⁶`, its Pfaffian and the group `PGSp₆`).
-/

public section

namespace TauCeti.PGSp6

open Matrix

variable {R : Type*} [CommRing R]

/-! ### Diagonal elements and the unit -/

/-- The diagonal element `a x₁₆ + b x₂₅ + c x₃₄` of `∧²F⁶`, as an alternating `6 × 6` matrix: the
basis vectors `e₁, …, e₆` are the indices `0, …, 5`, and `xᵢⱼ` has entry `1` at `(i, j)` and `-1`
at `(j, i)`. -/
def jordanDiagonal (a b c : R) : Matrix (Fin 6) (Fin 6) R :=
  !![0, 0, 0, 0, 0, a;
     0, 0, 0, 0, b, 0;
     0, 0, 0, c, 0, 0;
     0, 0, -c, 0, 0, 0;
     0, -b, 0, 0, 0, 0;
     -a, 0, 0, 0, 0, 0]

theorem jordanDiagonal_def (a b c : R) :
    jordanDiagonal a b c =
      !![0, 0, 0, 0, 0, a;
         0, 0, 0, 0, b, 0;
         0, 0, 0, c, 0, 0;
         0, 0, -c, 0, 0, 0;
         0, -b, 0, 0, 0, 0;
         -a, 0, 0, 0, 0, 0] :=
  (rfl)

/-- A diagonal element is alternating: it is the negative of its transpose. -/
theorem transpose_jordanDiagonal (a b c : R) :
    (jordanDiagonal a b c)ᵀ = -jordanDiagonal a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jordanDiagonal]

/-- A diagonal element is alternating: its diagonal vanishes. -/
@[simp]
theorem jordanDiagonal_apply_self (a b c : R) (i : Fin 6) : jordanDiagonal a b c i i = 0 := by
  fin_cases i <;> simp [jordanDiagonal]

/-- **The Pfaffian of a diagonal element** `a x₁₆ + b x₂₅ + c x₃₄` is `a b c`. -/
@[simp]
theorem pfaffian_jordanDiagonal (a b c : R) : (jordanDiagonal a b c).pfaffian = a * b * c := by
  simp [jordanDiagonal, pfaffian_succ_row, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- **The unit** `e = x₁₆ + x₂₅ + x₃₄` of the Jordan model is the antidiagonal symplectic form
`TauCeti.JAntidiag 3`, pairing `e₁, e₂, e₃` with `e₆, e₅, e₄`. -/
theorem jordanDiagonal_one_one_one : jordanDiagonal (1 : R) 1 1 = JAntidiag 3 R := by
  -- compare entries over the index type `Fin (3 + 3)` of `JAntidiag 3`, split into its halves
  have h : JAntidiag 3 R = jordanDiagonal 1 1 1 := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.natAdd_eq_addNat, JAntidiag_castAdd_castAdd, JAntidiag_castAdd_addNat,
        JAntidiag_addNat_castAdd, JAntidiag_addNat_addNat] <;>
      rename_i a b <;> fin_cases a <;> fin_cases b <;> simp [jordanDiagonal, Fin.rev]
  exact h.symm

/-- The Pfaffian is normalized at the unit: `Pf(e) = 1`. -/
@[simp]
theorem pfaffian_JAntidiag_three : (JAntidiag 3 R).pfaffian = 1 := by
  rw [← jordanDiagonal_one_one_one, pfaffian_jordanDiagonal, mul_one, mul_one]

/-! ### The twisted action of `GL₆ × 𝔾_m` -/

/-- **The twisted exterior-square action** of `GL₆ × 𝔾_m` on all `6 × 6` matrices,
`(h, r) • x = r⁻¹ (h x hᵀ)`. Its subrepresentation on the alternating matrices is the Jordan model
`∧²F⁶ ⊗ ν⁻¹` (`TauCeti.PGSp6.jordanSubrep`), where `ν` is the character `(h, r) ↦ r`. -/
def jordanRep : Representation R (GL (Fin 6) R × Rˣ) (Matrix (Fin 6) (Fin 6) R) where
  toFun p :=
    { toFun x := ((p.2⁻¹ : Rˣ) : R) • ((p.1 : Matrix (Fin 6) (Fin 6) R) * x * (p.1 : Matrix _ _ R)ᵀ)
      map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul, smul_add]
      map_smul' c x := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
        exact smul_comm _ _ _ }
  map_one' := by ext; simp
  map_mul' p q := by
    ext x : 1
    simp [Matrix.mul_assoc, smul_smul, mul_comm]

@[simp]
theorem jordanRep_apply (p : GL (Fin 6) R × Rˣ) (x : Matrix (Fin 6) (Fin 6) R) :
    jordanRep p x =
      ((p.2⁻¹ : Rˣ) : R) • ((p.1 : Matrix (Fin 6) (Fin 6) R) * x * (p.1 : Matrix _ _ R)ᵀ) :=
  (rfl)

/-- The twisted action preserves the matrices equal to the negative of their transpose. -/
theorem transpose_jordanRep (p : GL (Fin 6) R × Rˣ) {x : Matrix (Fin 6) (Fin 6) R}
    (hx : xᵀ = -x) : (jordanRep p x)ᵀ = -jordanRep p x := by
  simp [jordanRep_apply, transpose_mul, hx, Matrix.mul_assoc]

/-- The twisted action preserves alternating matrices: their images have zero diagonal. -/
theorem jordanRep_apply_self (p : GL (Fin 6) R × Rˣ) {x : Matrix (Fin 6) (Fin 6) R}
    (hx : xᵀ = -x) (hx₀ : ∀ i, x i i = 0) (i : Fin 6) : jordanRep p x i i = 0 := by
  have hx' : IsAltMod ⊥ x := isAltMod_iff.mpr ⟨fun i ↦ by simp [hx₀], fun i j ↦ by
    simpa [Ideal.mem_bot, add_eq_zero_iff_eq_neg] using congrFun (congrFun hx j) i⟩
  have h := (hx'.transpose_mul_mul (p.1 : Matrix (Fin 6) (Fin 6) R)ᵀ).diag_mem i
  rw [transpose_transpose, Ideal.mem_bot] at h
  simp [jordanRep_apply, h]

/-- **The Jordan model** `∧²F⁶ ⊗ ν⁻¹`: the alternating matrices (`xᵀ = -x` with zero diagonal),
as a subrepresentation of the twisted action `TauCeti.PGSp6.jordanRep`. -/
def jordanSubrep : Subrepresentation (jordanRep (R := R)) where
  toSubmodule :=
    { carrier := {x | xᵀ = -x ∧ ∀ i, x i i = 0}
      add_mem' {x y} hx hy :=
        ⟨by rw [transpose_add, hx.1, hy.1, neg_add], fun i ↦ by simp [hx.2, hy.2]⟩
      zero_mem' := ⟨by rw [transpose_zero, neg_zero], fun _ ↦ rfl⟩
      smul_mem' c x hx := ⟨by rw [transpose_smul, hx.1, smul_neg], fun i ↦ by simp [hx.2]⟩ }
  apply_mem_toSubmodule p _ hx := ⟨transpose_jordanRep p hx.1, jordanRep_apply_self p hx.1 hx.2⟩

@[simp]
theorem mem_jordanSubrep_iff {x : Matrix (Fin 6) (Fin 6) R} :
    x ∈ jordanSubrep ↔ xᵀ = -x ∧ ∀ i, x i i = 0 :=
  Iff.rfl

theorem jordanDiagonal_mem_jordanSubrep (a b c : R) : jordanDiagonal a b c ∈ jordanSubrep :=
  ⟨transpose_jordanDiagonal a b c, jordanDiagonal_apply_self a b c⟩

/-- The unit `e` lies in the Jordan model. -/
theorem JAntidiag_three_mem_jordanSubrep : JAntidiag 3 R ∈ jordanSubrep := by
  rw [← jordanDiagonal_one_one_one]
  exact jordanDiagonal_mem_jordanSubrep 1 1 1

/-- **The Pfaffian under the twisted action**: `Pf (r⁻¹ (h x hᵀ)) = r⁻³ det h Pf x` for an
alternating `x`. -/
theorem pfaffian_jordanRep (p : GL (Fin 6) R × Rˣ) {x : Matrix (Fin 6) (Fin 6) R}
    (hx : x ∈ jordanSubrep) :
    (jordanRep p x).pfaffian =
      ((p.2⁻¹ : Rˣ) : R) ^ 3 * (p.1 : Matrix (Fin 6) (Fin 6) R).det * x.pfaffian := by
  rw [jordanRep_apply, pfaffian_smul, pfaffian_mul_mul_transpose _ _ hx.1 hx.2, Fintype.card_fin,
    mul_assoc]

/-! ### The structure group -/

/-- **The structure group of the Pfaffian** inside `GL₆ × 𝔾_m`: the pairs `(h, r)` with
`det h = r³`, which are exactly those whose twisted action preserves the Pfaffian of every
alternating matrix (`TauCeti.PGSp6.mem_jordanStructureGroup_iff_forall_pfaffian`). The pairs
`(h, 1)` in it are the matrices of determinant one
(`TauCeti.PGSp6.mk_one_mem_jordanStructureGroup_iff`). -/
def jordanStructureGroup : Subgroup (GL (Fin 6) R × Rˣ) :=
  MonoidHom.ker (GeneralLinearGroup.det.comp (MonoidHom.fst (GL (Fin 6) R) Rˣ) /
    (powMonoidHom 3 : Rˣ →* Rˣ).comp (MonoidHom.snd (GL (Fin 6) R) Rˣ))

@[simp]
theorem mem_jordanStructureGroup_iff {p : GL (Fin 6) R × Rˣ} :
    p ∈ jordanStructureGroup ↔ (p.1 : Matrix (Fin 6) (Fin 6) R).det = (p.2 : R) ^ 3 := by
  simp [jordanStructureGroup, div_eq_one, Units.ext_iff]

/-- The elements `(h, 1)` of the structure group are the matrices of determinant one. -/
theorem mk_one_mem_jordanStructureGroup_iff {h : GL (Fin 6) R} :
    (h, 1) ∈ jordanStructureGroup ↔ (h : Matrix (Fin 6) (Fin 6) R).det = 1 := by
  simp [mem_jordanStructureGroup_iff]

/-- **The structure group is the isometry group of the Pfaffian** among the twisted actions: a
pair `(h, r)` satisfies `det h = r³` exactly when its twisted action preserves the Pfaffian of
every alternating matrix. -/
theorem mem_jordanStructureGroup_iff_forall_pfaffian {p : GL (Fin 6) R × Rˣ} :
    p ∈ jordanStructureGroup ↔ ∀ x ∈ jordanSubrep, (jordanRep p x).pfaffian = x.pfaffian := by
  have hr : ((p.2⁻¹ : Rˣ) : R) ^ 3 * (p.2 : R) ^ 3 = 1 := by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  rw [mem_jordanStructureGroup_iff]
  refine ⟨fun h x hx ↦ by rw [pfaffian_jordanRep p hx, h, hr, one_mul], fun h ↦ ?_⟩
  have h₁ := h _ JAntidiag_three_mem_jordanSubrep
  rw [pfaffian_jordanRep p JAntidiag_three_mem_jordanSubrep, pfaffian_JAntidiag_three,
    mul_one] at h₁
  linear_combination (p.2 : R) ^ 3 * h₁ - (p.1 : Matrix (Fin 6) (Fin 6) R).det * hr

/-! ### The stabilizer of the unit -/

/-- A pair `(h, r)` is a similitude of the symplectic form `e` when `h e hᵀ = r e`. -/
theorem mem_pointsSubgroup_JAntidiag_three_iff {p : GL (Fin 6) R × Rˣ} :
    p ∈ ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ↔
      (p.1 : Matrix (Fin 6) (Fin 6) R) * JAntidiag 3 R * (p.1 : Matrix (Fin 6) (Fin 6) R)ᵀ =
        (p.2 : R) • JAntidiag 3 R := by
  simp [ConstantFormSimilitude.mem_pointsSubgroup_iff]

/-- **The stabilizer of the unit is the similitude group** `GSp₆` of the symplectic form `e`:
the twisted action of `(h, r)` fixes `e` exactly when `h e hᵀ = r e`. -/
theorem jordanRep_JAntidiag_three_eq_iff {p : GL (Fin 6) R × Rˣ} :
    jordanRep p (JAntidiag 3 R) = JAntidiag 3 R ↔
      p ∈ ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R := by
  rw [mem_pointsSubgroup_JAntidiag_three_iff, jordanRep_apply, ← Units.smul_def, inv_smul_eq_iff,
    Units.smul_def]

/-- A similitude `(h, r)` of `e` has determinant `det h = r³`. -/
theorem det_eq_pow_three_of_mem_pointsSubgroup {p : GL (Fin 6) R × Rˣ}
    (hp : p ∈ ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R) :
    (p.1 : Matrix (Fin 6) (Fin 6) R).det = (p.2 : R) ^ 3 :=
  det_eq_pow_of_mul_mul_transpose_eq_smul JAntidiag_three_mem_jordanSubrep.1
    JAntidiag_three_mem_jordanSubrep.2 (by rw [pfaffian_JAntidiag_three]; exact one_mem _)
    (mem_pointsSubgroup_JAntidiag_three_iff.mp hp)

/-- **The stabilizer of the unit preserves the Pfaffian**: the similitude group of `e` lies in
the structure group. -/
theorem pointsSubgroup_le_jordanStructureGroup :
    ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ≤ jordanStructureGroup :=
  fun _ hp ↦ mem_jordanStructureGroup_iff.mpr (det_eq_pow_three_of_mem_pointsSubgroup hp)

/-! ### The action of the centre -/

/-- **The twist kills the centre**: the scalar `z` acts on `∧²F⁶` by `z²`, which the twist by
`ν⁻¹ = z⁻²` cancels, so the action of the similitude group factors through `PGSp₆`. -/
@[simp]
theorem jordanRep_scalar (z : Rˣ) : jordanRep (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) = 1 := by
  ext x : 1
  simp only [jordanRep_apply, GeneralLinearGroup.coe_scalar, scalar_apply,
    ← smul_one_eq_diagonal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    transpose_smul, transpose_one, smul_smul, one_apply_eq_self]
  rw [← Units.val_mul, ← Units.val_mul, ← sq, inv_mul_cancel, Units.val_one, one_smul]

/-- The central pair `(z, z²)` is a similitude of `e`. -/
theorem mk_scalar_mem_pointsSubgroup (z : Rˣ) :
    (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) ∈
      ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R := by
  rw [← jordanRep_JAntidiag_three_eq_iff, jordanRep_scalar, one_apply_eq_self]

/-- **Only the centre acts trivially on `∧²F⁶ ⊗ ν⁻¹`**: `(h, r)` fixes every alternating matrix
exactly when `h` is a scalar `z` and `r = z²`. -/
theorem forall_jordanRep_eq_self_iff {p : GL (Fin 6) R × Rˣ} :
    (∀ x ∈ jordanSubrep, jordanRep p x = x) ↔
      ∃ z : Rˣ, p = (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) := by
  refine ⟨fun hp ↦ ?_, fun ⟨z, hz⟩ x _ ↦ by rw [hz, jordanRep_scalar, one_apply_eq_self]⟩
  set h : Matrix (Fin 6) (Fin 6) R := (p.1 : Matrix (Fin 6) (Fin 6) R)
  set r : R := (p.2 : R)
  -- the action on `eᵢ ∧ eⱼ` multiplies the minors of `h` by `r⁻¹`
  have hm (i j k l : Fin 6) : h k i * h l j - h k j * h l i =
      r * (Matrix.single i j (1 : R) - Matrix.single j i 1 : Matrix (Fin 6) (Fin 6) R) k l := by
    have hx := hp (Matrix.single i j 1 - Matrix.single j i 1)
      ⟨transpose_single_sub_single i j 1,
        fun a ↦ by by_cases ha : i = a <;> by_cases hb : j = a <;> simp [ha, hb]⟩
    rw [jordanRep_apply, ← Units.smul_def, inv_smul_eq_iff, Units.smul_def] at hx
    rw [← mul_single_sub_single_mul_transpose_apply, hx, Matrix.smul_apply, smul_eq_mul]
  have hr : IsUnit r := p.2.isUnit
  have hne : ∀ i k : Fin 6, ∃ j, j ≠ i ∧ j ≠ k := by decide
  -- `h` is diagonal
  have hoff (k i : Fin 6) (hki : k ≠ i) : h k i = 0 := by
    obtain ⟨j, hji, hjk⟩ := hne i k
    have h₁ := hm i j k j
    have h₂ := hm i j i j
    have h₃ := hm i j k i
    simp [hji, hjk, hji.symm, hki.symm] at h₁ h₂ h₃
    refine hr.mul_left_eq_zero.mp ?_
    linear_combination h i i * h₁ - h k i * h₂ - h j i * h₃
  -- its diagonal entries are all equal, with product `r`
  have hdiag (i j : Fin 6) (hij : i ≠ j) : h i i * h j j = r := by
    simpa [hoff i j hij, hoff j i hij.symm, single_apply, hij, hij.symm] using hm i j i j
  have hu : IsUnit (h 0 0) := isUnit_of_mul_isUnit_left ((hdiag 0 1 (by decide)) ▸ hr)
  have heq (i : Fin 6) : h i i = h 0 0 := by
    obtain ⟨j, hj0, hji⟩ := hne 0 i
    have hju : IsUnit (h j j) := isUnit_of_mul_isUnit_right ((hdiag 0 j hj0.symm) ▸ hr)
    by_cases hi : i = 0
    · rw [hi]
    · exact hju.mul_left_inj.mp ((hdiag i j hji.symm).trans (hdiag 0 j hj0.symm).symm)
  refine ⟨hu.unit, Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
  · ext k l
    by_cases hkl : k = l
    · subst hkl
      simp [h, heq]
    · simp [h, hoff k l hkl, hkl]
  · have h₁ := hdiag 0 1 (by decide)
    rw [heq 1] at h₁
    simp [r, ← h₁, sq]


/-- **The kernel of the action on `∧²F⁶ ⊗ ν⁻¹` is the centre** `{(z, z²)}`. Together with
`TauCeti.PGSp6.jordanRep_JAntidiag_three_eq_iff`, the stabilizer `GSp₆` of the unit acts on the
Jordan model through its quotient `PGSp₆` by the central pairs, and faithfully on that quotient. -/
theorem ker_toRepresentation_jordanSubrep :
    (jordanSubrep (R := R)).toRepresentation.ker =
      ((GeneralLinearGroup.scalar (Fin 6)).prod (powMonoidHom 2)).range := by
  ext p
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  refine (LinearMap.ext_iff.trans ?_).trans
    (forall_jordanRep_eq_self_iff.trans (exists_congr fun z ↦ eq_comm))
  exact ⟨fun h x hx ↦ congrArg Subtype.val (h ⟨x, hx⟩), fun h x ↦ Subtype.ext (h x.val x.property)⟩

end TauCeti.PGSp6
