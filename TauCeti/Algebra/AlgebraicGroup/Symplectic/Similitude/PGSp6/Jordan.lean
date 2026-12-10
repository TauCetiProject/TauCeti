/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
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

The Pfaffian is normalized at the unit, `Pf e = 1` (`TauCeti.PGSp6.pfaffian_jordanUnit`), and
more generally `Pf (a x₁₆ + b x₂₅ + c x₃₄) = a b c` (`TauCeti.PGSp6.pfaffian_jordanDiagonal`);
for instance the diagonal element with coordinates `(1, 2, 3)` has Pfaffian `6`.

The group `GL₆ × 𝔾_m` acts on `6 × 6` matrices by the twisted exterior-square action
`(h, r) • x = r⁻¹ (h x hᵀ)` (`TauCeti.PGSp6.jordanRep`), preserving the alternating ones, which
form `∧²V ⊗ ν⁻¹` for the character `ν (h, r) = r`. Since `Pf (B A Bᵀ) = det B Pf A`
(`Matrix.pfaffian_mul_mul_transpose`), the action of `(h, r)` multiplies the Pfaffian by
`r⁻³ det h` (`TauCeti.PGSp6.pfaffian_jordanRep`). Hence:

* the pairs whose action preserves the Pfaffian are those with `det h = r³`, the subgroup
  `TauCeti.PGSp6.jordanStructureGroup`; its elements `(h, 1)` are the matrices of determinant
  one (`TauCeti.PGSp6.mk_one_mem_jordanStructureGroup_iff`), and `-1` acts trivially, so `SL₆`
  acts through `SL₆ / μ₂`, the reduced structure group of the cubic form;
* the pairs fixing the unit `e` are the similitudes `h e hᵀ = r e` of the symplectic form `e`,
  which pairs `e₁, e₂, e₃` with `e₆, e₅, e₄` (`TauCeti.PGSp6.jordanRep_jordanUnit_eq_iff`); they
  satisfy `det h = r³` (`TauCeti.PGSp6.det_eq_pow_three_of_mem_pointsSubgroup`), so they lie in
  the structure group (`TauCeti.PGSp6.pointsSubgroup_le_jordanStructureGroup`);
* the twist makes the central pairs `(z, z²)` act trivially (`TauCeti.PGSp6.jordanRep_scalar`), and
  they are the only pairs acting trivially on `∧²V` (`TauCeti.PGSp6.forall_jordanRep_eq_self_iff`),
  so the similitude group `GSp₆` acts on `∧²V` through its quotient by the central pairs, and
  faithfully on that quotient: this is the action of `PGSp₆`.

The similitude group is `TauCeti.ConstantFormSimilitude.pointsSubgroup` for the form `e`.

## Main declarations

* `TauCeti.PGSp6.jordanDiagonal`, `TauCeti.PGSp6.jordanUnit`: the diagonal elements and the unit.
* `TauCeti.PGSp6.jordanRep`: the twisted exterior-square action of `GL₆ × 𝔾_m`.
* `TauCeti.PGSp6.jordanStructureGroup`: the pairs with `det h = r³`, characterized by
  `TauCeti.PGSp6.mem_jordanStructureGroup_iff_forall_pfaffian` as the pairs preserving the
  Pfaffian.

## Main results

* `TauCeti.PGSp6.pfaffian_jordanRep`: the action of `(h, r)` multiplies the Pfaffian by
  `r⁻³ det h`.
* `TauCeti.PGSp6.jordanRep_jordanUnit_eq_iff`: the stabilizer of the unit is the similitude group
  of `e`, which lies in the structure group
  (`TauCeti.PGSp6.pointsSubgroup_le_jordanStructureGroup`).
* `TauCeti.PGSp6.forall_jordanRep_eq_self_iff`: the pairs acting trivially on `∧²V` are the
  central pairs `(z, z²)`.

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

/-- The unit `e = x₁₆ + x₂₅ + x₃₄` of the Jordan model. As a bilinear form on `F⁶` it is the
symplectic form pairing `e₁, e₂, e₃` with `e₆, e₅, e₄`. -/
def jordanUnit : Matrix (Fin 6) (Fin 6) R :=
  jordanDiagonal 1 1 1

theorem jordanUnit_def : (jordanUnit : Matrix (Fin 6) (Fin 6) R) = jordanDiagonal 1 1 1 :=
  (rfl)

theorem transpose_jordanUnit : (jordanUnit : Matrix (Fin 6) (Fin 6) R)ᵀ = -jordanUnit :=
  transpose_jordanDiagonal 1 1 1

@[simp]
theorem jordanUnit_apply_self (i : Fin 6) : (jordanUnit : Matrix (Fin 6) (Fin 6) R) i i = 0 :=
  jordanDiagonal_apply_self 1 1 1 i

/-- The Pfaffian is normalized at the unit: `Pf(e) = 1`. -/
@[simp]
theorem pfaffian_jordanUnit : (jordanUnit : Matrix (Fin 6) (Fin 6) R).pfaffian = 1 := by
  simp [jordanUnit_def]

/-! ### The twisted action of `GL₆ × 𝔾_m` -/

/-- **The twisted exterior-square action** of `GL₆ × 𝔾_m` on `6 × 6` matrices,
`(h, r) • x = r⁻¹ (h x hᵀ)`. On alternating matrices this is `∧²F⁶ ⊗ ν⁻¹`, where `ν` is the
character `(h, r) ↦ r`. -/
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

/-- **The Pfaffian under the twisted action**: `Pf (r⁻¹ (h x hᵀ)) = r⁻³ det h Pf x` for an
alternating `x`. -/
theorem pfaffian_jordanRep (p : GL (Fin 6) R × Rˣ) {x : Matrix (Fin 6) (Fin 6) R}
    (hx : xᵀ = -x) (hx₀ : ∀ i, x i i = 0) :
    (jordanRep p x).pfaffian =
      ((p.2⁻¹ : Rˣ) : R) ^ 3 * (p.1 : Matrix (Fin 6) (Fin 6) R).det * x.pfaffian := by
  rw [jordanRep_apply, pfaffian_smul, pfaffian_mul_mul_transpose _ _ hx hx₀, Fintype.card_fin,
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
    p ∈ jordanStructureGroup ↔ ∀ x : Matrix (Fin 6) (Fin 6) R, xᵀ = -x → (∀ i, x i i = 0) →
      (jordanRep p x).pfaffian = x.pfaffian := by
  have hr : ((p.2⁻¹ : Rˣ) : R) ^ 3 * (p.2 : R) ^ 3 = 1 := by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  rw [mem_jordanStructureGroup_iff]
  refine ⟨fun h x hx hx₀ ↦ by rw [pfaffian_jordanRep p hx hx₀, h, hr, one_mul], fun h ↦ ?_⟩
  have h₁ := h jordanUnit transpose_jordanUnit jordanUnit_apply_self
  rw [pfaffian_jordanRep p transpose_jordanUnit jordanUnit_apply_self, pfaffian_jordanUnit,
    mul_one] at h₁
  linear_combination (p.2 : R) ^ 3 * h₁ - (p.1 : Matrix (Fin 6) (Fin 6) R).det * hr

/-! ### The stabilizer of the unit -/

/-- A pair `(h, r)` is a similitude of the symplectic form `e` when `h e hᵀ = r e`. -/
theorem mem_pointsSubgroup_jordanUnit_iff {p : GL (Fin 6) R × Rˣ} :
    p ∈ ConstantFormSimilitude.pointsSubgroup R 6 jordanUnit R ↔
      (p.1 : Matrix (Fin 6) (Fin 6) R) * jordanUnit * (p.1 : Matrix (Fin 6) (Fin 6) R)ᵀ =
        (p.2 : R) • jordanUnit := by
  simp [ConstantFormSimilitude.mem_pointsSubgroup_iff]

/-- **The stabilizer of the unit is the similitude group** `GSp₆` of the symplectic form `e`:
the twisted action of `(h, r)` fixes `e` exactly when `h e hᵀ = r e`. -/
theorem jordanRep_jordanUnit_eq_iff {p : GL (Fin 6) R × Rˣ} :
    jordanRep p jordanUnit = jordanUnit ↔
      p ∈ ConstantFormSimilitude.pointsSubgroup R 6 jordanUnit R := by
  rw [mem_pointsSubgroup_jordanUnit_iff, jordanRep_apply, ← Units.smul_def, inv_smul_eq_iff,
    Units.smul_def]

/-- A similitude `(h, r)` of `e` has determinant `det h = r³`. -/
theorem det_eq_pow_three_of_mem_pointsSubgroup {p : GL (Fin 6) R × Rˣ}
    (hp : p ∈ ConstantFormSimilitude.pointsSubgroup R 6 jordanUnit R) :
    (p.1 : Matrix (Fin 6) (Fin 6) R).det = (p.2 : R) ^ 3 := by
  have h := congrArg pfaffian (mem_pointsSubgroup_jordanUnit_iff.mp hp)
  rwa [pfaffian_mul_mul_transpose _ _ transpose_jordanUnit jordanUnit_apply_self, pfaffian_smul,
    pfaffian_jordanUnit, mul_one, mul_one, Fintype.card_fin] at h

/-- **The stabilizer of the unit preserves the Pfaffian**: the similitude group of `e` lies in
the structure group. -/
theorem pointsSubgroup_le_jordanStructureGroup :
    ConstantFormSimilitude.pointsSubgroup R 6 jordanUnit R ≤ jordanStructureGroup :=
  fun _ hp ↦ mem_jordanStructureGroup_iff.mpr (det_eq_pow_three_of_mem_pointsSubgroup hp)

/-! ### The action of the centre -/

/-- **The twist kills the centre**: the scalar `z` acts on `∧²F⁶` by `z²`, which the twist by
`ν⁻¹ = z⁻²` cancels, so the action of the similitude group factors through `PGSp₆`. -/
theorem jordanRep_scalar (z : Rˣ) : jordanRep (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) = 1 := by
  ext x : 1
  simp only [jordanRep_apply, GeneralLinearGroup.coe_scalar, scalar_apply,
    ← smul_one_eq_diagonal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    transpose_smul, transpose_one, smul_smul, one_apply_eq_self]
  rw [← Units.val_mul, ← Units.val_mul, ← sq, inv_mul_cancel, Units.val_one, one_smul]

/-- The central pair `(z, z²)` is a similitude of `e`. -/
theorem mk_scalar_mem_pointsSubgroup (z : Rˣ) :
    (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) ∈
      ConstantFormSimilitude.pointsSubgroup R 6 jordanUnit R := by
  rw [← jordanRep_jordanUnit_eq_iff, jordanRep_scalar, one_apply_eq_self]

/-- **The kernel of the action on `∧²F⁶ ⊗ ν⁻¹` is the centre**: `(h, r)` acts trivially on
every alternating matrix exactly when `h` is a scalar `z` and `r = z²`. Together with
`TauCeti.PGSp6.jordanRep_jordanUnit_eq_iff`, the stabilizer of the unit acts on `∧²F⁶` through
its quotient by the central pairs `(z, z²)`, and faithfully on that quotient. -/
theorem forall_jordanRep_eq_self_iff {p : GL (Fin 6) R × Rˣ} :
    (∀ x : Matrix (Fin 6) (Fin 6) R, xᵀ = -x → (∀ i, x i i = 0) → jordanRep p x = x) ↔
      ∃ z : Rˣ, p = (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) := by
  refine ⟨fun hp ↦ ?_, fun ⟨z, hz⟩ x _ _ ↦ by rw [hz, jordanRep_scalar, one_apply_eq_self]⟩
  set h : Matrix (Fin 6) (Fin 6) R := (p.1 : Matrix (Fin 6) (Fin 6) R)
  set r : R := (p.2 : R)
  -- the action on `eᵢ ∧ eⱼ` multiplies the minors of `h` by `r⁻¹`
  have hm (i j k l : Fin 6) : h k i * h l j - h k j * h l i =
      r * (Matrix.single i j (1 : R) - Matrix.single j i 1 : Matrix (Fin 6) (Fin 6) R) k l := by
    have hx := hp (Matrix.single i j 1 - Matrix.single j i 1)
      (transpose_single_sub_single i j 1)
      fun a ↦ by by_cases ha : i = a <;> by_cases hb : j = a <;> simp [ha, hb]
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

end TauCeti.PGSp6
