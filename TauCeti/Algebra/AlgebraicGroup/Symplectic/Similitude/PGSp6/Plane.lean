/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.PGSp6.Siegel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Antidiagonal
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# The parabolic `P₂` of `PGSp₆` and its Levi subgroup `(GL₂ × GL₂) / {(z, z⁻¹)}`

The similitude group `GSp₆` of the symplectic form `e = x₁₆ + x₂₅ + x₃₄` acts on the Jordan model
`∧²F⁶ ⊗ ν⁻¹` of `PGSp₆` by `(h, r) • x = r⁻¹ (h x hᵀ)` (`TauCeti.PGSp6.jordanRep`), through its
quotient `PGSp₆` by the central pairs `(z, z²)`. This file sets up the maximal parabolic `P₂`,
the stabilizer of the standard isotropic plane `⟨e₁, e₂⟩`, and identifies its Levi subgroup `M₂`
modulo the central pairs with `(GL₂ × GL₂) / {(z, z⁻¹)}`, acting on the matrix module
`⟨e₁, e₂⟩ ∧ ⟨e₃, e₄⟩` (spanned by `x₁₃, x₁₄, x₂₃, x₂₄`) by `X ↦ α X βᵀ`, as Gan and Savin do.

* A similitude `(h, r)` stabilizing `⟨e₁, e₂⟩` also stabilizes its orthogonal `⟨e₁, …, e₄⟩`
  (`TauCeti.PGSp6.apply_eq_zero_of_mem_planeParabolic`). It acts on `⟨e₁, e₂⟩` by a matrix `α`
  and on `⟨e₁, …, e₄⟩ / ⟨e₁, e₂⟩ ≅ ⟨e₃, e₄⟩` by a matrix `γ` with `det γ = r`. The Levi
  coordinate `TauCeti.PGSp6.planeCoord : P₂ →* GL₂ × GL₂` is `(h, r) ↦ (α, β)` with `β = r⁻¹ γ`,
  so that `det β = r⁻¹` (`TauCeti.PGSp6.det_coe_planeCoord_snd`).
* The parabolic `P₂` acts on the line `⟨x₁₂⟩ = ∧²⟨e₁, e₂⟩` by `det α det β`
  (`TauCeti.PGSp6.jordanRep_siegelVector_zero`), and on the matrix module modulo `⟨x₁₂⟩` by
  `X ↦ α X βᵀ` (`TauCeti.PGSp6.exists_jordanRep_planeVector_eq_add`).
* The Levi subgroup `M₂` consists of the similitudes stabilizing both `⟨e₁, e₂⟩` and `⟨e₅, e₆⟩`.
  It maps the matrix module to itself, acting by `X ↦ α X βᵀ`
  (`TauCeti.PGSp6.jordanRep_planeVector`). The Levi coordinate is bijective on `M₂`, since the
  block diagonal similitude `(diag(α, β / det β, (det α det β)⁻¹ σ α σ), (det β)⁻¹)`, with
  `σ = diag(1, -1)`, has coordinate `(α, β)` (`TauCeti.PGSp6.planeLeviMulEquiv`). It carries the
  central pairs `(z, z²)` to the pairs `(z, z⁻¹)`, the kernel of the Kronecker product
  `(α, β) ↦ α ⊗ β`; hence `M₂ / {(z, z²)} ≅ (GL₂ × GL₂) / {(z, z⁻¹)}`
  (`TauCeti.PGSp6.planeLeviEquiv`).

## Main declarations

* `TauCeti.PGSp6.standardIsotropicPlane`, `TauCeti.PGSp6.oppositeIsotropicPlane`: the planes
  `⟨e₁, e₂⟩` and `⟨e₅, e₆⟩`.
* `TauCeti.PGSp6.planeParabolic`, `TauCeti.PGSp6.planeLevi`: the parabolic `P₂` and its Levi
  subgroup `M₂`, with the matrix forms `TauCeti.PGSp6.mem_planeParabolic_iff` and
  `TauCeti.PGSp6.mem_planeLevi_iff`.
* `TauCeti.PGSp6.planeCoord`, `TauCeti.PGSp6.planeLeviCoord`: the Levi coordinate on `P₂` and on
  `M₂`, with values in `GL₂ × GL₂`.
* `TauCeti.PGSp6.planeVector`: the matrix module `⟨e₁, e₂⟩ ∧ ⟨e₃, e₄⟩` inside `∧²F⁶`.
* `TauCeti.PGSp6.planeLeviMulEquiv`: the identification `M₂ ≃* GL₂ × GL₂`.
* `TauCeti.PGSp6.planeLeviEquiv`: the identification `M₂ / {(z, z²)} ≃* (GL₂ × GL₂) / {(z, z⁻¹)}`.

## Main results

* `TauCeti.PGSp6.jordanRep_planeVector`: the Levi subgroup acts on the matrix module by
  `X ↦ α X βᵀ`.
* `TauCeti.PGSp6.jordanRep_siegelVector_zero`: the parabolic acts on `x₁₂` by `det α det β`.
* `TauCeti.PGSp6.forall_jordanRep_planeVector_eq_iff`: the elements of `M₂` acting trivially on
  the matrix module are the central pairs `(z, z²)`; as a subgroup, this is
  `TauCeti.PGSp6.ker_kroneckerHom_comp_planeLeviCoord`.
* `TauCeti.PGSp6.coe_planeCoord_fst_mul_mul_transpose_submatrix`: the block `δ` of an element of
  `P₂` on `⟨e₅, e₆⟩` is determined by `α` and the multiplier.

## References

* W. T. Gan and G. Savin, *Howe duality and dichotomy for exceptional theta correspondences*,
  arXiv:2102.00372v1, §9 (the maximal parabolic `P₂` of `PGSp₆` and its Levi subgroup
  `M₂ ≅ (GL₂ × GL₂) / {(z, z⁻¹)}`, acting on the `2 × 2` matrices by `X ↦ α X βᵀ`).
-/

public section

namespace TauCeti.PGSp6

open Matrix

open scoped Pointwise

variable {R : Type*} [CommRing R]

/-! ### The standard isotropic planes and the parabolic `P₂` -/

variable (R) in
/-- **The standard isotropic plane** `⟨e₁, e₂⟩` of the symplectic form `e = x₁₆ + x₂₅ + x₃₄`: the
vectors of `F⁶` whose last four coordinates vanish. -/
def standardIsotropicPlane : Submodule R (Fin 6 → R) :=
  Submodule.pi {i | 2 ≤ (i : ℕ)} fun _ ↦ ⊥

variable (R) in
/-- **The opposite isotropic plane** `⟨e₅, e₆⟩`: the vectors of `F⁶` whose first four coordinates
vanish. -/
def oppositeIsotropicPlane : Submodule R (Fin 6 → R) :=
  Submodule.pi {i | (i : ℕ) < 4} fun _ ↦ ⊥

/-- Membership in the standard isotropic plane: the last four coordinates vanish. -/
theorem mem_standardIsotropicPlane_iff {v : Fin 6 → R} :
    v ∈ standardIsotropicPlane R ↔ ∀ i : Fin 6, 2 ≤ (i : ℕ) → v i = 0 := by
  simp [standardIsotropicPlane, Submodule.mem_pi]

/-- Membership in the opposite isotropic plane: the first four coordinates vanish. -/
theorem mem_oppositeIsotropicPlane_iff {v : Fin 6 → R} :
    v ∈ oppositeIsotropicPlane R ↔ ∀ i : Fin 6, (i : ℕ) < 4 → v i = 0 := by
  simp [oppositeIsotropicPlane, Submodule.mem_pi]

/-- The standard isotropic plane `⟨e₁, e₂⟩` lies in the standard Lagrangian `⟨e₁, e₂, e₃⟩`. -/
theorem standardIsotropicPlane_le_standardLagrangian :
    standardIsotropicPlane R ≤ standardLagrangian R := fun _ hv ↦
  mem_standardLagrangian_iff.mpr fun i ↦
    mem_standardIsotropicPlane_iff.mp hv (i.addNat 3) (by simp)

/-- The opposite isotropic plane `⟨e₅, e₆⟩` lies in the opposite Lagrangian `⟨e₄, e₅, e₆⟩`. -/
theorem oppositeIsotropicPlane_le_oppositeLagrangian :
    oppositeIsotropicPlane R ≤ oppositeLagrangian R := fun _ hv ↦
  mem_oppositeLagrangian_iff.mpr fun i ↦
    mem_oppositeIsotropicPlane_iff.mp hv (i.castAdd 3) (by simp; omega)

/-- **The standard isotropic plane is isotropic** for the symplectic form `e`, as it lies in the
standard Lagrangian. -/
theorem dotProduct_JAntidiag_mulVec_eq_zero_of_mem_standardIsotropicPlane {v w : Fin 6 → R}
    (hv : v ∈ standardIsotropicPlane R) (hw : w ∈ standardIsotropicPlane R) :
    v ⬝ᵥ (JAntidiag 3 R *ᵥ w) = 0 :=
  dotProduct_JAntidiag_mulVec_eq_zero_of_mem_standardLagrangian
    (standardIsotropicPlane_le_standardLagrangian hv)
    (standardIsotropicPlane_le_standardLagrangian hw)

/-- **The opposite isotropic plane is isotropic** for the symplectic form `e`, as it lies in the
opposite Lagrangian. -/
theorem dotProduct_JAntidiag_mulVec_eq_zero_of_mem_oppositeIsotropicPlane {v w : Fin 6 → R}
    (hv : v ∈ oppositeIsotropicPlane R) (hw : w ∈ oppositeIsotropicPlane R) :
    v ⬝ᵥ (JAntidiag 3 R *ᵥ w) = 0 :=
  dotProduct_JAntidiag_mulVec_eq_zero_of_mem_oppositeLagrangian
    (oppositeIsotropicPlane_le_oppositeLagrangian hv)
    (oppositeIsotropicPlane_le_oppositeLagrangian hw)

/-- An invertible matrix stabilizes the standard isotropic plane exactly when its first two columns
vanish below the second row. -/
theorem mem_stabilizer_standardIsotropicPlane_iff {g : GL (Fin 6) R} :
    g ∈ MulAction.stabilizer (GL (Fin 6) R) (standardIsotropicPlane R) ↔
      ∀ i : Fin 6, 2 ≤ (i : ℕ) → ∀ j : Fin 6, (j : ℕ) < 2 →
        (g : Matrix (Fin 6) (Fin 6) R) i j = 0 := by
  rw [standardIsotropicPlane]
  simpa using GeneralLinearGroup.mem_stabilizer_pi_iff (g := g) (s := {i | 2 ≤ (i : ℕ)}) (I := ⊥)

/-- An invertible matrix stabilizes the opposite isotropic plane exactly when its last two columns
vanish above the fifth row. -/
theorem mem_stabilizer_oppositeIsotropicPlane_iff {g : GL (Fin 6) R} :
    g ∈ MulAction.stabilizer (GL (Fin 6) R) (oppositeIsotropicPlane R) ↔
      ∀ i : Fin 6, (i : ℕ) < 4 → ∀ j : Fin 6, 4 ≤ (j : ℕ) →
        (g : Matrix (Fin 6) (Fin 6) R) i j = 0 := by
  rw [oppositeIsotropicPlane]
  simpa using GeneralLinearGroup.mem_stabilizer_pi_iff (g := g) (s := {i | (i : ℕ) < 4}) (I := ⊥)

variable (R) in
/-- **The parabolic** `P₂` of the similitude group `GSp₆` of `e`: the similitudes `(h, r)` whose
matrix `h` stabilizes the standard isotropic plane `⟨e₁, e₂⟩`. -/
def planeParabolic : Subgroup (GL (Fin 6) R × Rˣ) :=
  ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ⊓
    (MulAction.stabilizer (GL (Fin 6) R) (standardIsotropicPlane R)).comap (MonoidHom.fst _ _)

/-- Membership in the parabolic `P₂`: a similitude of `e` whose first two columns vanish below the
second row. -/
theorem mem_planeParabolic_iff {p : GL (Fin 6) R × Rˣ} :
    p ∈ planeParabolic R ↔ p ∈ ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ∧
      ∀ i : Fin 6, 2 ≤ (i : ℕ) → ∀ j : Fin 6, (j : ℕ) < 2 →
        (p.1 : Matrix (Fin 6) (Fin 6) R) i j = 0 := by
  rw [planeParabolic, Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.coe_fst,
    mem_stabilizer_standardIsotropicPlane_iff]

variable (R) in
/-- **The Levi subgroup** `M₂` of `P₂`: the similitudes of `e` stabilizing both the standard
isotropic plane `⟨e₁, e₂⟩` and the opposite isotropic plane `⟨e₅, e₆⟩`. -/
def planeLevi : Subgroup (GL (Fin 6) R × Rˣ) :=
  planeParabolic R ⊓
    (MulAction.stabilizer (GL (Fin 6) R) (oppositeIsotropicPlane R)).comap (MonoidHom.fst _ _)

/-- Membership in the Levi subgroup `M₂`: a similitude of `e` whose first two columns vanish below
the second row and whose last two columns vanish above the fifth row. -/
theorem mem_planeLevi_iff {p : GL (Fin 6) R × Rˣ} :
    p ∈ planeLevi R ↔ p ∈ ConstantFormSimilitude.pointsSubgroup R 6 (JAntidiag 3 R) R ∧
      (∀ i : Fin 6, 2 ≤ (i : ℕ) → ∀ j : Fin 6, (j : ℕ) < 2 →
        (p.1 : Matrix (Fin 6) (Fin 6) R) i j = 0) ∧
      ∀ i : Fin 6, (i : ℕ) < 4 → ∀ j : Fin 6, 4 ≤ (j : ℕ) →
        (p.1 : Matrix (Fin 6) (Fin 6) R) i j = 0 := by
  rw [planeLevi, Subgroup.mem_inf, mem_planeParabolic_iff, Subgroup.mem_comap,
    MonoidHom.coe_fst, mem_stabilizer_oppositeIsotropicPlane_iff, and_assoc]

/-- The Levi subgroup `M₂` lies in the parabolic `P₂`. -/
theorem planeLevi_le_planeParabolic : planeLevi R ≤ planeParabolic R :=
  inf_le_left

/-! ### Rows of the elements of `P₂` and `M₂` -/

/-- **The parabolic `P₂` stabilizes `⟨e₁, …, e₄⟩`**, the orthogonal of `⟨e₁, e₂⟩` for `e`: the
last two rows of an element of `P₂` vanish before the fifth column. -/
theorem apply_eq_zero_of_mem_planeParabolic {p : GL (Fin 6) R × Rˣ} (hp : p ∈ planeParabolic R)
    {i j : Fin 6} (hi : 4 ≤ (i : ℕ)) (hj : (j : ℕ) < 4) :
    (p.1 : Matrix (Fin 6) (Fin 6) R) i j = 0 := by
  have hinv := (mem_planeParabolic_iff.mp (inv_mem hp)).2
  refine (ConstantFormSimilitude.apply_eq_zero_iff_inv_apply_rev_eq_zero (m := 3)
    (mem_planeParabolic_iff.mp hp).1).mpr (hinv _ ?_ _ ?_) <;> simp only [Fin.val_rev] <;> omega

/-- **The Levi subgroup `M₂` stabilizes `⟨e₃, …, e₆⟩`**, the orthogonal of `⟨e₅, e₆⟩` for `e`: the
first two rows of an element of `M₂` vanish after the second column. -/
theorem apply_eq_zero_of_mem_planeLevi {p : GL (Fin 6) R × Rˣ} (hp : p ∈ planeLevi R)
    {i j : Fin 6} (hi : (i : ℕ) < 2) (hj : 2 ≤ (j : ℕ)) :
    (p.1 : Matrix (Fin 6) (Fin 6) R) i j = 0 := by
  have hinv := (mem_planeLevi_iff.mp (inv_mem hp)).2.2
  refine (ConstantFormSimilitude.apply_eq_zero_iff_inv_apply_rev_eq_zero (m := 3)
    (mem_planeLevi_iff.mp hp).1).mpr (hinv _ ?_ _ ?_) <;> simp only [Fin.val_rev] <;> omega

/-! ### The Levi coordinate -/

/-- The block `α` of an element of `P₂` on `⟨e₁, e₂⟩`, as a monoid homomorphism. -/
private def planeTopHom : planeParabolic R →* Matrix (Fin 2) (Fin 2) R where
  toFun p := (p.val.1 : Matrix (Fin 6) (Fin 6) R).submatrix ![0, 1] ![0, 1]
  map_one' := by
    ext a b
    simp only [OneMemClass.coe_one, Prod.fst_one, Units.val_one, submatrix_apply,
      Matrix.one_apply]
    fin_cases a <;> fin_cases b <;> simp
  map_mul' p q := by
    have hq := (mem_planeParabolic_iff.mp q.property).2
    ext a b
    simp only [Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, submatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_succ, hq]

/-- The block `γ` of an element of `P₂` on `⟨e₁, …, e₄⟩ / ⟨e₁, e₂⟩ ≅ ⟨e₃, e₄⟩`, twisted by the
inverse multiplier, as a monoid homomorphism. -/
private def planeMidHom : planeParabolic R →* Matrix (Fin 2) (Fin 2) R where
  toFun p := ((p.val.2⁻¹ : Rˣ) : R) • (p.val.1 : Matrix (Fin 6) (Fin 6) R).submatrix ![2, 3] ![2, 3]
  map_one' := by
    ext a b
    simp only [OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, inv_one, Units.val_one, one_smul,
      submatrix_apply, Matrix.one_apply]
    fin_cases a <;> fin_cases b <;> simp
  map_mul' p q := by
    have hp := (mem_planeParabolic_iff.mp p.property).2
    have hq (i j : Fin 6) (hi : 4 ≤ (i : ℕ)) (hj : (j : ℕ) < 4) :=
      apply_eq_zero_of_mem_planeParabolic q.property hi hj
    ext a b
    simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_inv,
      Matrix.smul_apply, submatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_succ, hp, hq] <;> ring

variable (R) in
/-- **The Levi coordinate of the parabolic `P₂`**: the element `(h, r)` of `P₂`, acting on
`⟨e₁, e₂⟩` by the matrix `α` and on `⟨e₁, …, e₄⟩ / ⟨e₁, e₂⟩ ≅ ⟨e₃, e₄⟩` by the matrix `γ`, goes
to the pair `(α, β)` with `β = r⁻¹ γ`. In these coordinates the Levi subgroup acts on the matrix
module `⟨e₁, e₂⟩ ∧ ⟨e₃, e₄⟩` of the Jordan model by `X ↦ α X βᵀ`
(`TauCeti.PGSp6.jordanRep_planeVector`). -/
def planeCoord : planeParabolic R →* GL (Fin 2) R × GL (Fin 2) R :=
  (MonoidHom.toHomUnits planeTopHom).prod (MonoidHom.toHomUnits planeMidHom)

/-- The first Levi coordinate of an element of `P₂` is its block `α` on `⟨e₁, e₂⟩`. -/
@[simp]
theorem coe_planeCoord_fst (p : planeParabolic R) :
    ((planeCoord R p).1 : Matrix (Fin 2) (Fin 2) R) =
      (p.val.1 : Matrix (Fin 6) (Fin 6) R).submatrix ![0, 1] ![0, 1] :=
  (rfl)

/-- The second Levi coordinate of an element `(h, r)` of `P₂` is `r⁻¹ γ`, for the block `γ` of `h`
on `⟨e₃, e₄⟩`. -/
@[simp]
theorem coe_planeCoord_snd (p : planeParabolic R) :
    ((planeCoord R p).2 : Matrix (Fin 2) (Fin 2) R) =
      ((p.val.2⁻¹ : Rˣ) : R) • (p.val.1 : Matrix (Fin 6) (Fin 6) R).submatrix ![2, 3] ![2, 3] :=
  (rfl)

/-- The entries of the first Levi coordinate of an element of `P₂`. -/
theorem planeCoord_fst_apply (p : planeParabolic R) (i j : Fin 2) :
    ((planeCoord R p).1 : Matrix (Fin 2) (Fin 2) R) i j =
      (p.val.1 : Matrix (Fin 6) (Fin 6) R) (![0, 1] i) (![0, 1] j) :=
  (rfl)

/-- The entries of the second Levi coordinate of an element of `P₂`. -/
theorem planeCoord_snd_apply (p : planeParabolic R) (i j : Fin 2) :
    ((planeCoord R p).2 : Matrix (Fin 2) (Fin 2) R) i j =
      ((p.val.2⁻¹ : Rˣ) : R) * (p.val.1 : Matrix (Fin 6) (Fin 6) R) (![2, 3] i) (![2, 3] j) :=
  (rfl)

/-- The block `γ` of an element `(h, r)` of `P₂` on `⟨e₃, e₄⟩` is a similitude of the hyperbolic
plane `⟨e₃, e₄⟩` with multiplier `r`, that is, `det γ = r`. -/
private theorem det_submatrix_two_three (p : planeParabolic R) :
    ((p.val.1 : Matrix (Fin 6) (Fin 6) R).submatrix ![2, 3] ![2, 3]).det = p.val.2 := by
  obtain ⟨hsim, hcol⟩ := mem_planeParabolic_iff.mp p.property
  have H := congrFun (congrFun (mem_pointsSubgroup_JAntidiag_three_iff.mp hsim) 2) 3
  rw [← jordanDiagonal_one_one_one] at H
  simp [jordanDiagonal_def, Matrix.mul_apply, Fin.sum_univ_succ, hcol] at H
  rw [det_fin_two]
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination H

/-- **The multiplier of the Levi coordinate**: the second coordinate `β = r⁻¹ γ` of an element
`(h, r)` of `P₂` has determinant `r⁻¹`. -/
theorem det_coe_planeCoord_snd (p : planeParabolic R) :
    ((planeCoord R p).2 : Matrix (Fin 2) (Fin 2) R).det = ((p.val.2⁻¹ : Rˣ) : R) := by
  rw [coe_planeCoord_snd, det_smul, det_submatrix_two_three, Fintype.card_fin, pow_two,
    mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- **The block `δ` of an element of `P₂` on `⟨e₅, e₆⟩`** is determined by its first Levi
coordinate `α` and its multiplier `r`: the form `e` pairs `⟨e₁, e₂⟩` with `⟨e₅, e₆⟩` by the matrix
`w = !![0, 1; 1, 0]`, and the similitude condition there reads `α w δᵀ = r w`. -/
theorem coe_planeCoord_fst_mul_mul_transpose_submatrix (p : planeParabolic R) :
    ((planeCoord R p).1 : Matrix (Fin 2) (Fin 2) R) * !![0, 1; 1, 0] *
        ((p.val.1 : Matrix (Fin 6) (Fin 6) R).submatrix ![4, 5] ![4, 5])ᵀ =
      (p.val.2 : R) • !![0, 1; 1, 0] := by
  obtain ⟨hsim, hcol⟩ := mem_planeParabolic_iff.mp p.property
  have hrow (i j : Fin 6) (hi : 4 ≤ (i : ℕ)) (hj : (j : ℕ) < 4) :=
    apply_eq_zero_of_mem_planeParabolic p.property hi hj
  have H := mem_pointsSubgroup_JAntidiag_three_iff.mp hsim
  rw [← jordanDiagonal_one_one_one] at H
  ext a b
  have E := congrFun (congrFun H (![0, 1] a)) (![4, 5] b)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, submatrix_apply,
    planeCoord_fst_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;>
    simp (disch := decide) [jordanDiagonal_def, Matrix.mul_apply, Fin.sum_univ_succ, hcol,
      hrow] at E ⊢ <;>
    linear_combination E

/-! ### The matrix module `⟨e₁, e₂⟩ ∧ ⟨e₃, e₄⟩` -/

variable (R) in
/-- **The matrix module** `⟨e₁, e₂⟩ ∧ ⟨e₃, e₄⟩` inside `∧²F⁶`: the `2 × 2` matrix `X` goes to
`∑ᵢⱼ Xᵢⱼ x_{i, j + 2}` (indices from `1`), the alternating `6 × 6` matrix with the block `X` in the
rows `e₁, e₂` and the columns `e₃, e₄`, and `-Xᵀ` in the transposed position. Its image is spanned
by `x₁₃, x₁₄, x₂₃, x₂₄`. -/
def planeVector : Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (Fin 6) (Fin 6) R where
  toFun X :=
    !![0, 0, X 0 0, X 0 1, 0, 0;
       0, 0, X 1 0, X 1 1, 0, 0;
       -X 0 0, -X 1 0, 0, 0, 0, 0;
       -X 0 1, -X 1 1, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0]
  map_add' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' c X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The vector of a `2 × 2` matrix in the matrix module, written out. -/
theorem planeVector_apply (X : Matrix (Fin 2) (Fin 2) R) :
    planeVector R X =
      !![0, 0, X 0 0, X 0 1, 0, 0;
         0, 0, X 1 0, X 1 1, 0, 0;
         -X 0 0, -X 1 0, 0, 0, 0, 0;
         -X 0 1, -X 1 1, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0] :=
  (rfl)

/-- The matrix module lies in the Jordan model. -/
theorem planeVector_mem_jordanSubrep (X : Matrix (Fin 2) (Fin 2) R) :
    planeVector R X ∈ jordanSubrep := by
  refine mem_jordanSubrep_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [planeVector_apply]
  · fin_cases i <;> simp [planeVector_apply]

/-- The embedding of the matrix module into `∧²F⁶` is injective. -/
theorem planeVector_injective : Function.Injective (planeVector R) := by
  intro X Y h
  ext i j
  have hij := congrFun (congrFun h (![0, 1] i)) (![2, 3] j)
  fin_cases i <;> fin_cases j <;> simpa [planeVector_apply] using hij

/-- The matrix module is spanned by the vectors `x_{i, j + 2}`. -/
private theorem planeVector_eq_sum (X : Matrix (Fin 2) (Fin 2) R) :
    planeVector R X = ∑ i, ∑ j, X i j •
      (single (![0, 1] i) (![2, 3] j) 1 - single (![2, 3] j) (![0, 1] i) 1 :
        Matrix (Fin 6) (Fin 6) R) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [planeVector_apply, Fin.sum_univ_two, Matrix.sum_apply, single_apply]

/-- The entries of `h X hᵀ` on the matrix module: `(h X hᵀ)_{ab} = ∑ᵢⱼ Xᵢⱼ (h_{a i} h_{b j'} -
h_{a j'} h_{b i})`, where `i` runs over the indices of `e₁, e₂` and `j'` over those of `e₃, e₄`. -/
private theorem mul_planeVector_mul_transpose_apply (h : Matrix (Fin 6) (Fin 6) R)
    (X : Matrix (Fin 2) (Fin 2) R) (a b : Fin 6) :
    (h * planeVector R X * hᵀ) a b = ∑ i, ∑ j, X i j *
      (h a (![0, 1] i) * h b (![2, 3] j) - h a (![2, 3] j) * h b (![0, 1] i)) := by
  simp only [planeVector_eq_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    mul_single_sub_single_mul_transpose_apply]

/-- The coefficient of `x₁₂` in the image of `X` under an element `(h, r)` of `P₂`: the
coefficient `r⁻¹ ∑ᵢⱼ Xᵢⱼ (h₁ᵢ h₂ⱼ' - h₁ⱼ' h₂ᵢ)` of `x₁₂` in `r⁻¹ ∑ᵢⱼ Xᵢⱼ (h eᵢ) ∧ (h eⱼ')`, where
`i` runs over the indices of `e₁, e₂` and `j'` over those of `e₃, e₄`. -/
private def planeCoeff (h : Matrix (Fin 6) (Fin 6) R) (r : R) (X : Matrix (Fin 2) (Fin 2) R) : R :=
  r * ∑ i, ∑ j, X i j * (h 0 (![0, 1] i) * h 1 (![2, 3] j) - h 0 (![2, 3] j) * h 1 (![0, 1] i))

/-- The action of an element `(h, r)` of `P₂` on the matrix module, with the coefficient of `x₁₂`
written out. -/
private theorem jordanRep_planeVector_eq_add (p : planeParabolic R)
    (X : Matrix (Fin 2) (Fin 2) R) :
    jordanRep p.val (planeVector R X) =
      planeVector R ((planeCoord R p).1 * X * ((planeCoord R p).2 : Matrix (Fin 2) (Fin 2) R)ᵀ) +
        planeCoeff (p.val.1 : Matrix (Fin 6) (Fin 6) R) ((p.val.2⁻¹ : Rˣ) : R) X •
          siegelVector R 0 := by
  have hcol := (mem_planeParabolic_iff.mp p.property).2
  have hrow (i j : Fin 6) (hi : 4 ≤ (i : ℕ)) (hj : (j : ℕ) < 4) :=
    apply_eq_zero_of_mem_planeParabolic p.property hi hj
  ext a b
  rw [jordanRep_apply, Matrix.smul_apply, mul_planeVector_mul_transpose_apply]
  fin_cases a <;> fin_cases b <;>
    simp (disch := decide) [-coe_planeCoord_fst, -coe_planeCoord_snd, planeCoord_fst_apply,
      planeCoord_snd_apply, planeVector_apply, planeCoeff, siegelVector_def,
      Matrix.mul_apply, Fin.sum_univ_two, hcol, hrow] <;>
    ring

/-- **The parabolic `P₂` acts on the matrix module modulo `x₁₂`** through its Levi coordinate
`(α, β)`: an element `p` of `P₂` maps `⟨e₁, e₂⟩ ∧ ⟨e₃, e₄⟩` into `⟨x₁₂⟩ ⊕ ⟨e₁, e₂⟩ ∧ ⟨e₃, e₄⟩`, and
acts on the quotient by `⟨x₁₂⟩` by `X ↦ α X βᵀ`. -/
theorem exists_jordanRep_planeVector_eq_add (p : planeParabolic R)
    (X : Matrix (Fin 2) (Fin 2) R) :
    ∃ c : R, jordanRep p.val (planeVector R X) =
      planeVector R ((planeCoord R p).1 * X * ((planeCoord R p).2 : Matrix (Fin 2) (Fin 2) R)ᵀ) +
        c • siegelVector R 0 :=
  ⟨_, jordanRep_planeVector_eq_add p X⟩

/-- **The parabolic `P₂` acts on `x₁₂` by `det α det β`**: the line `∧²⟨e₁, e₂⟩` is stable under
`P₂`, which acts on it by the product of the determinants of its Levi coordinates. -/
theorem jordanRep_siegelVector_zero (p : planeParabolic R) :
    jordanRep p.val (siegelVector R 0) =
      (((planeCoord R p).1 : Matrix (Fin 2) (Fin 2) R).det *
        ((planeCoord R p).2 : Matrix (Fin 2) (Fin 2) R).det) • siegelVector R 0 := by
  have hcol := (mem_planeParabolic_iff.mp p.property).2
  rw [det_coe_planeCoord_snd, coe_planeCoord_fst, det_fin_two]
  ext a b
  rw [jordanRep_apply, Matrix.smul_apply, siegelVector_def, exteriorSquarePairFinThree_zero,
    mul_single_sub_single_mul_transpose_apply]
  fin_cases a <;> fin_cases b <;> simp [hcol] <;> ring

/-! ### The Levi subgroup -/

variable (R) in
/-- **The Levi coordinate** `M₂ → GL₂ × GL₂`: the restriction of `TauCeti.PGSp6.planeCoord` to the
Levi subgroup. It is bijective (`TauCeti.PGSp6.planeLeviMulEquiv`), and it carries the central
pairs `(z, z²)` to the pairs `(z, z⁻¹)` (`TauCeti.PGSp6.ker_kroneckerHom_comp_planeLeviCoord`), so
it identifies the image `M₂ / {(z, z²)}` of `M₂` in `PGSp₆` with `(GL₂ × GL₂) / {(z, z⁻¹)}`
(`TauCeti.PGSp6.planeLeviEquiv`). -/
def planeLeviCoord : planeLevi R →* GL (Fin 2) R × GL (Fin 2) R :=
  (planeCoord R).comp (Subgroup.inclusion planeLevi_le_planeParabolic)

/-- The Levi coordinate of an element of `M₂` is its Levi coordinate as an element of `P₂`. -/
@[simp]
theorem planeLeviCoord_apply (p : planeLevi R) :
    planeLeviCoord R p = planeCoord R (Subgroup.inclusion planeLevi_le_planeParabolic p) :=
  (rfl)

/-- **The Levi subgroup acts on the matrix module by `X ↦ α X βᵀ`**: an element `p` of `M₂` with
Levi coordinate `(α, β)` maps `⟨e₁, e₂⟩ ∧ ⟨e₃, e₄⟩` to itself in the Jordan model, sending the
vector of the `2 × 2` matrix `X` to that of `α X βᵀ`. -/
theorem jordanRep_planeVector (p : planeLevi R) (X : Matrix (Fin 2) (Fin 2) R) :
    jordanRep p.val (planeVector R X) =
      planeVector R
        ((planeLeviCoord R p).1 * X * ((planeLeviCoord R p).2 : Matrix (Fin 2) (Fin 2) R)ᵀ) := by
  have hrow (i j : Fin 6) (hi : (i : ℕ) < 2) (hj : 2 ≤ (j : ℕ)) :=
    apply_eq_zero_of_mem_planeLevi p.property hi hj
  have h := jordanRep_planeVector_eq_add (Subgroup.inclusion planeLevi_le_planeParabolic p) X
  have hc : planeCoeff (p.val.1 : Matrix (Fin 6) (Fin 6) R) ((p.val.2⁻¹ : Rˣ) : R) X = 0 := by
    simp (disch := decide) [planeCoeff, Fin.sum_univ_two, hrow]
  rw [Subgroup.coe_inclusion, hc, zero_smul, add_zero] at h
  rw [h, planeLeviCoord_apply]

/-- An element of the Levi subgroup with trivial Levi coordinate is the identity. -/
theorem planeLeviCoord_injective : Function.Injective (planeLeviCoord R) := by
  refine (injective_iff_map_eq_one _).mpr fun p hp ↦ ?_
  set q : planeParabolic R := Subgroup.inclusion planeLevi_le_planeParabolic p
  have hq : planeCoord R q = 1 := hp
  obtain ⟨-, hcol, hcol'⟩ := mem_planeLevi_iff.mp p.property
  have hrow (i j : Fin 6) (hi : 4 ≤ (i : ℕ)) (hj : (j : ℕ) < 4) :=
    apply_eq_zero_of_mem_planeParabolic (planeLevi_le_planeParabolic p.property) hi hj
  have hrow' (i j : Fin 6) (hi : (i : ℕ) < 2) (hj : 2 ≤ (j : ℕ)) :=
    apply_eq_zero_of_mem_planeLevi p.property hi hj
  -- the multiplier is `1`, since `det β = r⁻¹` and `β = 1`
  have hr : p.val.2 = 1 := by
    have h := det_coe_planeCoord_snd q
    rw [hq, Prod.snd_one, Units.val_one, det_one, eq_comm, Units.val_eq_one, inv_eq_one] at h
    exact h
  -- the blocks `α` and `γ = r β` are `1`
  have hα (i j : Fin 2) : (p.val.1 : Matrix (Fin 6) (Fin 6) R) (![0, 1] i) (![0, 1] j) =
      if i = j then 1 else 0 := by
    have h := congrArg (fun u ↦ ((u.1 : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j) hq
    simpa only [planeCoord_fst_apply, Prod.fst_one, Units.val_one, Matrix.one_apply,
      Subgroup.coe_inclusion, q] using h
  have hγ (i j : Fin 2) : (p.val.1 : Matrix (Fin 6) (Fin 6) R) (![2, 3] i) (![2, 3] j) =
      if i = j then 1 else 0 := by
    have h := congrArg (fun u ↦ ((u.2 : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j) hq
    simpa only [planeCoord_snd_apply, Prod.snd_one, Units.val_one, Matrix.one_apply,
      Subgroup.coe_inclusion, q, hr, inv_one, one_mul] using h
  have h00 := hα 0 0
  have h01 := hα 0 1
  have h10 := hα 1 0
  have h11 := hα 1 1
  have h22 := hγ 0 0
  have h23 := hγ 0 1
  have h32 := hγ 1 0
  have h33 := hγ 1 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false, zero_ne_one,
    one_ne_zero] at h00 h01 h10 h11 h22 h23 h32 h33
  -- the block `δ` on `⟨e₅, e₆⟩` is then `1`, since `α w δᵀ = r w`
  have hδ := coe_planeCoord_fst_mul_mul_transpose_submatrix q
  rw [hq, Prod.fst_one, Units.val_one, Matrix.one_mul] at hδ
  have E (a b : Fin 2) := congrFun (congrFun hδ a) b
  simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, submatrix_apply] at E
  have h44 := E 1 0
  have h45 := E 0 0
  have h54 := E 1 1
  have h55 := E 0 1
  simp [q, hr] at h44 h45 h54 h55
  refine Subtype.ext (Prod.ext (Units.ext ?_) hr)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [hcol, hcol', hrow, hrow', h00, h01, h10, h11, h22, h23, h32, h33, h44,
      h45, h54, h55]

/-- The reindexing of `F⁶` as `⟨e₁, e₂⟩ ⊕ (⟨e₃, e₄⟩ ⊕ ⟨e₅, e₆⟩)`. -/
private def blockIndexEquiv : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 6 where
  toFun := Sum.elim ![0, 1] (Sum.elim ![2, 3] ![4, 5])
  invFun := ![.inl 0, .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inr 0), .inr (.inr 1)]
  left_inv := by decide
  right_inv := by decide

/-- A section of the Levi coordinate: `(α, β)` goes to the block diagonal similitude
`(diag(α, β / det β, (det α det β)⁻¹ σ α σ), (det β)⁻¹)`, with `σ = diag(1, -1)`. -/
private def planeLeviSection (q : GL (Fin 2) R × GL (Fin 2) R) : GL (Fin 6) R × Rˣ :=
  (blockIndexEquiv.reindexGL R (fromBlocksGL (q.1, fromBlocksGL
      (GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det q.2)⁻¹ * q.2,
        GeneralLinearGroup.scalar (Fin 2)
            (GeneralLinearGroup.det q.1 * GeneralLinearGroup.det q.2)⁻¹ *
          (GeneralLinearGroup.diagonal ![1, -1] * q.1 * GeneralLinearGroup.diagonal ![1, -1])))),
    (GeneralLinearGroup.det q.2)⁻¹)

/-- The section of the Levi coordinate, written out. -/
private theorem coe_planeLeviSection_fst (q : GL (Fin 2) R × GL (Fin 2) R) :
    ((planeLeviSection q).1 : Matrix (Fin 6) (Fin 6) R) =
      !![q.1 0 0, q.1 0 1, 0, 0, 0, 0;
         q.1 1 0, q.1 1 1, 0, 0, 0, 0;
         0, 0, (GeneralLinearGroup.det q.2)⁻¹ * q.2 0 0, (GeneralLinearGroup.det q.2)⁻¹ * q.2 0 1,
           0, 0;
         0, 0, (GeneralLinearGroup.det q.2)⁻¹ * q.2 1 0, (GeneralLinearGroup.det q.2)⁻¹ * q.2 1 1,
           0, 0;
         0, 0, 0, 0, (GeneralLinearGroup.det q.1 * GeneralLinearGroup.det q.2)⁻¹ * q.1 0 0,
           -((GeneralLinearGroup.det q.1 * GeneralLinearGroup.det q.2)⁻¹ * q.1 0 1);
         0, 0, 0, 0, -((GeneralLinearGroup.det q.1 * GeneralLinearGroup.det q.2)⁻¹ * q.1 1 0),
           (GeneralLinearGroup.det q.1 * GeneralLinearGroup.det q.2)⁻¹ * q.1 1 1] := by
  ext i j
  rw [planeLeviSection, Equiv.coe_reindexGL, submatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [-map_inv, blockIndexEquiv, coe_fromBlocksGL, Matrix.mul_apply, diagonal_apply]

/-- The multiplier of the section of the Levi coordinate. -/
private theorem planeLeviSection_snd (q : GL (Fin 2) R × GL (Fin 2) R) :
    (planeLeviSection q).2 = (GeneralLinearGroup.det q.2)⁻¹ :=
  (rfl)

/-- The section of the Levi coordinate takes values in the Levi subgroup. -/
private theorem planeLeviSection_mem (q : GL (Fin 2) R × GL (Fin 2) R) :
    planeLeviSection q ∈ planeLevi R := by
  have hu : (((GeneralLinearGroup.det q.2)⁻¹ : Rˣ) : R) *
      (q.2 0 0 * q.2 1 1 - q.2 0 1 * q.2 1 0) = 1 := by
    rw [← det_fin_two, ← GeneralLinearGroup.val_det_apply, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  have hc : (((GeneralLinearGroup.det q.1 * GeneralLinearGroup.det q.2)⁻¹ : Rˣ) : R) *
      ((q.1 0 0 * q.1 1 1 - q.1 0 1 * q.1 1 0) * (q.2 0 0 * q.2 1 1 - q.2 0 1 * q.2 1 0)) = 1 := by
    rw [← det_fin_two, ← det_fin_two, ← GeneralLinearGroup.val_det_apply,
      ← GeneralLinearGroup.val_det_apply, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  refine mem_planeLevi_iff.mpr ⟨?_, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
  · rw [mem_pointsSubgroup_JAntidiag_three_iff, coe_planeLeviSection_fst, planeLeviSection_snd,
      ← jordanDiagonal_one_one_one]
    generalize (((GeneralLinearGroup.det q.2)⁻¹ : Rˣ) : R) = u at hu ⊢
    generalize (((GeneralLinearGroup.det q.1 * GeneralLinearGroup.det q.2)⁻¹ : Rˣ) : R) = c at hc ⊢
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [jordanDiagonal_def, Matrix.mul_apply, Fin.sum_univ_succ] <;> grind
  · rw [coe_planeLeviSection_fst]
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
  · rw [coe_planeLeviSection_fst]
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢

/-- The section of the Levi coordinate is a right inverse. -/
private theorem planeLeviCoord_planeLeviSection (q : GL (Fin 2) R × GL (Fin 2) R) :
    planeLeviCoord R ⟨planeLeviSection q, planeLeviSection_mem q⟩ = q := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;> ext i j
  · simp only [planeLeviCoord_apply, planeCoord_fst_apply, Subgroup.coe_inclusion,
      coe_planeLeviSection_fst]
    fin_cases i <;> fin_cases j <;> simp
  · simp only [planeLeviCoord_apply, planeCoord_snd_apply, Subgroup.coe_inclusion,
      coe_planeLeviSection_fst, planeLeviSection_snd, inv_inv]
    have hdet : IsUnit (q.2 : Matrix (Fin 2) (Fin 2) R).det := q.2.isUnit.map detMonoidHom
    fin_cases i <;> fin_cases j <;> simp [-map_inv, ← mul_assoc, Ring.mul_inverse_cancel _ hdet]

/-- **The Levi coordinate is surjective**: every pair `(α, β)` is the Levi coordinate of an
element of `M₂`, the block diagonal similitude `diag(α, β / det β, (det α det β)⁻¹ σ α σ)` with
multiplier `(det β)⁻¹`, where `σ = diag(1, -1)`. -/
theorem planeLeviCoord_surjective : Function.Surjective (planeLeviCoord R) :=
  fun q ↦ ⟨⟨planeLeviSection q, planeLeviSection_mem q⟩, planeLeviCoord_planeLeviSection q⟩

variable (R) in
/-- **The Levi subgroup `M₂` of `GSp₆` is `GL₂ × GL₂`**, through the Levi coordinate
`(h, r) ↦ (α, r⁻¹ γ)` of `TauCeti.PGSp6.planeLeviCoord`. -/
noncomputable def planeLeviMulEquiv : planeLevi R ≃* GL (Fin 2) R × GL (Fin 2) R :=
  MulEquiv.ofBijective (planeLeviCoord R) ⟨planeLeviCoord_injective, planeLeviCoord_surjective⟩

/-- The identification `M₂ ≃* GL₂ × GL₂` is the Levi coordinate. -/
@[simp]
theorem planeLeviMulEquiv_apply (p : planeLevi R) : planeLeviMulEquiv R p = planeLeviCoord R p :=
  (rfl)

/-! ### The central pairs and `(GL₂ × GL₂) / {(z, z⁻¹)}` -/

/-- The central pair `(z, z²)` lies in the Levi subgroup `M₂`. -/
theorem mk_scalar_mem_planeLevi (z : Rˣ) :
    (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) ∈ planeLevi R := by
  refine mem_planeLevi_iff.mpr ⟨mk_scalar_mem_pointsSubgroup z, fun i hi j hj ↦ ?_,
    fun i hi j hj ↦ ?_⟩ <;>
    simp [GeneralLinearGroup.coe_scalar, diagonal_apply, Fin.ext_iff] <;> omega

/-- **The Levi coordinate of a central pair**: `(z, z²)` has Levi coordinate `(z, z⁻¹)`. -/
theorem planeLeviCoord_scalar (z : Rˣ) :
    planeLeviCoord R ⟨_, mk_scalar_mem_planeLevi z⟩ =
      (GeneralLinearGroup.scalar (Fin 2) z, GeneralLinearGroup.scalar (Fin 2) z⁻¹) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;> ext i j
  · simp only [planeLeviCoord_apply, planeCoord_fst_apply, Subgroup.coe_inclusion]
    fin_cases i <;> fin_cases j <;> simp
  · simp only [planeLeviCoord_apply, planeCoord_snd_apply, Subgroup.coe_inclusion]
    fin_cases i <;> fin_cases j <;> simp [-map_inv, ← Units.val_mul, sq]

/-- **The central pairs are the elements of `M₂` with Levi coordinate in `{(z, z⁻¹)}`**: the Levi
coordinate `(α, β)` of an element of `M₂` has `α ⊗ β = 1` exactly when the element is a central
pair `(z, z²)`. -/
theorem kroneckerHom_planeLeviCoord_eq_one_iff {p : planeLevi R} :
    GeneralLinearGroup.kroneckerHom (planeLeviCoord R p) = 1 ↔
      ∃ z : Rˣ, p.val = (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) := by
  rw [GeneralLinearGroup.kroneckerHom_eq_one_iff]
  refine exists_congr fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rw [← planeLeviCoord_scalar] at hz
    exact congrArg Subtype.val (planeLeviCoord_injective hz)
  · obtain rfl : p = ⟨_, mk_scalar_mem_planeLevi z⟩ := Subtype.ext hz
    exact planeLeviCoord_scalar z

/-- **The elements of `M₂` acting trivially on the matrix module** `⟨e₁, e₂⟩ ∧ ⟨e₃, e₄⟩` of the
Jordan model are the central pairs `(z, z²)`. -/
theorem forall_jordanRep_planeVector_eq_iff {p : planeLevi R} :
    (∀ X, jordanRep p.val (planeVector R X) = planeVector R X) ↔
      ∃ z : Rˣ, p.val = (GeneralLinearGroup.scalar (Fin 6) z, z ^ 2) := by
  simp only [jordanRep_planeVector, planeVector_injective.eq_iff]
  rw [← GeneralLinearGroup.kroneckerHom_eq_one_iff_forall, kroneckerHom_planeLeviCoord_eq_one_iff]

/-- **The kernel of the Levi coordinate modulo `{(z, z⁻¹)}`**: the elements of `M₂` whose Levi
coordinate `(α, β)` has `α ⊗ β = 1`, that is, which act trivially on the matrix module
(`TauCeti.PGSp6.forall_jordanRep_planeVector_eq_iff`), form the subgroup of central pairs
`(z, z²)`. -/
theorem ker_kroneckerHom_comp_planeLeviCoord :
    (GeneralLinearGroup.kroneckerHom.comp (planeLeviCoord R)).ker =
      ((GeneralLinearGroup.scalar (Fin 6)).prod (powMonoidHom 2)).range.subgroupOf
        (planeLevi R) := by
  ext p
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, kroneckerHom_planeLeviCoord_eq_one_iff,
    Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  exact exists_congr fun z ↦ eq_comm

variable (R) in
/-- **The Levi subgroup modulo the central pairs is `(GL₂ × GL₂) / {(z, z⁻¹)}`**: the Levi
coordinate identifies `M₂ / {(z, z²)}`, the image of the Levi subgroup in `PGSp₆`
(`TauCeti.PGSp6.ker_kroneckerHom_comp_planeLeviCoord`), with the quotient of `GL₂ × GL₂` by the
pairs `(z, z⁻¹)` (`Matrix.GeneralLinearGroup.ker_kroneckerHom`), acting faithfully on the matrix
module by `X ↦ α X βᵀ` (`TauCeti.PGSp6.jordanRep_planeVector`). -/
noncomputable def planeLeviEquiv :
    planeLevi R ⧸ (GeneralLinearGroup.kroneckerHom.comp (planeLeviCoord R)).ker ≃*
      (GL (Fin 2) R × GL (Fin 2) R) ⧸
        (GeneralLinearGroup.kroneckerHom : GL (Fin 2) R × GL (Fin 2) R →* _).ker :=
  QuotientGroup.congr _ _ (planeLeviMulEquiv R) <| by
    rw [← MonoidHom.comap_ker]
    exact Subgroup.map_comap_eq_self_of_surjective planeLeviCoord_surjective _

/-- The identification `M₂ / {(z, z²)} ≃* (GL₂ × GL₂) / {(z, z⁻¹)}` is induced by the Levi
coordinate. -/
@[simp]
theorem planeLeviEquiv_mk (p : planeLevi R) :
    planeLeviEquiv R (p : planeLevi R ⧸ (GeneralLinearGroup.kroneckerHom.comp
      (planeLeviCoord R)).ker) = (planeLeviCoord R p : (GL (Fin 2) R × GL (Fin 2) R) ⧸
        (GeneralLinearGroup.kroneckerHom : GL (Fin 2) R × GL (Fin 2) R →* _).ker) :=
  (rfl)

end TauCeti.PGSp6
