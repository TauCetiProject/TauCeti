/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Braid.HalfTwist
public import TauCeti.NumberTheory.Modular.Generators
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.KnotTheory.Burau.Reduced.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.NumberTheory.Modular.Amalgam

/-!
# Three-strand braid lifts of integral slopes

The two positive crossings of `B₃` act on the integral plane by the upper shear `T` and
`S T S⁻¹`, the **inverse** of the lower shear with parameter one. The half twist `Δ` maps to
`S⁻¹`, so right multiplication by it moves column zero to column one without changing sign.
The full twist `Δ²` is central but maps to `-1`, not `1`.

* `TauCeti.BraidGroup.ker_modularHom` identifies the kernel as the powers of `Δ⁴`.
  The presentation `TauCeti.ModularGroup.sl2zPresentationEquiv` gives an inverse modulo `Δ⁴`.
* `TauCeti.BraidGroup.modularHom_col_eq_iff` describes the ambiguity in lifting a primitive
  column: a power of its elementary crossing and a power of `Δ⁴`.
* `TauCeti.BraidGroup.smul_eq_of_modularHom_col_eq_iff` tests independence of both completion
  and lift for a point in a braid action. The kernel need not fix the whole space.

This separates the group calculation for DAHA slope operators from the question of which
polynomials the automorphisms fix. For the two column conventions see I. Cherednik,
*Jones polynomials of torus knots via DAHA*, §2.1, and E. Gorsky and A. Negut,
*Refined knot invariants and Hilbert schemes*, §2.4.
-/

public section

open scoped MatrixGroups
open ModularGroup TauCeti.ModularGroup
open TauCeti.KnotTheory Matrix.SpecialLinearGroup

namespace TauCeti.BraidGroup

local notation "σ₀" => sigma (n := 3) 0
local notation "σ₁" => sigma (n := 3) 1

/-- The modular representation of the three-strand braid group. Conjugating the reduced
Burau representation `TauCeti.KnotTheory.reducedBurauCol` at `-1` by `diag(-1, 1)` makes
both crossings act by positive twists about the coordinate vectors. -/
def modularHom : BraidGroup 3 →* SL(2, ℤ) :=
  conjJMulAut.toMonoidHom.comp <| toGLKerEquiv.symm.toMonoidHom.comp <|
    (reducedBurauCol 3 (-1 : ℤˣ)).codRestrict _ fun b => by
      simpa only [MonoidHom.mem_ker, neg_neg, one_zpow] using det_reducedBurauCol (-1 : ℤˣ) b

/-- The image of each elementary crossing under the modular representation. -/
@[simp]
theorem modularHom_sigma (j : Fin 2) : modularHom (sigma j) = ![T, S * T * S⁻¹] j := by
  apply Subtype.ext
  simp only [modularHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, conjJMulAut_apply,
    coe_conjJ, toGLKerEquiv_symm_apply_coe, MonoidHom.codRestrict_apply, reducedBurauCol_sigma,
    coe_reducedBurauColGL]
  revert j
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [reducedBurauColMatrix_three_zero]
    decide +kernel
  · rw [reducedBurauColMatrix_three_one]
    decide +kernel

/-- The half twist acts by the clockwise quarter-turn. -/
@[simp]
theorem modularHom_halfTwistThree : modularHom halfTwistThree = S⁻¹ := by
  simp only [halfTwistThree_def, map_mul, modularHom_sigma, Matrix.cons_val_zero,
    Matrix.cons_val_one, T_mul_S_mul_T_mul_S_inv]
  rw [← eq_inv_mul_iff_mul_eq, neg_U_inv_mul_S_inv]

/-- Every determinant-one integral matrix has a braid lift. -/
theorem modularHom_surjective : Function.Surjective modularHom := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SpecialLinearGroup.SL2Z_generators,
    Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact ⟨halfTwistThree⁻¹, by simp⟩
  · exact ⟨σ₀, modularHom_sigma 0⟩

/-- A primitive column in either position has a braid lift. -/
theorem _root_.IsCoprime.exists_modularHom_col {r s : ℤ} (h : IsCoprime r s) (j : Fin 2) :
    ∃ b : BraidGroup 3, modularHom b 0 j = r ∧ modularHom b 1 j = s := by
  obtain ⟨g, hr, hs⟩ := h.exists_SL2_col j
  obtain ⟨b, rfl⟩ := modularHom_surjective g
  exact ⟨b, hr, hs⟩

private theorem zpowers_halfTwistThree_pow_four_le_center :
    Subgroup.zpowers (halfTwistThree ^ 4) ≤ Subgroup.center (BraidGroup 3) := by
  rw [Subgroup.zpowers_le]
  simpa only [← pow_mul] using pow_mem halfTwistThree_sq_mem_center 2

/-- The kernel of the modular representation consists of the even powers of the full twist.
In particular the ambiguity in a braid lift is central. -/
theorem ker_modularHom : modularHom.ker = Subgroup.zpowers (halfTwistThree ^ 4) := by
  set K := Subgroup.zpowers (halfTwistThree ^ 4)
  let : K.Normal := Subgroup.normal_of_le_center zpowers_halfTwistThree_pow_four_le_center
  let π := QuotientGroup.mk' K
  -- Modulo Δ⁴, Δ⁻¹ and σ₀σ₁ satisfy the amalgam relations for S and -U.
  have hπ : π halfTwistThree ^ 4 = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact Subgroup.mem_zpowers _
  have hsq : (π halfTwistThree)⁻¹ ^ 2 = π (σ₀ * σ₁) ^ 3 := by
    rw [inv_pow, ← map_pow π (σ₀ * σ₁), ← halfTwistThree_sq, map_pow]
    exact inv_eq_of_mul_eq_one_left (by rw [← sq, ← pow_mul]; exact hπ)
  let f := (sl2zLift _ _ (by rw [inv_pow, hπ, inv_one]) hsq).comp
    sl2zPresentationEquiv.symm.toMonoidHom
  have hΔ : f (modularHom halfTwistThree) = π halfTwistThree := by simp [f]
  have hprod : f (modularHom (σ₀ * σ₁)) = π (σ₀ * σ₁) := by
    simp [f, T_mul_S_mul_T_mul_S_inv]
  -- Agreement on the product and half twist recovers the individual crossings.
  have h0 : f (modularHom σ₀) = π σ₀ := by
    rw [halfTwistThree_def, map_mul, map_mul, hprod, map_mul π] at hΔ
    exact mul_left_cancel hΔ
  have heq : f.comp modularHom = π := by
    apply hom_ext
    intro i
    fin_cases i
    · exact h0
    · rw [map_mul, map_mul, h0, map_mul π] at hprod
      exact mul_left_cancel hprod
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · rw [← QuotientGroup.ker_mk' K]
    have h := MonoidHom.ker_le_comap modularHom f.ker
    rwa [MonoidHom.comap_ker, heq] at h
  · simp [MonoidHom.mem_ker, inv_pow, S_pow_four]

/-- The kernel of the modular representation is central in the braid group. -/
theorem ker_modularHom_le_center : modularHom.ker ≤ Subgroup.center (BraidGroup 3) := by
  rw [ker_modularHom]
  exact zpowers_halfTwistThree_pow_four_le_center

/-- The half twist converts a first-column lift to a second-column lift with no sign change. -/
@[simp↓]
theorem modularHom_mul_halfTwistThree_col_one (b : BraidGroup 3) :
    (modularHom (b * halfTwistThree)).val.col 1 = (modularHom b).val.col 0 := by
  rw [map_mul, modularHom_halfTwistThree, S_inv, mul_neg]
  exact funext (neg_mul_S_apply_apply_one _)

/-- At the matrix level the ambiguity is just a power of the corresponding shear. -/
theorem modularHom_col_eq_iff_exists_zpow (b c : BraidGroup 3) (j : Fin 2) :
    (modularHom b).val.col j = (modularHom c).val.col j ↔
      ∃ n : ℤ, modularHom c = modularHom (b * sigma j ^ n) := by
  have h0 (x y : BraidGroup 3) :
      (modularHom x).val.col 0 = (modularHom y).val.col 0 ↔
        ∃ n : ℤ, modularHom y = modularHom (x * σ₀ ^ n) := by
    simp only [map_mul, map_zpow, modularHom_sigma, Matrix.cons_val_zero]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := Matrix.SpecialLinearGroup.exists_eq_mul_transvection_of_col_zero_eq h
      refine ⟨n, ?_⟩
      simpa [T_eq_transvection] using hn
    · rintro ⟨n, hn⟩
      rw [hn]
      exact (funext (mul_T_zpow_apply_apply_zero _ _)).symm
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · exact h0 b c
  obtain ⟨x, rfl⟩ := (Equiv.mulRight halfTwistThree).surjective b
  obtain ⟨y, rfl⟩ := (Equiv.mulRight halfTwistThree).surjective c
  simp only [Equiv.coe_mulRight, modularHom_mul_halfTwistThree_col_one, h0]
  apply exists_congr
  intro n
  have h : SemiconjBy halfTwistThree σ₁ σ₀ := sigma_zero_mul_halfTwistThree.symm
  rw [mul_assoc, (h.zpow_right n).eq, ← mul_assoc]
  simp only [map_mul, mul_left_inj]

/-- **Stabilizer of a lifted slope.** Two braids give the same oriented column precisely when
one differs from the other by right multiplication by a power of the corresponding crossing
and an even power of the full twist. -/
theorem modularHom_col_eq_iff (b c : BraidGroup 3) (j : Fin 2) :
    (modularHom b).val.col j = (modularHom c).val.col j ↔
      ∃ n m : ℤ, c = b * sigma j ^ n * (halfTwistThree ^ 4) ^ m := by
  rw [modularHom_col_eq_iff_exists_zpow]
  apply exists_congr
  intro n
  rw [MonoidHom.eq_iff, ker_modularHom, Subgroup.mem_zpowers_iff]
  exact exists_congr fun m ↦ by rw [eq_inv_mul_iff_mul_eq, eq_comm]

/-- A point in any three-strand braid action has well-defined translates indexed by the
chosen column if and only if both the elementary shear lift and the kernel generator fix it.
No descent of the entire action to the modular group is required. -/
theorem smul_eq_of_modularHom_col_eq_iff {X : Type*} [MulAction (BraidGroup 3) X]
    (j : Fin 2) (x : X) :
    (∀ b c : BraidGroup 3, (modularHom b).val.col j = (modularHom c).val.col j →
      b • x = c • x) ↔ sigma (n := 3) j • x = x ∧ halfTwistThree ^ 4 • x = x := by
  constructor
  · intro h
    constructor
    · have hσ := h 1 (sigma j) ((modularHom_col_eq_iff ..).mpr ⟨1, 0, by simp⟩)
      simpa using hσ.symm
    · have hΔ := h 1 (halfTwistThree ^ 4) ((modularHom_col_eq_iff ..).mpr ⟨0, 1, by simp⟩)
      simpa using hΔ.symm
  · rintro ⟨hσ, hΔ⟩ b c h
    obtain ⟨n, m, rfl⟩ := (modularHom_col_eq_iff ..).mp h
    rw [mul_smul, MulAction.mem_fixedBy_zpow hΔ m, mul_smul, MulAction.mem_fixedBy_zpow hσ n]

end TauCeti.BraidGroup
