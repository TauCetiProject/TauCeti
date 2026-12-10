/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Negative-row rotations in matrix Fock space

For a unitary transformation acting only on the negative rows, the Weil multiplier is the
inverse determinant raised to the number of positive columns. After a determinant twist,
this gives a vanishing criterion for fixed polynomial vectors: at each evaluation point,
rotate a negative line which does not move the negative columns of that point. On the
positive columns the inverse rotation extends holomorphically in its phase. If the twist
weight is less than the number of positive columns, the resulting polynomial in the phase
vanishes at zero, even though its boundary value is constant.

The rotation argument is from `New.Exchange.eval_eq_zero_of_rotation_fixed` and
`New.Exchange.eq_zero_of_stabilizer_fixes_polyVector` in [grh-lean][negative-indices].

[negative-indices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/NegativeIndices.lean
-/

public section

open Matrix Complex
open scoped ComplexConjugate Kronecker

namespace TauCeti.Fock

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ}

private theorem val_inv_eq_conjTranspose_of_signBlocks (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ ε j → g.val.val i j = 0) :
    (g⁻¹).val.val = g.val.valᴴ := by
  rw [val_inv_unitaryGroup]
  ext i j
  simp only [signMatrix_eq_diagonal, diagonal_mul, mul_diagonal, conjTranspose_apply]
  by_cases hi : ε i = ε j
  · rcases Int.units_eq_one_or (ε j) with hj | hj <;> simp [hi, hj]
  · simp [hg j i (Ne.symm hi)]

private theorem val_inv_eq_conjTranspose_of_negRows (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → g.val.val i j = (1 : Matrix R R ℂ) i j) :
    (g⁻¹).val.val = g.val.valᴴ :=
  val_inv_eq_conjTranspose_of_signBlocks g fun i j hij ↦ by
    have hpos : ε i ≠ -1 ∨ ε j ≠ -1 := by
      by_cases hi : ε i = -1
      · exact Or.inr (fun hj ↦ hij (hi.trans hj.symm))
      · exact Or.inl hi
    rw [hg i j hpos, Matrix.one_apply_ne (fun h ↦ hij (congrArg ε h))]

private theorem inv_val_apply_of_negRows (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → g.val.val i j = (1 : Matrix R R ℂ) i j)
    (i j : R) (h : ε i ≠ -1 ∨ ε j ≠ -1) :
    (g⁻¹).val.val i j = (1 : Matrix R R ℂ) i j := by
  rw [val_inv_eq_conjTranspose_of_negRows g hg, conjTranspose_apply, hg j i h.symm]
  simp [Matrix.one_apply, eq_comm]

private theorem det_negBlock_pairHom_left (g : unitaryGroup ε)
    (hg : ∀ i j, ε j ≠ -1 → g.val.val i j = (1 : Matrix R R ℂ) i j) :
    (negBlock (pairSigns ε ε') (pairHom ε ε' (g, 1)).val.val).det =
      g.val.val.det ^ Fintype.card {j // ε' j = 1} := by
  classical
  -- Group the negative coordinates of the matrix Fock space by their column index.
  let e : (Σ c : C, {i : R // ε i * ε' c = -1}) ≃ {p : R × C // pairSigns ε ε' p = -1} :=
    ((Equiv.subtypeProdEquivSigmaSubtype (fun c i ↦ ε i * ε' c = -1)).symm).trans
      ((Equiv.prodComm C R).subtypeEquiv fun ⟨c, i⟩ ↦ by simp [pairSigns_apply])
  let B (c : C) := g.val.val.toBlock (fun i ↦ ε i * ε' c = -1) (fun i ↦ ε i * ε' c = -1)
  have hblock : (negBlock (pairSigns ε ε') (pairHom ε ε' (g, 1)).val.val).submatrix e e =
      blockDiagonal' B := by
    ext ⟨i, r⟩ ⟨j, s⟩
    by_cases h : i = j
    · subst j
      simp [B, e, Equiv.subtypeProdEquivSigmaSubtype]
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      simp [e, Equiv.subtypeProdEquivSigmaSubtype, h]
  have hpos : g.val.val.toBlock (fun i ↦ ε i ≠ -1) (fun i ↦ ε i ≠ -1) = 1 := by
    ext i j
    simpa only [toBlock_apply, Matrix.one_apply, Subtype.ext_iff] using hg i j j.property
  have hdet_neg : (g.val.val.toBlock (fun i ↦ ε i = -1) (fun i ↦ ε i = -1)).det =
      g.val.val.det := by
    simpa only [toBlock_def, Function.Embedding.coe_subtype] using
      (g.val.val.det_eq_det_submatrix_of_col_eq_one
        (Function.Embedding.subtype fun i ↦ ε i = -1)
        (fun k hk i ↦ hg i k fun h ↦ hk ⟨⟨k, h⟩, rfl⟩)).symm
  have hdet (c : C) : (B c).det = if ε' c = 1 then g.val.val.det else 1 := by
    rcases Int.units_eq_one_or (ε' c) with hc | hc
    · rw [ite_eq_left hc]
      exact (det_toBlock_congr (M := g.val.val) rfl (fun i ↦ by simp [hc])).trans hdet_neg
    · rw [ite_eq_right (by simp [hc])]
      have hb (i : R) : ε i * ε' c = -1 ↔ ε i ≠ -1 := by
        rcases Int.units_eq_one_or (ε i) with hi | hi <;> simp [hi, hc]
      rw [det_toBlock_congr (M := g.val.val) rfl hb, hpos, det_one]
  rw [← det_submatrix_equiv_self e, hblock, det_blockDiagonal']
  simp only [hdet, ← Finset.prod_filter, Finset.prod_const, Fintype.card_subtype]

private theorem gaussian_pairHom_left_of_negRows (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → g.val.val i j = (1 : Matrix R R ℂ) i j)
    (y : R × C → ℂ) :
    gaussian (R × C) (pairHom ε ε' (g, 1) • y) = gaussian (R × C) y := by
  have hu : g.val.valᴴ * g.val.val = 1 := by
    rw [← val_inv_eq_conjTranspose_of_negRows g hg]
    exact g.val.inv_val
  have hp : (pairHom ε ε' (g, 1)).val.valᴴ * (pairHom ε ε' (g, 1)).val.val = 1 := by
    simp [pairHom_val, conjTranspose_kronecker, ← mul_kronecker_mul, hu]
  simp only [gaussian_eq_exp_star_dotProduct, smul_def,
    ← star_dotProduct_conjTranspose_mul_mulVec, hp, one_mulVec]

/-- The inverse of a negative-row unitary acts by substitution by the original matrix.
The phase before the determinant twist is one power of the original determinant per positive
column. -/
theorem pairWeil_inv_left_apply_of_negRows (γ γ' : ℤ) (g : unitaryGroup ε)
    (hg : ∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → g.val.val i j = (1 : Matrix R R ℂ) i j)
    (v : FockSpace (pairSigns ε ε')) (x : Matrix R C ℂ) :
    pairWeil ε ε' γ γ' (g⁻¹, 1) v (fun p ↦ x p.1 p.2) =
      g.val.val.det ^ ((Fintype.card {j // ε' j = 1} : ℤ) - γ) *
        v (fun p ↦ (g.val.val * x) p.1 p.2) := by
  have hginv := inv_val_apply_of_negRows g hg
  have hphase : conj (g⁻¹).val.val.det = g.val.val.det := by
    simp only [val_inv_eq_conjTranspose_of_negRows g hg, det_conjTranspose, Complex.star_def,
      conj_conj]
  rw [pairWeil_apply, ReproducingModel.smul_apply,
    ReproducingModel.weilRep_apply_of_vacuum (multiplier _) (pairHom ε ε' (g⁻¹, 1))
      (fun p ↦ x p.1 p.2) v cocycle_multiplier (gaussian_pairHom_left_of_negRows g⁻¹ hginv),
    multiplier_apply, det_negBlock_pairHom_left g⁻¹ (fun i j hj ↦ hginv i j (.inr hj)),
    map_pow, hphase, pairCharacter_apply]
  have hnonzero : g.val.val.det ≠ 0 := (isUnits_det_units g.val).ne_zero
  have hpow : (g.val.val.det ^ γ)⁻¹ * g.val.val.det ^ Fintype.card {j // ε' j = 1} =
      g.val.val.det ^ ((Fintype.card {j // ε' j = 1} : ℤ) - γ) := by
    rw [zpow_sub₀ hnonzero, zpow_natCast, div_eq_mul_inv, mul_comm]
  have he : (pairHom ε ε' (g⁻¹, 1))⁻¹ = pairHom ε ε' (g, 1) := by
    rw [← map_inv, Prod.inv_mk, inv_inv, inv_one]
  simp only [Subgroup.coe_inv, Subgroup.coe_one, map_inv, map_one,
    Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, GeneralLinearGroup.val_det_apply,
    Units.val_one, _root_.one_zpow, mul_one, _root_.inv_zpow, he, pairHom_smul, inv_one,
    Matrix.mul_one, ← mul_assoc, hpow]

/-- If the holomorphic coordinates move on an affine complex line under a family of
negative-row rotations of every phase, a fixed polynomial vector vanishes at the point
provided the row twist weight is strictly below the number of positive columns. -/
private theorem polyVector_apply_eq_zero_of_pairWeil_left_fixed (γ γ' : ℤ)
    (hγ : γ < (Fintype.card {j // ε' j = 1} : ℤ))
    {P : MvPolynomial (R × C) ℂ} {x : Matrix R C ℂ} {d : R × C → ℂ}
    (hrot : ∀ η : Circle, ∃ g : unitaryGroup ε,
      (∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → g.val.val i j = (1 : Matrix R R ℂ) i j) ∧
      g.val.val.det = (η : ℂ) ∧
      holomorphicCoord (pairSigns ε ε') (fun p ↦ (g.val.val * x) p.1 p.2) =
        holomorphicCoord (pairSigns ε ε') (fun p ↦ x p.1 p.2) + ((η : ℂ) - 1) • d ∧
      pairWeil ε ε' γ γ' (g⁻¹, 1) (polyVector (pairSigns ε ε') P) =
        polyVector (pairSigns ε ε') P) :
    polyVector (pairSigns ε ε') P (fun p ↦ x p.1 p.2) = 0 := by
  let z := holomorphicCoord (pairSigns ε ε') (fun p ↦ x p.1 p.2)
  let k := ((Fintype.card {j // ε' j = 1} : ℤ) - γ).toNat
  have hk : (k : ℤ) = (Fintype.card {j // ε' j = 1} : ℤ) - γ := Int.toNat_of_nonneg (by omega)
  have hk₀ : k ≠ 0 := by omega
  let F (w : ℂ) := w ^ k * MvPolynomial.eval (z + (w - 1) • d) P
  have heval : Differentiable ℂ (fun w : R × C → ℂ ↦ MvPolynomial.eval w P) :=
    fun w ↦ (P.hasFDerivAt_eval w).differentiableAt
  have hline : Differentiable ℂ (fun w : ℂ ↦ z + (w - 1) • d) := by fun_prop
  have hF : Differentiable ℂ F := (differentiable_id.pow k).mul (heval.comp hline)
  have hb : Set.EqOn F (fun _ ↦ MvPolynomial.eval z P) (Metric.sphere (0 : ℂ) 1) := by
    intro w hw
    let η : Circle := ⟨w, hw⟩
    obtain ⟨g, hg, hdet, hcoord, hfix⟩ := hrot η
    have he := congrFun (congrArg DFunLike.coe hfix) (fun p : R × C ↦ x p.1 p.2)
    rw [pairWeil_inv_left_apply_of_negRows γ γ' g hg, hdet, ← hk, zpow_natCast,
      polyVector_apply, polyVector_apply, hcoord] at he
    have hvac := gaussian_pairHom_left_of_negRows (ε' := ε') g hg (fun p ↦ x p.1 p.2)
    simp only [pairHom_smul, inv_one, OneMemClass.coe_one, Units.val_one, Matrix.mul_one] at hvac
    rw [hvac, ← mul_assoc] at he
    exact mul_right_cancel₀ (gaussian_ne_zero _) he
  have hzero := (Complex.eqOn_of_eqOn_frontier (U := Metric.ball (0 : ℂ) 1)
    Metric.isBounded_ball hF.diffContOnCl (Differentiable.diffContOnCl (differentiable_const _))
    (by simpa only [frontier_ball _ one_ne_zero] using hb))
    (Metric.mem_ball_self (by norm_num))
  have hz : MvPolynomial.eval z P = 0 := by simpa [F, hk₀] using hzero.symm
  rw [polyVector_apply, hz, zero_mul]

/-- A subgroup with enough negative-row rotations has no nonzero fixed Fock polynomial
when the row twist weight is less than the number of positive columns. For each test matrix
`x`, the rotations have the form `1 + (η - 1) • D` for a single matrix `D` supported on the
negative block. The matrix `D` annihilates the negative columns of `x`, but need not annihilate
its positive columns. -/
theorem eq_zero_of_pairWeil_left_fixed (γ γ' : ℤ)
    (hγ : γ < (Fintype.card {j // ε' j = 1} : ℤ)) {G : Subgroup (unitaryGroup ε)}
    (hrot : ∀ x : Matrix R C ℂ, ∃ D : Matrix R R ℂ,
      (∀ i j, ε i ≠ -1 ∨ ε j ≠ -1 → D i j = 0) ∧
      (∀ i j, ε' j = -1 → (D * x) i j = 0) ∧
      ∀ η : Circle, ∃ g ∈ G, g.val.val = 1 + ((η : ℂ) - 1) • D ∧ g.val.val.det = (η : ℂ))
    {P : MvPolynomial (R × C) ℂ}
    (hfixed : ∀ g ∈ G, pairWeil ε ε' γ γ' (g, 1) (polyVector (pairSigns ε ε') P) =
      polyVector (pairSigns ε ε') P) : P = 0 := by
  apply polyVector_injective (ε := pairSigns ε ε')
  refine ReproducingModel.ext fun y ↦ ?_
  let x : Matrix R C ℂ := Matrix.of fun i j ↦ y (i, j)
  obtain ⟨D, hsupp, hneg, hphase⟩ := hrot x
  rw [map_zero, ReproducingModel.zero_apply]
  exact polyVector_apply_eq_zero_of_pairWeil_left_fixed γ γ' hγ (x := x)
    (d := fun p ↦ (D * x) p.1 p.2) fun η ↦ by
      obtain ⟨g, hg, he, hdet⟩ := hphase η
      refine ⟨g, fun i j hij ↦ ?_, hdet, ?_, hfixed g⁻¹ (G.inv_mem hg)⟩
      · rw [he, Matrix.add_apply, Matrix.smul_apply, hsupp i j hij, smul_zero, add_zero]
      · have hx : g.val.val * x = x + ((η : ℂ) - 1) • (D * x) := by
          rw [he, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
        ext ⟨i, j⟩
        by_cases hij : pairSigns ε ε' (i, j) = 1
        · have hz : (D * x) i j = 0 := by
            rcases Int.units_eq_one_or (ε' j) with hj | hj
            · have hi : ε i = 1 := by simpa [hj] using hij
              simp [Matrix.mul_apply, hsupp i _ (.inl (by simp [hi]))]
            · exact hneg i j hj
          simp only [holomorphicCoord_apply, Pi.add_apply, Pi.smul_apply, ite_eq_left hij,
            hx, Matrix.add_apply, Matrix.smul_apply, hz, smul_zero, add_zero]
        · simp only [holomorphicCoord_apply, Pi.add_apply, Pi.smul_apply, ite_eq_right hij,
            hx, Matrix.add_apply, Matrix.smul_apply]

end TauCeti.Fock
