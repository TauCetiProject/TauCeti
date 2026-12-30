/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.CStarAlgebra.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.Matrix.DiscreteWeyl
import TauCeti.LinearAlgebra.Matrix.TensorProduct

/-!
# Operator-norm bounds and commutator localization for partial traces

For a matrix `Y` indexed by `m × n` over `ℂ`, endowed with the Euclidean (`ℓ²`) operator norm,
the discrete Weyl (clock-and-shift) unitaries `W_{a,b}` on `n` satisfy the averaging identity

  `∑ a b, (1 ⊗ₖ W_{a,b}) * Y * (1 ⊗ₖ W_{a,b}ᴴ) = |n| • (Tr₂ Y ⊗ₖ 1)`.

From this identity we deduce:

* Contractivity of the normalized partial traces `|n|⁻¹ • Tr₂ Y` and `|m|⁻¹ • Tr₁ Y`, and the
  unnormalized bounds `‖Tr₂ Y‖ ≤ |n| ‖Y‖` and `‖Tr₁ Y‖ ≤ |m| ‖Y‖`.
* Unitary-commutator localization: if `‖[Y, 1 ⊗ₖ U]‖ ≤ ε` for every unitary `U` on `n`, then
  `‖Y - (|n|⁻¹ • Tr₂ Y) ⊗ₖ 1‖ ≤ ε`, and symmetrically for `Tr₁`.

## Main results

* `Matrix.l2_opNorm_inv_card_smul_partialTraceRight_le` and
  `Matrix.l2_opNorm_inv_card_smul_partialTraceLeft_le`: contractivity of the normalized partial
  traces.
* `Matrix.l2_opNorm_partialTraceRight_le` and `Matrix.l2_opNorm_partialTraceLeft_le`: operator
  norm bounds for the unnormalized partial traces.
* `Matrix.l2_opNorm_sub_inv_card_smul_partialTraceRight_kronecker_one_le` and
  `Matrix.l2_opNorm_sub_one_kronecker_inv_card_smul_partialTraceLeft_le`: localization bounds
  from commutator bounds against unitaries on the traced factor.
-/

public section

open scoped Kronecker Matrix.Norms.L2Operator

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

section Weyl

private noncomputable def weylRightUnitary [DecidableEq n] [Nonempty n]
    (p : ZMod (Fintype.card n) × ZMod (Fintype.card n)) : unitary (Matrix n n ℂ) :=
  letI : NeZero (Fintype.card n) := ⟨Fintype.card_ne_zero⟩
  let e : n ≃ ZMod (Fintype.card n) := (Fintype.equivFin n).trans (ZMod.finEquiv _).toEquiv
  ⟨TauCeti.weylMatrix e p.1 p.2, TauCeti.weylMatrix_mem_unitary e p.1 p.2⟩

private noncomputable def weylUnitary [DecidableEq m] [DecidableEq n] [Nonempty n]
    (p : ZMod (Fintype.card n) × ZMod (Fintype.card n)) : unitary (Matrix (m × n) (m × n) ℂ) :=
  ⟨(1 : Matrix m m ℂ) ⊗ₖ (weylRightUnitary p : Matrix n n ℂ),
    Matrix.kronecker_mem_unitary (one_mem _) (weylRightUnitary p).property⟩

private theorem coe_weylUnitary [DecidableEq m] [DecidableEq n] [Nonempty n]
    (p : ZMod (Fintype.card n) × ZMod (Fintype.card n)) :
    (weylUnitary (m := m) (n := n) p : Matrix (m × n) (m × n) ℂ) =
      (1 : Matrix m m ℂ) ⊗ₖ (weylRightUnitary p : Matrix n n ℂ) :=
  rfl

private theorem inv_card_smul_partialTraceRight_kronecker_one_eq_weyl_avg
    [DecidableEq m] [DecidableEq n] [Nonempty n] (Y : Matrix (m × n) (m × n) ℂ) :
    ((Fintype.card n : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ (1 : Matrix n n ℂ) =
      ((Finset.univ : Finset (ZMod (Fintype.card n) × ZMod (Fintype.card n))).card : ℂ)⁻¹ •
        ∑ p : ZMod (Fintype.card n) × ZMod (Fintype.card n),
          (weylUnitary (m := m) (n := n) p : Matrix _ _ ℂ) * Y *
            star (weylUnitary (m := m) (n := n) p : Matrix _ _ ℂ) := by
  let : NeZero (Fintype.card n) := ⟨Fintype.card_ne_zero⟩
  set e : n ≃ ZMod (Fintype.card n) := (Fintype.equivFin n).trans (ZMod.finEquiv _).toEquiv
  have hd_ne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [weylUnitary, weylRightUnitary, star_eq_conjTranspose, conjTranspose_kronecker,
    conjTranspose_one]
  rw [TauCeti.sum_weylMatrix_conj_eq e Y, smul_smul, smul_kronecker]
  congr 1
  simp only [Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  field_simp [hd_ne]

end Weyl

section Bounds

/-- The normalized partial trace over the second factor is contractive in the Euclidean (`ℓ²`)
operator norm: `‖|n|⁻¹ • Tr₂ Y‖ ≤ ‖Y‖`. -/
theorem l2_opNorm_inv_card_smul_partialTraceRight_le [DecidableEq m] [DecidableEq n]
    (Y : Matrix (m × n) (m × n) ℂ) :
    ‖(Fintype.card n : ℂ)⁻¹ • partialTraceRight Y‖ ≤ ‖Y‖ := by
  by_cases hn : Nonempty n
  · have hnorm_eq :
        ‖(Fintype.card n : ℂ)⁻¹ • partialTraceRight Y‖ =
          ‖((Fintype.card n : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ (1 : Matrix n n ℂ)‖ := by
      have := NonUnitalStarAlgHom.norm_map
        (kroneckerOneStarAlgHom ℂ n (α := ℂ) (m := m)).toNonUnitalStarAlgHom
        (kroneckerOneStarAlgHom_injective (R := ℂ) (α := ℂ) (m := m) (n := n))
        ((Fintype.card n : ℂ)⁻¹ • partialTraceRight Y)
      rw [StarAlgHom.coe_toNonUnitalStarAlgHom, kroneckerOneStarAlgHom_apply] at this
      exact this.symm
    rw [hnorm_eq, inv_card_smul_partialTraceRight_kronecker_one_eq_weyl_avg Y]
    exact CStarRing.norm_average_unitary_conj_le (𝕜 := ℂ) Y (weylUnitary (m := m) (n := n))
      Finset.univ
  · have : IsEmpty n := not_nonempty_iff.1 hn
    simp [Fintype.card_eq_zero]

/-- The partial trace over the second factor satisfies `‖Tr₂ Y‖ ≤ |n| ‖Y‖` in the Euclidean (`ℓ²`)
operator norm. -/
theorem l2_opNorm_partialTraceRight_le [DecidableEq m] [DecidableEq n]
    (Y : Matrix (m × n) (m × n) ℂ) :
    ‖partialTraceRight Y‖ ≤ Fintype.card n * ‖Y‖ := by
  by_cases hn : Nonempty n
  · have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
    have h := l2_opNorm_inv_card_smul_partialTraceRight_le Y
    rw [norm_smul, norm_inv, Complex.norm_natCast] at h
    have := mul_le_mul_of_nonneg_left h hd_pos.le
    simpa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne'] using this
  · have : IsEmpty n := not_nonempty_iff.1 hn
    have h0 : partialTraceRight Y = 0 := by ext; simp
    simp [h0]

private theorem sub_inv_card_smul_partialTraceRight_eq_weyl_avg
    [DecidableEq m] [DecidableEq n] [Nonempty n] (Y : Matrix (m × n) (m × n) ℂ) :
    Y - ((Fintype.card n : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ (1 : Matrix n n ℂ) =
      ((Finset.univ : Finset (ZMod (Fintype.card n) × ZMod (Fintype.card n))).card : ℂ)⁻¹ •
        ∑ p : ZMod (Fintype.card n) × ZMod (Fintype.card n),
          (Y * (weylUnitary (m := m) (n := n) p : Matrix _ _ ℂ) -
            (weylUnitary (m := m) (n := n) p : Matrix _ _ ℂ) * Y) *
            star (weylUnitary (m := m) (n := n) p : Matrix _ _ ℂ) := by
  let : NeZero (Fintype.card n) := ⟨Fintype.card_ne_zero⟩
  have hcard_ne :
      ((Finset.univ : Finset (ZMod (Fintype.card n) × ZMod (Fintype.card n))).card : ℂ) ≠ 0 := by
    simp [Fintype.card_prod, ZMod.card, Fintype.card_ne_zero]
  rw [inv_card_smul_partialTraceRight_kronecker_one_eq_weyl_avg Y]
  have hterm (p : ZMod (Fintype.card n) × ZMod (Fintype.card n)) :
      (Y * (weylUnitary (m := m) (n := n) p : Matrix _ _ ℂ) -
        (weylUnitary (m := m) (n := n) p : Matrix _ _ ℂ) * Y) *
        star (weylUnitary (m := m) (n := n) p : Matrix _ _ ℂ) =
      Y - (weylUnitary (m := m) (n := n) p : Matrix _ _ ℂ) * Y *
        star (weylUnitary (m := m) (n := n) p : Matrix _ _ ℂ) := by
    rw [sub_mul, Matrix.mul_assoc,
      Unitary.mul_star_self_of_mem (weylUnitary (m := m) (n := n) p).property, Matrix.mul_one]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul,
    inv_mul_cancel₀ hcard_ne, one_smul]

/-- **Unitary-commutator localization (right partial trace).** If `‖[Y, 1 ⊗ₖ U]‖ ≤ ε` for every
unitary `U` on `n`, then `Y` is within `ε` of `(|n|⁻¹ • Tr₂ Y) ⊗ₖ 1` in the Euclidean (`ℓ²`)
operator norm. -/
theorem l2_opNorm_sub_inv_card_smul_partialTraceRight_kronecker_one_le
    [DecidableEq m] [DecidableEq n] (Y : Matrix (m × n) (m × n) ℂ) {ε : ℝ}
    (h : ∀ U : unitary (Matrix n n ℂ),
      ‖Y * ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) -
        ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) * Y‖ ≤ ε) :
    ‖Y - ((Fintype.card n : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ ε := by
  by_cases hn : Nonempty n
  · let : NeZero (Fintype.card n) := ⟨Fintype.card_ne_zero⟩
    set I : Finset (ZMod (Fintype.card n) × ZMod (Fintype.card n)) := Finset.univ
    have hcard_pos : (0 : ℝ) < I.card := by
      exact_mod_cast (by simp [I, Fintype.card_prod, ZMod.card, Fintype.card_pos] : 0 < I.card)
    rw [sub_inv_card_smul_partialTraceRight_eq_weyl_avg Y, norm_smul, norm_inv,
      Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le I (n := fun _ => ε) fun p _ => ?_)
      (by positivity)).trans_eq ?_
    · rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary _
        (star (weylUnitary (m := m) (n := n) p)), coe_weylUnitary]
      exact h (weylRightUnitary p)
    · simp only [I, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
  · have : IsEmpty n := not_nonempty_iff.1 hn
    have h0 : Y - ((Fintype.card n : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ (1 : Matrix n n ℂ) = 0 :=
      Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact (norm_nonneg _).trans (h 1)

/-- The normalized partial trace over the first factor is contractive in the Euclidean (`ℓ²`)
operator norm: `‖|m|⁻¹ • Tr₁ Y‖ ≤ ‖Y‖`. -/
theorem l2_opNorm_inv_card_smul_partialTraceLeft_le [DecidableEq m] [DecidableEq n]
    (Y : Matrix (m × n) (m × n) ℂ) :
    ‖(Fintype.card m : ℂ)⁻¹ • partialTraceLeft Y‖ ≤ ‖Y‖ := by
  rw [← partialTraceRight_reindex_prodComm Y]
  exact (l2_opNorm_inv_card_smul_partialTraceRight_le _).trans_eq <| by
    rw [reindex_apply]; exact l2_opNorm_submatrix_equiv Y _ _

/-- The partial trace over the first factor satisfies `‖Tr₁ Y‖ ≤ |m| ‖Y‖` in the Euclidean (`ℓ²`)
operator norm. -/
theorem l2_opNorm_partialTraceLeft_le [DecidableEq m] [DecidableEq n]
    (Y : Matrix (m × n) (m × n) ℂ) :
    ‖partialTraceLeft Y‖ ≤ Fintype.card m * ‖Y‖ := by
  rw [← partialTraceRight_reindex_prodComm Y]
  exact (l2_opNorm_partialTraceRight_le _).trans_eq <| by
    rw [reindex_apply, l2_opNorm_submatrix_equiv Y _ _]

/-- **Unitary-commutator localization (left partial trace).** If `‖[Y, U ⊗ₖ 1]‖ ≤ ε` for every
unitary `U` on `m`, then `Y` is within `ε` of `1 ⊗ₖ (|m|⁻¹ • Tr₁ Y)` in the Euclidean (`ℓ²`)
operator norm. -/
theorem l2_opNorm_sub_one_kronecker_inv_card_smul_partialTraceLeft_le
    [DecidableEq m] [DecidableEq n] (Y : Matrix (m × n) (m × n) ℂ) {ε : ℝ}
    (h : ∀ U : unitary (Matrix m m ℂ),
      ‖Y * ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) -
        ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * Y‖ ≤ ε) :
    ‖Y - (1 : Matrix m m ℂ) ⊗ₖ ((Fintype.card m : ℂ)⁻¹ • partialTraceLeft Y)‖ ≤ ε := by
  set e := Equiv.prodComm m n
  have hswap :
      reindex e e (Y - (1 : Matrix m m ℂ) ⊗ₖ ((Fintype.card m : ℂ)⁻¹ • partialTraceLeft Y)) =
      reindex e e Y - ((Fintype.card m : ℂ)⁻¹ • partialTraceRight (reindex e e Y)) ⊗ₖ
        (1 : Matrix m m ℂ) := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp [e, mul_comm]
  rw [← l2_opNorm_submatrix_equiv _ e.symm e.symm, ← reindex_apply, hswap]
  refine l2_opNorm_sub_inv_card_smul_partialTraceRight_kronecker_one_le (reindex e e Y) fun U => ?_
  have hU : reindex e e (Y * ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) -
      ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * Y) =
      reindex e e Y * ((1 : Matrix n n ℂ) ⊗ₖ (U : Matrix m m ℂ)) -
        ((1 : Matrix n n ℂ) ⊗ₖ (U : Matrix m m ℂ)) * reindex e e Y := by
    have hk : reindex e e ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) =
        (1 : Matrix n n ℂ) ⊗ₖ (U : Matrix m m ℂ) := by
      ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; simp [e, mul_comm]
    rw [← coe_reindexStarAlgEquiv ℂ ℂ e, map_sub, map_mul, map_mul,
      coe_reindexStarAlgEquiv, hk]
  rw [← hU, reindex_apply, l2_opNorm_submatrix_equiv _ e.symm e.symm]
  exact h U

end Bounds

end Matrix
