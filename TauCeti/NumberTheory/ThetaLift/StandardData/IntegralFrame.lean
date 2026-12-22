/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IntegralFrame
public import TauCeti.NumberTheory.ThetaLift.StandardData.Frame

/-!
# Standard row data in two integral frames

Let `O` be a subring of a commutative ring `A` and `χ` a multiplicative character of `O`. Let
`Q_A = (K_A | I_A | L_A)` be an integral frame of `n′` with core `n`, with dual frame
`(K_A^∨; I_A^∨; L_A^∨)`, and `Q_X = (K | I | L)` an integral frame of `m′` with core `m`, both of
rank `p`. This file first evaluates the standard row datum of `y I_A^∨`, for an integral `b × n`
matrix `y`, at a matrix `Q_X T Q_A^∨` for any `T`: it is a constant `χ⁻¹(u)`, independent of
`T`, times the standard row datum of `(y_b, 0, y_m, 0)` at `T`, where `(y_b, y_m)` is `y`
read in coordinates `b ⊕ m ≃ n`. It then specialises to frames along a line (`p = Unit`) and `T`
block upper triangular in the blocks of lines and cores: the datum is `χ⁻¹(u)` times `χ⁻¹` of the
two corner entries of `T` times the standard row datum of `y` at the core block of `T`, provided
the other entries of `T` are integral, and `0` otherwise, where `χ⁻¹` is extended by zero off `O`.

## Main definitions

* `Equiv.frameCore`: the reindexing `b ⊕ (p ⊕ (m ⊕ p)) ≃ p ⊕ (n ⊕ p)` that moves `b` next to `m`
  and applies coordinates `σ : b ⊕ m ≃ n`.

## Main results

* `Subring.exists_standardRowDatum_integralFrame_mul_eq`: the datum of `y I_A^∨` at `Q_X T Q_A^∨`,
  for any `T` and frames of any rank, as a constant times a standard row datum at `T`.
* `Subring.exists_standardRowDatum_integralFrame_triangular_eq`: the datum of `y I_A^∨` at
  `Q_X T Q_A^∨`, for frames along a line and a block triangular `T`.

## References

This combines the two steps `New.Exchange.stdColDatum_one_mul_mul` and
`New.Exchange.mul_stdColDatum_triangularForm` (`Subring.standardRowDatum_mul_mul` and
`Subring.standardRowDatum_triangular` here) as in
`New.Exchange.stdRowDatum_frameAt_lineTermSplitting` of
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source works with the Kronecker form of
the frame of the composite splitting `New.Exchange.lineTermSplitting`; here the two steps are
combined for any two integral frames `Q_A` and `Q_X`, of any rank for the change of frames.
-/

public section

noncomputable section

open Matrix

namespace Equiv

variable {b m n p : Type*}

/-- The reindexing `b ⊕ (p ⊕ (m ⊕ p)) ≃ p ⊕ (n ⊕ p)` that moves `b` next to `m` and applies the
coordinates `σ : b ⊕ m ≃ n`, fixing both copies of `p`. -/
def frameCore (σ : b ⊕ m ≃ n) : b ⊕ (p ⊕ (m ⊕ p)) ≃ p ⊕ (n ⊕ p) :=
  (Equiv.sumAssoc b p (m ⊕ p)).symm.trans <|
    ((Equiv.sumComm b p).sumCongr (Equiv.refl _)).trans <|
      (Equiv.sumAssoc p b (m ⊕ p)).trans <|
        (Equiv.refl p).sumCongr ((Equiv.sumAssoc b m p).symm.trans
          (σ.sumCongr (Equiv.refl p)))

@[simp]
theorem frameCore_apply_inl (σ : b ⊕ m ≃ n) (j : b) :
    frameCore (p := p) σ (.inl j) = .inr (.inl (σ (.inl j))) :=
  (rfl)

@[simp]
theorem frameCore_apply_inr_inl (σ : b ⊕ m ≃ n) (k : p) :
    frameCore σ (.inr (.inl k)) = .inl k :=
  (rfl)

@[simp]
theorem frameCore_apply_inr_inr_inl (σ : b ⊕ m ≃ n) (i : m) :
    frameCore (p := p) σ (.inr (.inr (.inl i))) = .inr (.inl (σ (.inr i))) :=
  (rfl)

@[simp]
theorem frameCore_apply_inr_inr_inr (σ : b ⊕ m ≃ n) (l : p) :
    frameCore σ (.inr (.inr (.inr l))) = .inr (.inr l) :=
  (rfl)

end Equiv

namespace Subring

variable {A C : Type*} [CommRing A] [CommGroupWithZero C] (O : Subring A) (χ : MulChar O C)
  {b m m' n n' : Type*} [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {p : Type*}
  [Fintype p] [DecidableEq p]

/-- **The standard row datum through two integral frames.** Let `Q_A` be an integral frame of `n′`
with core `n` and rank `p`, and `Q_X` one of `m′` with core `m` and rank `p`, with
`σ′ : b ⊕ m′ ≃ n′` and `σ : b ⊕ m ≃ n`, and let `y` be an integral `b × n` matrix. There is a unit
`u` of `O` such that for every `T`, the datum of `y I_A^∨` (read in the coordinates `σ′`) at
`P_X T Q_A^∨` is `χ⁻¹(u)` times the datum of `(y_b, 0, y_m, 0)` at `T` with its columns in the
order `σ.frameCore`, where `(y_b, y_m)` is `y` read in the coordinates `σ`. Here
`P_X = (K | I | L)` is the frame of `Q_X` and `Q_A^∨ = (K^∨; I^∨; L^∨)` the dual frame of `Q_A`. -/
theorem exists_standardRowDatum_integralFrame_mul_eq (QA : TauCeti.IntegralFrame O n' n p)
    (QX : TauCeti.IntegralFrame O m' m p) (σ' : b ⊕ m' ≃ n') (σ : b ⊕ m ≃ n)
    (y : Matrix b n O) :
    ∃ u : Oˣ, ∀ T : Matrix (p ⊕ (m ⊕ p)) (p ⊕ (n ⊕ p)) A,
      O.standardRowDatum χ
          (of fun i j ↦ ⟨(y.map Subtype.val * QA.dualI) i (σ' j),
            Matrix.mul_apply_mem (fun i k ↦ (y i k).property) QA.mem_dualI i (σ' j)⟩)
          (of fun i j ↦ (fromCols QX.K (fromCols QX.I QX.L) * T *
            fromRows QA.dualK (fromRows QA.dualI QA.dualL)) i (σ' j)) =
        (χ u)⁻¹ * O.standardRowDatum χ (fromCols (of fun i j ↦ y i (σ j)).toCols₁
          (fromCols 0 (fromCols (of fun i j ↦ y i (σ j)).toCols₂ 0)))
          (T.submatrix id σ.frameCore) := by
  -- The frame of the rows, from `QX`, and its inverse.
  let G : Matrix m' (p ⊕ (m ⊕ p)) O := of fun i j ↦ ⟨_, QX.mem_P i j⟩
  let G' : Matrix (p ⊕ (m ⊕ p)) m' O := of fun i j ↦ ⟨_, QX.mem_Q i j⟩
  have hGG' : G * G' = 1 := by
    ext i j
    simpa [G, G', Matrix.mul_apply, Matrix.one_apply, apply_ite] using
      congrFun (congrFun QX.P_mul_Q i) j
  have hG'G : G' * G = 1 := by
    ext i j
    simpa [G, G', Matrix.mul_apply, Matrix.one_apply, apply_ite] using
      congrFun (congrFun QX.Q_mul_P i) j
  -- The frame of the columns, from `QA` read in the columns `σ.frameCore`, and its inverse.
  set e := σ.frameCore (p := p)
  let QF : Matrix (p ⊕ (n ⊕ p)) n' A := fromRows QA.dualK (fromRows QA.dualI QA.dualL)
  let PF : Matrix n' (p ⊕ (n ⊕ p)) A := fromCols QA.K (fromCols QA.I QA.L)
  let R : Matrix (b ⊕ (p ⊕ (m ⊕ p))) (b ⊕ m') O :=
    of fun i j ↦ ⟨QF (e i) (σ' j), QA.mem_Q _ _⟩
  let R' : Matrix (b ⊕ m') (b ⊕ (p ⊕ (m ⊕ p))) O :=
    of fun i j ↦ ⟨PF (σ' i) (e j), QA.mem_P _ _⟩
  have hRR' : R * R' = 1 := by
    ext i j
    have h := congrFun (congrFun QA.Q_mul_P (e i)) (e j)
    rw [Matrix.mul_apply, ← Equiv.sum_comp σ'] at h
    simpa [R, R', QF, PF, Matrix.mul_apply, Matrix.one_apply, apply_ite, e.apply_eq_iff_eq,
      -Fintype.sum_sum_type] using h
  -- `R (1 ⊕ G)` has the inverse `(1 ⊕ G') R'`, so its determinant is a unit.
  have h_unit : IsUnit (R * fromBlocks 1 0 0 G).det := by
    refine Matrix.isUnit_det_of_right_inverse (B := fromBlocks 1 0 0 G' * R') ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (fromBlocks 1 0 0 G), fromBlocks_multiply]
    simp [hGG', hRR']
  refine ⟨h_unit.unit, fun T ↦ ?_⟩
  have h_row : (of fun i j ↦ ⟨(y.map Subtype.val * QA.dualI) i (σ' j),
      Matrix.mul_apply_mem (fun i k ↦ (y i k).property) QA.mem_dualI i (σ' j)⟩ :
        Matrix b (b ⊕ m') O) = fromCols (of fun i j ↦ y i (σ j)).toCols₁
          (fromCols 0 (fromCols (of fun i j ↦ y i (σ j)).toCols₂ 0)) * R := by
    ext i j
    simp [R, QF, e, Matrix.mul_apply, Fintype.sum_sum_type, ← Equiv.sum_comp σ]
  have h_pt : (of fun i j ↦ (fromCols QX.K (fromCols QX.I QX.L) * T * QF) i (σ' j)) =
      G.map Subtype.val * T.submatrix id e * R.map Subtype.val := by
    have hR : R.map Subtype.val = QF.submatrix e σ' := by
      ext
      simp [R]
    have hG : G.map Subtype.val = fromCols QX.K (fromCols QX.I QX.L) := by
      ext
      simp [G]
    rw [hR, hG, Matrix.mul_assoc _ (T.submatrix id e), submatrix_mul_equiv, Matrix.mul_assoc]
    ext i j
    simp only [of_apply, Matrix.mul_apply, submatrix_apply, id_eq]
  rw [h_row, h_pt, standardRowDatum_mul_mul O χ _ hRR' hGG' hG'G, IsUnit.unit_spec]

open scoped Classical in
/-- **The standard row datum in two integral frames.** Let `Q_A` be an integral frame of `n′`
with core `n` along a line, and `Q_X` one of `m′` with core `m` along a line, with
`σ′ : b ⊕ m′ ≃ n′` and `σ : b ⊕ m ≃ n`. Let `y` be an integral `b × n` matrix. There is a unit
`u` of `O` such that the datum of `y I_A^∨` (read in the coordinates `σ′`) at `P_X T Q_A^∨` is
`χ⁻¹(u) χ⁻¹(α) χ⁻¹(c₃)` times the datum of `y` at `Y` (both read in the coordinates `σ`) if `r`,
`c₂` and `v` are integral, and `0` otherwise. Here `P_X = (K | I | L)` is the frame of `Q_X`,
`Q_A^∨ = (K^∨; I^∨; L^∨)` the dual frame of `Q_A`, and `T` the block triangular matrix with rows
`(α, r, c₂)`, `(0, Y, v)` and `(0, 0, c₃)` in the blocks of lines and cores; `χ⁻¹` is extended by
zero off `O`. -/
theorem exists_standardRowDatum_integralFrame_triangular_eq (QA : TauCeti.IntegralFrame O n' n Unit)
    (QX : TauCeti.IntegralFrame O m' m Unit) (σ' : b ⊕ m' ≃ n') (σ : b ⊕ m ≃ n)
    (y : Matrix b n O) :
    ∃ u : Oˣ, ∀ (α c₂ c₃ : A) (r : n → A) (Y : Matrix m n A) (v : m → A),
      O.standardRowDatum χ
          (of fun i j ↦ ⟨(y.map Subtype.val * QA.dualI) i (σ' j),
            Matrix.mul_apply_mem (fun i k ↦ (y i k).property) QA.mem_dualI i (σ' j)⟩)
          (of fun i j ↦ (QX.K * of (fun _ _ ↦ α) * QA.dualK +
            (QX.K * of (fun _ j ↦ r j) + QX.I * Y) * QA.dualI +
              (QX.K * of (fun _ _ ↦ c₂) + QX.I * of (fun i _ ↦ v i) + QX.L * of (fun _ _ ↦ c₃)) *
                QA.dualL : Matrix m' n' A) i (σ' j)) =
        (χ u)⁻¹ * ((if (∀ j, r j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O then 1 else 0) *
          O.invExtend χ α * O.invExtend χ c₃ *
            O.standardRowDatum χ (of fun i j ↦ y i (σ j)) (of fun i j ↦ Y i (σ j))) := by
  obtain ⟨u, hu⟩ := O.exists_standardRowDatum_integralFrame_mul_eq χ QA QX σ' σ y
  refine ⟨u, fun α c₂ c₃ r Y v ↦ ?_⟩
  -- The point is `P_X T Q_A^∨` for the block triangular `T`, multiplying out the blocks.
  set T : Matrix (Unit ⊕ (m ⊕ Unit)) (Unit ⊕ (n ⊕ Unit)) A :=
    fromRows (fromCols (of fun _ _ ↦ α) (fromCols (of fun _ j ↦ r j) (of fun _ _ ↦ c₂)))
      (fromRows (fromCols 0 (fromCols Y (of fun i _ ↦ v i)))
        (fromCols 0 (fromCols 0 (of fun _ _ ↦ c₃))))
  have h_blocks : QX.K * of (fun _ _ ↦ α) * QA.dualK +
      (QX.K * of (fun _ j ↦ r j) + QX.I * Y) * QA.dualI +
        (QX.K * of (fun _ _ ↦ c₂) + QX.I * of (fun i _ ↦ v i) + QX.L * of (fun _ _ ↦ c₃)) *
          QA.dualL = fromCols QX.K (fromCols QX.I QX.L) * T *
            fromRows QA.dualK (fromRows QA.dualI QA.dualL) := by
    simp only [T, fromCols_mul_fromRows, mul_fromCols, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  -- In the columns `σ.frameCore`, `T` has the block triangular shape of
  -- `standardRowDatum_triangular`.
  have hT : T.submatrix id σ.frameCore = fromRows (of fun _ : Unit ↦ Sum.elim
      (fun j ↦ r (σ (.inl j))) (Sum.elim (fun _ ↦ α) (Sum.elim (fun j ↦ r (σ (.inr j)))
        fun _ ↦ c₂))) (fromRows (fromCols (of fun i j ↦ Y i (σ (.inl j)))
          (fromCols 0 (fromCols (of fun i j ↦ Y i (σ (.inr j))) (of fun i _ ↦ v i))))
          (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃)))) := by
    ext i j
    rcases i with _ | i | _ <;> rcases j with j | _ | j | _ <;> simp [T]
  have h_core : (fromCols (of fun i j ↦ Y i (σ (.inl j))) (of fun i j ↦ Y i (σ (.inr j))) :
      Matrix m (b ⊕ m) A) = of fun i j ↦ Y i (σ j) := by
    ext i (j | j) <;> simp
  have h_cond : ((∀ j, r (σ (.inl j)) ∈ O) ∧ (∀ j, r (σ (.inr j)) ∈ O) ∧ c₂ ∈ O ∧
      ∀ i, v i ∈ O) ↔ (∀ j, r j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O := by
    rw [← and_assoc, ← Sum.forall (p := fun j ↦ r (σ j) ∈ O), σ.forall_congr_left]
    simp only [Equiv.apply_symm_apply]
  rw [h_blocks, hu, hT, standardRowDatum_triangular, h_core]
  simp only [h_cond]

end Subring
