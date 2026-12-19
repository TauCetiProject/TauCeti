/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.AnalyticDeterminant

/-!
# Changing-weight Serre jets

This file builds the actual changing-weight Serre jet from Lean's general `Function.iterate`
on a state recording the current derivative index.  It proves covariance under an arbitrary
constant row change.  Consequently the actual Wronskian, not merely its formal Laurent
expansion, is multiplied by the determinant of the row-change matrix.
-/

public noncomputable section

open Finset Matrix ModularForm
open UpperHalfPlane
open scoped Manifold MatrixGroups

namespace TauCeti.EchelonWronskian

/-- Constant change of the row basis of a family of functions. -/
@[expose]
public def rowChange {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (F : Fin n → ℍ → ℂ) :
    Fin n → ℍ → ℂ :=
  fun i => ∑ r, U i r • F r

/-- The actual matrix whose columns are successive changing-weight Serre derivatives. -/
@[expose]
public def serreJetMatrix {n : ℕ} (weight : ℂ) (F : Fin n → ℍ → ℂ) :
    Matrix (Fin n) (Fin n) (ℍ → ℂ) :=
  Matrix.of fun i j =>
    ((fun p : ℕ × (ℍ → ℂ) =>
      (p.1 + 1, Derivative.serreDerivative (weight + 2 * p.1) p.2))^[j.1] (0, F i)).2

/-- The integral slash weight of column `j` in the changing-weight Serre jet. -/
@[expose]
public def serreJetWeight (k : ℤ) (j : ℕ) : ℤ := k + 2 * j

/-- Slash every column of a Serre jet by its actual changing weight. -/
@[expose]
public def slashSerreJetMatrix {n : ℕ} (k : ℤ) (γ : SL(2, ℤ))
    (F : Fin n → ℍ → ℂ) : Matrix (Fin n) (Fin n) (ℍ → ℂ) :=
  Matrix.of fun i j => serreJetMatrix (k : ℂ) F i j ∣[serreJetWeight k j] γ

/-- A vector-valued automorphy law implies the corresponding row covariance of every
changing-weight Serre-jet column. -/
theorem slashSerreJetMatrix_eq_mul_of_automorphy {n : ℕ} (k : ℤ)
    (rho : Matrix (Fin n) (Fin n) ℂ) (F : Fin n → ℍ → ℂ) (hF : ∀ i, MDiff (F i))
    (γ : SL(2, ℤ)) (hauto : ∀ i, F i ∣[k] γ = ∑ r, rho i r • F r) :
    slashSerreJetMatrix k γ F =
      (Matrix.of fun i r => fun _ : ℍ => rho i r) * serreJetMatrix (k : ℂ) F := by
  classical
  ext i j τ
  let step : ℕ × (ℍ → ℂ) → ℕ × (ℍ → ℂ) := fun p =>
    (p.1 + 1, Derivative.serreDerivative ((k : ℂ) + 2 * p.1) p.2)
  have hfst (m : ℕ) (G : ℍ → ℂ) : (step^[m] (0, G)).1 = m := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        change (step^[m] (0, G)).1 + 1 = m + 1
        exact congrArg (· + 1) ih
  have hdiff (m : ℕ) {G : ℍ → ℂ} (hG : MDiff G) : MDiff (step^[m] (0, G)).2 := by
    induction m with
    | zero => simpa
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        simpa only [step, hfst] using Derivative.serreDerivative_mdifferentiable _ ih
  have hslash (m : ℕ) :
      (step^[m] (0, F i)).2 ∣[k + 2 * m] γ =
        (step^[m] (0, F i ∣[k] γ)).2 := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        simp only [step, hfst]
        change
          Derivative.serreDerivative ((k : ℂ) + 2 * m) (step^[m] (0, F i)).2
              ∣[k + 2 * ((m + 1 : ℕ) : ℤ)] γ =
            Derivative.serreDerivative ((k : ℂ) + 2 * m)
              (step^[m] (0, F i ∣[k] γ)).2
        have hstep := Derivative.serreDerivative_slash_equivariant
          (k := k + 2 * (m : ℤ)) (F := (step^[m] (0, F i)).2)
          (hdiff m (hF i)) (γ := γ)
        rw [ih] at hstep
        convert hstep using 1 <;> push_cast <;> ring
  have hsmul (m : ℕ) (c : ℂ) {G : ℍ → ℂ} (hG : MDiff G) :
      (step^[m] (0, c • G)).2 = c • (step^[m] (0, G)).2 := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        simp only [step, hfst]
        rw [ih, Derivative.serreDerivative_smul _ c (hdiff m hG)]
  have hadd (m : ℕ) {G H : ℍ → ℂ} (hG : MDiff G) (hH : MDiff H) :
      (step^[m] (0, G + H)).2 = (step^[m] (0, G)).2 + (step^[m] (0, H)).2 := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply']
        simp only [step, hfst]
        rw [ih, Derivative.serreDerivative_add _ (hdiff m hG) (hdiff m hH)]
  have hsum (m : ℕ) :
      (step^[m] (0, ∑ r, rho i r • F r)).2 =
        ∑ r, rho i r • (step^[m] (0, F r)).2 := by
    induction (univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
        have hz := hsmul m 0 (G := fun _ : ℍ => 0) mdifferentiable_const
        simpa using hz
    | @insert r s hr ih =>
        rw [sum_insert hr, sum_insert hr,
          hadd m ((hF r).const_smul (rho i r))
            (MDifferentiable.sum fun a ha => (hF a).const_smul (rho i a)),
          hsmul m (rho i r) (hF r), ih]
  simp only [slashSerreJetMatrix, Matrix.of_apply, serreJetWeight, serreJetMatrix]
  change ((step^[j.1] (0, F i)).2 ∣[k + 2 * j.1] γ) τ = _
  rw [congrFun (hslash j.1) τ, hauto i]
  simpa [serreJetMatrix, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul, step] using
    congrFun (hsum j.1) τ

/-- Serre jets commute with every constant row change. -/
theorem serreJetMatrix_rowChange {n : ℕ} (weight : ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (F : Fin n → ℍ → ℂ) (hF : ∀ i, MDiff (F i)) :
    serreJetMatrix weight (rowChange U F) =
      (Matrix.of fun i r => fun _ : ℍ => U i r) * serreJetMatrix weight F := by
  classical
  ext i j τ
  let step : ℕ × (ℍ → ℂ) → ℕ × (ℍ → ℂ) := fun p =>
    (p.1 + 1, Derivative.serreDerivative (weight + 2 * p.1) p.2)
  have hfst (m : ℕ) (G : ℍ → ℂ) : (step^[m] (0, G)).1 = m := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        change (step^[m] (0, G)).1 + 1 = m + 1
        exact congrArg (· + 1) ih
  have hdiff (m : ℕ) {G : ℍ → ℂ} (hG : MDiff G) : MDiff (step^[m] (0, G)).2 := by
    induction m with
    | zero => simpa
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        simpa only [step, hfst] using Derivative.serreDerivative_mdifferentiable _ ih
  have hsmul (m : ℕ) (c : ℂ) {G : ℍ → ℂ} (hG : MDiff G) :
      (step^[m] (0, c • G)).2 = c • (step^[m] (0, G)).2 := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        simp only [step, hfst]
        rw [ih, Derivative.serreDerivative_smul _ c (hdiff m hG)]
  have hadd (m : ℕ) {G H : ℍ → ℂ} (hG : MDiff G) (hH : MDiff H) :
      (step^[m] (0, G + H)).2 = (step^[m] (0, G)).2 + (step^[m] (0, H)).2 := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply']
        simp only [step, hfst]
        rw [ih, Derivative.serreDerivative_add _ (hdiff m hG) (hdiff m hH)]
  have hsum (m : ℕ) :
      (step^[m] (0, ∑ r, U i r • F r)).2 =
        ∑ r, U i r • (step^[m] (0, F r)).2 := by
    induction (univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
        have hz := hsmul m 0 (G := fun _ : ℍ => 0) mdifferentiable_const
        simpa using hz
    | @insert r s hr ih =>
        rw [sum_insert hr, sum_insert hr,
          hadd m ((hF r).const_smul (U i r))
            (MDifferentiable.sum fun a ha => (hF a).const_smul (U i a)),
          hsmul m (U i r) (hF r), ih]
  simpa [serreJetMatrix, rowChange, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul, step] using
    congrFun (hsum j.1) τ

/-- The actual changing-weight Serre Wronskian. -/
@[expose]
public def serreWronskian {n : ℕ} (weight : ℂ) (F : Fin n → ℍ → ℂ) : ℍ → ℂ :=
  functionMatrixDet (serreJetMatrix weight F)

/-- Taking the pointwise determinant commutes with slashing its columns by their respective
weights, with the determinant carrying the sum of those weights. -/
theorem functionMatrixDet_slash_columns {n : ℕ} (weight : Fin n → ℤ)
    (γ : SL(2, ℤ)) (F : Matrix (Fin n) (Fin n) (ℍ → ℂ)) :
    functionMatrixDet (Matrix.of fun i j => F i j ∣[weight j] γ) =
      functionMatrixDet F ∣[∑ j, weight j] γ := by
  classical
  let T : Equiv.Perm (Fin n) → ℍ → ℂ :=
    fun σ => Equiv.Perm.sign σ • ∏ j, F (σ j) j
  let Tslash : Equiv.Perm (Fin n) → ℍ → ℂ :=
    fun σ => Equiv.Perm.sign σ • ∏ j, F (σ j) j ∣[weight j] γ
  have hdet : functionMatrixDet F = ∑ σ, T σ := by
    ext τ
    simp [functionMatrixDet, Matrix.det_apply, T, Pi.smul_apply]
  have hdetSlash :
      functionMatrixDet (Matrix.of fun i j => F i j ∣[weight j] γ) = ∑ σ, Tslash σ := by
    ext τ
    simp [functionMatrixDet, Matrix.det_apply, Tslash, Pi.smul_apply]
  rw [hdet, hdetSlash, SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [T, Tslash, ModularForm.SL_smul_slash]
  congr 1
  symm
  simpa [ModularForm.SL_slash] using
    (ModularForm.prod_slash_sum_weights
      (k := weight) (g := (γ : GL (Fin 2) ℝ))
      (f := fun j => F (σ j) j) (s := (univ : Finset (Fin n))))

/-- A constant matrix on the left multiplies the pointwise function determinant by its
determinant. -/
theorem functionMatrixDet_const_mul {n : ℕ} (rho : Matrix (Fin n) (Fin n) ℂ)
    (F : Matrix (Fin n) (Fin n) (ℍ → ℂ)) :
    functionMatrixDet ((Matrix.of fun i r => fun _ : ℍ => rho i r) * F) =
      rho.det • functionMatrixDet F := by
  classical
  ext τ
  simp only [functionMatrixDet, Pi.smul_apply, smul_eq_mul]
  rw [show (Matrix.of fun i j =>
      (((Matrix.of fun i r => fun _ : ℍ => rho i r) * F) i j) τ) =
      rho * Matrix.of (fun i j => F i j τ) by
        ext i j
        simp [Matrix.mul_apply]]
  exact Matrix.det_mul rho (Matrix.of fun i j => F i j τ)

/-- The vector-valued automorphy law itself, rather than a postulated determinant covariance,
gives the exact determinant multiplier of the actual changing-weight Serre Wronskian. -/
theorem serreWronskian_slash_eq_det_smul_of_automorphy {n : ℕ} (k : ℤ)
    (rho : Matrix (Fin n) (Fin n) ℂ) (F : Fin n → ℍ → ℂ) (hF : ∀ i, MDiff (F i))
    (γ : SL(2, ℤ)) (hauto : ∀ i, F i ∣[k] γ = ∑ r, rho i r • F r) :
    serreWronskian (k : ℂ) F ∣[∑ j : Fin n, serreJetWeight k j] γ =
      rho.det • serreWronskian (k : ℂ) F := by
  rw [serreWronskian, ← functionMatrixDet_slash_columns
    (fun j : Fin n => serreJetWeight k j) γ (serreJetMatrix (k : ℂ) F)]
  change functionMatrixDet (slashSerreJetMatrix k γ F) = _
  rw [slashSerreJetMatrix_eq_mul_of_automorphy k rho F hF γ hauto,
    functionMatrixDet_const_mul]

/-- The sum of the changing Serre-jet column weights is `n * k + n * (n - 1)`. -/
theorem sum_serreJetWeight (n : ℕ) (k : ℤ) :
    ∑ j : Fin n, serreJetWeight k j =
      (n : ℤ) * k + (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have hcast :
          (∑ i : Fin n, serreJetWeight k i.castSucc) =
            ∑ i : Fin n, serreJetWeight k i := by
        apply Finset.sum_congr rfl
        intro i _
        simp [serreJetWeight]
      rw [hcast, ih]
      simp only [serreJetWeight, Fin.val_last]
      push_cast
      ring

/-- Closed-weight form of the determinant multiplier: the Wronskian has weight
`n * k + n * (n - 1)`. -/
theorem serreWronskian_slash_eq_det_smul_of_automorphy_closed_weight {n : ℕ} (k : ℤ)
    (rho : Matrix (Fin n) (Fin n) ℂ) (F : Fin n → ℍ → ℂ) (hF : ∀ i, MDiff (F i))
    (γ : SL(2, ℤ)) (hauto : ∀ i, F i ∣[k] γ = ∑ r, rho i r • F r) :
    serreWronskian (k : ℂ) F ∣[(n : ℤ) * k + (n : ℤ) * ((n : ℤ) - 1)] γ =
      rho.det • serreWronskian (k : ℂ) F := by
  rw [← sum_serreJetWeight n k]
  exact serreWronskian_slash_eq_det_smul_of_automorphy k rho F hF γ hauto

/-- A constant row change multiplies the actual Serre Wronskian by its determinant. -/
theorem serreWronskian_rowChange {n : ℕ} (weight : ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (F : Fin n → ℍ → ℂ) (hF : ∀ i, MDiff (F i)) :
    serreWronskian weight (rowChange U F) = U.det • serreWronskian weight F := by
  classical
  ext τ
  simp only [serreWronskian, functionMatrixDet, Pi.smul_apply, smul_eq_mul]
  rw [serreJetMatrix_rowChange weight U F hF]
  change (Matrix.of fun i j =>
      (((Matrix.of fun i r => fun _ : ℍ => U i r) * serreJetMatrix weight F) i j) τ).det =
    U.det * (Matrix.of fun i j => serreJetMatrix weight F i j τ).det
  rw [show (Matrix.of fun i j =>
      (((Matrix.of fun i r => fun _ : ℍ => U i r) * serreJetMatrix weight F) i j) τ) =
      U * Matrix.of (fun i j => serreJetMatrix weight F i j τ) by
        ext i j
        simp [Matrix.mul_apply]]
  exact Matrix.det_mul U (Matrix.of fun i j => serreJetMatrix weight F i j τ)

end TauCeti.EchelonWronskian

end
