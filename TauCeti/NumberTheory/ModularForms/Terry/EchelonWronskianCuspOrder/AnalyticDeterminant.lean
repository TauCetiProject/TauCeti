/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.EchelonWronskianCuspOrder.BasisChange
public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Analytic realization of a finite-principal-part determinant

Each row is first multiplied by a sufficiently large power of the cusp parameter. The resulting
entries have ordinary Taylor `q`-expansions, and the expansion of their actual determinant is the
determinant of those expansions. The product of the row twists is then factored back out. This is
the analytic bridge from normally convergent finite-principal-part entries to the formal Laurent
determinant; no nonvanishing or expected leading coefficient is assumed here.
-/

public noncomputable section

open Filter Finset Function Matrix ModularForm Topology
open UpperHalfPlane
open scoped Manifold

namespace TauCeti.EchelonWronskian

/-- Pointwise determinant of a matrix of functions on the upper half-plane. -/
@[expose]
public def functionMatrixDet {n : ℕ} (F : Matrix (Fin n) (Fin n) (ℍ → ℂ)) : ℍ → ℂ :=
  fun τ ↦ (Matrix.of fun i j ↦ F i j τ).det

private theorem analyticAt_cuspFunction_const (h : ℝ) (c : ℂ) :
    AnalyticAt ℂ (cuspFunction h (fun _ : ℍ ↦ c)) 0 := by
  have hlim : Filter.limUnder (𝓝[≠] (0 : ℂ))
      (((fun _ ↦ c : ℍ → ℂ) ∘ ofComplex) ∘ Periodic.invQParam h) = c :=
    Filter.Tendsto.limUnder_eq tendsto_const_nhds
  have hcusp : cuspFunction h (fun _ : ℍ ↦ c) = fun _ ↦ c := by
    rw [cuspFunction, Periodic.cuspFunction, hlim]
    exact Function.update_eq_self 0 (fun _ ↦ c)
  rw [hcusp]
  exact analyticAt_const

private theorem analyticAt_cuspFunction_add {h : ℝ} {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (hg : AnalyticAt ℂ (cuspFunction h g) 0) :
    AnalyticAt ℂ (cuspFunction h (f + g)) 0 := by
  rw [cuspFunction_add hf.continuousAt hg.continuousAt]
  exact hf.add hg

private theorem analyticAt_cuspFunction_mul {h : ℝ} {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0)
    (hg : AnalyticAt ℂ (cuspFunction h g) 0) :
    AnalyticAt ℂ (cuspFunction h (f * g)) 0 := by
  rw [cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg

private theorem analyticAt_cuspFunction_smul {h : ℝ} {f : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (c : ℂ) :
    AnalyticAt ℂ (cuspFunction h (c • f)) 0 := by
  rw [cuspFunction_smul hf.continuousAt]
  exact hf.const_smul

private theorem analyticAt_cuspFunction_prod {ι : Type*} (s : Finset ι) (h : ℝ)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (F i)) 0) :
    AnalyticAt ℂ (cuspFunction h (∏ i ∈ s, F i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change AnalyticAt ℂ (cuspFunction h (fun _ : ℍ ↦ 1)) 0
      exact analyticAt_cuspFunction_const h 1
  | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact analyticAt_cuspFunction_mul (hF i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private theorem qExpansion_prod {ι : Type*} (s : Finset ι) (h : ℝ)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (F i)) 0) :
    qExpansion h (∏ i ∈ s, F i) = ∏ i ∈ s, qExpansion h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qExpansion_one]
  | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      rw [qExpansion_mul (hF i (Finset.mem_insert_self i s))
        (analyticAt_cuspFunction_prod s h F
          (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))),
        ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))]

private theorem qExpansion_sum {ι : Type*} (s : Finset ι) (h : ℝ)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (F i)) 0) :
    AnalyticAt ℂ (cuspFunction h (∑ i ∈ s, F i)) 0 ∧
      qExpansion h (∑ i ∈ s, F i) = ∑ i ∈ s, qExpansion h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      constructor
      · change AnalyticAt ℂ (cuspFunction h (fun _ : ℍ ↦ 0)) 0
        exact analyticAt_cuspFunction_const h 0
      · simp [qExpansion_zero]
  | insert i s hi ih =>
      have hFi := hF i (Finset.mem_insert_self i s)
      have hFs : ∀ j ∈ s, AnalyticAt ℂ (cuspFunction h (F j)) 0 :=
        fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
      rcases ih hFs with ⟨hmer, hexp⟩
      constructor
      · simpa [Finset.sum_insert hi] using analyticAt_cuspFunction_add hFi hmer
      · rw [Finset.sum_insert hi, Finset.sum_insert hi, qExpansion_add hFi hmer, hexp]

/-- Ordinary `q`-expansion commutes with a finite determinant of cusp-analytic entries. -/
theorem qExpansion_functionMatrixDet {n : ℕ} (h : ℝ)
    (F : Matrix (Fin n) (Fin n) (ℍ → ℂ))
    (hF : ∀ i j, AnalyticAt ℂ (cuspFunction h (F i j)) 0) :
    qExpansion h (functionMatrixDet F) =
      (Matrix.of fun i j ↦ qExpansion h (F i j)).det := by
  classical
  let T : Equiv.Perm (Fin n) → ℍ → ℂ := fun σ ↦
    (Equiv.Perm.sign σ : ℂ) • ∏ i, F (σ i) i
  have hT : ∀ σ, AnalyticAt ℂ (cuspFunction h (T σ)) 0 := by
    intro σ
    have hp : AnalyticAt ℂ (cuspFunction h (∏ i, F (σ i) i)) 0 :=
      analyticAt_cuspFunction_prod Finset.univ h (fun i ↦ F (σ i) i)
        (fun i _ ↦ hF (σ i) i)
    simpa [T] using analyticAt_cuspFunction_smul hp (Equiv.Perm.sign σ : ℂ)
  have hfun : functionMatrixDet F = ∑ σ, T σ := by
    funext τ
    simp [functionMatrixDet, Matrix.det_apply', T, smul_eq_mul]
  rw [hfun]
  have hsum := (qExpansion_sum (Finset.univ : Finset (Equiv.Perm (Fin n))) h T
    (fun σ _ ↦ hT σ)).2
  rw [hsum, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ hσ
  have hp : AnalyticAt ℂ (cuspFunction h (∏ i, F (σ i) i)) 0 :=
    analyticAt_cuspFunction_prod Finset.univ h (fun i ↦ F (σ i) i)
      (fun i _ ↦ hF (σ i) i)
  rw [show T σ = (Equiv.Perm.sign σ : ℂ) • ∏ i, F (σ i) i by rfl,
    qExpansion_smul hp,
    qExpansion_prod Finset.univ h (fun i ↦ F (σ i) i) (fun i _ ↦ hF (σ i) i)]
  simp [Algebra.smul_def]

/-- Multiply row `i` by a cusp-parameter power removing its supplied finite principal part. -/
def rowTwist {n : ℕ} (h : ℝ) (pole : Fin n → ℕ)
    (F : Matrix (Fin n) (Fin n) (ℍ → ℂ)) : Matrix (Fin n) (Fin n) (ℍ → ℂ) :=
  Matrix.of fun i j τ ↦ Function.Periodic.qParam h τ ^ pole i * F i j τ

/-- The row-twisted determinant is the original determinant times the total cusp-parameter
power. -/
theorem functionMatrixDet_rowTwist {n : ℕ} (h : ℝ) (pole : Fin n → ℕ)
    (F : Matrix (Fin n) (Fin n) (ℍ → ℂ)) :
    functionMatrixDet (rowTwist h pole F) = fun (τ : ℍ) ↦
      Function.Periodic.qParam h τ ^ (∑ i, pole i) * functionMatrixDet F τ := by
  funext τ
  have hprod : (∏ i, Function.Periodic.qParam h τ ^ pole i) =
      Function.Periodic.qParam h τ ^ (∑ i, pole i) := by
    simpa using Finset.prod_pow_eq_pow_sum Finset.univ pole
      (Function.Periodic.qParam h τ)
  let v : Fin n → ℂ := fun i ↦ Function.Periodic.qParam h τ ^ pole i
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ F i j τ
  change (Matrix.of fun i j ↦ v i * A i j).det =
    Function.Periodic.qParam h τ ^ (∑ i, pole i) * A.det
  calc
    _ = (∏ i, v i) * A.det := Matrix.det_mul_column v A
    _ = _ := by simpa [v] using congrArg (fun z : ℂ ↦ z * A.det) hprod

/-- After finite row pole removal, the actual determinant has the determinant of the entry
Taylor expansions as its `q`-expansion. -/
theorem qExpansion_rowTwist_det {n : ℕ} (h : ℝ) (pole : Fin n → ℕ)
    (F : Matrix (Fin n) (Fin n) (ℍ → ℂ))
    (hF : ∀ i j, AnalyticAt ℂ (cuspFunction h (rowTwist h pole F i j)) 0) :
    qExpansion h (fun τ ↦
        Function.Periodic.qParam h τ ^ (∑ i, pole i) * functionMatrixDet F τ) =
      (Matrix.of fun i j ↦ qExpansion h (rowTwist h pole F i j)).det := by
  rw [← functionMatrixDet_rowTwist h pole F]
  exact qExpansion_functionMatrixDet h (rowTwist h pole F) hF

/-- Laurent matrix obtained from the ordinary Taylor expansions after removing the supplied pole
in each row. -/
def rowFinitePartLaurentMatrix {n : ℕ} (h : ℝ) (pole : Fin n → ℕ)
    (F : Matrix (Fin n) (Fin n) (ℍ → ℂ)) :
    Matrix (Fin n) (Fin n) (LaurentSeries ℂ) :=
  Matrix.of fun i j ↦ HahnSeries.single (-(pole i : ℤ)) 1 *
    HahnSeries.ofPowerSeries ℤ ℂ (qExpansion h (rowTwist h pole F i j))

/-- The formal Laurent determinant of the actual entries is the Taylor expansion of the
pole-removed actual determinant, shifted back by the total pole order. -/
theorem det_rowFinitePartLaurentMatrix {n : ℕ} (h : ℝ) (pole : Fin n → ℕ)
    (F : Matrix (Fin n) (Fin n) (ℍ → ℂ))
    (hF : ∀ i j, AnalyticAt ℂ (cuspFunction h (rowTwist h pole F i j)) 0) :
    (rowFinitePartLaurentMatrix h pole F).det =
      HahnSeries.single (-((∑ i, pole i : ℕ) : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ ℂ
          (qExpansion h (fun τ ↦ Function.Periodic.qParam h τ ^ (∑ i, pole i) *
            functionMatrixDet F τ)) := by
  let Q : Matrix (Fin n) (Fin n) (PowerSeries ℂ) :=
    Matrix.of fun i j ↦ qExpansion h (rowTwist h pole F i j)
  have hdet := det_shiftedLaurentMatrix (fun i ↦ -(pole i : ℤ)) Q
  have hsum : (∑ i, -(pole i : ℤ)) = -((∑ i, pole i : ℕ) : ℤ) := by simp
  have hmatrix : rowFinitePartLaurentMatrix h pole F =
      shiftedLaurentMatrix (fun i ↦ -(pole i : ℤ)) Q := by
    ext i j
    simp [rowFinitePartLaurentMatrix, Q]
  rw [hmatrix, hdet, hsum, qExpansion_rowTwist_det h pole F hF]

/-- Native Taylor convergence gives a convergent expansion of the pole-removed actual
determinant. -/
theorem hasSum_rowTwist_det {n : ℕ} {h : ℝ} (hh : 0 < h) (pole : Fin n → ℕ)
    (F : Matrix (Fin n) (Fin n) (ℍ → ℂ))
    (hF : ∀ i j, AnalyticAt ℂ (cuspFunction h (rowTwist h pole F i j)) 0)
    (hper : Periodic
      ((functionMatrixDet (rowTwist h pole F)) ∘ UpperHalfPlane.ofComplex) h)
    (hhol : MDiff (functionMatrixDet (rowTwist h pole F)))
    (hbdd : IsBoundedAtImInfty (functionMatrixDet (rowTwist h pole F))) (τ : ℍ) :
    HasSum (fun m : ℕ ↦
      ((Matrix.of fun i j ↦ qExpansion h (rowTwist h pole F i j)).det).coeff m *
        Function.Periodic.qParam h τ ^ m)
      (Function.Periodic.qParam h τ ^ (∑ i, pole i) * functionMatrixDet F τ) := by
  have hsum := UpperHalfPlane.hasSum_qExpansion hh hper hhol hbdd τ
  rw [qExpansion_functionMatrixDet h (rowTwist h pole F) hF,
    congrFun (functionMatrixDet_rowTwist h pole F) τ] at hsum
  exact hsum

end TauCeti.EchelonWronskian

end
