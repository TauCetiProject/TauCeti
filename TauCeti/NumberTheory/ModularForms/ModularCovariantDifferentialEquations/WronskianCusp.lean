/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.CuspIndicial
public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Leading cusp terms of changing-weight Serre Wronskians

The initial analytic cusp germs determine the germs of every Serre iterate.
Taking their determinant gives an analytic germ whose constant term is the product
of the initial leading coefficients and the Vandermonde of the total exponents.
-/

public noncomputable section
open Filter UpperHalfPlane Matrix
open scoped Topology
namespace TauCeti
namespace ModularCovariantDifferentialEquations

/-- The determinant of the analytic cusp germs forced by the Serre recurrence. -/
def serreWronskianCuspGerm {s : ℕ} (k : ℤ) (n : Fin s → ℤ) (r : Fin s → ℂ)
    (v : Fin s → ℂ → ℂ) (q : ℂ) : ℂ :=
  (Matrix.of fun i j : Fin s ↦ shiftedSerreCuspGerm k (n i) (r i) (v i) j q).det

private theorem det_serreIndicialFactorEval {s : ℕ} (k : ℤ) (x : Fin s → ℂ) :
    (Matrix.of fun i j : Fin s ↦ serreIndicialFactorEval k j (x i)).det =
      (Matrix.vandermonde x).det := by
  let p : ℕ → Polynomial ℂ := fun j ↦
    ∏ t ∈ Finset.range j,
      (Polynomial.X - Polynomial.C (((k + 2 * (t : ℤ) : ℤ) : ℂ) / 12))
  have hdeg (j : Fin s) : (p j).natDegree = j := by
    simp [p, Polynomial.natDegree_prod_of_monic, Polynomial.monic_X_sub_C]
  have hmonic (j : Fin s) : (p j).Monic :=
    Polynomial.monic_prod_X_sub_C _ _
  have heval (j : ℕ) (z : ℂ) : (p j).eval z = serreIndicialFactorEval k j z := by
    induction j with
    | zero => simp [p]
    | succ j ih =>
        simp only [p, Finset.prod_range_succ, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          serreIndicialFactorEval_succ]
        rw [← ih]
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x (fun j ↦ p j)
    hdeg hmonic
  simpa only [heval] using h.symm

/-- The leading normalized cusp coefficient is independent of the Serre weight. -/
theorem serreWronskianCuspGerm_apply_zero {s : ℕ} (k : ℤ) (n : Fin s → ℤ)
    (r : Fin s → ℂ) (v : Fin s → ℂ → ℂ) :
    serreWronskianCuspGerm k n r v 0 =
      (∏ i, v i 0) * (Matrix.vandermonde fun i ↦ (n i : ℂ) + r i).det := by
  simp only [serreWronskianCuspGerm, shiftedSerreCuspGerm_apply_zero]
  simp_rw [mul_comm _ (v _ 0)]
  have h := Matrix.det_mul_column (fun i ↦ v i 0)
    (Matrix.of fun i j : Fin s ↦ serreIndicialFactorEval k j ((n i : ℂ) + r i))
  simp only [Matrix.of_apply] at h
  rw [h, det_serreIndicialFactorEval]

/-- Nonzero initial leading coefficients and distinct total exponents prevent leading
cancellation in the actual Serre cusp determinant. -/
theorem serreWronskianCuspGerm_apply_zero_ne_zero {s : ℕ} (k : ℤ) (n : Fin s → ℤ)
    (r : Fin s → ℂ) (v : Fin s → ℂ → ℂ) (hv : ∀ i, v i 0 ≠ 0)
    (hx : Function.Injective fun i ↦ (n i : ℂ) + r i) :
    serreWronskianCuspGerm k n r v 0 ≠ 0 := by
  rw [serreWronskianCuspGerm_apply_zero]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hv i)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hx)

/-- Analytic initial cusp germs give an analytic normalized Wronskian germ. -/
theorem analyticAt_serreWronskianCuspGerm {s : ℕ} (k : ℤ) (n : Fin s → ℤ)
    (r : Fin s → ℂ) (v : Fin s → ℂ → ℂ) (hv : ∀ i, AnalyticAt ℂ (v i) 0) :
    AnalyticAt ℂ (serreWronskianCuspGerm k n r v) 0 := by
  have hj (i j : Fin s) := analyticAt_shiftedSerreCuspGerm_zero (k := k) (n := n i)
    (r := r i) (hv i) j
  have heq : serreWronskianCuspGerm k n r v = fun q ↦
      (Matrix.of fun i j : Fin s ↦ shiftedSerreCuspGerm k (n i) (r i) (v i) j q).det :=
    funext fun _ ↦ rfl
  rw [heq]
  simp_rw [Matrix.det_apply', Matrix.of_apply]
  fun_prop

/-- The normalized germ represents the actual Wronskian after factoring the component
cusp prefactors on a punctured slit-plane neighbourhood. -/
theorem eventually_cuspFunction_modularWronskian_eq {s : ℕ} (k : ℤ)
    (n : Fin s → ℤ) (r : Fin s → ℂ) (F : Fin s → ℍ → ℂ) (v : Fin s → ℂ → ℂ)
    (hF : ∀ i, HasShiftedCuspGerm (n i) (r i) (F i) (v i)) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Complex.slitPlane →
      cuspFunction 1 (modularWronskian k F) q =
        (∏ i, cuspPrefactor (n i) (r i) q) * serreWronskianCuspGerm k n r v q := by
  have hrep : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ i j : Fin s, q ∈ Complex.slitPlane →
      IsCuspRep (n i) (r i) (serreIter k j (F i))
        (shiftedSerreCuspGerm k (n i) (r i) (v i) j) q :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      (hF i).eventually_isCuspRep_shiftedSerreCuspGerm k j
  filter_upwards [hrep] with q hq hslit
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero hslit
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0, modularWronskian_apply]
  have hm : (Matrix.of fun i j : Fin s ↦ serreIter k j (F i)
      (ofComplex (Function.Periodic.invQParam 1 q))) =
      Matrix.of fun i j : Fin s ↦ cuspPrefactor (n i) (r i) q *
        shiftedSerreCuspGerm k (n i) (r i) (v i) j q := by
    ext i j
    simpa only [Matrix.of_apply, TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0] using
      (isCuspRep_iff _ _ _ _ _).mp (hq i j hslit)
  rw [hm]
  have h := Matrix.det_mul_column (fun i ↦ cuspPrefactor (n i) (r i) q)
    (Matrix.of fun i j : Fin s ↦ shiftedSerreCuspGerm k (n i) (r i) (v i) j q)
  simpa only [Matrix.of_apply, serreWronskianCuspGerm] using h

/-- Along the principal slit-plane cusp coordinate, the Wronskian divided by its
component prefactors tends to the Vandermonde leading coefficient. -/
theorem tendsto_cuspFunction_modularWronskian_div_prefactors {s : ℕ} (k : ℤ)
    (n : Fin s → ℤ) (r : Fin s → ℂ) (F : Fin s → ℍ → ℂ) (v : Fin s → ℂ → ℂ)
    (hF : ∀ i, HasShiftedCuspGerm (n i) (r i) (F i) (v i)) :
    Tendsto (fun q ↦ cuspFunction 1 (modularWronskian k F) q /
      ∏ i, cuspPrefactor (n i) (r i) q)
      (𝓝[Complex.slitPlane] (0 : ℂ))
      (𝓝 ((∏ i, v i 0) * (Matrix.vandermonde fun i ↦ (n i : ℂ) + r i).det)) := by
  have hsub : Complex.slitPlane ⊆ {0}ᶜ := fun q hq ↦
    Set.mem_compl_singleton_iff.mpr (Complex.slitPlane_ne_zero hq)
  have heq := (eventually_cuspFunction_modularWronskian_eq k n r F v hF).filter_mono
    (nhdsWithin_mono 0 hsub)
  have heq' : (fun q ↦ cuspFunction 1 (modularWronskian k F) q /
      ∏ i, cuspPrefactor (n i) (r i) q) =ᶠ[𝓝[Complex.slitPlane] 0]
      serreWronskianCuspGerm k n r v := by
    filter_upwards [heq, self_mem_nhdsWithin] with q hq hslit
    rw [hq hslit, mul_div_cancel_left₀ _
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        cuspPrefactor_ne_zero (n i) (r i) (Complex.slitPlane_ne_zero hslit))]
  have hcont := (analyticAt_serreWronskianCuspGerm k n r v fun i ↦
    ((hasShiftedCuspGerm_iff _ _ _ _).mp (hF i)).1).continuousAt
  have htend := hcont.tendsto
  rw [serreWronskianCuspGerm_apply_zero] at htend
  exact htend.mono_left nhdsWithin_le_nhds |>.congr' heq'.symm

end ModularCovariantDifferentialEquations
end TauCeti
