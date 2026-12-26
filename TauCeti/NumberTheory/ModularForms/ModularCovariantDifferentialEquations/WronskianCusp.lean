/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.CuspIndicial
public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian
public import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.LinearAlgebra.Matrix.Determinant.LinearFactors

/-!
# Leading cusp terms of changing-weight Serre Wronskians

The initial cusp germs `v i` with total exponents `n i + r i` determine the germs of every
Serre iterate. Their determinant `serreWronskianCuspGerm` has constant term the product of the
initial values `v i 0` and the Vandermonde determinant of the exponents `n i + r i`; it is
analytic at `0` when the `v i` are.

After dividing by the component prefactors, the cusp function of `TauCeti.modularWronskian`
agrees with this germ near `0` on the principal slit plane
(`eventually_cuspFunction_modularWronskian_eq`) and tends to its constant term
(`tendsto_cuspFunction_modularWronskian_div_prod_cuspPrefactor`). When the exponents are distinct
and the initial values nonzero, this constant term is nonzero, so it determines the leading cusp
exponent of the Wronskian.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, §2.4, equations (15)–(16) and Lemma 2.2(a), pp. 7–8.
* M. Knopp and G. Mason, *Logarithmic vector-valued modular forms*, arXiv:0910.3976v1,
  Theorem 2.2 and Lemma 2.3, p. 5.

These supply the conventions for the Serre Wronskian and the shifted cusp expansions. The
Vandermonde leading coefficient is deduced here from `Matrix.det_prod_add_eq_det_vandermonde`.
-/

public noncomputable section
open Filter UpperHalfPlane Matrix
open scoped Topology
namespace TauCeti
namespace ModularCovariantDifferentialEquations

/-- The determinant whose row `i` consists of the germs `shiftedSerreCuspGerm k (n i) (r i) (v i) j`
generated from `v i` with total exponent `n i + r i`, with the cusp prefactors removed. -/
def serreWronskianCuspGerm {s : ℕ} (k : ℤ) (n : Fin s → ℤ) (r : Fin s → ℂ)
    (v : Fin s → ℂ → ℂ) (q : ℂ) : ℂ :=
  (Matrix.of fun i j : Fin s ↦ shiftedSerreCuspGerm k (n i) (r i) (v i) j q).det

theorem serreWronskianCuspGerm_apply {s : ℕ} (k : ℤ) (n : Fin s → ℤ) (r : Fin s → ℂ)
    (v : Fin s → ℂ → ℂ) (q : ℂ) :
    serreWronskianCuspGerm k n r v q =
      (Matrix.of fun i j : Fin s ↦ shiftedSerreCuspGerm k (n i) (r i) (v i) j q).det :=
  (rfl)

private theorem det_serreIndicialFactorEval {s : ℕ} (k : ℤ) (x : Fin s → ℂ) :
    (Matrix.of fun i j : Fin s ↦ serreIndicialFactorEval k j (x i)).det =
      (Matrix.vandermonde x).det := by
  have hfactor (j : ℕ) (z : ℂ) : serreIndicialFactorEval k j z =
      ∏ t ∈ Finset.range j, (z + -(((k + 2 * (t : ℤ) : ℤ) : ℂ) / 12)) := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [serreIndicialFactorEval_succ, ih, Finset.prod_range_succ, sub_eq_add_neg]
        push_cast
  simp only [hfactor]
  exact Matrix.det_prod_add_eq_det_vandermonde x fun t ↦ -(((k + 2 * (t : ℤ) : ℤ) : ℂ) / 12)

/-- The value at zero of the Wronskian cusp germ is the product of the initial values `v i 0`
and the Vandermonde determinant of the total exponents `n i + r i`; in particular it does not
depend on `k`. -/
theorem serreWronskianCuspGerm_apply_zero {s : ℕ} (k : ℤ) (n : Fin s → ℤ)
    (r : Fin s → ℂ) (v : Fin s → ℂ → ℂ) :
    serreWronskianCuspGerm k n r v 0 =
      (∏ i, v i 0) * (Matrix.vandermonde fun i ↦ (n i : ℂ) + r i).det := by
  simp only [serreWronskianCuspGerm_apply, shiftedSerreCuspGerm_apply_zero]
  simp_rw [mul_comm _ (v _ 0)]
  have h := Matrix.det_mul_column (fun i ↦ v i 0)
    (Matrix.of fun i j : Fin s ↦ serreIndicialFactorEval k j ((n i : ℂ) + r i))
  simp only [Matrix.of_apply] at h
  rw [h, det_serreIndicialFactorEval]

/-- If the initial values `v i 0` are nonzero and the total exponents `n i + r i` are distinct,
then `serreWronskianCuspGerm k n r v` is nonzero at zero. -/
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
  have heq : serreWronskianCuspGerm k n r v = fun q ↦
      (Matrix.of fun i j : Fin s ↦ shiftedSerreCuspGerm k (n i) (r i) (v i) j q).det :=
    funext (serreWronskianCuspGerm_apply k n r v)
  rw [heq]
  exact AnalyticAt.matrix_det fun i j ↦ by
    simpa only [Matrix.of_apply] using
      analyticAt_shiftedSerreCuspGerm_zero (k := k) (n := n i) (r := r i) (hv i) j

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
  simpa only [Matrix.of_apply, serreWronskianCuspGerm_apply] using h

/-- Along the principal slit-plane cusp coordinate, the cusp function of the Wronskian divided by
`∏ i, cuspPrefactor (n i) (r i) q` tends to `∏ i, v i 0` times the Vandermonde determinant of
the total exponents `n i + r i`. -/
theorem tendsto_cuspFunction_modularWronskian_div_prod_cuspPrefactor {s : ℕ} (k : ℤ)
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
