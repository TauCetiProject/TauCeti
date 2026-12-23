/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Mul
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.MeasureTheory.Function.LpSeminorm.Polynomial

/-!
# Polynomial spectral integrals on their full domains

The domain of the `n`-fold iterate of a spectral integral is exactly the domain of the spectral
integral of the `n`-th power of its symbol. A polynomial spectral integral has the domain indexed
by its natural degree and acts there by the finite sum of its coefficient-weighted spectral
powers. Zero coefficients impose no domain restrictions, and the zero polynomial is everywhere
defined. The existing partial-map and spectral-integral carriers are used throughout.

## References

* W. Rudin, *Functional Analysis*, second edition, Theorem 13.24.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Theorem 4.16.
-/

public noncomputable section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Membership in the maximal polynomial spectral domain is exactly membership in its highest
natural moment domain. The zero polynomial is included. -/
theorem mem_spectralIntegral_polynomial_eval_domain_iff (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (p : Polynomial ℂ) (x : H) :
    x ∈ (P.spectralIntegral (fun t ↦ p.eval (f t)) (p.continuous.measurable.comp hf)).domain ↔
      x ∈ (P.spectralIntegral (fun t ↦ f t ^ p.natDegree) (hf.pow_const p.natDegree)).domain := by
  rw [P.mem_spectralIntegral_domain_iff_memLp, P.mem_spectralIntegral_domain_iff_memLp]
  exact hf.aestronglyMeasurable.memLp_polynomial_eval_iff_pow_natDegree p

/-- The full domain of the `n`-fold iterate of a spectral integral is the highest spectral
moment domain. This uses the actual recursive partial-map domain, not a chosen common core. -/
theorem domainPow_spectralIntegral (P : ProjValMeasure X H) {f : X → ℂ}
    (hf : Measurable f) (n : ℕ) :
    (P.spectralIntegral f hf).domainPow n =
      (P.spectralIntegral (fun t ↦ f t ^ n) (hf.pow_const n)).domain := by
  induction n with
  | zero =>
      rw [LinearPMap.domainPow_zero]
      have hzero : P.spectralIntegral (fun t ↦ f t ^ 0) (hf.pow_const 0) =
          P.spectralIntegral 1 measurable_const :=
        P.spectralIntegral_congr_ae (hf.pow_const 0) measurable_const
          (Filter.Eventually.of_forall fun t ↦ pow_zero (f t))
      rw [hzero, P.spectralIntegral_one, LinearMap.toPMap_domain]
  | succ n ih =>
      ext x
      rw [LinearPMap.mem_domainPow_succ, ih]
      constructor
      · rintro ⟨hx, hAx⟩
        have hprod := (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
          (hf.pow_const n) hf ⟨x, hx⟩).mp hAx
        simpa [pow_succ] using hprod
      · intro hx
        have hfn := (P.mem_spectralIntegral_domain_iff_memLp (hf.pow_const (n + 1)) x).mp hx
        have hfm := hfn.polynomial_eval_of_degree_le hf.aestronglyMeasurable
          Polynomial.X (Polynomial.degree_X_le.trans (by exact_mod_cast n.succ_pos))
        have hxf : x ∈ (P.spectralIntegral f hf).domain :=
          (P.mem_spectralIntegral_domain_iff_memLp hf x).mpr (by simpa using hfm)
        refine ⟨hxf, ?_⟩
        apply (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
          (hf.pow_const n) hf ⟨x, hxf⟩).mpr
        simpa [pow_succ] using hx

/-- Membership in a full iterate domain admits every lower spectral power. -/
theorem mem_spectralIntegral_pow_domain_of_le (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) {j n : ℕ} {x : H} (hjn : j ≤ n)
    (hx : x ∈ (P.spectralIntegral f hf).domainPow n) :
    x ∈ (P.spectralIntegral (fun t ↦ f t ^ j) (hf.pow_const j)).domain := by
  rw [← P.domainPow_spectralIntegral hf j]
  exact (P.spectralIntegral f hf).domainPow_antitone hjn hx

/-- A polynomial spectral integral has precisely the full iterate domain indexed by its
natural degree. In particular a constant, including zero, has domain `⊤`. -/
theorem spectralIntegral_polynomial_eval_domain (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (p : Polynomial ℂ) :
    (P.spectralIntegral (fun t ↦ p.eval (f t)) (p.continuous.measurable.comp hf)).domain =
      (P.spectralIntegral f hf).domainPow p.natDegree := by
  rw [P.domainPow_spectralIntegral hf]
  exact Submodule.ext (P.mem_spectralIntegral_polynomial_eval_domain_iff hf p)

/-- On its entire maximal domain a polynomial spectral integral acts by its finite coefficient
sum. Each nonzero support term is evaluated on its actual spectral-power domain. -/
theorem spectralIntegral_polynomial_eval_apply (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (p : Polynomial ℂ)
    (x : (P.spectralIntegral f hf).domainPow p.natDegree) :
    P.spectralIntegral (fun t ↦ p.eval (f t)) (p.continuous.measurable.comp hf)
      ⟨(x : H), by rw [P.spectralIntegral_polynomial_eval_domain hf p]; exact x.property⟩ =
      ∑ j : p.support, p.coeff j • P.spectralIntegral (fun t ↦ f t ^ (j : ℕ)) (hf.pow_const (j : ℕ))
          ⟨(x : H), P.mem_spectralIntegral_pow_domain_of_le hf
            (Polynomial.le_natDegree_of_mem_supp (j : ℕ) j.property) x.property⟩ := by
  classical
  let hxj (j : p.support) : (x : H) ∈
      (P.spectralIntegral (fun t ↦ f t ^ (j : ℕ)) (hf.pow_const (j : ℕ))).domain :=
    P.mem_spectralIntegral_pow_domain_of_le hf
      (Polynomial.le_natDegree_of_mem_supp (j : ℕ) j.property) x.property
  have heval (t : X) : p.eval (f t) = ∑ j : p.support, p.coeff j * f t ^ (j : ℕ) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact (Finset.sum_coe_sort p.support (fun j : ℕ ↦ p.coeff j * f t ^ j)).symm
  apply ext_inner_left ℂ
  intro y
  rw [P.inner_spectralIntegral_apply]
  simp only [inner_sum, inner_smul_right]
  simp_rw [heval]
  rw [VectorMeasure.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [VectorMeasure.integral_const_mul, P.inner_spectralIntegral_apply]
  · intro j _
    exact (P.integrable_polarizedComplexMeasure_of_mem_spectralIntegral_domain
      (hf.pow_const (j : ℕ)) (hxj j) y).const_mul (p.coeff j)

end TauCeti.ProjValMeasure
