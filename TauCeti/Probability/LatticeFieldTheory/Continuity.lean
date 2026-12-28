/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Pi

/-!
# Continuity of finite-volume lattice fields in the single-site measure

Let probability measures `ρ_i` on `ℝ` converge weakly to `ρ` along a filter, and suppose that for
every real `c` the quadratic exponential moments `∫ exp (c φ²) dρ_i` are eventually bounded. Then
the finite-volume Gibbs measures converge: for every finite set `V` of sites, every coupling `J` and
every continuous observable `F` that grows at most like `exp (c ∑_x φ_x²)`,
`Z_{V,J}(ρ_i) → Z_{V,J}(ρ)` and `⟨F⟩_{V,J,ρ_i} → ⟨F⟩_{V,J,ρ}`. This is how correlation inequalities
for Ising systems pass to the φ⁴ measures.

Weak convergence alone does not suffice, since `exp (-H)` is unbounded: mass escaping to infinity
can make `Z_{V,J}(ρ_i)` diverge.

The moment hypothesis is stated with lower Lebesgue integrals, so that it includes the integrability
of `exp (c φ²)`. For admissible `ρ_i` a bound on the Bochner integrals is enough
(`IsAdmissible.lintegral_exp_mul_sq_le_of_integral_le`).

## Main declarations

* `TauCeti.LatticeFieldTheory.isAdmissible_of_tendsto`: the limit `ρ` is admissible.
* `TauCeti.LatticeFieldTheory.tendsto_partitionFunction`: convergence of the partition functions.
* `TauCeti.LatticeFieldTheory.tendsto_integral_gibbsMeasure`: convergence of expectations under the
  Gibbs measures.
* `TauCeti.LatticeFieldTheory.tendsto_gibbsMeasure`: weak convergence of the Gibbs measures.

## Proof

The integrals of a continuous function `G` with `|G φ| ≤ C exp (c ∑_x φ_x²)` under the products
`ρ_i^{⊗V}` converge to its integral under `ρ^{⊗V}`
(`MeasureTheory.ProbabilityMeasure.tendsto_integral_pi_of_exp_mul_sq_bound`). This applies to
`G = exp (-H)` and `G = F exp (-H)`, whose quotient of integrals is `⟨F⟩`.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), Section 7.
-/

public section

noncomputable section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} [Fintype V] {ι : Type*} {l : Filter ι} {ρs : ι → ProbabilityMeasure ℝ}
  {ρ : ProbabilityMeasure ℝ}

/-- **Weak limits with bounded quadratic exponential moments are admissible.** If `ρ_i` converges
weakly to `ρ` along a nontrivial filter and `∫ exp (c φ²) dρ_i` is eventually bounded for every real
`c`, then `ρ` is admissible. -/
theorem isAdmissible_of_tendsto [l.NeBot] (hlim : Tendsto ρs l (𝓝 ρ))
    (hbound : ∀ c : ℝ, ∃ C : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ φ, ENNReal.ofReal (Real.exp (c * φ ^ 2)) ∂(ρs i : Measure ℝ) ≤ C) :
    IsAdmissible (ρ : Measure ℝ) := by
  refine isAdmissible_iff.2 fun c ↦ ?_
  obtain ⟨C, hC⟩ := hbound c
  have hcont : Continuous fun φ : ℝ ↦ Real.exp (c * φ ^ 2) := by fun_prop
  have h := hcont.memLp_of_tendsto_of_rpow_bound (p := 1) (C := C)
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).1 hlim)
    (by simpa only [Function.comp_apply, ENNReal.rpow_one,
      Real.eNorm_eq_ofReal (Real.exp_pos _).le,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using hC)
  exact memLp_one_iff_integrable.1 (by simpa using h)

variable [DecidableEq V]

/-- `exp (-H)` has at most Gaussian growth. -/
private theorem exists_exp_neg_hamiltonian_le (J : Sym2 V → ℝ) :
    ∃ K : ℝ, ∀ φ, Real.exp (-hamiltonian J φ) ≤ Real.exp (K * ∑ x, φ x ^ 2) := by
  obtain ⟨K, hK⟩ := Finite.exists_le fun x ↦ ∑ y ∈ univ.erase x, |J s(x, y)|
  exact ⟨K / 2, fun φ ↦ Real.exp_le_exp.2 (neg_hamiltonian_le hK φ)⟩

/-- **Continuity of the partition function in the single-site measure.** If `ρ_i → ρ` weakly and
`∫ exp (c φ²) dρ_i` is eventually bounded for every real `c`, then `Z_{V,J}(ρ_i) → Z_{V,J}(ρ)` for
every coupling `J`. -/
theorem tendsto_partitionFunction (hlim : Tendsto ρs l (𝓝 ρ))
    (hbound : ∀ c : ℝ, ∃ C : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ φ, ENNReal.ofReal (Real.exp (c * φ ^ 2)) ∂(ρs i : Measure ℝ) ≤ C)
    (J : Sym2 V → ℝ) :
    Tendsto (fun i ↦ partitionFunction J (ρs i : Measure ℝ)) l
      (𝓝 (partitionFunction J (ρ : Measure ℝ))) := by
  obtain ⟨K, hK⟩ := exists_exp_neg_hamiltonian_le J
  simp_rw [partitionFunction_def]
  exact ProbabilityMeasure.tendsto_lintegral_pi_of_exp_mul_sq_bound (C := 1) (fun _ ↦ hlim)
    (fun _ ↦ hbound _) (by fun_prop) fun φ ↦ by simpa only [Real.abs_exp, one_mul] using hK φ

/-- **Continuity of Gibbs expectations in the single-site measure.** If `ρ_i → ρ` weakly and
`∫ exp (c φ²) dρ_i` is eventually bounded for every real `c`, then `⟨F⟩_{V,J,ρ_i} → ⟨F⟩_{V,J,ρ}` for
every coupling `J` and every continuous observable `F` with `|F φ| ≤ C exp (c ∑_x φ_x²)`. An
observable of polynomial growth, `|F φ| ≤ C (1 + ∑_x φ_x²)^k`, satisfies this with `c = k`, since
`1 + t ≤ exp t`. -/
theorem tendsto_integral_gibbsMeasure (hlim : Tendsto ρs l (𝓝 ρ))
    (hbound : ∀ c : ℝ, ∃ C : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ φ, ENNReal.ofReal (Real.exp (c * φ ^ 2)) ∂(ρs i : Measure ℝ) ≤ C)
    (J : Sym2 V → ℝ) {F : (V → ℝ) → ℝ} (hF : Continuous F) {C c : ℝ}
    (hFC : ∀ φ, |F φ| ≤ C * Real.exp (c * ∑ x, φ x ^ 2)) :
    Tendsto (fun i ↦ ∫ φ, F φ ∂gibbsMeasure J (ρs i : Measure ℝ)) l
      (𝓝 (∫ φ, F φ ∂gibbsMeasure J (ρ : Measure ℝ))) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  obtain ⟨K, hK⟩ := exists_exp_neg_hamiltonian_le J
  have hnum := ProbabilityMeasure.tendsto_integral_pi_of_exp_mul_sq_bound
    (G := fun φ ↦ F φ * Real.exp (-hamiltonian J φ)) (C := C) (c := c + K)
    (fun _ : V ↦ hlim) (fun _ ↦ hbound _) (by fun_prop) fun φ ↦ by
      rw [abs_mul, Real.abs_exp, add_mul, Real.exp_add, ← mul_assoc]
      exact mul_le_mul (hFC φ) (hK φ) (Real.exp_pos _).le ((abs_nonneg _).trans (hFC φ))
  have htop := (isAdmissible_of_tendsto hlim hbound).partitionFunction_ne_top J
  have hZ := (ENNReal.tendsto_toReal htop).comp (tendsto_partitionFunction hlim hbound J)
  simp_rw [integral_gibbsMeasure_eq_div]
  exact hnum.div hZ (ENNReal.toReal_pos partitionFunction_pos.ne' htop).ne'

/-- **Weak convergence of the Gibbs measures.** If admissible probability measures `ρ_i` converge
weakly to an admissible `ρ`, and `∫ exp (c φ²) dρ_i` is eventually bounded for every real `c`, then
`μ_{V,J,ρ_i}` converges weakly to `μ_{V,J,ρ}` for every coupling `J`. Along a nontrivial filter the
admissibility of `ρ` follows from the other hypotheses (`isAdmissible_of_tendsto`). -/
theorem tendsto_gibbsMeasure (hρs : ∀ i, IsAdmissible (ρs i : Measure ℝ))
    (hρ : IsAdmissible (ρ : Measure ℝ)) (hlim : Tendsto ρs l (𝓝 ρ))
    (hbound : ∀ c : ℝ, ∃ C : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ φ, ENNReal.ofReal (Real.exp (c * φ ^ 2)) ∂(ρs i : Measure ℝ) ≤ C)
    (J : Sym2 V → ℝ) :
    Tendsto (β := ProbabilityMeasure (V → ℝ))
      (fun i ↦ ⟨gibbsMeasure J (ρs i : Measure ℝ), (hρs i).isProbabilityMeasure_gibbsMeasure J⟩) l
      (𝓝 ⟨gibbsMeasure J (ρ : Measure ℝ), hρ.isProbabilityMeasure_gibbsMeasure J⟩) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦
    tendsto_integral_gibbsMeasure (C := ‖f‖) (c := 0) hlim hbound J f.continuous fun φ ↦ by
      simpa using f.norm_coe_le_norm φ

end TauCeti.LatticeFieldTheory
