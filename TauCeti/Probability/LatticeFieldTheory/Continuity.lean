/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable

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
(`lintegral_exp_mul_sq_le_of_integral_le`).

## Main declarations

* `TauCeti.LatticeFieldTheory.isAdmissible_of_tendsto`: the limit `ρ` is admissible.
* `TauCeti.LatticeFieldTheory.tendsto_integral_pi_of_tendsto`: expectations of continuous
  observables of at most Gaussian growth under the product measures `ρ_i^{⊗V}` converge.
* `TauCeti.LatticeFieldTheory.tendsto_partitionFunction`: convergence of the partition functions.
* `TauCeti.LatticeFieldTheory.tendsto_integral_gibbsMeasure`: convergence of expectations under the
  Gibbs measures.
* `TauCeti.LatticeFieldTheory.tendsto_gibbsMeasure`: weak convergence of the Gibbs measures.

## Proof

The products `ρ_i^{⊗V}` converge weakly to `ρ^{⊗V}` (Mathlib's
`MeasureTheory.ProbabilityMeasure.continuous_pi`). For a continuous `G` with
`|G φ| ≤ C exp (c ∑_x φ_x²)` the second moments `∫ G² dρ_i^{⊗V}` are eventually at most
`C² (∫ exp (2 c φ²) dρ_i)^{|V|}`, hence bounded, so the integrals of `G` converge
(`TauCeti.tendsto_integral_of_rpow_bound`). This applies to `G = exp (-H)` and `G = F exp (-H)`,
whose quotient of integrals is `⟨F⟩`.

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

private theorem enorm_exp (t : ℝ) : ‖Real.exp t‖ₑ = ENNReal.ofReal (Real.exp t) :=
  Real.eNorm_eq_ofReal (Real.exp_pos t).le

/-- For an admissible measure, a bound on the Bochner integral of `exp (c φ²)` is a bound on its
lower Lebesgue integral, the form of the moment hypothesis in this file. -/
theorem lintegral_exp_mul_sq_le_of_integral_le {ν : Measure ℝ} (hν : IsAdmissible ν) {c : ℝ}
    {C : ℝ≥0} (h : ∫ φ, Real.exp (c * φ ^ 2) ∂ν ≤ C) :
    ∫⁻ φ, ENNReal.ofReal (Real.exp (c * φ ^ 2)) ∂ν ≤ C := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hν.integrable_exp_mul_sq c)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_coe_nnreal)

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
    (by simpa only [Function.comp_apply, ENNReal.rpow_one, enorm_exp,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using hC)
  exact memLp_one_iff_integrable.1 (by simpa using h)

/-- The product measures converge weakly. -/
private theorem tendsto_pi (hlim : Tendsto ρs l (𝓝 ρ)) :
    Tendsto (fun i ↦ (ProbabilityMeasure.pi fun _ : V ↦ ρs i).toFiniteMeasure) l
      (𝓝 (ProbabilityMeasure.pi fun _ : V ↦ ρ).toFiniteMeasure) :=
  (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).1
    ((ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 fun _ ↦ hlim))

/-- The second moments of an observable of at most Gaussian growth are eventually bounded along the
product measures. -/
private theorem exists_lintegral_rpow_le
    (hbound : ∀ c : ℝ, ∃ C : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ φ, ENNReal.ofReal (Real.exp (c * φ ^ 2)) ∂(ρs i : Measure ℝ) ≤ C)
    {G : (V → ℝ) → ℝ} {C c : ℝ} (hGC : ∀ φ, |G φ| ≤ C * Real.exp (c * ∑ x, φ x ^ 2)) :
    ∃ D : ℝ≥0, ∀ᶠ i in l, ∫⁻ φ, ‖G φ‖ₑ ^ (2 : ℝ) ∂(Measure.pi fun _ : V ↦ (ρs i : Measure ℝ)) ≤
      D := by
  obtain ⟨B, hB⟩ := hbound (2 * c)
  refine ⟨(C ^ 2).toNNReal * B ^ Fintype.card V, hB.mono fun i hi ↦ ?_⟩
  have hpt (φ : V → ℝ) : ‖G φ‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (C ^ 2) * ∏ x, ENNReal.ofReal (Real.exp (2 * c * φ x ^ 2)) := by
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (sq_nonneg C), ← Real.exp_sum, ← mul_sum]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (abs_nonneg _) (hGC φ) 2).trans_eq ?_)
    rw [mul_pow, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  calc ∫⁻ φ, ‖G φ‖ₑ ^ (2 : ℝ) ∂(Measure.pi fun _ : V ↦ (ρs i : Measure ℝ))
      ≤ ∫⁻ φ, ENNReal.ofReal (C ^ 2) * ∏ x, ENNReal.ofReal (Real.exp (2 * c * φ x ^ 2))
          ∂(Measure.pi fun _ : V ↦ (ρs i : Measure ℝ)) := lintegral_mono hpt
    _ = ENNReal.ofReal (C ^ 2) *
          ∏ _x : V, ∫⁻ t, ENNReal.ofReal (Real.exp (2 * c * t ^ 2)) ∂(ρs i : Measure ℝ) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_fintype_prod_eq_prod
          (fun _ : V ↦ (ρs i : Measure ℝ))
          (f := fun _ t ↦ ENNReal.ofReal (Real.exp (2 * c * t ^ 2))) fun _ ↦ by fun_prop]
    _ ≤ ENNReal.ofReal (C ^ 2) * ∏ _x : V, (B : ℝ≥0∞) := by gcongr
    _ = ((C ^ 2).toNNReal * B ^ Fintype.card V : ℝ≥0) := by
        simp [ENNReal.ofReal]

/-- **Continuity of product expectations.** If `ρ_i → ρ` weakly and `∫ exp (c φ²) dρ_i` is
eventually bounded for every real `c`, then `∫ G dρ_i^{⊗V} → ∫ G dρ^{⊗V}` for every continuous `G`
with `|G φ| ≤ C exp (c ∑_x φ_x²)`. -/
theorem tendsto_integral_pi_of_tendsto (hlim : Tendsto ρs l (𝓝 ρ))
    (hbound : ∀ c : ℝ, ∃ C : ℝ≥0, ∀ᶠ i in l,
      ∫⁻ φ, ENNReal.ofReal (Real.exp (c * φ ^ 2)) ∂(ρs i : Measure ℝ) ≤ C)
    {G : (V → ℝ) → ℝ} (hG : Continuous G) {C c : ℝ}
    (hGC : ∀ φ, |G φ| ≤ C * Real.exp (c * ∑ x, φ x ^ 2)) :
    Tendsto (fun i ↦ ∫ φ, G φ ∂(Measure.pi fun _ : V ↦ (ρs i : Measure ℝ))) l
      (𝓝 (∫ φ, G φ ∂(Measure.pi fun _ : V ↦ (ρ : Measure ℝ)))) := by
  obtain ⟨D, hD⟩ := exists_lintegral_rpow_le hbound hGC
  exact tendsto_integral_of_rpow_bound hG (tendsto_pi (V := V) hlim) one_lt_two hD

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
  obtain ⟨D, hD⟩ := exists_lintegral_rpow_le (G := fun φ ↦ Real.exp (-hamiltonian J φ)) (C := 1)
    hbound fun φ ↦ by simpa only [Real.abs_exp, one_mul] using hK φ
  simp_rw [enorm_exp] at hD
  simp_rw [partitionFunction_def]
  exact tendsto_lintegral_of_rpow_bound (g := fun φ ↦ (Real.exp (-hamiltonian J φ)).toNNReal)
    (by fun_prop) (tendsto_pi (V := V) hlim) one_lt_two hD

/-- **Continuity of Gibbs expectations in the single-site measure.** If `ρ_i → ρ` weakly and
`∫ exp (c φ²) dρ_i` is eventually bounded for every real `c`, then `⟨F⟩_{V,J,ρ_i} → ⟨F⟩_{V,J,ρ}` for
every coupling `J` and every continuous observable `F` with `|F φ| ≤ C exp (c ∑_x φ_x²)`. An
observable of polynomial growth satisfies this
(`norm_le_abs_mul_exp_of_le_mul_one_add_pow`). -/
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
  have hnum := tendsto_integral_pi_of_tendsto (G := fun φ ↦ F φ * Real.exp (-hamiltonian J φ))
    (C := C) (c := c + K) hlim hbound (by fun_prop) fun φ ↦ by
      rw [abs_mul, Real.abs_exp, add_mul, Real.exp_add, ← mul_assoc]
      exact mul_le_mul (hFC φ) (hK φ) (Real.exp_pos _).le ((abs_nonneg _).trans (hFC φ))
  have htop := (isAdmissible_of_tendsto hlim hbound).partitionFunction_ne_top J
  have hZ := (ENNReal.tendsto_toReal htop).comp (tendsto_partitionFunction hlim hbound J)
  simp_rw [integral_gibbsMeasure_eq_div]
  exact hnum.div hZ ((isAdmissible_of_tendsto hlim hbound).toReal_partitionFunction_pos J).ne'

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
