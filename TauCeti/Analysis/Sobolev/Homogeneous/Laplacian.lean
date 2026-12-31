/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.Complete
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# The Laplacian on the realised homogeneous Sobolev spaces

The Laplacian on `𝓢'(E, F)` is the Fourier multiplier by `-(2π‖ξ‖)²`. On the realised homogeneous
Sobolev spaces (`TauCeti.HomogeneousSobolevSpace`) it lowers the order by two: if
`u ∈ \dot W^{s,p}`, `f ∈ \dot W^{t,p}` and `s = t + 2`, then

`Δ u = f` exactly when `|D|^t f = -|D|^s u`

(`TauCeti.HomogeneousSobolevSpace.laplacian_toDistr_eq_iff`), and then `‖u‖ = ‖f‖`. For `s < n / p`,
where `n` is the dimension of `E`, every `f ∈ \dot W^{t,p}` has exactly one such `u`
(`TauCeti.HomogeneousSobolevSpace.existsUnique_laplacian_toDistr_eq`), whose blocks are
`Pⱼ u = -|D|^{-2} Pⱼ f`: the solution is the Fourier multiplier by `-(4π²‖ξ‖²)⁻¹` for `ξ ≠ 0`. The
zero frequency needs no convention, since the elements of these spaces vanish at low frequencies.

## Main declarations

* `TemperedDistribution.rieszDerivBlock_laplacian`: `|D|^t Pⱼ Δ u = -|D|^{t + 2} Pⱼ u`.
* `TauCeti.HomogeneousSobolevSpace.laplacian_toDistr_eq_iff`: the equation `Δ u = f` in terms of
  Riesz derivatives.
* `TauCeti.HomogeneousSobolevSpace.homogeneousLittlewoodPaleyBlock_eq_neg_rieszDerivBlock`: the
  blocks of a solution.
* `TauCeti.HomogeneousSobolevSpace.existsUnique_laplacian_toDistr_eq`: the equation `Δ u = f` has
  exactly one solution.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapter 2
  (homogeneous Littlewood–Paley decomposition).
-/

public section

open MeasureTheory TemperedDistribution
open scoped ENNReal Laplacian SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

/-- The Laplacian is minus the Fourier multiplier by `(2π)²‖ξ‖²`. -/
private theorem laplacian_eq_neg_fourierMultiplierCLM (u : 𝓢'(E, F)) :
    Δ u = -fourierMultiplierCLM F (fun ξ ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ 1) u := by
  have h : (fun ξ : E ↦ (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ 1) =
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) • fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    funext ξ
    simp
  rw [laplacian_eq_fourierMultiplierCLM, h, fourierMultiplierCLM_smul (by fun_prop), neg_smul,
    smul_apply, Complex.coe_smul]

/-- **The Laplacian raises the order of the Riesz derivatives of blocks by two**, with a sign:
`|D|^t Pⱼ (Δ u) = -|D|^{t + 2} Pⱼ u`. -/
theorem rieszDerivBlock_laplacian (φ : ContDiffBump (0 : E)) (t : ℝ) (j : ℤ) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ t j (Δ u) = -rieszDerivBlock F φ (t + 2) j u := by
  rw [laplacian_eq_neg_fourierMultiplierCLM, map_neg, rieszDerivBlock_fourierMultiplierCLM_comm,
    fourierMultiplierCLM_sq_pow_rieszDerivBlock, Nat.cast_one, mul_one]

/-- The Laplacian preserves the distributions vanishing at low frequencies. -/
theorem laplacian_mem_vanishingAtLowFrequencies (φ : ContDiffBump (0 : E)) {u : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) : Δ u ∈ vanishingAtLowFrequencies F φ := by
  rw [laplacian_eq_neg_fourierMultiplierCLM]
  exact neg_mem (fourierMultiplierCLM_mem_vanishingAtLowFrequencies φ _ hu)

end TemperedDistribution

namespace TauCeti.HomogeneousSobolevSpace

variable [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The Poisson equation in terms of Riesz derivatives.** For `u ∈ \dot W^{s,p}` and
`f ∈ \dot W^{t,p}` with `s = t + 2`, `Δ u = f` exactly when `|D|^t f = -|D|^s u`. -/
theorem laplacian_toDistr_eq_iff (hst : s = t + 2) {u : HomogeneousSobolevSpace F φ s p}
    {f : HomogeneousSobolevSpace F φ t p} :
    Δ u.toDistr = f.toDistr ↔ f.rieszDeriv = -u.rieszDeriv := by
  have hneg : ((-u.rieszDeriv : Lp F p volume) : 𝓢'(E, F)) = -(u.rieszDeriv : 𝓢'(E, F)) :=
    map_neg (Lp.toTemperedDistributionCLM F volume p) u.rieszDeriv
  have hblock (j : ℤ) : homogeneousLittlewoodPaleyBlock F φ j ((-u.rieszDeriv : Lp F p volume) :
      𝓢'(E, F)) = rieszDerivBlock F φ t j (Δ u.toDistr) := by
    rw [rieszDerivBlock_laplacian, ← hst, ← u.homogeneousLittlewoodPaleyBlock_rieszDeriv,
      hneg, map_neg]
  constructor
  · intro h
    refine Lp.toTemperedDistribution_injective (eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ
      f.mem_vanishingAtLowFrequencies_rieszDeriv ?_ fun j ↦ ?_)
    · simpa only [hneg] using
        neg_mem u.mem_vanishingAtLowFrequencies_rieszDeriv
    · rw [f.homogeneousLittlewoodPaleyBlock_rieszDeriv, hblock, h]
  · intro h
    refine eq_of_forall_rieszDerivBlock_eq φ (s := t)
      (laplacian_mem_vanishingAtLowFrequencies φ u.mem_vanishingAtLowFrequencies_toDistr)
      f.mem_vanishingAtLowFrequencies_toDistr fun j ↦ ?_
    rw [← hblock, ← h, f.homogeneousLittlewoodPaleyBlock_rieszDeriv]

/-- **The solution of the Poisson equation as a Fourier multiplier.** If `Δ u = f`, then
`Pⱼ u = -|D|^{-2} Pⱼ f` for every `j`, where `-|D|^{-2} Pⱼ` is the Fourier multiplier by
`-(4π²‖ξ‖²)⁻¹ ψⱼ ξ`. -/
theorem homogeneousLittlewoodPaleyBlock_eq_neg_rieszDerivBlock {u : HomogeneousSobolevSpace F φ s p}
    {f : HomogeneousSobolevSpace F φ t p} (h : Δ u.toDistr = f.toDistr) (j : ℤ) :
    homogeneousLittlewoodPaleyBlock F φ j u.toDistr = -rieszDerivBlock F φ (-2) j f.toDistr := by
  rw [← h, rieszDerivBlock_laplacian, neg_add_cancel, rieszDerivBlock_zero_left, neg_neg]

/-- A solution of the Poisson equation `Δ u = f` satisfies `‖u‖ = ‖f‖`, for the norms
`‖|D|^s u‖_p` and `‖|D|^t f‖_p`, `s = t + 2`. -/
theorem norm_eq_of_laplacian_toDistr_eq (hst : s = t + 2) {u : HomogeneousSobolevSpace F φ s p}
    {f : HomogeneousSobolevSpace F φ t p} (h : Δ u.toDistr = f.toDistr) : ‖u‖ = ‖f‖ := by
  rw [← norm_rieszDeriv, ← norm_rieszDeriv, (laplacian_toDistr_eq_iff hst).1 h, norm_neg]

/-- **The Poisson equation in the homogeneous Sobolev spaces.** For `s = t + 2 < n / p`, where `n`
is the dimension of `E`, every `f ∈ \dot W^{t,p}` is the Laplacian of exactly one
`u ∈ \dot W^{s,p}`. -/
theorem existsUnique_laplacian_toDistr_eq (hst : s = t + 2)
    (hs : s < Module.finrank ℝ E * p.toReal⁻¹) (f : HomogeneousSobolevSpace F φ t p) :
    ∃! u : HomogeneousSobolevSpace F φ s p, Δ u.toDistr = f.toDistr := by
  obtain ⟨u, hu, -⟩ := exists_rieszDeriv_eq hs
    (neg_mem f.rieszDeriv_mem_vanishingAtLowFrequenciesLp)
  refine ⟨u, (laplacian_toDistr_eq_iff hst).2 (by rw [hu, neg_neg]), fun v hv ↦ ?_⟩
  rw [← rieszDeriv_inj, hu, (laplacian_toDistr_eq_iff hst).1 hv, neg_neg]

end TauCeti.HomogeneousSobolevSpace
