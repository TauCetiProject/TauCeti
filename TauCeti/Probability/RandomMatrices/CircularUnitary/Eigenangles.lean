/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Eigenangles
public import TauCeti.Probability.RandomMatrices.CircularUnitary.Weyl
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Probability.IdentDistrib
import TauCeti.Analysis.Matrix.SpectralMeasure.Continuous
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal

/-!
# The eigenangles of a Haar unitary matrix

The circular unitary ensemble of size `n` is a random matrix `U` with the Haar probability law of
`U(n)`. Its eigenvalues are `e^{iθⱼ}` for angles `θⱼ ∈ [0, 2π)`, and by Weyl's integration formula
(`TauCeti.map_haarProb_unitaryGroup_of_conj_eq`) every statistic of `U` that does not change under
conjugation has the law of the same statistic of `diag(e^{iθ₁}, …, e^{iθₙ})` for `θ` with density
`((2π) ^ n n!)⁻¹ ∏_{i<j} |e^{iθⱼ} - e^{iθᵢ}|²`. This file applies the formula to the eigenvalues.

The eigenangles have no canonical order, so they are recorded as the point measure
`Matrix.eigenanglePointMeasure U` on `ℝ`. For a Haar unitary matrix this random point measure is the
determinantal point process with the CUE kernel `Kₙ(θ, ψ) = (2π)⁻¹ ∑_{k<n} e^{ik(θ-ψ)}`. In
particular the number of eigenvalues in a Borel set `A ⊆ ℂ` has the generating function
`det (1 + (z - 1) T)`, and `A` contains no eigenvalue with probability `det (1 - T)`, for the
Toeplitz matrix `T` of the Fourier coefficients of the set of angles `θ` with `e^{iθ} ∈ A`.

## Main results

* `TauCeti.Probability.map_eigenanglePointMeasure_haarProb`: the eigenangles of a Haar unitary
  matrix have the law of `∑ⱼ δ_{θⱼ}` under the CUE eigenangle density.
* `TauCeti.Probability.isDeterminantal_eigenanglePointMeasure_haarProb`: the eigenangles of a Haar
  unitary matrix are a determinantal point process with the CUE kernel.
* `TauCeti.Probability.map_card_filter_roots_charpoly_haarProb`: the law of the number of
  eigenvalues in a Borel set.
* `TauCeti.Probability.integral_pow_card_filter_roots_charpoly_haarProb`,
  `TauCeti.Probability.measureReal_haarProb_disjoint_spectrum`: its generating function and the gap
  probabilities, as Toeplitz determinants.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Proposition 4.1.6.
* F. J. Dyson, *Statistical theory of the energy levels of complex systems. I*, J. Math. Phys. 3
  (1962), 140–156.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory TauCeti

namespace TauCeti.Probability

variable {n : ℕ}

/-- Conjugation in the unitary group does not change the characteristic polynomial. -/
private theorem charpoly_coe_mul_mul_inv (U V : unitaryGroup (Fin n) ℂ) :
    ((V * U * V⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).charpoly =
      (U : Matrix (Fin n) (Fin n) ℂ).charpoly := by
  simpa only [← Unitary.star_eq_inv, Unitary.coe_star, star_star, Submonoid.coe_mul] using
    charpoly_unitary_conj (U : Matrix (Fin n) (Fin n) ℂ) V⁻¹

/-- The eigenangle point measure is measurable on the unitary group. -/
private theorem measurable_eigenanglePointMeasure_coe :
    Measurable fun U : unitaryGroup (Fin n) ℂ ↦
      (U : Matrix (Fin n) (Fin n) ℂ).eigenanglePointMeasure :=
  measurable_eigenanglePointMeasure.comp measurable_subtypeVal

/-- The number of eigenvalues in a Borel set is measurable on the unitary group. -/
private theorem measurable_card_filter_roots_charpoly_coe {A : Set ℂ} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] :
    Measurable fun U : unitaryGroup (Fin n) ℂ ↦
      ((U : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.filter (· ∈ A)).card :=
  (measurable_card_filter_roots_charpoly hA).comp measurable_subtypeVal

/-- **The law of the eigenangles of a Haar unitary matrix**: the eigenangle point measure of a
Haar unitary matrix has the law of `∑ⱼ δ_{θⱼ}` for `θ` with the CUE eigenangle density. -/
theorem map_eigenanglePointMeasure_haarProb (n : ℕ) :
    (haarProb (unitaryGroup (Fin n) ℂ)).map
        (fun U : unitaryGroup (Fin n) ℂ ↦
          (U : Matrix (Fin n) (Fin n) ℂ).eigenanglePointMeasure) =
      (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ cueFunction k)).map PointMeasure.ofTuple := by
  rw [map_haarProb_unitaryGroup_of_conj_eq measurable_eigenanglePointMeasure_coe.aemeasurable
    fun U V ↦ by
      simpa only [Submonoid.coe_mul, ← Unitary.val_inv_toUnits_apply, coe_units_inv,
        Unitary.val_toUnits_apply] using
        eigenanglePointMeasure_units_conj (Unitary.toUnits V) (U : Matrix (Fin n) (Fin n) ℂ)]
  exact Measure.map_congr ((ae_mem_Ico_determinantalEnsemble_cueFunction n).mono fun θ hθ ↦
    eigenanglePointMeasure_unitaryTorusHom_circleExp hθ)

/-- **The eigenangles of a Haar unitary matrix form a determinantal point process** with the CUE
kernel `Kₙ(θ, ψ) = (2π)⁻¹ ∑_{k<n} e^{ik(θ-ψ)}`, for Lebesgue measure on `[0, 2π)`. -/
theorem isDeterminantal_eigenanglePointMeasure_haarProb (n : ℕ) :
    IsDeterminantal (haarProb (unitaryGroup (Fin n) ℂ))
      (fun U ↦ (U : Matrix (Fin n) (Fin n) ℂ).eigenanglePointMeasure) (cueKernel n)
      (volume.restrict (Set.Ico 0 (2 * Real.pi))) := by
  refine (isDeterminantal_map_iff measurable_eigenanglePointMeasure_coe).1 ?_
  have h := (isDeterminantal_ofTuple_determinantalEnsemble_cueFunction n).map
  rw [← map_eigenanglePointMeasure_haarProb] at h
  exact h

/-- **The law of the eigenvalue counts of a Haar unitary matrix**: the number of eigenvalues in a
Borel set `A ⊆ ℂ`, counted with multiplicity, has the law of the number of angles `θⱼ` with
`e^{iθⱼ} ∈ A` under the CUE eigenangle density. -/
theorem map_card_filter_roots_charpoly_haarProb (n : ℕ) {A : Set ℂ} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] :
    (haarProb (unitaryGroup (Fin n) ℂ)).map (fun U : unitaryGroup (Fin n) ℂ ↦
        ((U : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.filter (· ∈ A)).card) =
      (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        (fun k : Fin n ↦ cueFunction k)).map
          fun θ ↦ particleCount θ {θ : ℝ | exp (θ * I) ∈ A} := by
  classical
  rw [map_haarProb_unitaryGroup_of_conj_eq
    (measurable_card_filter_roots_charpoly_coe hA).aemeasurable
    fun U V ↦ by rw [charpoly_coe_mul_mul_inv]]
  congr 1
  funext θ
  rw [coe_unitaryTorusHom, roots_charpoly_diagonal, Multiset.filter_map, Multiset.card_map,
    particleCount_def]
  simp only [Function.comp_def, Circle.coe_exp, Set.mem_ofPred_eq, Finset.card_def,
    Finset.filter_val]
  -- The two sides differ only in the decidability instance of the filter.
  congr

/-- The number of eigenvalues of a Haar unitary matrix in a Borel set `A` and the number of angles
`θⱼ` with `e^{iθⱼ} ∈ A` under the CUE eigenangle density are identically distributed. -/
private theorem identDistrib_card_filter_roots_charpoly (n : ℕ) {A : Set ℂ} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] (hB : MeasurableSet {θ : ℝ | exp (θ * I) ∈ A}) :
    IdentDistrib (fun U : unitaryGroup (Fin n) ℂ ↦
        ((U : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.filter (· ∈ A)).card)
      (fun θ : Fin n → ℝ ↦ particleCount θ {θ : ℝ | exp (θ * I) ∈ A})
      (haarProb (unitaryGroup (Fin n) ℂ))
      (determinantalEnsemble (volume.restrict (Set.Ico 0 (2 * Real.pi)))
        fun k : Fin n ↦ cueFunction k) where
  aemeasurable_fst := (measurable_card_filter_roots_charpoly_coe hA).aemeasurable
  aemeasurable_snd := (measurable_particleCount hB).aemeasurable
  map_eq := map_card_filter_roots_charpoly_haarProb n hA

/-- **The count generating function of a Haar unitary matrix is a Toeplitz determinant**: for the
number `N(A)` of eigenvalues in a Borel set `A ⊆ ℂ`, counted with multiplicity,
`E z ^ N(A) = det (δⱼₖ + (z - 1) Tⱼₖ)` with `Tⱼₖ = (2π)⁻¹ ∫ e^{i(j-k)θ} dθ` over the `θ ∈ [0, 2π)`
with `e^{iθ} ∈ A`. -/
theorem integral_pow_card_filter_roots_charpoly_haarProb (n : ℕ) {A : Set ℂ}
    (hA : MeasurableSet A) [DecidablePred (· ∈ A)] (z : ℂ) :
    ∫ U, z ^ ((U : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.filter (· ∈ A)).card
        ∂haarProb (unitaryGroup (Fin n) ℂ) =
      det (1 + (z - 1) • Matrix.of fun j k : Fin n ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in {θ : ℝ | exp (θ * I) ∈ A} ∩ Set.Ico 0 (2 * Real.pi),
          exp (((j : ℤ) - k : ℤ) * θ * I)) := by
  have hB : MeasurableSet {θ : ℝ | exp (θ * I) ∈ A} :=
    (Continuous.measurable (by fun_prop : Continuous fun θ : ℝ ↦ exp (θ * I))) hA
  rw [← integral_pow_particleCount_determinantalEnsemble_cueFunction n hB.nullMeasurableSet z]
  exact ((identDistrib_card_filter_roots_charpoly n hA hB).comp
    (Measurable.of_discrete (f := fun k : ℕ ↦ z ^ k))).integral_eq

/-- **Gap probabilities of a Haar unitary matrix are Toeplitz determinants**: no eigenvalue lies in
the Borel set `A ⊆ ℂ` with probability `det (δⱼₖ - Tⱼₖ)`, with `Tⱼₖ = (2π)⁻¹ ∫ e^{i(j-k)θ} dθ` over
the `θ ∈ [0, 2π)` with `e^{iθ} ∈ A`. -/
theorem measureReal_haarProb_disjoint_spectrum (n : ℕ) {A : Set ℂ} (hA : MeasurableSet A) :
    (haarProb (unitaryGroup (Fin n) ℂ)).real
        {U | Disjoint (spectrum ℂ (U : Matrix (Fin n) (Fin n) ℂ)) A} =
      RCLike.re (det (1 - Matrix.of fun j k : Fin n ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in {θ : ℝ | exp (θ * I) ∈ A} ∩ Set.Ico 0 (2 * Real.pi),
          exp (((j : ℤ) - k : ℤ) * θ * I))) := by
  classical
  have hB : MeasurableSet {θ : ℝ | exp (θ * I) ∈ A} :=
    (Continuous.measurable (by fun_prop : Continuous fun θ : ℝ ↦ exp (θ * I))) hA
  have hset : {U : unitaryGroup (Fin n) ℂ |
      Disjoint (spectrum ℂ (U : Matrix (Fin n) (Fin n) ℂ)) A} =
      (fun U : unitaryGroup (Fin n) ℂ ↦
        ((U : Matrix (Fin n) (Fin n) ℂ).charpoly.roots.filter (· ∈ A)).card) ⁻¹' {0} := by
    ext U
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Multiset.card_eq_zero,
      Multiset.filter_eq_nil, Set.disjoint_left, Set.mem_ofPred_eq,
      mem_spectrum_iff_isRoot_charpoly, Polynomial.mem_roots (charpoly_monic _).ne_zero]
  rw [← measureReal_determinantalEnsemble_cueFunction_particleCount_eq_zero n
    hB.nullMeasurableSet, hset, measureReal_def, measureReal_def,
    (identDistrib_card_filter_roots_charpoly n hA hB).measure_mem_eq (measurableSet_singleton 0)]
  simp only [Set.preimage, Set.mem_singleton_iff]

end TauCeti.Probability
