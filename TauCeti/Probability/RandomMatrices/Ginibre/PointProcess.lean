/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Matrix.SpectralMeasure.PointMeasure
public import TauCeti.Probability.Determinantal.PointProcess
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.Kernel
import Mathlib.Analysis.Complex.Isometry
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.Probability.Determinantal.Correlation
import TauCeti.Probability.Determinantal.Map
import TauCeti.Probability.RandomMatrices.Ginibre.Eigenvalues

/-!
# The point process of complex Ginibre eigenvalues

The eigenvalues of an `n × n` complex Ginibre matrix, counted with multiplicity, form a
determinantal point process on `ℂ` with the complex Ginibre kernel
`K(z, w) = π⁻¹ e^{-(|z|² + |w|²) / 2} ∑_{k<n} (z conj w) ^ k / k!` with respect to Lebesgue measure
(Ginibre 1965). This is the eigenvalue density of
`TauCeti.Probability.RandomMatrices.Ginibre.Eigenvalues` read through the point measure
`Matrix.eigenvaluePointMeasure`, and it turns the formulas for the finite determinantal ensemble of
the Ginibre functions into statements about the eigenvalues of the matrix.

The number of eigenvalues in a centered disc of radius `r` has the generating function of a sum of
independent Bernoulli variables with parameters `P(Γ_{k+1} ≤ r²)`, `k < n`, for Gamma variables
`Γ_{k+1}` with shape `k + 1` and rate `1` (Kostlan 1992). The probabilities that the disc contains
no eigenvalue, and that it contains all of them, are products over `k < n` as well:
`P(all |λ| ≤ r) = ∏_{k<n} P(Γ_{k+1} ≤ r²)` is the law of the spectral radius.

## Main results

* `TauCeti.Probability.identDistrib_eigenvaluePointMeasure_ginibreComplex`: the eigenvalue point
  process and the point process of the determinantal ensemble are identically distributed.
* `TauCeti.Probability.isDeterminantal_eigenvaluePointMeasure_ginibreComplex`: the eigenvalues form
  a determinantal point process with the complex Ginibre kernel;
  `TauCeti.Probability.isDeterminantal_eigenvaluePointMeasure_smul_ginibreComplex` is the rescaled
  form.
* `TauCeti.Probability.map_toNat_count_eigenvaluePointMeasure_ginibreComplex`: the joint laws of
  eigenvalue counts.
* `TauCeti.Probability.integral_pow_count_closedBall_ginibreComplex`: Kostlan's theorem for the
  number of eigenvalues in a centered disc.
* `TauCeti.Probability.measureReal_disjoint_spectrum_ginibreComplex` and
  `TauCeti.Probability.measureReal_disjoint_spectrum_closedBall_ginibreComplex`: gap probabilities
  of rotation-invariant windows and the hole probability of a centered disc.
* `TauCeti.Probability.measureReal_spectrum_subset_closedBall_ginibreComplex`: the law of the
  spectral radius.

## References

* J. Ginibre, *Statistical ensembles of complex, quaternion, and real matrices*, J. Math. Phys. 6
  (1965), 440–449.
* E. Kostlan, *On the spectra of Gaussian matrices*, Linear Algebra Appl. 162–164 (1992),
  385–388.
* J. B. Hough, M. Krishnapur, Y. Peres, B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS (2009), §4.7 and §6.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set

namespace TauCeti.Probability

variable {n : ℕ}

/-! ### The eigenvalue point process -/

/-- The point process of the eigenvalues of a complex Ginibre matrix, counted with multiplicity,
has the law of the point process of the determinantal ensemble of the Ginibre functions. -/
theorem map_eigenvaluePointMeasure_ginibreComplex (n : ℕ) :
    (ginibreComplex n n).map eigenvaluePointMeasure =
      (determinantalEnsemble volume fun k : Fin n ↦ ginibreFunction k).map
        PointMeasure.ofTuple := by
  have hG : (fun z : Fin n → ℂ ↦ ((Finset.univ.val.map z).map PointMeasure.dirac).sum) =
      PointMeasure.ofTuple := by
    funext z
    rw [← roots_charpoly_diagonal, ← eigenvaluePointMeasure_def, eigenvaluePointMeasure_diagonal]
  have h := map_comp_roots_charpoly_ginibreComplex (n := n)
    (G := fun m ↦ (m.map PointMeasure.dirac).sum)
    (by rw [hG]; exact PointMeasure.measurable_ofTuple)
  simp only [hG, ← eigenvaluePointMeasure_def] at h
  exact h

/-- The point process of the eigenvalues of a complex Ginibre matrix and the point process of the
determinantal ensemble of the Ginibre functions are identically distributed. So every measurable
statistic has the same law, the same mean and the same probabilities for both. -/
theorem identDistrib_eigenvaluePointMeasure_ginibreComplex (n : ℕ) :
    IdentDistrib eigenvaluePointMeasure PointMeasure.ofTuple (ginibreComplex n n)
      (determinantalEnsemble volume fun k : Fin n ↦ ginibreFunction k) :=
  ⟨measurable_eigenvaluePointMeasure.aemeasurable, PointMeasure.measurable_ofTuple.aemeasurable,
    map_eigenvaluePointMeasure_ginibreComplex n⟩

/-- **The complex Ginibre eigenvalues form a determinantal point process** (Ginibre 1965;
Hough–Krishnapur–Peres–Virág, §6.3). The point measure of the eigenvalues of an `n × n` complex
Ginibre matrix, counted with multiplicity, is a determinantal point process with the complex
Ginibre kernel with respect to Lebesgue measure on `ℂ`: its correlation functions are
`ρₖ(z₁, …, zₖ) = det [K(zᵢ, zⱼ)]`. -/
theorem isDeterminantal_eigenvaluePointMeasure_ginibreComplex (n : ℕ) :
    IsDeterminantal (ginibreComplex n n) eigenvaluePointMeasure (ginibreKernel n) volume := by
  have h := isDeterminantal_determinantalEnsemble (μ := volume)
    (φ := fun k : Fin n ↦ ginibreFunction k) (fun k ↦ (continuous_ginibreFunction k).measurable)
    (fun k ↦ memLp_two_ginibreFunction k) integral_ginibreFunction_mul_star
  have hk : ginibreKernel n = finiteRankKernel fun k : Fin n ↦ ginibreFunction k :=
    funext₂ (ginibreKernel_def n)
  refine (isDeterminantal_map_iff measurable_eigenvaluePointMeasure).1 ?_
  rw [map_eigenvaluePointMeasure_ginibreComplex, hk]
  exact h.map

/-- **Rescaled complex Ginibre eigenvalues form a determinantal point process.** For real `c ≠ 0`
the eigenvalues of `c A`, `A` an `n × n` complex Ginibre matrix, form a determinantal point process
with kernel `c⁻² K(c⁻¹ z, c⁻¹ w)` with respect to Lebesgue measure on `ℂ`. For `c = n^(-1/2)`
these are the eigenvalues at the scale of the circular law. -/
theorem isDeterminantal_eigenvaluePointMeasure_smul_ginibreComplex (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    IsDeterminantal (ginibreComplex n n) (fun A ↦ ((c : ℂ) • A).eigenvaluePointMeasure)
      (fun z w ↦ (((c ^ 2)⁻¹ : ℝ) : ℂ) * ginibreKernel n (c⁻¹ * z) (c⁻¹ * w)) volume := by
  have h := (isDeterminantal_eigenvaluePointMeasure_ginibreComplex n).map_smulOfNeZero hc
  have he : Homeomorph.smulOfNeZero (c : ℂ) (Complex.ofReal_ne_zero.2 hc) =
      Homeomorph.smulOfNeZero (α := ℂ) c hc := by
    ext z
    simp
  simp_rw [eigenvaluePointMeasure_smul (Complex.ofReal_ne_zero.2 hc), he]
  simpa only [Complex.finrank_real_complex, sq_abs, Complex.real_smul, Complex.ofReal_inv,
    RCLike.ofReal_eq_complex_ofReal] using h

/-! ### Eigenvalue counts and Kostlan's theorem -/

/-- **The complex Ginibre eigenvalue counts are determinantal.** The joint law of the numbers of
eigenvalues of an `n × n` complex Ginibre matrix, counted with multiplicity, in a family of
measurable windows is the count law of the determinantal ensemble of the Ginibre functions `φₖ`,
`k < n`. -/
theorem map_toNat_count_eigenvaluePointMeasure_ginibreComplex {κ : Type*} {B : κ → Set ℂ}
    (hB : ∀ j, MeasurableSet (B j)) :
    (ginibreComplex n n).map (fun A j ↦ (A.eigenvaluePointMeasure.count (B j)).toNat) =
      determinantalCountLaw volume (fun k : Fin n ↦ ginibreFunction k) B := by
  have hF : Measurable fun (ξ : PointMeasure ℂ) j ↦ (ξ.count (B j)).toNat :=
    Measurable.of_eval fun j ↦ PointMeasure.measurable_comp_toNat_count (hB j) id
  simpa only [determinantalCountLaw_def, Function.comp_def, ENat.toNat_natCast,
    PointMeasure.count_ofTuple_eq_particleCount _ (hB _)] using
    ((identDistrib_eigenvaluePointMeasure_ginibreComplex n).comp hF).map_eq

/-- **Kostlan's theorem for complex Ginibre eigenvalues**, in generating-function form: the number
`N` of eigenvalues of an `n × n` complex Ginibre matrix in the centered closed disc of radius
`r ≥ 0`, counted with multiplicity, satisfies
`E z ^ N = ∏_{k<n} (1 + (z - 1) P(Γ_{k+1} ≤ r²))`. This is the generating function of
`#{k < n : Γ_{k+1} ≤ r²}` for independent Gamma variables `Γ_{k+1}` with shape `k + 1` and
rate `1`. -/
theorem integral_pow_count_closedBall_ginibreComplex (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ∫ A, z ^ (A.eigenvaluePointMeasure.count (Metric.closedBall 0 r)).toNat ∂ginibreComplex n n =
      ∏ k ∈ Finset.range n, (1 + (z - 1) * (cdf (gammaMeasure (k + 1) 1) (r ^ 2) : ℂ)) := by
  have hB : MeasurableSet (Metric.closedBall (0 : ℂ) r) := measurableSet_closedBall
  have h := ((identDistrib_eigenvaluePointMeasure_ginibreComplex n).comp
    (PointMeasure.measurable_comp_toNat_count hB (z ^ ·))).integral_eq
  simpa only [Function.comp_def, PointMeasure.count_ofTuple_eq_particleCount _ hB,
    ENat.toNat_natCast,
    integral_pow_particleCount_closedBall_determinantalEnsemble_ginibreFunction n hr z] using h

/-- **Gap probabilities of complex Ginibre eigenvalues**: a null-measurable window `B` that is
invariant under rotations up to null sets contains no eigenvalue of an `n × n` complex Ginibre
matrix with probability `∏_{k<n} (1 - ∫_B |φₖ|²)`, with `φₖ` the Ginibre functions. -/
theorem measureReal_disjoint_spectrum_ginibreComplex (n : ℕ) {B : Set ℂ}
    (hBm : NullMeasurableSet B) (hB : ∀ u : ℂ, ‖u‖ = 1 → (u * ·) ⁻¹' B =ᵐ[volume] B) :
    (ginibreComplex n n).real {A | Disjoint (spectrum ℂ A) B} =
      ∏ k ∈ Finset.range n, (1 - ∫ w in B, ‖ginibreFunction k w‖ ^ 2) := by
  -- Replace `B` by a measurable superset `C`. Almost surely no eigenvalue lies in the null set
  -- `C \ B`, so `B` and `C` have the same gap probability.
  obtain ⟨C, hBC, hCm, hC⟩ := hBm.exists_measurable_superset_ae_eq
  have hgap : {A | Disjoint (spectrum ℂ A) B} =ᵐ[ginibreComplex n n]
      eigenvaluePointMeasure ⁻¹' {ξ | ξ.count C = 0} := by
    filter_upwards [(isDeterminantal_eigenvaluePointMeasure_ginibreComplex n).ae_count_eq_zero
      (ae_eq_set.1 hC).1] with A hA
    rw [count_eigenvaluePointMeasure_eq_zero_iff] at hA
    rw [mem_preimage, mem_ofPred_eq, count_eigenvaluePointMeasure_eq_zero_iff,
      ← union_sdiff_cancel hBC, disjoint_union_right]
    exact (and_iff_left hA).symm
  have hCrot (u : ℂ) (hu : ‖u‖ = 1) : (u * ·) ⁻¹' C =ᵐ[volume] C := by
    have h := (rotation ⟨u, mem_sphere_zero_iff_norm.2 hu⟩).measurePreserving
      |>.quasiMeasurePreserving.preimage_ae_eq hC
    exact (h.trans (hB u hu)).trans hC.symm
  have hs : MeasurableSet {ξ : PointMeasure ℂ | ξ.count C = 0} :=
    PointMeasure.measurable_count hCm (measurableSet_singleton 0)
  have hcount : PointMeasure.ofTuple ⁻¹' {ξ | ξ.count C = 0} =
      {x : Fin n → ℂ | particleCount x C = 0} := by
    ext x
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq,
      PointMeasure.count_ofTuple_eq_particleCount x hCm, Nat.cast_eq_zero]
  rw [measureReal_congr hgap, measureReal_def,
    (identDistrib_eigenvaluePointMeasure_ginibreComplex n).measure_mem_eq hs, hcount,
    ← measureReal_def,
    measureReal_determinantalEnsemble_ginibreFunction_particleCount_eq_zero n
      hCm.nullMeasurableSet hCrot]
  simp_rw [setIntegral_congr_set hC]

/-- **The hole probability of a complex Ginibre matrix**: no eigenvalue of an `n × n` complex
Ginibre matrix lies in the centered closed disc of radius `r ≥ 0` with probability
`∏_{k<n} e^{-r²} ∑_{j ≤ k} r ^ (2j) / j!`. -/
theorem measureReal_disjoint_spectrum_closedBall_ginibreComplex (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (ginibreComplex n n).real {A | Disjoint (spectrum ℂ A) (Metric.closedBall 0 r)} =
      ∏ k ∈ Finset.range n,
        Real.exp (-r ^ 2) * ∑ j ∈ Finset.range (k + 1), (r ^ 2) ^ j / j.factorial := by
  rw [measureReal_disjoint_spectrum_ginibreComplex n measurableSet_closedBall.nullMeasurableSet
    fun u hu ↦ .of_eq (Set.ext fun _ ↦ by simp [hu])]
  simp_rw [setIntegral_closedBall_norm_ginibreFunction_sq _ hr, sub_sub_cancel]

/-- **Kostlan's law of the spectral radius** (Kostlan 1992): all eigenvalues of an `n × n` complex
Ginibre matrix lie in the centered closed disc of radius `r ≥ 0` with probability
`∏_{k<n} P(Γ_{k+1} ≤ r²)`, for Gamma variables `Γ_{k+1}` with shape `k + 1` and rate `1`. This is
the distribution function at `r²` of the maximum of `n` independent such variables. -/
theorem measureReal_spectrum_subset_closedBall_ginibreComplex (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (ginibreComplex n n).real {A | spectrum ℂ A ⊆ Metric.closedBall 0 r} =
      ∏ k ∈ Finset.range n, cdf (gammaMeasure (k + 1) 1) (r ^ 2) := by
  have hB : MeasurableSet (Metric.closedBall (0 : ℂ) r) := measurableSet_closedBall
  have hint (k : ℕ) : Integrable fun w ↦ ‖ginibreFunction k w‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (continuous_ginibreFunction k).aestronglyMeasurable).1
      (memLp_two_ginibreFunction k)
  have hone (k : ℕ) : ∫ w, ‖ginibreFunction k w‖ ^ 2 = 1 := by
    have h := integral_ginibreFunction_mul_conj k k
    simp only [Complex.mul_conj', ↓reduceIte] at h
    exact_mod_cast h
  simp_rw [← disjoint_compl_right_iff_subset]
  rw [measureReal_disjoint_spectrum_ginibreComplex n hB.compl.nullMeasurableSet
    fun u hu ↦ .of_eq (Set.ext fun _ ↦ by simp [hu])]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← setIntegral_closedBall_norm_ginibreFunction_sq_eq_cdf_gammaMeasure k hr, ← hone k,
    ← integral_add_compl hB (hint k), add_sub_cancel_right]

end TauCeti.Probability
