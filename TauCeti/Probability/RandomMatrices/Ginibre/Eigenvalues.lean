/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.Kernel
import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular.Coordinates
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.LexChamber
import TauCeti.MeasureTheory.Measure.Matrix.Charpoly.Roots
import TauCeti.MeasureTheory.Measure.Matrix.Schur.Integration
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.RandomMatrices.Ginibre.Density

/-!
# The eigenvalue density of the complex Ginibre ensemble

The eigenvalues of an `n × n` complex Ginibre matrix, counted with algebraic multiplicity and
numbered in uniformly random order, have the joint density
`(π ^ n ∏_{k=1}^{n} k!)⁻¹ e^{-∑ᵢ |zᵢ|²} ∏_{i<j} |zᵢ - zⱼ|²` on `ℂ ^ n` with respect to Lebesgue
measure (Ginibre 1965). This is the determinantal ensemble of the Ginibre functions
`φₖ(z) = (π k!) ^ (-1 / 2) z ^ k e^{-|z|² / 2}`, `k < n`
(`TauCeti.Probability.determinantalEnsemble_ginibreFunction`).

The unordered eigenvalues are the multiset of roots of the characteristic polynomial, and a
statistic of them is a function `G` of finite multisets. The statements ask only that `G` be
measurable as a function of `n` complex numbers, so they need no measurable choice of an ordering.

The proof starts from the Schur change of variables
(`TauCeti.exists_lintegral_eq_mul_setLIntegral_schurMatrixEquiv`): Lebesgue measure on the
matrices, tested against functions invariant under unitary conjugation, is a constant multiple of
Lebesgue measure on the upper triangular matrices whose diagonal is lexicographically increasing,
weighted by the squared Vandermonde of the diagonal. The Gaussian density of the matrix is
invariant, and on a triangular matrix it is a product over the entries. So the entries above the
diagonal integrate out, and the diagonal keeps the weight `e^{-∑ᵢ |zᵢ|²} ∏_{i<j} |zᵢ - zⱼ|²`.
Both sides are probability measures, so the constant is one.

## Main results

* `TauCeti.Probability.lintegral_comp_roots_charpoly_ginibreComplex`,
  `TauCeti.Probability.map_comp_roots_charpoly_ginibreComplex` and
  `TauCeti.Probability.integral_comp_roots_charpoly_ginibreComplex`: means and laws of statistics
  of the eigenvalues, through the determinantal ensemble.
* `TauCeti.Probability.ginibreComplex_eigenvalue_density`: the explicit density.
* `TauCeti.Probability.lintegral_sum_perm_comp_ginibreComplex` and
  `TauCeti.Probability.map_comp_perm_ginibreComplex_prod_uniformOn`: the eigenvalues numbered in
  uniformly random order.

## References

* J. Ginibre, *Statistical ensembles of complex, quaternion, and real matrices*, J. Math. Phys. 6
  (1965), 440–449.
* J. B. Hough, M. Krishnapur, Y. Peres, B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS (2009), §6.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Polynomial
open scoped ENNReal

namespace TauCeti.Probability

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
/-- The entries of an upper triangular matrix, on and above the diagonal. -/
local notation "Upper" => {ij : Fin n × Fin n // Prod.fst ij ≤ Prod.snd ij} → ℂ
/-- The diagonal entries of upper triangular coordinates. -/
local notation "dg" a:max => fun i ↦ a (Subtype.mk (i, i) le_rfl)
/-- The upper triangular matrix with entries `a`. -/
local notation "tri" a => schurMatrixEquiv (a, (0 : FinStrictUpper n → ℂ))

/-- The characteristic roots of a triangular matrix are its diagonal entries. -/
private theorem roots_charpoly_schurMatrixEquiv (a : Upper) :
    (tri a).charpoly.roots = Finset.univ.val.map (dg a) := by
  have h : (tri a).IsUpperTriangular := (isUpperTriangular_schurMatrixEquiv_iff _).2 rfl
  rw [charpoly_of_isUpperTriangular _ h, ← charpoly_diagonal, roots_charpoly_diagonal]
  simp only [schurMatrixEquiv_apply_of_le _ le_rfl]

/-- A product of standard complex Gaussian densities is one exponential of the squared norms. -/
private theorem prod_ofReal_exp_neg_norm_sq_div_pi {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ∏ i, ENNReal.ofReal (Real.exp (-‖z i‖ ^ 2) / Real.pi) =
      ENNReal.ofReal (Real.exp (-∑ i, ‖z i‖ ^ 2) / Real.pi ^ Fintype.card ι) := by
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity, Finset.prod_div_distrib,
    ← Real.exp_sum, Finset.sum_neg_distrib, Finset.prod_const, Finset.card_univ]

/-- On triangular matrices the Ginibre density is a constant multiple of the product, over the
entries on and above the diagonal, of standard complex Gaussian densities. -/
private theorem exists_ginibreComplexPDF_schurMatrixEquiv :
    ∃ C : ℝ≥0∞, ∀ a : Upper, ginibreComplexPDF n n (tri a) =
      C * ∏ ij, ENNReal.ofReal (Real.exp (-‖a ij‖ ^ 2) / Real.pi) := by
  refine ⟨ENNReal.ofReal (Real.pi ^ Fintype.card {ij : Fin n × Fin n // ij.1 ≤ ij.2} /
    Real.pi ^ (n * n)), fun a ↦ ?_⟩
  -- The entries below the diagonal vanish.
  have hsum : ∑ i, ∑ j, ‖(tri a) i j‖ ^ 2 = ∑ ij, ‖a ij‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' fun i j ↦ ‖(tri a) i j‖ ^ 2,
      ← Fintype.sum_subtype_add_sum_subtype fun ij : Fin n × Fin n ↦ ij.1 ≤ ij.2]
    have h0 (ij : {ij : Fin n × Fin n // ¬ij.1 ≤ ij.2}) :
        ‖(tri a) ij.val.1 ij.val.2‖ ^ 2 = 0 := by
      rw [schurMatrixEquiv_apply_of_gt _ (not_le.1 ij.property)]
      simp
    rw [Finset.sum_congr rfl fun ij _ ↦ h0 ij, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun ij _ ↦ by rw [schurMatrixEquiv_apply_of_le _ ij.property]
  rw [ginibreComplexPDF_def, hsum, prod_ofReal_exp_neg_norm_sq_div_pi,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Up to a constant, the Gaussian weight of the diagonal times the squared gaps of its entries is
the determinantal density of the Ginibre functions. -/
private theorem exists_ofReal_prod_norm_sub_sq_mul_prod_exp_eq (n : ℕ) :
    ∃ C : ℝ≥0∞, ∀ z : Fin n → ℂ,
      ENNReal.ofReal (∏ ij : FinStrictUpper n, ‖z ij.val.1 - z ij.val.2‖ ^ 2) *
          ∏ i, ENNReal.ofReal (Real.exp (-‖z i‖ ^ 2) / Real.pi) =
        C * ENNReal.ofReal (determinantalDensity (fun k : Fin n ↦ ginibreFunction k) z) := by
  refine ⟨ENNReal.ofReal ((Real.pi ^ n * ∏ k ∈ Finset.range (n + 1), (k.factorial : ℝ)) /
    Real.pi ^ n), fun z ↦ ?_⟩
  -- The product over the pairs `i < j` as an iterated product.
  have hprod : ∏ ij : FinStrictUpper n, ‖z ij.val.1 - z ij.val.2‖ ^ 2 =
      ∏ i, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2 := by
    have h := congrArg (‖·‖ ^ 2) (det_vandermonde_eq_prod_finStrictUpper z)
    simp only [det_vandermonde, norm_prod, ← Finset.prod_pow] at h
    rw [h]
    exact Finset.prod_congr rfl fun ij _ ↦ by rw [norm_sub_rev]
  rw [prod_ofReal_exp_neg_norm_sq_div_pi, determinantalDensity_ginibreFunction, hprod,
    Fintype.card_fin, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Integrating out the entries above the diagonal of a triangular matrix with independent
standard complex Gaussian entries. -/
private theorem lintegral_comp_diag_mul_prod_exp {Φ : (Fin n → ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ a : Upper, Φ (dg a) * ∏ ij, ENNReal.ofReal (Real.exp (-‖a ij‖ ^ 2) / Real.pi) =
      ∫⁻ z, Φ z * ∏ i, ENNReal.ofReal (Real.exp (-‖z i‖ ^ 2) / Real.pi) := by
  let w (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)
  have hw : Measurable w := by fun_prop
  have hγ : volume.withDensity w = properComplexGaussianScalar :=
    properComplexGaussianScalar_eq_withDensity.symm
  have : IsProbabilityMeasure (volume.withDensity w) := hγ ▸ inferInstance
  have hpi {ι : Type} [Fintype ι] {Ψ : (ι → ℂ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
      ∫⁻ z, Ψ z * ∏ i, w (z i) = ∫⁻ z, Ψ z ∂Measure.pi fun _ : ι ↦ volume.withDensity w := by
    rw [pi_withDensity _ fun _ ↦ hw, ← volume_pi,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hΨ]
    simp only [Pi.mul_apply, mul_comm]
  -- The diagonal entries of a Gaussian array are a Gaussian vector.
  have hdiag := measurePreserving_infinitePi_comp_of_injective
    (fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ volume.withDensity w)
    (f := fun i : Fin n ↦ ⟨(i, i), le_rfl⟩) fun i j h ↦ congrArg (fun p ↦ p.val.1) h
  rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi] at hdiag
  exact ((hpi (hΦ.comp hdiag.measurable)).trans (hdiag.lintegral_comp hΦ)).trans (hpi hΦ).symm

/-- The integral of a symmetric statistic against a determinantal ensemble on `ℂ ^ n` is `n!` times
the integral over the lexicographic chamber. -/
private theorem lintegral_determinantalEnsemble_eq_factorial_mul_setLIntegral_lexChamber
    {f : Fin n → ℂ → ℂ} (hf : ∀ k, Measurable (f k)) {G : Multiset ℂ → ℝ≥0∞}
    (hG : Measurable fun z : Fin n → ℂ ↦ G (Finset.univ.val.map z)) :
    ∫⁻ z, G (Finset.univ.val.map z) ∂determinantalEnsemble volume f =
      Nat.factorial n * ∫⁻ z in lexChamber n,
        ENNReal.ofReal (determinantalDensity f z) * G (Finset.univ.val.map z) := by
  rw [determinantalEnsemble_def, ← volume_pi, lintegral_withDensity_eq_lintegral_mul _
    (measurable_determinantalDensity hf).ennreal_ofReal hG]
  refine lintegral_eq_factorial_mul_setLIntegral_lexChamber fun σ z ↦ ?_
  simp only [Pi.mul_apply, determinantalDensity_comp_perm]
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Over triangular matrices with diagonal in the lexicographic chamber, the Ginibre density times
the squared Vandermonde of the diagonal integrates a symmetric statistic of the diagonal to a
constant multiple of its integral against the determinantal ensemble of the Ginibre functions. -/
private theorem exists_setLIntegral_ginibreComplexPDF_schurMatrixEquiv_eq_mul :
    ∃ C : ℝ≥0∞, ∀ G : Multiset ℂ → ℝ≥0∞,
      Measurable (fun z : Fin n → ℂ ↦ G (Finset.univ.val.map z)) →
        ∫⁻ a : Upper in {a | dg a ∈ lexChamber n},
            ENNReal.ofReal (∏ ij : FinStrictUpper n, ‖(dg a) ij.val.1 - (dg a) ij.val.2‖ ^ 2) *
              (ginibreComplexPDF n n (tri a) * G (tri a).charpoly.roots) =
          C * ∫⁻ z, G (Finset.univ.val.map z)
            ∂determinantalEnsemble volume (fun k : Fin n ↦ ginibreFunction k) := by
  obtain ⟨C₁, hC₁⟩ := exists_ginibreComplexPDF_schurMatrixEquiv (n := n)
  obtain ⟨C₂, hC₂⟩ := exists_ofReal_prod_norm_sub_sq_mul_prod_exp_eq n
  refine ⟨C₁ * (C₂ * (Nat.factorial n : ℝ≥0∞)⁻¹), fun G hG ↦ ?_⟩
  let D (z : Fin n → ℂ) : ℝ≥0∞ :=
    ENNReal.ofReal (determinantalDensity (fun k : Fin n ↦ ginibreFunction k) z)
  let V (z : Fin n → ℂ) : ℝ≥0∞ :=
    ENNReal.ofReal (∏ ij : FinStrictUpper n, ‖z ij.val.1 - z ij.val.2‖ ^ 2)
  have hf (k : Fin n) : Measurable (ginibreFunction k) := (continuous_ginibreFunction k).measurable
  have hDG : Measurable fun z ↦ D z * G (Finset.univ.val.map z) :=
    (measurable_determinantalDensity hf).ennreal_ofReal.mul hG
  have hV : Measurable V := by fun_prop
  let Φ := (lexChamber n).indicator fun z ↦ V z * G (Finset.univ.val.map z)
  have hΦ : Measurable Φ := (hV.mul hG).indicator (measurableSet_lexChamber (n := n))
  have hdg : Measurable fun a : Upper ↦ dg a := by fun_prop
  have hΦw : Measurable fun a : Upper ↦
      Φ (dg a) * ∏ ij, ENNReal.ofReal (Real.exp (-‖a ij‖ ^ 2) / Real.pi) :=
    (hΦ.comp hdg).mul (by fun_prop)
  have hset : MeasurableSet {a : Upper | dg a ∈ lexChamber n} := hdg measurableSet_lexChamber
  calc _ = ∫⁻ a : Upper, C₁ * (Φ (dg a) *
        ∏ ij, ENNReal.ofReal (Real.exp (-‖a ij‖ ^ 2) / Real.pi)) := by
        rw [← lintegral_indicator hset]
        refine lintegral_congr fun a ↦ ?_
        by_cases ha : dg a ∈ lexChamber n
        · rw [indicator_of_mem (s := {a : Upper | dg a ∈ lexChamber n}) ha,
            roots_charpoly_schurMatrixEquiv, hC₁]
          simp only [Φ, V, indicator_of_mem ha]
          ring
        · rw [indicator_of_notMem (s := {a : Upper | dg a ∈ lexChamber n}) ha]
          simp only [Φ, indicator_of_notMem ha, zero_mul, mul_zero]
    _ = C₁ * ∫⁻ z in lexChamber n, C₂ * (D z * G (Finset.univ.val.map z)) := by
        rw [lintegral_const_mul _ hΦw, lintegral_comp_diag_mul_prod_exp hΦ,
          ← lintegral_indicator measurableSet_lexChamber]
        congr 1
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ lexChamber n
        · simp only [Φ, indicator_of_mem hz, V, D, ← mul_assoc, ← hC₂]
          ring
        · simp only [Φ, indicator_of_notMem hz, zero_mul]
    _ = _ := by
        rw [lintegral_const_mul _ hDG,
          lintegral_determinantalEnsemble_eq_factorial_mul_setLIntegral_lexChamber hf hG,
          mul_assoc, mul_assoc,
          ENNReal.inv_mul_cancel_left (by positivity) (ENNReal.natCast_ne_top _)]

/-- The Schur change of variables for the Ginibre law, up to a constant. -/
private theorem exists_lintegral_comp_roots_charpoly_eq_mul :
    ∃ C : ℝ≥0∞, ∀ G : Multiset ℂ → ℝ≥0∞,
      Measurable (fun z : Fin n → ℂ ↦ G (Finset.univ.val.map z)) →
        ∫⁻ A, G A.charpoly.roots ∂ginibreComplex n n =
          C * ∫⁻ z, G (Finset.univ.val.map z)
            ∂determinantalEnsemble volume (fun k : Fin n ↦ ginibreFunction k) := by
  obtain ⟨c, -, hc⟩ := exists_lintegral_eq_mul_setLIntegral_schurMatrixEquiv (n := n)
  obtain ⟨C, hC⟩ := exists_setLIntegral_ginibreComplexPDF_schurMatrixEquiv_eq_mul (n := n)
  refine ⟨c * C, fun G hG ↦ ?_⟩
  have hGm : Measurable fun A : Mat ↦ G A.charpoly.roots := hG.comp_roots_charpoly
  -- The weighted statistic is invariant under unitary conjugation.
  have hinv (U : unitaryGroup (Fin n) ℂ) (A : Mat) :
      ginibreComplexPDF n n (Unitary.conjStarAlgAut ℂ Mat U A) *
          G (Unitary.conjStarAlgAut ℂ Mat U A).charpoly.roots =
        ginibreComplexPDF n n A * G A.charpoly.roots := by
    have hχ : (U.val * A * star U.val).charpoly = A.charpoly := by
      simpa only [Unitary.coe_star, star_star] using charpoly_unitary_conj A (star U)
    rw [Unitary.conjStarAlgAut_apply, hχ, ginibreComplexPDF_unitary_mul_mul n n U.property
      (Unitary.star_mem U.property)]
  rw [mul_assoc, ← hC G hG, ginibreComplex_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ginibreComplexPDF n n) hGm]
  exact hc _ ((measurable_ginibreComplexPDF n n).mul hGm) hinv

/-! ### The law of the eigenvalues -/

/-- **The complex Ginibre eigenvalue density**, for nonnegative statistics: the mean of a statistic
of the characteristic roots of an `n × n` complex Ginibre matrix is its mean for the determinantal
ensemble of the Ginibre functions `φₖ`, `k < n`. -/
theorem lintegral_comp_roots_charpoly_ginibreComplex {G : Multiset ℂ → ℝ≥0∞}
    (hG : Measurable fun z : Fin n → ℂ ↦ G (Finset.univ.val.map z)) :
    ∫⁻ A, G A.charpoly.roots ∂ginibreComplex n n =
      ∫⁻ z, G (Finset.univ.val.map z)
        ∂determinantalEnsemble volume fun k : Fin n ↦ ginibreFunction k := by
  obtain ⟨C, hC⟩ := exists_lintegral_comp_roots_charpoly_eq_mul (n := n)
  have := isProbabilityMeasure_determinantalEnsemble_ginibreFunction n
  -- Both laws are probability measures, so the constant is one.
  have h1 : C = 1 := by simpa using (hC (fun _ ↦ 1) measurable_const).symm
  rw [hC G hG, h1, one_mul]

/-- **The law of the complex Ginibre eigenvalues.** A statistic of the characteristic roots of an
`n × n` complex Ginibre matrix, as a multiset, has the law of the same statistic of the
determinantal ensemble of the Ginibre functions `φₖ`, `k < n`. -/
theorem map_comp_roots_charpoly_ginibreComplex {X : Type*} [MeasurableSpace X]
    {G : Multiset ℂ → X} (hG : Measurable fun z : Fin n → ℂ ↦ G (Finset.univ.val.map z)) :
    (ginibreComplex n n).map (fun A ↦ G A.charpoly.roots) =
      (determinantalEnsemble volume fun k : Fin n ↦ ginibreFunction k).map
        fun z ↦ G (Finset.univ.val.map z) := by
  ext s hs
  have h := lintegral_comp_roots_charpoly_ginibreComplex (n := n)
    (G := fun m ↦ s.indicator 1 (G m)) ((measurable_one.indicator hs).comp hG)
  rwa [← lintegral_map (measurable_one.indicator hs) hG.comp_roots_charpoly,
    ← lintegral_map (measurable_one.indicator hs) hG, lintegral_indicator_one hs,
    lintegral_indicator_one hs] at h

/-- **The complex Ginibre eigenvalue density**, for vector-valued statistics: the mean of a
statistic of the characteristic roots is its mean for the determinantal ensemble of the Ginibre
functions. No integrability is needed: if one integral is undefined, so is the other. -/
theorem integral_comp_roots_charpoly_ginibreComplex {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {G : Multiset ℂ → F} (hG : Measurable fun z : Fin n → ℂ ↦ G (Finset.univ.val.map z)) :
    ∫ A, G A.charpoly.roots ∂ginibreComplex n n =
      ∫ z, G (Finset.univ.val.map z)
        ∂determinantalEnsemble volume fun k : Fin n ↦ ginibreFunction k := by
  have h1 := integral_map (μ := ginibreComplex n n) (f := fun y : F ↦ y)
    hG.comp_roots_charpoly.aemeasurable aestronglyMeasurable_id
  have h2 := integral_map (μ := determinantalEnsemble volume fun k : Fin n ↦ ginibreFunction k)
    (f := fun y : F ↦ y) hG.aemeasurable aestronglyMeasurable_id
  rw [← h1, map_comp_roots_charpoly_ginibreComplex hG, h2]

/-- **The complex Ginibre eigenvalue density** (Ginibre 1965). For a measurable statistic `G` of
the characteristic roots of an `n × n` complex Ginibre matrix, counted with multiplicity,
`E G = ∫_{ℂ ^ n} G(z) (π ^ n ∏_{k=1}^{n} k!)⁻¹ e^{-∑ᵢ |zᵢ|²} ∏_{i<j} |zᵢ - zⱼ|² dz`. No
integrability of `G` is needed: if one integral is undefined, so is the other. -/
theorem ginibreComplex_eigenvalue_density (n : ℕ) (G : Multiset ℂ → ℝ)
    (hG : Measurable fun z : Fin n → ℂ ↦ G (Finset.univ.val.map z)) :
    ∫ M, G M.charpoly.roots ∂ginibreComplex n n =
      ∫ z : Fin n → ℂ, G (Finset.univ.val.map z) *
        ((Real.pi ^ n * ∏ k ∈ Finset.range n, ((k + 1).factorial : ℝ))⁻¹ *
          Real.exp (-∑ i, ‖z i‖ ^ 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2) := by
  rw [integral_comp_roots_charpoly_ginibreComplex hG, integral_determinantalEnsemble
    fun k : Fin n ↦ (continuous_ginibreFunction k).aemeasurable, ← volume_pi]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have hrev : ∏ i, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ^ 2 =
      ∏ i, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ 2 :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by rw [norm_sub_rev]
  beta_reduce
  rw [determinantalDensity_ginibreFunction, hrev, Finset.prod_range_succ', Nat.factorial_zero,
    Nat.cast_one, mul_one, smul_eq_mul, mul_comm]

/-- **The eigenvalues in uniformly random order**, averaged form. If `Λ` lists the characteristic
roots of every matrix with multiplicity, in any order, then averaging a function `H` of `n` complex
numbers over the `n!` reorderings of `Λ A`, and then over the complex Ginibre matrix `A`, gives the
integral of `H` against the determinantal ensemble of the Ginibre functions. The listing `Λ` need
not be measurable. -/
theorem lintegral_sum_perm_comp_ginibreComplex {Λ : Matrix (Fin n) (Fin n) ℂ → Fin n → ℂ}
    (hΛ : ∀ A, A.charpoly.roots = Finset.univ.val.map (Λ A)) {H : (Fin n → ℂ) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ A, (Nat.factorial n : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin n), H (Λ A ∘ σ)
        ∂ginibreComplex n n =
      ∫⁻ z, H z ∂determinantalEnsemble volume fun k : Fin n ↦ ginibreFunction k := by
  have hHσ (σ : Equiv.Perm (Fin n)) : Measurable fun z : Fin n → ℂ ↦ H (z ∘ σ) :=
    hH.comp (by fun_prop)
  let F (z : Fin n → ℂ) : ℝ≥0∞ := (Nat.factorial n : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin n), H (z ∘ σ)
  have hF : Measurable F := (Finset.measurable_fun_sum _ fun σ _ ↦ hHσ σ).const_mul _
  -- The average over the reorderings does not depend on the order, so it is a function of the
  -- multiset of the coordinates.
  have hfac : F.FactorsThrough fun z : Fin n → ℂ ↦ Finset.univ.val.map z := fun z w hzw ↦ by
    obtain ⟨τ, rfl⟩ := Function.exists_perm_of_map_univ_eq hzw
    simp only [F, Function.comp_assoc, ← Equiv.Perm.coe_mul]
    exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft τ) fun σ : Equiv.Perm (Fin n) ↦ H (w ∘ σ))
  let G := Function.extend (fun z : Fin n → ℂ ↦ Finset.univ.val.map z) F 0
  have hG (z : Fin n → ℂ) : G (Finset.univ.val.map z) = F z := hfac.extend_apply _ z
  calc ∫⁻ A, F (Λ A) ∂ginibreComplex n n = ∫⁻ A, G A.charpoly.roots ∂ginibreComplex n n := by
        simp_rw [hΛ, hG]
    _ = ∫⁻ z, F z ∂determinantalEnsemble volume fun k : Fin n ↦ ginibreFunction k := by
        rw [lintegral_comp_roots_charpoly_ginibreComplex (by simpa only [hG] using hF)]
        simp_rw [hG]
    _ = _ := by
        have hσ (σ : Equiv.Perm (Fin n)) := (measurePreserving_comp_perm_determinantalEnsemble
          volume (fun k : Fin n ↦ ginibreFunction k) σ).lintegral_comp hH
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun σ _ ↦ hHσ σ),
          lintegral_finsetSum _ fun σ _ ↦ hHσ σ, Finset.sum_congr rfl fun σ _ ↦ hσ σ,
          Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.inv_mul_cancel_left (by positivity) (ENNReal.natCast_ne_top _)]

/-- **The eigenvalues in uniformly random order** (Ginibre 1965). Let `Λ` list the characteristic
roots of every matrix with multiplicity, measurably in the matrix; such listings exist
(`Matrix.exists_measurable_roots_charpoly_eq`). If the eigenvalues `Λ A` of an `n × n` complex
Ginibre matrix `A` are numbered by an independent uniform permutation, their joint law is the
determinantal ensemble of the Ginibre functions, with the density
`(π ^ n ∏_{k=1}^{n} k!)⁻¹ e^{-∑ᵢ |zᵢ|²} ∏_{i<j} |zᵢ - zⱼ|²` on `ℂ ^ n`
(`TauCeti.Probability.determinantalEnsemble_ginibreFunction`). -/
theorem map_comp_perm_ginibreComplex_prod_uniformOn [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {Λ : Matrix (Fin n) (Fin n) ℂ → Fin n → ℂ} (hΛm : Measurable Λ)
    (hΛ : ∀ A, A.charpoly.roots = Finset.univ.val.map (Λ A)) :
    ((ginibreComplex n n).prod (uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))).map
        (fun p ↦ Λ p.1 ∘ p.2) =
      determinantalEnsemble volume fun k : Fin n ↦ ginibreFunction k := by
  have hmeas : Measurable fun p : Matrix (Fin n) (Fin n) ℂ × Equiv.Perm (Fin n) ↦ Λ p.1 ∘ p.2 :=
    measurable_from_prod_countable_left fun σ ↦
      Measurable.of_eval fun i ↦ (measurable_pi_apply (σ i)).comp hΛm
  ext s hs
  have h := lintegral_sum_perm_comp_ginibreComplex hΛ (measurable_one.indicator hs)
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs), ← lintegral_indicator_one hs, ← h]
  refine lintegral_congr fun A ↦ ?_
  classical
  have hcount : (Prod.mk A ⁻¹' ((fun p : Matrix (Fin n) (Fin n) ℂ × Equiv.Perm (Fin n) ↦
      Λ p.1 ∘ p.2) ⁻¹' s)) = ↑(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ Λ A ∘ σ ∈ s) := by
    ext σ
    simp
  rw [hcount, uniformOn_univ, Measure.count_apply_finset, Fintype.card_perm, Fintype.card_fin,
    ENNReal.div_eq_inv_mul]
  simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]

end TauCeti.Probability
