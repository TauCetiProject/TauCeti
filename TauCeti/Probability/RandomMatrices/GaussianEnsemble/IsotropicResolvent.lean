/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.Integrable
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Concentration
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Matrix.Polarization
import TauCeti.Analysis.Matrix.Resolvent.Secular
import TauCeti.Analysis.Matrix.Resolvent.Stability
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Unitary
import TauCeti.MeasureTheory.Integral.Bochner.Matrix
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.AlmostSure
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Semicircle.Spike
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Conjugation
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Principle
import TauCeti.Topology.Order.Lattice

/-!
# The isotropic resolvent of the GOE and GUE

Let `H_N = gaussianEnsemble β N G` be built from an array `G` of independent standard Gaussian
coordinates: the GOE for `β = 1` and the GUE otherwise. For a non-real `z` and a deterministic unit
vector `u`, the quadratic form `uᴴ (H_N - z)⁻¹ u` of the resolvent converges almost surely to the
resolvent transform `m(z) = ∫ (x - z)⁻¹ dσ(x)` of the semicircle law `σ`, whatever the unit vectors
`u = u_N` and whatever the coupling of the arrays across `N`. The normalized trace of the
resolvent, the average of these quadratic forms over an orthonormal basis, tends to `m(z)` by the
semicircle law; the point here is that a single direction already sees the limit.

The mean and the fluctuations are treated separately.

* The law of `H_N` is invariant under conjugation by real orthogonal matrices, which act on the
  array by orthogonal matrices (`TauCeti.Probability.gaussianEnsemble_one_goeConjMatrix_mulVec`
  and `TauCeti.Probability.gaussianEnsemble_gueConjMatrix_mulVec_of_ne_one`) and so preserve the
  standard Gaussian law. The mean resolvent therefore commutes with every real orthogonal matrix
  and is scalar (`TauCeti.mem_range_scalar_of_forall_commute_orthogonalComplexMatrix`): it is the
  mean normalized resolvent trace times the identity. So the mean of `uᴴ (H_N - z)⁻¹ u` is the
  mean normalized resolvent trace, which tends to `m(z)` by the almost sure semicircle law and
  dominated convergence.
* The quadratic form is `|Im z|⁻²`-Lipschitz in the matrix for the operator norm
  (`Matrix.IsHermitian.norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_le`), hence
  `√2 |Im z|⁻² / √N`-Lipschitz in the array, so by Gaussian concentration and the Borel–Cantelli
  lemma it is almost surely asymptotic to its mean
  (`TauCeti.Probability.ae_tendsto_sub_integral_of_lipschitzWith_complex`).

Almost surely the law holds at every non-real `z` simultaneously: it holds at the non-real points
of a countable dense set, and the quadratic forms are uniformly Lipschitz in `z` away from the real
axis (`Matrix.IsHermitian.norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_le_parameter`), hence
equicontinuous.

A real `x` off the spectrum of `H_N` is an eigenvalue of the rank-one spiked matrix
`H_N + θ u uᴴ` exactly when `1 + θ uᴴ (H_N - x)⁻¹ u = 0`
(`Matrix.mem_spectrum_add_vecMulVec_iff`). So the convergence at real `x` is the isotropic input for
locating the outliers of spiked GOE and GUE matrices. Since the largest eigenvalue of `H_N` tends to
the edge `2`, the convergence off the real axis extends to every real `x > 2`. We state this for the
compression `Uᴴ (H_N - x)⁻¹ U` by a matrix `U` with finitely many orthonormal columns.

## Main results

* `ProbabilityTheory.HasLaw.integral_inv_gaussianEnsemble_sub_smul_one`: the mean resolvent of
  the GOE and GUE is the mean normalized resolvent trace times the identity.
* `ProbabilityTheory.HasLaw.integral_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec`:
  the mean of `uᴴ (H_N - z)⁻¹ u` is `uᴴ u` times the mean normalized resolvent trace.
* `TauCeti.Probability.tendsto_integral_normalizedResolventTrace_gaussianEnsemble`: the mean
  normalized resolvent trace tends to the resolvent transform of the semicircle law.
* `lipschitzWith_star_dotProduct_inv_add_smul_gaussianEnsemble_sub_smul_one_mulVec`:
  for a Hermitian matrix `D`, the form `uᴴ (D + s H - z)⁻¹ v` is
  `‖u‖ ‖v‖ |Im z|⁻² |s| √2 / √N`-Lipschitz in the array; its case `D = 0`, `s = 1`, `u = v` is
  `TauCeti.Probability.lipschitzWith_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec`.
* `TauCeti.Probability.ae_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec`: for
  deterministic unit vectors `u_N`, almost surely `uᴴ (H_N - z)⁻¹ u` tends to the resolvent
  transform of the semicircle law at `z`.
* `TauCeti.Probability.ae_forall_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec`:
  almost surely, this holds at every non-real `z` at once.
* `TauCeti.Probability.ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul`:
  almost surely, the compression `Uᴴ (H_N - x)⁻¹ U` by a deterministic `U` with finitely many
  orthonormal columns tends to `m(x) • 1` at every real `x > 2`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.3 and §2.5.1.
* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521, §§2–4.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace TauCeti.Probability

variable {β n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For every `β`, conjugating `gaussianEnsemble β n g` by the complex matrix of a real
orthogonal matrix transforms the coordinates `g` by an orthogonal matrix. -/
private theorem exists_mem_orthogonalGroup_gaussianEnsemble_mulVec (β : ℕ)
    (O : orthogonalGroup (Fin n) ℝ) :
    ∃ M ∈ orthogonalGroup (Fin n × Fin n) ℝ, ∀ g : Fin n × Fin n → ℝ,
      gaussianEnsemble β n (M *ᵥ g) = (orthogonalComplexMatrix O : Matrix (Fin n) (Fin n) ℂ) *
        gaussianEnsemble β n g * (orthogonalComplexMatrix O : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  rcases eq_or_ne β 1 with rfl | hβ
  · exact ⟨goeConjMatrix n O, goeConjMatrix_mem_orthogonalGroup O, fun g ↦ by
      rw [coe_orthogonalComplexMatrix, gaussianEnsemble_one_goeConjMatrix_mulVec]⟩
  · exact ⟨gueConjMatrix n (orthogonalComplexMatrix O), gueConjMatrix_mem_orthogonalGroup _,
      gaussianEnsemble_gueConjMatrix_mulVec_of_ne_one hβ _⟩

/-- The GOE or GUE matrix is a continuous function of the Euclidean coordinates. -/
private theorem continuous_gaussianEnsemble_ofLp (β n : ℕ) :
    Continuous fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦ gaussianEnsemble β n x.ofLp :=
  continuous_gaussianEnsemble.comp (PiLp.continuous_ofLp 2 _)

/-- At a non-real `z`, the resolvent of `gaussianEnsemble β n` is integrable under the standard
Gaussian law of the Euclidean coordinates. -/
private theorem integrable_inv_gaussianEnsemble_sub_smul_one_stdGaussian (β n : ℕ) {z : ℂ}
    (hz : z.im ≠ 0) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦ (gaussianEnsemble β n x.ofLp - z • 1)⁻¹)
      (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))) :=
  (continuous_gaussianEnsemble_ofLp β n).integrable_inv_sub_smul_one
    (fun x ↦ isHermitian_gaussianEnsemble β n x.ofLp) hz

/-- At a non-real `z`, the resolvent of `gaussianEnsemble β n G` is integrable when the array `G`
has independent standard Gaussian coordinates. -/
private theorem integrable_inv_gaussianEnsemble_sub_smul_one {G : Ω → Fin n × Fin n → ℝ}
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun ω ↦ (gaussianEnsemble β n (G ω) - z • 1)⁻¹) P :=
  hG.toLp_stdGaussian.integrable_comp
    (integrable_inv_gaussianEnsemble_sub_smul_one_stdGaussian β n hz)

/-- The mean resolvent of `gaussianEnsemble β n` under the standard Gaussian law of the
coordinates is a scalar matrix. -/
private theorem integral_inv_gaussianEnsemble_sub_smul_one_mem_range_scalar (β n : ℕ) {z : ℂ}
    (hz : z.im ≠ 0) :
    ∫ x, (gaussianEnsemble β n x.ofLp - z • 1)⁻¹ ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin n)) ∈
      Set.range (scalar (Fin n)) := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))
  set R : EuclideanSpace ℝ (Fin n × Fin n) → Matrix (Fin n) (Fin n) ℂ :=
    fun x ↦ (gaussianEnsemble β n x.ofLp - z • 1)⁻¹ with hR_def
  have hR : Integrable R μ := integrable_inv_gaussianEnsemble_sub_smul_one_stdGaussian β n hz
  refine mem_range_scalar_of_forall_commute_orthogonalComplexMatrix fun O ↦ ?_
  set U : Matrix (Fin n) (Fin n) ℂ := ↑(orthogonalComplexMatrix O)
  have hU : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 (orthogonalComplexMatrix O).property
  have hU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 (orthogonalComplexMatrix O).property
  obtain ⟨M, hM, hconj⟩ := exists_mem_orthogonalGroup_gaussianEnsemble_mulVec β O
  set L := UnitaryGroup.toLinearIsometryEquiv (⟨M, hM⟩ : unitaryGroup (Fin n × Fin n) ℝ)
  -- The coordinate isometry `L` conjugates the resolvent by `U`.
  have hRL (x : EuclideanSpace ℝ (Fin n × Fin n)) : R (L x) = U * R x * Uᴴ := by
    set H := gaussianEnsemble β n x.ofLp
    have hsub : U * H * Uᴴ - z • 1 = U * (H - z • 1) * Uᴴ := by
      rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hU]
    simp only [hR_def, L, UnitaryGroup.toLinearIsometryEquiv_apply, hconj]
    rw [hsub, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hU, inv_eq_left_inv hU',
      mul_assoc]
  -- Averaging over the invariant Gaussian law, the mean resolvent is fixed by conjugation by `U`.
  have hfix : U * (∫ x, R x ∂μ) * Uᴴ = ∫ x, R x ∂μ := by
    calc U * (∫ x, R x ∂μ) * Uᴴ = ∫ x, U * R x * Uᴴ ∂μ := by
          rw [integral_mul_const_of_integrable (hR.const_mul U),
            integral_const_mul_of_integrable hR]
      _ = ∫ x, R (L x) ∂μ := by simp_rw [hRL]
      _ = ∫ x, R x ∂μ := L.integral_comp_stdGaussian R
  calc U * (∫ x, R x ∂μ) = U * (∫ x, R x ∂μ) * Uᴴ * U := by rw [mul_assoc _ Uᴴ, hU', mul_one]
    _ = (∫ x, R x ∂μ) * U := by rw [hfix]

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti TauCeti.Probability

variable {β n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The mean resolvent of the GOE and GUE is scalar.** If the array `G` has independent standard
Gaussian coordinates, then at every non-real `z` the mean resolvent of `gaussianEnsemble β n G` is
the mean normalized resolvent trace times the identity. -/
theorem integral_inv_gaussianEnsemble_sub_smul_one
    {G : Ω → Fin n × Fin n → ℝ} (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∫ ω, (gaussianEnsemble β n (G ω) - z • 1)⁻¹ ∂P =
      (∫ ω, (gaussianEnsemble β n (G ω)).normalizedResolventTrace z ∂P) • 1 := by
  have hY := hG.toLp_stdGaussian
  have hH (x : EuclideanSpace ℝ (Fin n × Fin n)) := isHermitian_gaussianEnsemble β n x.ofLp
  have h₁ := hY.integral_comp
    ((integrable_inv_gaussianEnsemble_sub_smul_one_stdGaussian β n hz).aestronglyMeasurable)
  have h₂ := hY.integral_comp ((continuous_gaussianEnsemble_ofLp β n)
    |>.matrix_normalizedResolventTrace_of_isHermitian hH hz).aestronglyMeasurable
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁, h₂]
  obtain ⟨c, hcR⟩ := integral_inv_gaussianEnsemble_sub_smul_one_mem_range_scalar β n hz
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact Subsingleton.elim _ _
  simp_rw [normalizedResolventTrace_eq_normalizedTraceCLM]
  rw [ContinuousLinearMap.integral_comp_comm _
      (integrable_inv_gaussianEnsemble_sub_smul_one_stdGaussian β n hz), ← hcR]
  simp [← smul_one_eq_diagonal, normalizedTraceCLM_one]

/-- The mean of the quadratic form `uᴴ (H - z)⁻¹ u` of the resolvent of the GOE or GUE matrix
`H = gaussianEnsemble β n G` is `uᴴ u` times its mean normalized resolvent trace. -/
theorem integral_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec
    {G : Ω → Fin n × Fin n → ℝ} (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {z : ℂ} (hz : z.im ≠ 0) (u : Fin n → ℂ) :
    ∫ ω, star u ⬝ᵥ (gaussianEnsemble β n (G ω) - z • 1)⁻¹ *ᵥ u ∂P =
      (star u ⬝ᵥ u) * ∫ ω, (gaussianEnsemble β n (G ω)).normalizedResolventTrace z ∂P := by
  have hR := integrable_inv_gaussianEnsemble_sub_smul_one (β := β) hG hz
  rw [integral_dotProduct_matrix_mulVec hR, hG.integral_inv_gaussianEnsemble_sub_smul_one hz,
    smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]

end ProbabilityTheory.HasLaw

namespace TauCeti.Probability

variable {β n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The semicircle law for the mean resolvent of the GOE and GUE.** Let each array `G n` have
independent standard Gaussian coordinates. At every non-real `z`, the mean normalized resolvent
trace of `gaussianEnsemble β N (G n)`, `N = n + 1`, tends to the resolvent transform of the
semicircle law at `z`. -/
theorem tendsto_integral_normalizedResolventTrace_gaussianEnsemble
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n ↦ ∫ ω, (gaussianEnsemble β (n + 1) (G n ω)).normalizedResolventTrace z ∂P)
      atTop (𝓝 (resolventTransform (semicircleReal 0 1 : Measure ℝ) z)) := by
  have := (hG 0).isProbabilityMeasure
  -- Dominated convergence, with the constant limit written as its own mean.
  suffices h : Tendsto (fun n ↦ ∫ ω, (gaussianEnsemble β (n + 1) (G n ω)).normalizedResolventTrace z
      ∂P) atTop (𝓝 (∫ _ : Ω, resolventTransform (semicircleReal 0 1 : Measure ℝ) z ∂P)) by
    simpa only [integral_const, probReal_univ, one_smul] using h
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ |z.im|⁻¹) (fun n ↦ ?_)
    (integrable_const _) (fun n ↦ .of_forall fun ω ↦ ?_) ?_
  · exact ((continuous_gaussianEnsemble.matrix_normalizedResolventTrace_of_isHermitian
      (isHermitian_gaussianEnsemble β (n + 1)) hz).measurable.comp_aemeasurable
        (hG n).aemeasurable).aestronglyMeasurable
  · rw [normalizedResolventTrace_eq_normalizedTraceCLM]
    exact (norm_normalizedTraceCLM_apply_le _).trans
      ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).l2_opNorm_inv_sub_smul_one_le hz)
  · filter_upwards [ae_tendsto_spectralMeasure_gaussianEnsemble_of_hasLaw (β := β) hG] with ω hω
    have h := ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hω hz
    simp only [Measure.coe_toProbabilityMeasure] at h
    refine h.congr fun n ↦ ?_
    exact resolventTransform_spectralMeasure _ _
      ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).notMem_spectrum_of_im_ne_zero hz)

/-- Let `D` be a Hermitian matrix. At a non-real `z`, the sesquilinear form `uᴴ (D + s H - z)⁻¹ v`
of the resolvent of `D + s H`, `H = gaussianEnsemble β n g`, is a
`‖u‖ ‖v‖ |Im z|⁻² |s| √2 / √n`-Lipschitz function of the Euclidean coordinates `g`. -/
theorem lipschitzWith_star_dotProduct_inv_add_smul_gaussianEnsemble_sub_smul_one_mulVec (β : ℕ)
    {D : Matrix (Fin n) (Fin n) ℂ} (hD : D.IsHermitian) (s : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (u v : Fin n → ℂ) :
    LipschitzWith (‖WithLp.toLp 2 u‖₊ * ‖WithLp.toLp 2 v‖₊ * ‖z.im‖₊⁻¹ ^ 2 * ‖s‖₊ *
        (NNReal.sqrt 2 / NNReal.sqrt n))
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        star u ⬝ᵥ (D + s • gaussianEnsemble β n x.ofLp - z • 1)⁻¹ *ᵥ v) := by
  refine lipschitzWith_iff_norm_sub_le.2 fun x y ↦ ?_
  refine ((isHermitian_add_smul_gaussianEnsemble hD β s x.ofLp)
    |>.norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_le
      (isHermitian_add_smul_gaussianEnsemble hD β s y.ofLp) hz u v).trans ?_
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
  calc ‖WithLp.toLp 2 u‖ * (|z.im|⁻¹ * (‖s‖ * ‖gaussianEnsemble β n y.ofLp -
        gaussianEnsemble β n x.ofLp‖) * |z.im|⁻¹) * ‖WithLp.toLp 2 v‖
      ≤ ‖WithLp.toLp 2 u‖ * (|z.im|⁻¹ * (‖s‖ * ((NNReal.sqrt 2 / NNReal.sqrt n : ℝ≥0) *
        ‖x - y‖)) * |z.im|⁻¹) * ‖WithLp.toLp 2 v‖ := by
        gcongr
        rw [norm_sub_rev x y]
        exact l2_opNorm_gaussianEnsemble_sub_le β n y x
    _ = _ := by
        push_cast
        rw [Real.norm_eq_abs z.im]
        ring

/-- At a non-real `z`, the quadratic form `uᴴ (H - z)⁻¹ u` of the resolvent of
`H = gaussianEnsemble β n g` is a `‖u‖² |Im z|⁻² √2 / √n`-Lipschitz function of the Euclidean
coordinates `g`. -/
theorem lipschitzWith_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec (β n : ℕ) {z : ℂ}
    (hz : z.im ≠ 0) (u : Fin n → ℂ) :
    LipschitzWith (‖WithLp.toLp 2 u‖₊ ^ 2 * ‖z.im‖₊⁻¹ ^ 2 * (NNReal.sqrt 2 / NNReal.sqrt n))
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        star u ⬝ᵥ (gaussianEnsemble β n x.ofLp - z • 1)⁻¹ *ᵥ u) := by
  simpa [sq] using lipschitzWith_star_dotProduct_inv_add_smul_gaussianEnsemble_sub_smul_one_mulVec
    β (isHermitian_zero (n := Fin n) (α := ℂ)) 1 hz u u

/-- **The isotropic semicircle law for the GOE and GUE.** Let each array `G n` have independent
standard Gaussian coordinates, with any coupling across `n`, and let `u n` be deterministic unit
vectors. At every non-real `z`, almost surely the quadratic form `uᴴ (H_N - z)⁻¹ u` of the
resolvent of `H_N = gaussianEnsemble β N (G n)`, `N = n + 1`, `u = u n`, tends to the resolvent
transform of the semicircle law at `z`. -/
theorem ae_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (u : ∀ n : ℕ, Fin (n + 1) → ℂ) (hu : ∀ n, ∑ i, ‖u n i‖ ^ 2 = 1) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
        star (u n) ⬝ᵥ (gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ *ᵥ u n) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1 : Measure ℝ) z)) := by
  have hunit (n : ℕ) : ‖WithLp.toLp 2 (u n)‖₊ = 1 := by
    rw [← NNReal.coe_eq_one, coe_nnNorm, EuclideanSpace.norm_eq]
    simp [hu n]
  -- The fluctuations of the quadratic form about its mean vanish almost surely.
  have hfluct := ae_tendsto_sub_integral_of_lipschitzWith_complex hG
    (c := ‖z.im‖₊⁻¹ ^ 2 * NNReal.sqrt 2)
    (F := fun n x ↦ star (u n) ⬝ᵥ (gaussianEnsemble β (n + 1) x.ofLp - z • 1)⁻¹ *ᵥ u n)
    fun n ↦ by
      convert lipschitzWith_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec β (n + 1) hz
        (u n) using 1
      rw [hunit, one_pow, one_mul, Nat.cast_add_one, mul_div_assoc]
  -- Its mean is the mean normalized resolvent trace, which tends to the limit.
  have hmean : Tendsto (fun n ↦ ∫ ω,
      star (u n) ⬝ᵥ (gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ *ᵥ u n ∂P) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1 : Measure ℝ) z)) := by
    refine (tendsto_integral_normalizedResolventTrace_gaussianEnsemble (β := β) hG hz).congr
      fun n ↦ ?_
    have hdot : star (u n) ⬝ᵥ u n = 1 := by
      rw [← ofReal_sum_norm_sq_eq_dotProduct_star_self, hu n, RCLike.ofReal_one]
    rw [(hG n).integral_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec hz, hdot, one_mul]
  filter_upwards [hfluct] with ω hω
  simpa using hω.add hmean

/-- **The isotropic semicircle law at every non-real point at once.** Let each array `G n` have
independent standard Gaussian coordinates, with any coupling across `n`, and let `u n` be
deterministic unit vectors. Then almost surely, for every non-real `z`, the quadratic form
`uᴴ (H_N - z)⁻¹ u` of the resolvent of `H_N = gaussianEnsemble β N (G n)`, `N = n + 1`, tends to
the resolvent transform of the semicircle law at `z`. -/
theorem ae_forall_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (u : ∀ n : ℕ, Fin (n + 1) → ℂ) (hu : ∀ n, ∑ i, ‖u n i‖ ^ 2 = 1) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, z.im ≠ 0 → Tendsto (fun n ↦
        star (u n) ⬝ᵥ (gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ *ᵥ u n) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1 : Measure ℝ) z)) := by
  -- The law holds simultaneously at the non-real points of a countable dense set `D`.
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hD : ∀ᵐ ω ∂P, ∀ d ∈ D, d.im ≠ 0 → Tendsto (fun n ↦
      star (u n) ⬝ᵥ (gaussianEnsemble β (n + 1) (G n ω) - d • 1)⁻¹ *ᵥ u n) atTop
        (𝓝 (resolventTransform (semicircleReal 0 1 : Measure ℝ) d)) := by
    refine (ae_ball_iff hDc).2 fun d _ ↦ ?_
    by_cases hd : d.im = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hd h
    filter_upwards [ae_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec
      (β := β) hG u hu hd] with ω hω _
    exact hω
  filter_upwards [hD] with ω hω z hz
  set y := |z.im| with hy_def
  have hy : 0 < y := abs_pos.2 hz
  have hcont : ContinuousAt (resolventTransform (semicircleReal 0 1 : Measure ℝ) : ℂ → ℂ) z := by
    refine (hasDerivAt_resolventTransform z ?_).continuousAt
    rintro ⟨t, -, rfl⟩
    exact hz (by simp)
  -- On the ball of radius `y / 2` about `z`, the quadratic forms are Lipschitz in the spectral
  -- parameter with the common constant `(y / 2)⁻²`, so they are equicontinuous at `z`.
  have hequi : EquicontinuousAt (fun n (w : ℂ) ↦
      star (u n) ⬝ᵥ (gaussianEnsemble β (n + 1) (G n ω) - w • 1)⁻¹ *ᵥ u n) z := by
    refine Metric.equicontinuousAt_of_continuity_modulus (fun w ↦ dist z w / (y / 2) ^ 2) ?_ _ ?_
    · rw [← zero_div ((y / 2) ^ 2), ← dist_self z]
      exact (tendsto_const_nhds.dist tendsto_id).div_const _
    filter_upwards [Metric.ball_mem_nhds z (half_pos hy)] with w hw n
    have hH := isHermitian_gaussianEnsemble β (n + 1) (G n ω)
    rw [dist_eq_norm]
    refine (hH.norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_le_parameter (half_pos hy)
      (fun j ↦ ?_) (fun j ↦ ?_) (u n)).trans_eq ?_
    · refine (half_le_self hy.le).trans ?_
      simpa [y] using Complex.abs_im_le_norm ((hH.eigenvalues j : ℂ) - z)
    · -- `|Im w| ≥ |Im z| - |z - w| > y / 2`.
      have h1 : |(z - w).im| ≤ dist z w := by rw [dist_eq_norm]; exact Complex.abs_im_le_norm _
      rw [Complex.sub_im] at h1
      have h2 : y / 2 ≤ |w.im| := by
        linarith [abs_sub_abs_le_abs_sub z.im w.im, Metric.mem_ball'.1 hw]
      refine h2.trans ?_
      simpa using Complex.abs_im_le_norm ((hH.eigenvalues j : ℂ) - w)
    · rw [hu n, one_mul, dist_eq_norm]
  exact hequi.tendsto_of_mem_closure (s := {w : ℂ | w.im ≠ 0} ∩ D)
    (hcont.tendsto.mono_left nhdsWithin_le_nhds) (fun w hw ↦ hω w hw.2 hw.1)
    (hDd.open_subset_closure_inter (isOpen_ne_fun Complex.continuous_im continuous_const) hz)

/-! ### The real axis above the edge, in finitely many directions -/

variable {r : ℕ} {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
  {U : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin r) ℂ}

/-- The resolvent quadratic form in the direction `U a`, for `U` with eventually orthonormal
columns. -/
private lemma ae_forall_tendsto_quadraticForm_gaussianEnsemble
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : ∀ᶠ n in atTop, (U n)ᴴ * U n = 1) (a : Fin r → ℂ) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, 2 < x → Tendsto (fun n ↦
      star a ⬝ᵥ ((U n)ᴴ * (gaussianEnsemble β (n + 1) (G n ω) - (x : ℂ) • 1)⁻¹ * U n) *ᵥ a) atTop
        (𝓝 (((resolventTransform (semicircleReal 0 1) x : ℝ) : ℂ) * (star a ⬝ᵥ a))) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  set t : ℝ := ∑ i, ‖a i‖ ^ 2
  have hta : star a ⬝ᵥ a = (t : ℂ) := (ofReal_sum_norm_sq_eq_dotProduct_star_self a).symm
  have ht : 0 < t := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    exact Finset.sum_pos' (fun i _ ↦ by positivity)
      ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩
  -- Normalize the direction, and use any unit vector while the columns are not orthonormal.
  let u (n : ℕ) : Fin (n + 1) → ℂ :=
    if (U n)ᴴ * U n = 1 then (((√t)⁻¹ : ℝ) : ℂ) • (U n *ᵥ a) else Pi.single 0 1
  have htt : (((√t)⁻¹ : ℝ) : ℂ) * (((√t)⁻¹ : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_inv] using Complex.inv_ofReal_sqrt_mul_self ht.le
  have hform {n : ℕ} (hn : (U n)ᴴ * U n = 1) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      star (u n) ⬝ᵥ M *ᵥ u n = ((t⁻¹ : ℝ) : ℂ) * (star a ⬝ᵥ ((U n)ᴴ * M * U n) *ᵥ a) := by
    simp only [u, hn, ↓reduceIte, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, htt,
      star_dotProduct_conjTranspose_mul_mul_mulVec]
  have hu (n : ℕ) : ∑ i, ‖u n i‖ ^ 2 = 1 := by
    by_cases hn : (U n)ᴴ * U n = 1
    swap
    · simp [u, hn, Pi.single_apply, apply_ite]
    have h := hform hn 1
    rw [one_mulVec, Matrix.mul_one, hn, one_mulVec, hta, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ht.ne'] at h
    rw [← Complex.ofReal_inj, ← h]
    exact ofReal_sum_norm_sq_eq_dotProduct_star_self (u n)
  filter_upwards [ae_tendsto_iSup_eigenvalues_gaussianEnsemble (β := β) hG,
    ae_forall_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec (β := β) hG u hu]
    with ω h2 hiso x hx
  have h := (tendsto_star_dotProduct_inv_sub_ofReal_smul_one_mulVec_semicircleReal
    (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) (.of_forall fun n ↦ (hu n).le)
    (fun _ ↦ eventually_forall_lt_of_tendsto_ciSup h2) (fun z hz ↦ hiso z hz.ne') x hx).const_mul
      (t : ℂ)
  rw [hta, mul_comm]
  refine h.congr' (hU.mono fun n hn ↦ ?_)
  rw [hform hn, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one,
    one_mul]

/-- **The isotropic semicircle law in finitely many directions.** Let each array `G n` have
independent standard Gaussian coordinates, with any coupling across `n`, and let `U n` be
deterministic matrices whose `r` columns are orthonormal for all large `n`. Then almost surely, at
every real `x` above the edge `2`, the compressions `Uᴴ (H_N - x)⁻¹ U` of the resolvents of
`H_N = gaussianEnsemble β N (G n)`, `N = n + 1`, tend to `m(x) • 1`, where `m` is the resolvent
transform of the standard semicircle law. -/
theorem ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hU : ∀ᶠ n in atTop, (U n)ᴴ * U n = 1) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, 2 < x → Tendsto (fun n ↦
      (U n)ᴴ * (gaussianEnsemble β (n + 1) (G n ω) - (x : ℂ) • 1)⁻¹ * U n) atTop
        (𝓝 (((resolventTransform (semicircleReal 0 1) x : ℝ) : ℂ) • 1)) := by
  have hdir := ae_all_iff.2 fun i : Fin r ↦ ae_all_iff.2 fun j : Fin r ↦
    (ae_ball_iff (Set.toFinite ({0, 1, Complex.I} : Set ℂ)).countable).2 fun c _ ↦
      ae_forall_tendsto_quadraticForm_gaussianEnsemble (β := β) hG hU
        (Pi.single i 1 + c • Pi.single j 1)
  filter_upwards [hdir] with ω hω x hx
  refine tendsto_of_forall_tendsto_star_dotProduct_mulVec fun i j c hc ↦ ?_
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  exact hω i j c hc x hx

end TauCeti.Probability
