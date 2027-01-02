/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.Integrable
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Concentration
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.Resolvent.Stability
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Unitary
import TauCeti.MeasureTheory.Integral.Bochner.Matrix
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.AlmostSure
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Conjugation
import TauCeti.Topology.Instances.Matrix

/-!
# The isotropic resolvent of the GOE and GUE

Let `H_N = gaussianEnsemble β N G` be built from an array `G` of independent standard Gaussian
coordinates: the GOE for `β = 1` and the GUE otherwise. For a non-real `z` and a deterministic unit
vector `u`, the quadratic form `uᴴ (H_N - z)⁻¹ u` of the resolvent converges almost surely to the
resolvent transform `m(z) = ∫ (x - z)⁻¹ dσ(x)` of the semicircle law `σ`, whatever the unit vectors
`u = u_N` and whatever the coupling of the arrays across `N`. More generally, if the columns of the
deterministic matrices `U = U_N` are indexed by a fixed countable type and the entries of `Uᴴ U`
tend to those of `M`, then almost surely the entries of the compressed resolvents `Uᴴ (H_N - z)⁻¹ U`
tend to those of `m(z) • M`. The normalized trace of the resolvent, the average of the quadratic
forms over an orthonormal basis, tends to `m(z)` by the semicircle law; the point here is that a
single direction already sees the limit.

The mean and the fluctuations are treated separately.

* The law of `H_N` is invariant under conjugation by real orthogonal matrices, which act on the
  array by orthogonal matrices (`TauCeti.Probability.gaussianEnsemble_one_goeConjMatrix_mulVec`
  and `TauCeti.Probability.gaussianEnsemble_gueConjMatrix_mulVec_of_ne_one`) and so preserve the
  standard Gaussian law. The mean resolvent therefore commutes with every real orthogonal matrix
  and is scalar (`TauCeti.mem_range_scalar_of_forall_commute_orthogonalComplexMatrix`): it is the
  mean normalized resolvent trace times the identity. So the mean of `uᴴ (H_N - z)⁻¹ w` is `uᴴ w`
  times the mean normalized resolvent trace, which tends to `m(z)` by the almost sure semicircle law
  and dominated convergence.
* The form `uᴴ (H_N - z)⁻¹ w` is `‖u‖ ‖w‖ |Im z|⁻² √2 / √N`-Lipschitz in the array, so by Gaussian
  concentration and the Borel–Cantelli lemma it is almost surely asymptotic to its mean
  (`TauCeti.Probability.ae_tendsto_sub_integral_of_lipschitzWith_complex`).

Almost surely the law holds at every non-real `z` simultaneously: it holds at the non-real points
of a countable dense set, and the limits of the compressed resolvents extend from there to all
non-real points (`Matrix.tendsto_conjTranspose_mul_inv_sub_smul_one_mul_of_le_nhds`).

The convergence proved here, off the real axis, is the isotropic input for the outliers of GOE and
GUE matrices with finitely many spikes, `H_N + U Θ Uᴴ`. A real `x` off the spectrum of `H_N` is an
eigenvalue of this matrix exactly when `1 + Uᴴ (H_N - x)⁻¹ U Θ` is singular; using the law at real
`x` outside `[-2, 2]` also requires the convergence of the extreme eigenvalues of `H_N`. This is
carried out in `TauCeti.Probability.RandomMatrices.GaussianEnsemble.FinitelyManySpikes`.

## Main results

* `ProbabilityTheory.HasLaw.integral_inv_gaussianEnsemble_sub_smul_one`: the mean resolvent of
  the GOE and GUE is the mean normalized resolvent trace times the identity.
* `ProbabilityTheory.HasLaw.integral_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec`:
  the mean of `uᴴ (H_N - z)⁻¹ w` is `uᴴ w` times the mean normalized resolvent trace.
* `TauCeti.Probability.tendsto_integral_normalizedResolventTrace_gaussianEnsemble`: the mean
  normalized resolvent trace tends to the resolvent transform of the semicircle law.
* `lipschitzWith_star_dotProduct_inv_add_smul_gaussianEnsemble_sub_smul_one_mulVec`:
  for a Hermitian matrix `D`, the form `uᴴ (D + s H - z)⁻¹ v` is
  `‖u‖ ‖v‖ |Im z|⁻² |s| √2 / √N`-Lipschitz in the array.
* `TauCeti.Probability.ae_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec`: for
  deterministic vectors with `uᴴ w → b` and bounded products `‖u‖ ‖w‖`, almost surely
  `uᴴ (H_N - z)⁻¹ w → b m(z)` at a fixed non-real `z`.
* `TauCeti.Probability.ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul`:
  for deterministic matrices `U_N` whose columns are indexed by a fixed countable type and such that
  `Uᴴ U → M` entrywise, almost surely `Uᴴ (H_N - z)⁻¹ U → m(z) • M` entrywise at every non-real `z`.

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

/-- At a non-real `z`, the mean of the sesquilinear form `uᴴ (H - z)⁻¹ w` of the resolvent of the
GOE or GUE matrix `H = gaussianEnsemble β n G` is `uᴴ w` times its mean normalized resolvent trace.
-/
theorem integral_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec
    {G : Ω → Fin n × Fin n → ℝ} (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {z : ℂ} (hz : z.im ≠ 0) (u w : Fin n → ℂ) :
    ∫ ω, star u ⬝ᵥ (gaussianEnsemble β n (G ω) - z • 1)⁻¹ *ᵥ w ∂P =
      (star u ⬝ᵥ w) * ∫ ω, (gaussianEnsemble β n (G ω)).normalizedResolventTrace z ∂P := by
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

/-- **The isotropic semicircle law for two vectors.** Let each array `G n` have independent standard
Gaussian coordinates, with any coupling across `n`, and let `u n` and `w n` be deterministic vectors
whose products of norms `‖u‖ ‖w‖` are bounded and whose inner products `uᴴ w` converge; the norms
need not converge, or be bounded separately. At every non-real `z`,
almost surely the sesquilinear forms `uᴴ (H_N - z)⁻¹ w` of the resolvents of
`H_N = gaussianEnsemble β N (G n)`, `N = n + 1`, tend to the limit of `uᴴ w` times the resolvent
transform of the semicircle law at `z`. If the Gram matrices of the vectors converge,
`TauCeti.Probability.ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul`
gives the limits almost surely for all non-real `z` at once. -/
theorem ae_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {u w : ∀ n : ℕ, Fin (n + 1) → ℂ} {c : ℝ≥0}
    (hc : ∀ n, ‖WithLp.toLp 2 (u n)‖₊ * ‖WithLp.toLp 2 (w n)‖₊ ≤ c) {b : ℂ}
    (huw : Tendsto (fun n ↦ star (u n) ⬝ᵥ w n) atTop (𝓝 b)) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
        star (u n) ⬝ᵥ (gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ *ᵥ w n) atTop
      (𝓝 (b * resolventTransform (semicircleReal 0 1 : Measure ℝ) z)) := by
  -- The fluctuations of the form about its mean vanish almost surely.
  have hfluct := ae_tendsto_sub_integral_of_lipschitzWith_complex hG
    (c := c * ‖z.im‖₊⁻¹ ^ 2 * NNReal.sqrt 2)
    (F := fun n x ↦ star (u n) ⬝ᵥ (gaussianEnsemble β (n + 1) x.ofLp - z • 1)⁻¹ *ᵥ w n)
    fun n ↦ by
      have h := lipschitzWith_star_dotProduct_inv_add_smul_gaussianEnsemble_sub_smul_one_mulVec β
        (isHermitian_zero (n := Fin (n + 1)) (α := ℂ)) 1 hz (u n) (w n)
      simp only [zero_add, one_smul] at h
      refine h.weaken ?_
      rw [nnNorm_one, mul_one, Nat.cast_add_one, mul_div_assoc]
      gcongr
      exact hc n
  -- Its mean is `uᴴ w` times the mean normalized resolvent trace.
  have hmean := huw.mul
    (tendsto_integral_normalizedResolventTrace_gaussianEnsemble (β := β) hG hz)
  simp only [← (hG _).integral_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec hz] at hmean
  filter_upwards [hfluct] with ω hω
  simpa using hω.add hmean

/-- **The isotropic semicircle law for the GOE and GUE.** Let each array `G n` have independent
standard Gaussian coordinates, with any coupling across `n`, and let `U n` be deterministic matrices
with a fixed countable family of columns whose Gram matrices `(U n)ᴴ * U n` tend to `M` entrywise.
Then almost surely, for every non-real `z`, the compressed resolvents `Uᴴ (H_N - z)⁻¹ U` of
`H_N = gaussianEnsemble β N (G n)`, `N = n + 1`, `U = U n`, tend to `m(z) • M` entrywise, where `m`
is the resolvent transform of the semicircle law. For a single column `u` of norm `1` this says that
`uᴴ (H_N - z)⁻¹ u` tends to `m(z)`. -/
theorem ae_forall_tendsto_conjTranspose_mul_inv_gaussianEnsemble_sub_smul_one_mul
    {m : Type*} [Countable m] {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    {U : ∀ n : ℕ, Matrix (Fin (n + 1)) m ℂ} {M : Matrix m m ℂ}
    (hU : Tendsto (fun n ↦ (U n)ᴴ * U n) atTop (𝓝 M)) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, z.im ≠ 0 → Tendsto (fun n ↦
        (U n)ᴴ * (gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ * U n) atTop
      (𝓝 (resolventTransform (semicircleReal 0 1 : Measure ℝ) z • M)) := by
  have hentry (i j : m) :
      Tendsto (fun n ↦ star ((U n).col i) ⬝ᵥ (U n).col j) atTop (𝓝 (M i j)) :=
    (tendsto_iff_tendsto_apply.1 hU i j).congr fun n ↦ by
      simpa only [Matrix.mul_one, one_mulVec] using conjTranspose_mul_mul_apply (U n) 1 (U n) i j
  have hbdd (i : m) : ∃ c : ℝ≥0, ∀ n, ‖WithLp.toLp 2 ((U n).col i)‖₊ ≤ c := by
    obtain ⟨c, hc⟩ := (hentry i i).norm.bddAbove_range
    refine ⟨NNReal.sqrt c.toNNReal, fun n ↦ ?_⟩
    rw [NNReal.le_sqrt_iff_sq_le, ← NNReal.coe_le_coe, NNReal.coe_pow, coe_nnNorm,
      ← EuclideanSpace.norm_star_dotProduct_self]
    exact (hc ⟨n, rfl⟩).trans (Real.le_coe_toNNReal c)
  choose c hc using hbdd
  -- The law holds simultaneously at the non-real points of a countable dense set `D`.
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hD : ∀ᵐ ω ∂P, ∀ d ∈ D, d.im ≠ 0 → Tendsto (fun n ↦
      (U n)ᴴ * (gaussianEnsemble β (n + 1) (G n ω) - d • 1)⁻¹ * U n) atTop
        (𝓝 (resolventTransform (semicircleReal 0 1 : Measure ℝ) d • M)) := by
    refine (ae_ball_iff hDc).2 fun d _ ↦ ?_
    by_cases hd : d.im = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hd h
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      ae_tendsto_star_dotProduct_inv_gaussianEnsemble_sub_smul_one_mulVec (β := β) hG
        (fun n ↦ mul_le_mul' (hc i n) (hc j n)) (hentry i j) hd] with ω hω _
    refine tendsto_iff_tendsto_apply.2 fun i j ↦ ?_
    simpa only [conjTranspose_mul_mul_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (M i j)]
      using hω i j
  filter_upwards [hD] with ω hω z hz
  have hcont := continuousAt_resolventTransform_of_im_ne_zero (μ := semicircleReal 0 1) hz
  have hne : (𝓝[{w : ℂ | w.im ≠ 0} ∩ D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (hDd.open_subset_closure_inter (isOpen_ne_fun Complex.continuous_im continuous_const) hz)
  -- The eigenvalues are real, so they have distance at least `|Im z|` from `z`.
  exact tendsto_conjTranspose_mul_inv_sub_smul_one_mul_of_le_nhds
    (fun n ↦ isHermitian_gaussianEnsemble β (n + 1) (G n ω)) (abs_pos.2 hz)
    (.of_forall fun n j ↦ by
      simpa using Complex.abs_im_le_norm
        ((((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).eigenvalues j : ℝ) : ℂ) - z))
    (l' := 𝓝[{w : ℂ | w.im ≠ 0} ∩ D] z) nhdsWithin_le_nhds
    (eventually_nhdsWithin_of_forall fun w hw ↦ hω w hw.2 hw.1)
    ((hcont.tendsto.mono_left nhdsWithin_le_nhds).smul_const M)

end TauCeti.Probability
