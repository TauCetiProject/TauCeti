/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Pfaffian
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# The eigenvalues of the Gaussian orthogonal ensemble of even size

The eigenvalues of a matrix of the Gaussian orthogonal ensemble of even size `2m` have the Pfaffian
correlation functions `pf [K(yᵢ, yⱼ)]` of the kernel `K = TauCeti.Probability.goeKernel m`. In
particular the expected number of eigenvalues in a window `B` is `∫_B K(x, x)₀₁ dx`, the probability
that no eigenvalue lies in `B` is the Fredholm Pfaffian of `K` on `B`, and the distribution
function of the largest eigenvalue at `t` is the Fredholm Pfaffian of `K` on `(t, ∞)`.

The eigenvalues rescaled about a point `a` by a step `h > 0`, `(λᵢ - a) / h`, have the Pfaffian
correlation functions of the kernel `D K(a + h x, a + h y) D` with `D = diag(h, 1)`: the Jacobian
`hᵏ` of the change of variables is distributed over the two sides of the kernel, which is the
normalization in which the kernel has a scaling limit.

## Main definitions

* `TauCeti.Probability.goeRescaledKernel m a h`: the matrix kernel of the rescaled eigenvalues.

## Main results

* `TauCeti.Probability.lintegral_sum_embedding_comp_orderedEigenvalues_goeMeasure`: the correlation
  functions of the GOE eigenvalues.
* `TauCeti.Probability.lintegral_particleCount_orderedEigenvalues_goeMeasure`: the density of the
  GOE eigenvalues.
* `TauCeti.Probability.measureReal_goeMeasure_particleCount_orderedEigenvalues_eq_zero`: gap
  probabilities.
* `TauCeti.Probability.measureReal_goeMeasure_forall_orderedEigenvalues_le` and
  `ProbabilityTheory.HasLaw.measureReal_iSup_eigenvalues_gaussianEnsemble_one_le`: the
  distribution function of the largest eigenvalue.
* `TauCeti.Probability.lintegral_sum_embedding_comp_rescaled_orderedEigenvalues_goeMeasure`,
  `TauCeti.Probability.lintegral_particleCount_rescaled_orderedEigenvalues_goeMeasure`,
  `TauCeti.Probability.measureReal_goeMeasure_particleCount_rescaled_orderedEigenvalues_eq_zero`:
  the correlation functions, the density and the gap probabilities of the rescaled eigenvalues.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.9.
* C. A. Tracy and H. Widom, *On orthogonal and symplectic matrix ensembles*,
  Comm. Math. Phys. 177 (1996), 727–754.
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Set selfAdjoint
open scoped ENNReal

namespace TauCeti.Probability

variable {m k : ℕ}

/-- **The correlation functions of the GOE eigenvalues are Pfaffians.** For the GOE of size `2m`
with eigenvalues `λ` and every measurable `f ≥ 0`, the expected sum of `f (λ ∘ a)` over the
injective choices `a` of `k` indices is `∫ f(y) pf [K(yᵢ, yⱼ)] dy` for the GOE kernel `K`. -/
theorem lintegral_sum_embedding_comp_orderedEigenvalues_goeMeasure
    {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ H, ∑ a : Fin k ↪ Fin (2 * m), f (orderedEigenvalues H ∘ a) ∂goeMeasure (2 * m) =
      ∫⁻ y, f y * ENNReal.ofReal (kernelPfaffian (goeKernel m) y) := by
  let F : (Fin (2 * m) → ℝ) → ℝ≥0∞ := fun x ↦ ∑ a : Fin k ↪ Fin (2 * m), f (x ∘ a)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun a _ ↦ hf.comp (by fun_prop)
  have hFσ (σ : Equiv.Perm (Fin (2 * m))) (x : Fin (2 * m) → ℝ) : F (x ∘ σ) = F x :=
    -- Reindexing by `a ↦ σ ∘ a`: `(x ∘ σ) ∘ a = x ∘ (σ ∘ a)`.
    Fintype.sum_equiv ((Equiv.refl _).embeddingCongr σ) _ _ fun a ↦ congrArg f <| by
      ext i
      simp
  have h : IdentDistrib (F ∘ orderedEigenvalues) F (goeMeasure (2 * m))
      (hermiteBetaEnsemble 1 (2 * m)) :=
    ⟨(hF.comp continuous_orderedEigenvalues.measurable).aemeasurable, hF.aemeasurable,
      map_comp_orderedEigenvalues_goeMeasure hF hFσ⟩
  refine h.lintegral_eq.trans ?_
  rw [(isConsistentDensity_hermiteBetaEnsemble_one m).lintegral_sum_embedding_comp hf, volume_pi]

/-- **The density of the GOE eigenvalues.** For the GOE of size `2m`, the expected number of
eigenvalues in a measurable window `B` is the integral over `B` of the diagonal `K(x, x)₀₁` of the
GOE kernel `K`. -/
theorem lintegral_particleCount_orderedEigenvalues_goeMeasure {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ H, particleCount (orderedEigenvalues H) B ∂goeMeasure (2 * m) =
      ∫⁻ y in B, ENNReal.ofReal (goeKernel m y y 0 1) := by
  have hc : Measurable fun k : ℕ ↦ (k : ℝ≥0∞) := measurable_of_countable _
  rw [← lintegral_particleCount_hermiteBetaEnsemble_one m hB]
  exact ((identDistrib_particleCount_orderedEigenvalues_goeMeasure hB).comp hc).lintegral_eq

/-- **Gap probabilities of the GOE.** For the GOE of size `2m`, no eigenvalue lies in the measurable
window `B` with probability the Fredholm Pfaffian of the GOE kernel on `B`. -/
theorem measureReal_goeMeasure_particleCount_orderedEigenvalues_eq_zero {B : Set ℝ}
    (hB : MeasurableSet B) :
    (goeMeasure (2 * m)).real {H | particleCount (orderedEigenvalues H) B = 0} =
      fredholmPfaffian (goeKernel m) (volume.restrict B) := by
  rw [← measureReal_hermiteBetaEnsemble_one_particleCount_eq_zero m hB]
  exact congrArg ENNReal.toReal <| (identDistrib_particleCount_orderedEigenvalues_goeMeasure
    hB).measure_mem_eq (measurableSet_singleton 0)

/-- **The distribution function of the largest GOE eigenvalue.** For the GOE of size `2m`, all
eigenvalues are at most `t` with probability the Fredholm Pfaffian of the GOE kernel on `(t, ∞)`. -/
theorem measureReal_goeMeasure_forall_orderedEigenvalues_le (m : ℕ) (t : ℝ) :
    (goeMeasure (2 * m)).real {H | ∀ i, orderedEigenvalues H i ≤ t} =
      fredholmPfaffian (goeKernel m) (volume.restrict (Ioi t)) := by
  rw [← measureReal_goeMeasure_particleCount_orderedEigenvalues_eq_zero measurableSet_Ioi]
  simp only [particleCount_eq_zero_iff, mem_Ioi, not_lt]

/-! ### Rescaled eigenvalues -/

/-- The **rescaled matrix kernel of the GOE** of size `2m`, about the point `a` with step `h`:
`D K(a + h x, a + h y) D`, where `K` is the GOE kernel and `D = diag(h, 1)`. For `h > 0` its
Pfaffians are the correlation functions of the rescaled eigenvalues `(λᵢ - a) / h`. -/
def goeRescaledKernel (m : ℕ) (a h x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![h, 1] * goeKernel m (a + h * x) (a + h * y) * diagonal ![h, 1]

/-- The defining formula of `TauCeti.Probability.goeRescaledKernel`. -/
theorem goeRescaledKernel_def (m : ℕ) (a h x y : ℝ) : goeRescaledKernel m a h x y =
    diagonal ![h, 1] * goeKernel m (a + h * x) (a + h * y) * diagonal ![h, 1] :=
  (rfl)

/-- The entries of the rescaled GOE kernel. -/
theorem goeRescaledKernel_apply (m : ℕ) (a h x y : ℝ) (σ τ : Fin 2) :
    goeRescaledKernel m a h x y σ τ =
      ![h, 1] σ * goeKernel m (a + h * x) (a + h * y) σ τ * ![h, 1] τ := by
  rw [goeRescaledKernel_def, mul_diagonal, diagonal_mul]

/-- The rescaled GOE kernel is skew. -/
theorem goeRescaledKernel_transpose (m : ℕ) (a h x y : ℝ) :
    (goeRescaledKernel m a h y x)ᵀ = -goeRescaledKernel m a h x y := by
  rw [goeRescaledKernel_def, goeRescaledKernel_def, transpose_mul, transpose_mul,
    diagonal_transpose, goeKernel_transpose, ← Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

/-- The entries of the rescaled GOE kernel are measurable. -/
theorem measurable_goeRescaledKernel (m : ℕ) (a h : ℝ) (σ τ : Fin 2) :
    Measurable fun p : ℝ × ℝ ↦ goeRescaledKernel m a h p.1 p.2 σ τ := by
  simp only [goeRescaledKernel_apply]
  exact (((measurable_goeKernel m σ τ).comp (f := fun p : ℝ × ℝ ↦ (a + h * p.1, a + h * p.2))
    (by fun_prop)).const_mul _).mul_const _

/-- The Pfaffians of the rescaled GOE kernel at `k` points are `hᵏ` times those of the GOE
kernel. -/
theorem kernelPfaffian_goeRescaledKernel (m : ℕ) (a h : ℝ) (x : Fin k → ℝ) :
    kernelPfaffian (goeRescaledKernel m a h) x =
      h ^ k * kernelPfaffian (goeKernel m) fun i ↦ a + h * x i := by
  have hK : goeRescaledKernel m a h = fun x y ↦
      diagonal ![h, 1] * goeKernel m (a + h * x) (a + h * y) * diagonal ![h, 1] :=
    funext₂ (goeRescaledKernel_def m a h)
  rw [hK, kernelPfaffian_diagonal_mul_mul_diagonal (fun _ ↦ ![h, 1])
    fun x y ↦ goeKernel m (a + h * x) (a + h * y),
    kernelPfaffian_comp (goeKernel m) fun x ↦ a + h * x]
  simp [Function.comp_def]

/-- The Pfaffians of the rescaled GOE kernel are nonnegative. -/
theorem kernelPfaffian_goeRescaledKernel_nonneg (m : ℕ) (a : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (x : Fin k → ℝ) : 0 ≤ kernelPfaffian (goeRescaledKernel m a h) x := by
  rw [kernelPfaffian_goeRescaledKernel]
  exact mul_nonneg (pow_nonneg hh k) (kernelPfaffian_goeKernel_nonneg m _)

/-- **The correlation functions of the rescaled GOE eigenvalues.** For the GOE of size `2m` with
eigenvalues `λ`, a point `a`, a step `h > 0` and every measurable `f ≥ 0`, the expected sum of
`f ((λ ∘ b - a) / h)` over the injective choices `b` of `k` indices is `∫ f(y) pf [L(yᵢ, yⱼ)] dy`
for the rescaled GOE kernel `L`. -/
theorem lintegral_sum_embedding_comp_rescaled_orderedEigenvalues_goeMeasure (a : ℝ) {h : ℝ}
    (hh : 0 < h) {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ H, ∑ b : Fin k ↪ Fin (2 * m), f (fun i ↦ h⁻¹ * (orderedEigenvalues H (b i) - a))
        ∂goeMeasure (2 * m) =
      ∫⁻ y, f y * ENNReal.ofReal (kernelPfaffian (goeRescaledKernel m a h) y) := by
  have hg : Measurable fun y : Fin k → ℝ ↦ f fun i ↦ h⁻¹ * (y i - a) := hf.comp (by fun_prop)
  refine (lintegral_sum_embedding_comp_orderedEigenvalues_goeMeasure hg).trans ?_
  have hcv := Measure.lintegral_comp_inv_smul_sub (volume : Measure (Fin k → ℝ))
    (fun y ↦ f y * ENNReal.ofReal (kernelPfaffian (goeKernel m) fun i ↦ a + h * y i)) hh.ne'
    fun _ ↦ a
  simp only [Pi.smul_def, Pi.sub_apply, smul_eq_mul, mul_inv_cancel_left₀ hh.ne',
    add_sub_cancel, Module.finrank_fin_fun, abs_of_pos (pow_pos hh k)] at hcv
  rw [hcv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [kernelPfaffian_goeRescaledKernel, ENNReal.ofReal_mul (by positivity), mul_left_comm]

/-- The number of rescaled points in a window is the number of points in its preimage. -/
private theorem particleCount_inv_mul_sub {n : ℕ} (x : Fin n → ℝ) (a h : ℝ) (B : Set ℝ) :
    particleCount (fun i ↦ h⁻¹ * (x i - a)) B =
      particleCount x ((fun t ↦ h⁻¹ * (t - a)) ⁻¹' B) :=
  particleCount_preimage (fun t ↦ h⁻¹ * (t - a)) x B

/-- **The density of the rescaled GOE eigenvalues.** For the GOE of size `2m`, a point `a` and a
step `h > 0`, the expected number of rescaled eigenvalues `(λᵢ - a) / h` in a measurable window
`B` is the integral over `B` of the diagonal `L(y, y)₀₁` of the rescaled GOE kernel `L`. -/
theorem lintegral_particleCount_rescaled_orderedEigenvalues_goeMeasure (a : ℝ) {h : ℝ}
    (hh : 0 < h) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ H, particleCount (fun i ↦ h⁻¹ * (orderedEigenvalues H i - a)) B ∂goeMeasure (2 * m) =
      ∫⁻ y in B, ENNReal.ofReal (goeRescaledKernel m a h y y 0 1) := by
  classical
  have hg : Measurable fun x : ℝ ↦ h⁻¹ * (x - a) := by fun_prop
  have hcv := Measure.lintegral_comp_inv_smul_sub (volume : Measure ℝ)
    (B.indicator fun y ↦ ENNReal.ofReal (goeKernel m (a + h * y) (a + h * y) 0 1)) hh.ne' a
  simp only [indicator_apply, smul_eq_mul, mul_inv_cancel_left₀ hh.ne', add_sub_cancel,
    Module.finrank_self, pow_one, abs_of_pos hh] at hcv
  simp only [particleCount_inv_mul_sub]
  rw [lintegral_particleCount_orderedEigenvalues_goeMeasure (hg hB), ← lintegral_indicator (hg hB)]
  simp only [indicator_apply, mem_preimage]
  rw [hcv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hB]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ B
  · simp [hy, goeRescaledKernel_apply, ENNReal.ofReal_mul hh.le]
  · simp [hy]

/-- **Gap probabilities of the rescaled GOE eigenvalues.** For the GOE of size `2m`, a point `a`
and a step `h > 0`, no rescaled eigenvalue `(λᵢ - a) / h` lies in the measurable window `B` with
probability the Fredholm Pfaffian of the rescaled GOE kernel on `B`. -/
theorem measureReal_goeMeasure_particleCount_rescaled_orderedEigenvalues_eq_zero (a : ℝ) {h : ℝ}
    (hh : 0 < h) {B : Set ℝ} (hB : MeasurableSet B) :
    (goeMeasure (2 * m)).real
        {H | particleCount (fun i ↦ h⁻¹ * (orderedEigenvalues H i - a)) B = 0} =
      fredholmPfaffian (goeRescaledKernel m a h) (volume.restrict B) := by
  have hg : Measurable fun x : ℝ ↦ h⁻¹ * (x - a) := by fun_prop
  let e : ℝ ≃ᵐ ℝ := ((Homeomorph.mulLeft₀ h hh.ne').trans (Homeomorph.addLeft a)).toMeasurableEquiv
  have he : ⇑e = fun x ↦ a + h • x := rfl
  have hpre : e ⁻¹' ((fun x ↦ h⁻¹ * (x - a)) ⁻¹' B) = B := by
    ext x
    simp [he, inv_mul_cancel_left₀ hh.ne']
  -- Lebesgue measure on the window of the eigenvalues is `h` times the image under `e` of
  -- Lebesgue measure on `B`
  have hμ : (volume : Measure ℝ).restrict ((fun x ↦ h⁻¹ * (x - a)) ⁻¹' B) =
      h.toNNReal • (volume.restrict B).map e := by
    have hmap := Measure.map_addHaar_const_add_smul (volume : Measure ℝ) a hh.ne'
    have hr := e.restrict_map volume ((fun x ↦ h⁻¹ * (x - a)) ⁻¹' B)
    rw [hpre] at hr
    have h1 : (h.toNNReal : ℝ≥0∞) * ENNReal.ofReal h⁻¹ = 1 := by
      rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul hh.le, mul_inv_cancel₀ hh.ne', ENNReal.ofReal_one]
    rw [← hr, he, hmap, Measure.restrict_smul, ENNReal.smul_def, smul_smul, Module.finrank_self,
      pow_one, abs_of_pos (inv_pos.2 hh), h1, one_smul]
  have := e.sigmaFinite_map (μ := volume.restrict B)
  simp only [particleCount_inv_mul_sub]
  rw [measureReal_goeMeasure_particleCount_orderedEigenvalues_eq_zero (hg hB), hμ,
    fredholmPfaffian_smul_measure, fredholmPfaffian_map]
  simp only [he, Real.coe_toNNReal h hh.le, RCLike.ofReal_real_eq_id, id, smul_eq_mul,
    ← goeRescaledKernel_def]

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti TauCeti.Probability

/-- **The distribution function of the largest GOE eigenvalue, in Gaussian coordinates.** Let `G`
have independent standard Gaussian coordinates, so that `gaussianEnsemble 1 (2 * m) G` is a GOE
matrix of size `2m`, `m ≠ 0`. Its largest eigenvalue is at most `t` with probability the Fredholm
Pfaffian of the GOE kernel on `(t, ∞)`. -/
theorem measureReal_iSup_eigenvalues_gaussianEnsemble_one_le {m : ℕ} [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Fin (2 * m) × Fin (2 * m) → ℝ}
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) (t : ℝ) :
    P.real {ω | ⨆ i, (isHermitian_gaussianEnsemble 1 (2 * m) (G ω)).eigenvalues i ≤ t} =
      fredholmPfaffian (goeKernel m) (volume.restrict (Ioi t)) := by
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by have := NeZero.pos m; omega⟩⟩
  have hS : Measurable fun x : Fin (2 * m) → ℝ ↦ ⨆ i, x i := .iSup measurable_pi_apply
  have h := (hasLaw_iSup_eigenvalues_gaussianEnsemble (.inl rfl) hG).measureReal_eq
    (p := fun x ↦ x ≤ t) measurableSet_Iic
  have ht : MeasurableSet {x : ℝ | x ≤ t} := measurableSet_Iic
  rw [betaGasMeasure_quadratic_eq_hermite, Nat.cast_one, map_measureReal_apply hS ht] at h
  rw [h, ← measureReal_hermiteBetaEnsemble_one_particleCount_eq_zero m measurableSet_Ioi]
  congr 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq, particleCount_eq_zero_iff, mem_Ioi, not_lt]
  exact ciSup_le_iff (Finite.bddAbove_range _)

end ProbabilityTheory.HasLaw
