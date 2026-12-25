/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Deformed.SpectralLimit
import TauCeti.Analysis.Complex.HalfPlane.Separable
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.Resolvent.UniformConvergence
import TauCeti.Analysis.Matrix.SpectralMeasure.ExtremeEigenvalues
import TauCeti.MeasureTheory.Integral.Bochner.Matrix
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.AlmostSure
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Deformed.MeanResolvent
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.IsotropicResolvent

/-!
# The deterministic equivalent of the resolvent of a deformed Gaussian ensemble

For `N = n + 1` let `D n` be deterministic Hermitian `N × N` matrices whose spectral measures tend
weakly to `ν`, and let `H n = gaussianEnsemble β N (G n)` be GOE or GUE matrices, with any coupling
across `n`. Let `μ` be the almost sure weak limit of the spectral measures of `D n + √t H n`
(`TauCeti.Probability.ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble`), and `m_μ` its
resolvent transform. This file compares the resolvents

`R_n(z) = (D n + √t H n - z)⁻¹` and `Q_n(z) = (D n - (z + t m_μ(z)))⁻¹`.

The matrix `Q_n(z)` is deterministic. For deterministic vectors `u n`, `v n` of norm at most one,
almost surely `(u n)ᴴ (R_n(z) - Q_n(z)) (v n) → 0`, uniformly for `z` in every compact set `K` of
the closed upper half-plane that eventually stays at a distance `δ > 0` from the spectra of
`D n + √t H n`. This contains locally uniform convergence on the open upper half-plane, where the
distance to the spectra is at least `Im z`, and uniform convergence on compact real intervals that
are separated from the spectra.

At a fixed `z` in the upper half-plane, the sesquilinear form of `R_n(z)` is a Lipschitz function of
the Gaussian coordinates with constant `O(1 / √N)`, so it concentrates about its mean, and the mean
of `R_n(z)` is asymptotic to `Q_n(z)` in operator norm
(`TauCeti.Probability.tendsto_norm_integral_inv_add_smul_gaussianEnsemble_sub`). To pass to the real
axis one has to know that `Q_n` stays bounded there, that is, that `z + t m_μ(z)` stays away from
the spectrum of `D n` for `z ∈ K`. This follows from the convergence itself. For `z` in the upper
half-plane take for both `u n` and `v n` a unit eigenvector of `D n` whose eigenvalue is nearest to
`z + t m_μ(z)`. The form of `Q_n(z)` at it has modulus `‖Q_n(z)‖`, so almost surely
`‖Q_n(z)‖ ≤ ‖R_n(z)‖ + o(1)`, and `‖R_n(z)‖ ≤ 2 / δ` for `z` within `δ / 2` of `K`. Both resolvents
are then Lipschitz in the spectral parameter near `K`, uniformly in `n`, and the convergence on a
countable dense set of the upper half-plane extends to `K`
(`Matrix.eventually_forall_le_norm_eigenvalues_sub` and
`Matrix.tendstoUniformlyOn_star_dotProduct_inv_sub_smul_one_sub_inv_sub_smul_one_mulVec`).

## Main results

* `ae_tendsto_star_dotProduct_inv_add_smul_gaussianEnsemble_sub`: the deterministic equivalent at a
  fixed point of the upper half-plane.
* `ae_forall_eventually_le_norm_eigenvalues_sub_add_mul_resolventTransform`: the points
  `z + t m_μ(z)`, `z ∈ K`, stay away from the spectra of the `D n`.
* `ae_forall_tendstoUniformlyOn_star_dotProduct_inv_add_smul_gaussianEnsemble_sub`: uniform
  convergence on compact sets of the closed upper half-plane separated from the spectra.
* `ae_tendstoLocallyUniformlyOn_star_dotProduct_inv_add_smul_gaussianEnsemble_sub`: locally uniform
  convergence on the upper half-plane.
* `ae_forall_tendstoUniformlyOn_ofReal_star_dotProduct_inv_add_smul_gaussianEnsemble_sub`: uniform
  convergence on compact sets of real numbers separated from the spectra.

All of them are in the namespace `TauCeti.Probability`.

## References

* L. A. Pastur, *On the spectrum of random matrices*, Theoret. and Math. Phys. 10 (1972), 67–74.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §5.4.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Topology Matrix.Norms.L2Operator

namespace TauCeti.Probability

/-! ### The deterministic equivalent -/

variable {β : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
  {D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {ν μ : ProbabilityMeasure ℝ} {t : ℝ≥0}
  {z m : ℂ}

/-- **The deterministic equivalent of the resolvent of a deformed Gaussian ensemble** at a fixed
point of the upper half-plane. Let `D n` be Hermitian matrices of size `N = n + 1` whose spectral
measures tend weakly to `ν`, let each array `G n` have independent standard Gaussian coordinates,
with any coupling across `n`, and let `u n`, `v n` be deterministic vectors of norm at most one. For
`Im z > 0` and the solution `m` of the Pastur equation `m = ∫ (x - z - t m)⁻¹ dν(x)`, almost surely
the sesquilinear form at `u n`, `v n` of the difference between the resolvent of
`D n + √t gaussianEnsemble β N (G n)` at `z` and the resolvent of `D n` at `z + t m` tends to `0`.
-/
theorem ae_tendsto_star_dotProduct_inv_add_smul_gaussianEnsemble_sub
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν)) (hz : 0 < z.im)
    (hm : IsPasturSolution (ν : Measure ℝ) t z m) {u v : ∀ n : ℕ, Fin (n + 1) → ℂ}
    (hu : ∀ n, ‖WithLp.toLp 2 (u n)‖ ≤ 1) (hv : ∀ n, ‖WithLp.toLp 2 (v n)‖ ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ star (u n) ⬝ᵥ
      ((D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ -
        (D n - (z + t * m) • 1)⁻¹) *ᵥ v n) atTop (𝓝 0) := by
  have hint (n : ℕ) :
      Integrable (fun ω ↦ (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹) P := by
    have := (hG n).isProbabilityMeasure
    have hc : Continuous fun g ↦ D n + √(t : ℝ) • gaussianEnsemble β (n + 1) g := by fun_prop
    exact (hG n).integrable_comp (hc.integrable_inv_sub_smul_one
      (isHermitian_add_smul_gaussianEnsemble (hD n) β _) hz.ne')
  -- The fluctuations of the sesquilinear form about its mean vanish almost surely.
  have hfluct := ae_tendsto_sub_integral_of_lipschitzWith_complex hG
    (c := ‖z.im‖₊⁻¹ ^ 2 * ‖√(t : ℝ)‖₊ * NNReal.sqrt 2)
    (F := fun n x ↦ star (u n) ⬝ᵥ
      (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) x.ofLp - z • 1)⁻¹ *ᵥ v n) fun n ↦
    (lipschitzWith_star_dotProduct_inv_add_smul_gaussianEnsemble_sub_smul_one_mulVec β (hD n)
      √(t : ℝ) hz.ne' (u n) (v n)).weaken (by
        rw [mul_div_assoc, Nat.cast_add_one]
        gcongr
        exact mul_le_of_le_one_left zero_le (mul_le_one (hu n) (hv n)))
  -- Its mean is controlled by the mean resolvent in operator norm.
  have hmean : Tendsto (fun n ↦ star (u n) ⬝ᵥ
      (∫ ω, (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ ∂P -
        (D n - (z + t * m) • 1)⁻¹) *ᵥ v n) atTop (𝓝 0) :=
    squeeze_zero_norm
      (fun n ↦ norm_star_dotProduct_mulVec_le_l2_opNorm_of_norm_le_one _ (hu n) (hv n))
      (tendsto_norm_integral_inv_add_smul_gaussianEnsemble_sub (β := β) hG hD hν hz hm)
  filter_upwards [hfluct] with ω hω
  refine (add_zero (0 : ℂ) ▸ hω.add hmean).congr fun n ↦ ?_
  rw [integral_dotProduct_matrix_mulVec (hint n)]
  simp only [sub_mulVec, dotProduct_sub]
  ring

/-- At a fixed point of the upper half-plane, the resolvent of `D n` at the shifted parameter is
almost surely not asymptotically larger than the resolvent of `D n + √t H n`: the sesquilinear form
at an eigenvector of `D n` with eigenvalue nearest to the shifted parameter attains the norm. -/
private theorem ae_forall_eventually_inv_norm_eigenvalues_sub_le
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν)) (hz : 0 < z.im)
    (hm : IsPasturSolution (ν : Measure ℝ) t z m) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ j, ‖((hD n).eigenvalues j : ℂ) - (z + t * m)‖⁻¹ ≤
      ‖(D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹‖ + ε := by
  choose j₀ hj₀ using fun n ↦
    Finite.exists_max fun j ↦ ‖((hD n).eigenvalues j : ℂ) - (z + t * m)‖⁻¹
  let w (n : ℕ) : Fin (n + 1) → ℂ := ⇑((hD n).eigenvectorBasis (j₀ n))
  have hw₁ (n : ℕ) : ‖WithLp.toLp 2 (w n)‖ = 1 := (hD n).eigenvectorBasis.norm_eq_one _
  have hQ (n : ℕ) : star (w n) ⬝ᵥ (D n - (z + t * m) • 1)⁻¹ *ᵥ w n =
      (((hD n).eigenvalues (j₀ n) : ℂ) - (z + t * m))⁻¹ := by
    have hself : star (w n) ⬝ᵥ w n = 1 := by
      simpa [hw₁] using EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 (w n))
    rw [(hD n).inv_sub_smul_one_mulVec_eigenvectorBasis
      ((hD n).notMem_spectrum_of_im_ne_zero (hz.trans_le hm.im_le_im_add_mul).ne'), dotProduct_smul,
      hself, smul_eq_mul, mul_one, RCLike.ofReal_eq_complex_ofReal]
  filter_upwards [ae_tendsto_star_dotProduct_inv_add_smul_gaussianEnsemble_sub (β := β) hG hD hν hz
    hm (fun n ↦ (hw₁ n).le) fun n ↦ (hw₁ n).le] with ω hω ε hε
  filter_upwards [hω.norm.eventually_lt_const (u := ε) (by simpa using hε)] with n hn j
  refine (hj₀ n j).trans ?_
  rw [← norm_inv, ← hQ]
  rw [sub_mulVec, dotProduct_sub] at hn
  have hR := norm_star_dotProduct_mulVec_le_l2_opNorm_of_norm_le_one
    (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ (hw₁ n).le (hw₁ n).le
  refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add hR hn.le)

/-- A real number at positive distance from the eigenvalues, eventually, lies outside the support of
the weak limit of the spectral measures; so the shifted parameter depends continuously on `z` at
the points of the closed upper half-plane at positive distance from the eigenvalues. -/
private theorem continuousAt_add_mul_resolventTransform
    {A : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : ∀ n, (A n).IsHermitian)
    (hμ : Tendsto (fun n ↦ (A n).spectralMeasure (hA n)) atTop (𝓝 μ)) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ᶠ n in atTop, ∀ j, δ ≤ ‖((hA n).eigenvalues j : ℂ) - z‖) (t : ℝ≥0) :
    ContinuousAt (fun z : ℂ ↦ z + t * resolventTransform (μ : Measure ℝ) z) z := by
  suffices h : z ∉ ((↑) : ℝ → ℂ) '' (μ : Measure ℝ).support from
    continuousAt_id.add (continuousAt_const.mul (hasDerivAt_resolventTransform z h).continuousAt)
  rintro ⟨x, hx, rfl⟩
  obtain ⟨n, hn, k, hk⟩ := (hsep.and (eventually_exists_eigenvalues₀_mem_of_tendsto_spectralMeasure
    hμ hx (Metric.ball_mem_nhds x hδ))).exists
  have h := hn (Fintype.equivOfCardEq (Fintype.card_fin _) k)
  rw [(hA n).eigenvalues_apply_equivOfCardEq, ← Complex.ofReal_sub, Complex.norm_real] at h
  exact h.not_gt (mem_ball_iff_norm.1 hk)

/-- **The shifted parameters stay away from the deterministic spectra.** Let `D n` be Hermitian
matrices of size `N = n + 1` whose spectral measures tend weakly to `ν`, let each array `G n` have
independent standard Gaussian coordinates, with any coupling across `n`, and let `μ` be the
probability measure whose resolvent transform `m_μ` solves the Pastur equation of `ν` and `t`.
Almost surely, for every compact set `K` of the closed upper half-plane that is eventually at
distance at least `δ > 0` from the spectra of `D n + √t gaussianEnsemble β N (G n)`, the points
`z + t m_μ(z)`, `z ∈ K`, are for every `c < δ` eventually at distance at least `c` from the spectra
of `D n`. -/
theorem ae_forall_eventually_le_norm_eigenvalues_sub_add_mul_resolventTransform
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν))
    (hμ : ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ : Measure ℝ) z)) :
    ∀ᵐ ω ∂P, ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, 0 ≤ z.im) → ∀ δ > 0,
      (∀ᶠ n in atTop, ∀ z ∈ K, ∀ j, δ ≤ ‖((isHermitian_add_smul_gaussianEnsemble (hD n) β √(t : ℝ)
        (G n ω)).eigenvalues j : ℂ) - z‖) →
      ∀ c < δ, ∀ᶠ n in atTop, ∀ z ∈ K, ∀ j,
        c ≤ ‖((hD n).eigenvalues j : ℂ) - (z + t * resolventTransform (μ : Measure ℝ) z)‖ := by
  obtain ⟨S, hS, hSc, hSd⟩ := Complex.exists_countable_subset_closure_eq_setOfPred_le_im 0
  filter_upwards [ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble (β := β) hG hD hν hμ,
    (ae_ball_iff hSc).2 fun z hz ↦ ae_forall_eventually_inv_norm_eigenvalues_sub_le (β := β) hG hD
      hν (hS hz) (hμ z (hS hz))]
    with ω hω hωS K hK hKim δ hδ hsep c hc
  have hH (n : ℕ) := isHermitian_add_smul_gaussianEnsemble (hD n) β √(t : ℝ) (G n ω)
  refine eventually_forall_le_norm_eigenvalues_sub (S := S) hH hD hK (fun z hz ↦ hSd.ge (hKim z hz))
    (fun z hz ↦ ?_) hsep (fun z hz ↦ .of_forall fun n j h ↦ ?_) hωS hc
  · exact continuousAt_add_mul_resolventTransform hH hω hδ (hsep.mono fun n hn ↦ hn z hz) t
  · -- The shifted parameter lies in the upper half-plane, so it is not a real eigenvalue.
    refine ((hS hz).trans_le (hμ z (hS hz)).im_le_im_add_mul).ne' ?_
    rw [← h, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_im]

/-- **The deterministic equivalent of the resolvent of a deformed Gaussian ensemble, uniformly on
compact sets separated from the spectra.** Let `D n` be Hermitian matrices of size `N = n + 1` whose
spectral measures tend weakly to `ν`, let each array `G n` have independent standard Gaussian
coordinates, with any coupling across `n`, let `μ` be the probability measure whose resolvent
transform `m_μ` solves the Pastur equation of `ν` and `t`, and let `u n`, `v n` be deterministic
vectors of norm at most one. Almost surely, for every compact set `K` of the closed upper half-plane
that is eventually at distance at least `δ > 0` from the spectra of
`D n + √t gaussianEnsemble β N (G n)`, the sesquilinear form at `u n`, `v n` of the difference
between the resolvent of `D n + √t gaussianEnsemble β N (G n)` at `z` and the resolvent of `D n` at
`z + t m_μ(z)` tends to `0` uniformly for `z ∈ K`. -/
theorem ae_forall_tendstoUniformlyOn_star_dotProduct_inv_add_smul_gaussianEnsemble_sub
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν))
    (hμ : ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ : Measure ℝ) z))
    {u v : ∀ n : ℕ, Fin (n + 1) → ℂ} (hu : ∀ n, ‖WithLp.toLp 2 (u n)‖ ≤ 1)
    (hv : ∀ n, ‖WithLp.toLp 2 (v n)‖ ≤ 1) :
    ∀ᵐ ω ∂P, ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, 0 ≤ z.im) → ∀ δ > 0,
      (∀ᶠ n in atTop, ∀ z ∈ K, ∀ j, δ ≤ ‖((isHermitian_add_smul_gaussianEnsemble (hD n) β √(t : ℝ)
        (G n ω)).eigenvalues j : ℂ) - z‖) →
      TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ star (u n) ⬝ᵥ
        ((D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ -
          (D n - (z + t * resolventTransform (μ : Measure ℝ) z) • 1)⁻¹) *ᵥ v n) 0 atTop K := by
  obtain ⟨S, hS, hSc, hSd⟩ := Complex.exists_countable_subset_closure_eq_setOfPred_le_im 0
  filter_upwards [ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble (β := β) hG hD hν hμ,
    ae_forall_eventually_le_norm_eigenvalues_sub_add_mul_resolventTransform (β := β) hG hD hν hμ,
    (ae_ball_iff hSc).2 fun z hz ↦ ae_tendsto_star_dotProduct_inv_add_smul_gaussianEnsemble_sub
      (β := β) hG hD hν (hS hz) (hμ z (hS hz)) hu hv]
    with ω hω hωsep hωS K hK hKim δ hδ hsep
  have hH (n : ℕ) := isHermitian_add_smul_gaussianEnsemble (hD n) β √(t : ℝ) (G n ω)
  refine tendstoUniformlyOn_star_dotProduct_inv_sub_smul_one_sub_inv_sub_smul_one_mulVec (S := S) hH
    hD hK (fun z hz ↦ hSd.ge (hKim z hz)) (fun z hz ↦ ?_) hδ (half_pos hδ) hsep
    (hωsep K hK hKim δ hδ hsep _ (half_lt_self hδ)) hu hv hωS
  exact continuousAt_add_mul_resolventTransform hH hω hδ (hsep.mono fun n hn ↦ hn z hz) t

/-- **The deterministic equivalent on the upper half-plane.** Under the assumptions of
`TauCeti.Probability.ae_forall_tendstoUniformlyOn_star_dotProduct_inv_add_smul_gaussianEnsemble_sub`
the convergence is almost surely locally uniform on the upper half-plane. In particular, almost
surely it holds at all points `z` with `Im z > 0` at once. -/
theorem ae_tendstoLocallyUniformlyOn_star_dotProduct_inv_add_smul_gaussianEnsemble_sub
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν))
    (hμ : ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ : Measure ℝ) z))
    {u v : ∀ n : ℕ, Fin (n + 1) → ℂ} (hu : ∀ n, ‖WithLp.toLp 2 (u n)‖ ≤ 1)
    (hv : ∀ n, ‖WithLp.toLp 2 (v n)‖ ≤ 1) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ star (u n) ⬝ᵥ
      ((D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ -
        (D n - (z + t * resolventTransform (μ : Measure ℝ) z) • 1)⁻¹) *ᵥ v n) 0 atTop
      {z | 0 < z.im} := by
  filter_upwards [ae_forall_tendstoUniformlyOn_star_dotProduct_inv_add_smul_gaussianEnsemble_sub
    (β := β) hG hD hν hμ hu hv] with ω hω
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_lt continuous_const Complex.continuous_im)).2 fun K hKim hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  -- The distance of `K` from the real axis bounds its distance from the spectra.
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  refine hω K hK (fun z hz ↦ (hKim hz).le) z₀.im (hKim hz₀) (.of_forall fun n z hz j ↦ ?_)
  refine (isMinOn_iff.1 hmin z hz).trans ((le_abs_self _).trans ?_)
  simpa using Complex.abs_im_le_norm (((isHermitian_add_smul_gaussianEnsemble (hD n) β √(t : ℝ)
    (G n ω)).eigenvalues j : ℂ) - z)

/-- **The deterministic equivalent on the real axis outside the spectra.** Under the assumptions of
`TauCeti.Probability.ae_forall_tendstoUniformlyOn_star_dotProduct_inv_add_smul_gaussianEnsemble_sub`
the following holds almost surely, for every compact set `K` of real numbers, for instance a compact
interval, that is eventually at distance at least `δ > 0` from the spectra of
`D n + √t gaussianEnsemble β N (G n)`. For every `c < δ`, eventually `x + t m_μ(x)` is at distance
at least `c` from the spectrum of `D n` for every `x ∈ K`, and the sesquilinear forms at `u n`,
`v n` of the difference of the two resolvents tend to `0` uniformly on `K`. The distance of `K` from
the support of the limiting law `μ` need not be assumed, since it is at least `δ` by weak
convergence. -/
theorem ae_forall_tendstoUniformlyOn_ofReal_star_dotProduct_inv_add_smul_gaussianEnsemble_sub
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν))
    (hμ : ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ : Measure ℝ) z))
    {u v : ∀ n : ℕ, Fin (n + 1) → ℂ} (hu : ∀ n, ‖WithLp.toLp 2 (u n)‖ ≤ 1)
    (hv : ∀ n, ‖WithLp.toLp 2 (v n)‖ ≤ 1) :
    ∀ᵐ ω ∂P, ∀ K : Set ℝ, IsCompact K → ∀ δ > 0,
      (∀ᶠ n in atTop, ∀ x ∈ K, ∀ j, δ ≤ |(isHermitian_add_smul_gaussianEnsemble (hD n) β √(t : ℝ)
        (G n ω)).eigenvalues j - x|) →
      (∀ c < δ, ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j, c ≤
        ‖((hD n).eigenvalues j : ℂ) - (x + t * resolventTransform (μ : Measure ℝ) (x : ℂ))‖) ∧
      TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ star (u n) ⬝ᵥ
        ((D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω) - (x : ℂ) • 1)⁻¹ -
          (D n - (x + t * resolventTransform (μ : Measure ℝ) (x : ℂ)) • 1)⁻¹) *ᵥ v n)
        0 atTop K := by
  filter_upwards [ae_forall_eventually_le_norm_eigenvalues_sub_add_mul_resolventTransform
      (β := β) hG hD hν hμ,
    ae_forall_tendstoUniformlyOn_star_dotProduct_inv_add_smul_gaussianEnsemble_sub
      (β := β) hG hD hν hμ hu hv] with ω h₁ h₂ K hK δ hδ hsep
  have hK' : IsCompact (((↑) : ℝ → ℂ) '' K) := hK.image Complex.continuous_ofReal
  have him : ∀ z ∈ ((↑) : ℝ → ℂ) '' K, 0 ≤ z.im := by
    rintro _ ⟨x, -, rfl⟩
    exact (Complex.ofReal_im x).ge
  have hsep' : ∀ᶠ n in atTop, ∀ z ∈ ((↑) : ℝ → ℂ) '' K, ∀ j,
      δ ≤ ‖((isHermitian_add_smul_gaussianEnsemble (hD n) β √(t : ℝ)
        (G n ω)).eigenvalues j : ℂ) - z‖ := by
    filter_upwards [hsep] with n hn
    rintro _ ⟨x, hx, rfl⟩ j
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact hn x hx j
  refine ⟨fun c hc ↦ (h₁ _ hK' him δ hδ hsep' c hc).mono fun n hn x hx ↦
    hn x (Set.mem_image_of_mem _ hx), ?_⟩
  exact ((h₂ _ hK' him δ hδ hsep').comp ((↑) : ℝ → ℂ)).mono (Set.subset_preimage_image _ K)

end TauCeti.Probability
