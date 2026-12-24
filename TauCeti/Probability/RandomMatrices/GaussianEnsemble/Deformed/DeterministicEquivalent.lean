/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Deformed.SpectralLimit
import TauCeti.Analysis.Matrix.Resolvent.Stability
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
countable dense set of the upper half-plane extends to `K`.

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

/-! ### Passing from a dense set to compact sets -/

section Compact

variable {A B : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {φ : ℂ → ℂ} {K S : Set ℂ} {δ δ' : ℝ}

/-- Near a point of the closure of `S` at which `φ` is continuous there is a point of `S` at which
`φ` takes a nearby value. -/
private theorem exists_ball_forall_norm_sub_lt {x : ℂ} (hx : x ∈ closure S) (hφ : ContinuousAt φ x)
    {r₀ η : ℝ} (hr₀ : 0 < r₀) (hη : 0 < η) :
    ∃ r, 0 < r ∧ r ≤ r₀ ∧ (∀ y ∈ Metric.ball x r, ‖φ y - φ x‖ < η) ∧
      ∃ z ∈ S, z ∈ Metric.ball x r := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hφ (Metric.ball_mem_nhds (φ x) hη))
  have hmin : 0 < min r r₀ := lt_min hr hr₀
  obtain ⟨z, hzS, hz⟩ := Metric.mem_closure_iff.1 hx _ hmin
  refine ⟨min r r₀, hmin, min_le_right _ _, fun y hy ↦ ?_, z, hzS, Metric.mem_ball'.2 hz⟩
  exact mem_ball_iff_norm.1 (hball (Metric.ball_subset_ball (min_le_left _ _) hy))

/-- If a parameter `x` is at distance at least `δ` from the eigenvalues of a Hermitian matrix, a
parameter within `η` of `x` is at distance at least `δ - η`. -/
private theorem sub_le_norm_eigenvalues_sub {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) {x y : ℂ} {η : ℝ}
    (hx : ∀ j, δ ≤ ‖(hM.eigenvalues j : ℂ) - x‖) (hxy : ‖y - x‖ ≤ η) (j : n) :
    δ - η ≤ ‖(hM.eigenvalues j : ℂ) - y‖ := by
  have h := norm_add_le ((hM.eigenvalues j : ℂ) - y) (y - x)
  rw [sub_add_sub_cancel] at h
  linarith [hx j]

/-- **Separation of the shifted parameters.** Let `K` be a compact set at distance at least `δ` from
the eigenvalues of `A n`, eventually. If the resolvents of `B n` at `φ z` are asymptotically not
larger than those of `A n` at `z`, for the points `z` of a set `S` whose closure contains `K`, then
`φ '' K` is eventually at distance at least `δ / 8` from the eigenvalues of `B n`. -/
private theorem eventually_forall_le_norm_eigenvalues_sub (hA : ∀ n, (A n).IsHermitian)
    (hB : ∀ n, (B n).IsHermitian) (hK : IsCompact K) (hKS : K ⊆ closure S)
    (hφ : ∀ x ∈ K, ContinuousAt φ x) (hφS : ∀ z ∈ S, 0 < (φ z).im) (hδ : 0 < δ)
    (hsep : ∀ᶠ n in atTop, ∀ z ∈ K, ∀ j, δ ≤ ‖((hA n).eigenvalues j : ℂ) - z‖)
    (hop : ∀ z ∈ S, ∀ ε > 0, ∀ᶠ n in atTop, ∀ j,
      ‖((hB n).eigenvalues j : ℂ) - φ z‖⁻¹ ≤ ‖(A n - z • 1)⁻¹‖ + ε) :
    ∀ᶠ n in atTop, ∀ z ∈ K, ∀ j, δ / 8 ≤ ‖((hB n).eigenvalues j : ℂ) - φ z‖ := by
  have hprod : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝ˢ K,
      ∀ j, δ / 8 ≤ ‖((hB p.1).eigenvalues j : ℂ) - φ p.2‖ := by
    refine hK.mem_prod_nhdsSet_of_forall fun x hx ↦ ?_
    obtain ⟨r, hr, hrδ, hrφ, z, hzS, hz⟩ :=
      exists_ball_forall_norm_sub_lt (hKS hx) (hφ x hx) (half_pos hδ) (by positivity : 0 < δ / 16)
    have hn : ∀ᶠ n in atTop, ∀ j, δ / 4 ≤ ‖((hB n).eigenvalues j : ℂ) - φ z‖ := by
      filter_upwards [hsep, hop z hzS (2 / δ) (by positivity)] with n hsn hon j
      have hAz (j) : δ / 2 ≤ ‖((hA n).eigenvalues j : ℂ) - z‖ :=
        (by linarith : δ / 2 ≤ δ - r).trans
          (sub_le_norm_eigenvalues_sub (hA n) (hsn x hx) (mem_ball_iff_norm.1 hz).le j)
      have hR := (hA n).l2_opNorm_inv_sub_smul_one_le_inv (half_pos hδ) hAz
      have hne : 0 < ‖((hB n).eigenvalues j : ℂ) - φ z‖ := by
        refine norm_pos_iff.2 fun h ↦ (hφS z hzS).ne' ?_
        simpa using congrArg Complex.im h
      have h4 : ‖((hB n).eigenvalues j : ℂ) - φ z‖⁻¹ ≤ 4 / δ := by
        refine (hon j).trans ((add_le_add_left hR _).trans_eq ?_)
        field_simp
        norm_num
      rw [inv_le_comm₀ hne (by positivity), inv_div] at h4
      exact h4
    filter_upwards [prod_mem_prod hn (Metric.ball_mem_nhds x hr)] with p hp j
    refine (by linarith : δ / 8 ≤ δ / 4 - δ / 8).trans
      (sub_le_norm_eigenvalues_sub (hB p.1) hp.1 ?_ j)
    have h := norm_sub_le_norm_sub_add_norm_sub (φ p.2) (φ x) (φ z)
    rw [norm_sub_rev (φ x)] at h
    linarith [hrφ p.2 hp.2, hrφ z hz]
  exact hprod.curry.mono fun n hn z hz ↦ hn.self_of_nhdsSet z hz

/-- The resolvent of a Hermitian matrix varies by at most `ε / 4` on a small enough neighbourhood of
a parameter at distance at least `δ` from the eigenvalues. -/
private theorem norm_inv_sub_smul_one_sub_le_div_four {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) {x y z : ℂ} {ε : ℝ} (hδ : 0 < δ)
    (hx : ∀ j, δ ≤ ‖(hM.eigenvalues j : ℂ) - x‖) (hy : ∀ j, δ ≤ ‖(hM.eigenvalues j : ℂ) - y‖)
    (hyx : ‖y - x‖ < min (δ / 2) (ε * δ ^ 2 / 16)) (hzx : ‖z - x‖ < min (δ / 2) (ε * δ ^ 2 / 16)) :
    ‖(M - y • 1)⁻¹ - (M - z • 1)⁻¹‖ ≤ ε / 4 := by
  rw [lt_min_iff] at hyx hzx
  have hz (j) : δ / 2 ≤ ‖(hM.eigenvalues j : ℂ) - z‖ :=
    (sub_half δ).symm.trans_le (sub_le_norm_eigenvalues_sub hM hx hzx.1.le j)
  refine (hM.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_div hδ (half_pos hδ) hy hz).trans ?_
  have h := norm_sub_le_norm_sub_add_norm_sub y x z
  rw [norm_sub_rev x] at h
  rw [div_le_iff₀ (by positivity)]
  linarith [show ε / 4 * (δ * (δ / 2)) = ε * δ ^ 2 / 8 by ring]

/-- **Uniform convergence on compact sets.** Let `K` be a compact set at distance at least `δ` from
the eigenvalues of `A n`, and with `φ '' K` at distance at least `δ'` from those of `B n`,
eventually. If the sesquilinear forms of the difference of the resolvents of `A n` at `z` and of
`B n` at `φ z` tend to `0` for `z` in a set `S` whose closure contains `K`, they do so uniformly
on `K`. -/
private theorem tendstoUniformlyOn_star_dotProduct_inv_sub (hA : ∀ n, (A n).IsHermitian)
    (hB : ∀ n, (B n).IsHermitian) (hK : IsCompact K) (hKS : K ⊆ closure S)
    (hφ : ∀ x ∈ K, ContinuousAt φ x) (hδ : 0 < δ) (hδ' : 0 < δ')
    (hsep : ∀ᶠ n in atTop, ∀ z ∈ K, ∀ j, δ ≤ ‖((hA n).eigenvalues j : ℂ) - z‖)
    (hsep' : ∀ᶠ n in atTop, ∀ z ∈ K, ∀ j, δ' ≤ ‖((hB n).eigenvalues j : ℂ) - φ z‖)
    {u v : ∀ n : ℕ, Fin (n + 1) → ℂ} (hu : ∀ n, ‖WithLp.toLp 2 (u n)‖ ≤ 1)
    (hv : ∀ n, ‖WithLp.toLp 2 (v n)‖ ≤ 1)
    (hpt : ∀ z ∈ S, Tendsto (fun n ↦
      star (u n) ⬝ᵥ ((A n - z • 1)⁻¹ - (B n - φ z • 1)⁻¹) *ᵥ v n) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n z ↦
      star (u n) ⬝ᵥ ((A n - z • 1)⁻¹ - (B n - φ z • 1)⁻¹) *ᵥ v n) 0 atTop K := by
  have hform (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
      ‖star (u n) ⬝ᵥ M *ᵥ v n‖ ≤ ‖M‖ := by
    refine (norm_star_dotProduct_mulVec_le_l2_opNorm M _ _).trans ?_
    exact (mul_le_of_le_one_right (by positivity) (hv n)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hu n))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hprod : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝ˢ K, p.2 ∈ K →
      ‖star (u p.1) ⬝ᵥ ((A p.1 - p.2 • 1)⁻¹ - (B p.1 - φ p.2 • 1)⁻¹) *ᵥ v p.1‖ < ε := by
    refine hK.mem_prod_nhdsSet_of_forall fun x hx ↦ ?_
    obtain ⟨r, hr, hrδ, hrφ, z, hzS, hz⟩ := exists_ball_forall_norm_sub_lt (hKS hx) (hφ x hx)
      (lt_min (half_pos hδ) (by positivity : 0 < ε * δ ^ 2 / 16))
      (lt_min (half_pos hδ') (by positivity : 0 < ε * δ' ^ 2 / 16))
    have hball := Metric.ball_mem_nhds x hr
    filter_upwards [prod_mem_prod (hsep.and (hsep'.and ((hpt z hzS).norm.eventually_lt_const
      (u := ε / 2) (by simpa using half_pos hε)))) hball] with ⟨n, y⟩ ⟨⟨hsn, hsn', hzn⟩, hy⟩ hyK
    have h₁ := norm_inv_sub_smul_one_sub_le_div_four (hA n) hδ (hsn x hx) (hsn y hyK)
      ((mem_ball_iff_norm.1 hy).trans_le hrδ) ((mem_ball_iff_norm.1 hz).trans_le hrδ)
    have h₂ := norm_inv_sub_smul_one_sub_le_div_four (hB n) hδ' (hsn' x hx) (hsn' y hyK)
      (hrφ y hy) (hrφ z hz)
    -- Compare the difference at `y` with the one at the point `z` of the dense set.
    have hsplit : star (u n) ⬝ᵥ ((A n - y • 1)⁻¹ - (B n - φ y • 1)⁻¹) *ᵥ v n =
        star (u n) ⬝ᵥ ((A n - z • 1)⁻¹ - (B n - φ z • 1)⁻¹) *ᵥ v n +
          (star (u n) ⬝ᵥ ((A n - y • 1)⁻¹ - (A n - z • 1)⁻¹) *ᵥ v n -
            star (u n) ⬝ᵥ ((B n - φ y • 1)⁻¹ - (B n - φ z • 1)⁻¹) *ᵥ v n) := by
      simp only [sub_mulVec, dotProduct_sub]
      ring
    rw [hsplit]
    calc _ ≤ _ + (ε / 4 + ε / 4) := norm_add_le_of_le le_rfl
          (norm_sub_le_of_le ((hform n _).trans h₁) ((hform n _).trans h₂))
      _ < ε := by linarith [hzn]
  filter_upwards [hprod.curry] with n hn z hz
  simpa using hn.self_of_nhdsSet z hz hz

end Compact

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
        (D n - (z + t * m) • 1)⁻¹) *ᵥ v n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ (norm_star_dotProduct_mulVec_le_l2_opNorm _ _ _).trans ?_)
      (tendsto_norm_integral_inv_add_smul_gaussianEnsemble_sub (β := β) hG hD hν hz hm)
    exact (mul_le_of_le_one_right (by positivity) (hv n)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hu n))
  filter_upwards [hfluct] with ω hω
  refine (add_zero (0 : ℂ) ▸ hω.add hmean).congr fun n ↦ ?_
  rw [integral_dotProduct_mulVec (hint n)]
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
      have h := EuclideanSpace.inner_toLp_toLp (𝕜 := ℂ) (w n) (w n)
      rw [inner_self_eq_norm_sq_to_K, hw₁, dotProduct_comm] at h
      simpa using h.symm
    rw [(hD n).inv_sub_smul_one_mulVec_eigenvectorBasis
      ((hD n).notMem_spectrum_of_im_ne_zero (hz.trans_le hm.im_le_im_add_mul).ne'), dotProduct_smul,
      hself, smul_eq_mul, mul_one]
    rfl
  filter_upwards [ae_tendsto_star_dotProduct_inv_add_smul_gaussianEnsemble_sub (β := β) hG hD hν hz
    hm (fun n ↦ (hw₁ n).le) fun n ↦ (hw₁ n).le] with ω hω ε hε
  filter_upwards [hω.norm.eventually_lt_const (u := ε) (by simpa using hε)] with n hn j
  refine (hj₀ n j).trans ?_
  rw [← norm_inv, ← hQ]
  rw [sub_mulVec, dotProduct_sub] at hn
  have hR := norm_star_dotProduct_mulVec_le_l2_opNorm
    (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω) - z • 1)⁻¹ (w n) (w n)
  rw [hw₁, one_mul, mul_one] at hR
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

/-- The upper half-plane has a countable subset whose closure is the closed upper half-plane. -/
private theorem exists_countable_im_pos_subset_closure :
    ∃ S ⊆ {z : ℂ | 0 < z.im}, S.Countable ∧ {z : ℂ | 0 ≤ z.im} ⊆ closure S := by
  obtain ⟨S, hS, hSc, hSd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {z : ℂ | 0 < z.im}).exists_countable_dense_subset
  refine ⟨S, hS, hSc, ?_⟩
  rw [← Complex.closure_setOfPred_lt_im]
  exact closure_minimal hSd isClosed_closure

/-- **The shifted parameters stay away from the deterministic spectra.** Let `D n` be Hermitian
matrices of size `N = n + 1` whose spectral measures tend weakly to `ν`, let each array `G n` have
independent standard Gaussian coordinates, with any coupling across `n`, and let `μ` be the
probability measure whose resolvent transform `m_μ` solves the Pastur equation of `ν` and `t`.
Almost surely, for every compact set `K` of the closed upper half-plane that is eventually at
distance at least `δ > 0` from the spectra of `D n + √t gaussianEnsemble β N (G n)`, the points
`z + t m_μ(z)`, `z ∈ K`, are eventually at distance at least `δ / 8` from the spectra of `D n`. -/
theorem ae_forall_eventually_le_norm_eigenvalues_sub_add_mul_resolventTransform
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν))
    (hμ : ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ : Measure ℝ) z)) :
    ∀ᵐ ω ∂P, ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, 0 ≤ z.im) → ∀ δ > 0,
      (∀ᶠ n in atTop, ∀ z ∈ K, ∀ j, δ ≤ ‖((isHermitian_add_smul_gaussianEnsemble (hD n) β √(t : ℝ)
        (G n ω)).eigenvalues j : ℂ) - z‖) →
      ∀ᶠ n in atTop, ∀ z ∈ K, ∀ j,
        δ / 8 ≤ ‖((hD n).eigenvalues j : ℂ) - (z + t * resolventTransform (μ : Measure ℝ) z)‖ := by
  obtain ⟨S, hS, hSc, hSd⟩ := exists_countable_im_pos_subset_closure
  filter_upwards [ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble (β := β) hG hD hν hμ,
    (ae_ball_iff hSc).2 fun z hz ↦ ae_forall_eventually_inv_norm_eigenvalues_sub_le (β := β) hG hD
      hν (hS hz) (hμ z (hS hz))]
    with ω hω hωS K hK hKim δ hδ hsep
  refine eventually_forall_le_norm_eigenvalues_sub (S := S) _ hD hK (fun z hz ↦ hSd (hKim z hz))
    (fun z hz ↦ ?_) (fun z hz ↦ (hS hz).trans_le (hμ z (hS hz)).im_le_im_add_mul) hδ hsep hωS
  exact continuousAt_add_mul_resolventTransform _ hω hδ (hsep.mono fun n hn ↦ hn z hz) t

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
  obtain ⟨S, hS, hSc, hSd⟩ := exists_countable_im_pos_subset_closure
  filter_upwards [ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble (β := β) hG hD hν hμ,
    ae_forall_eventually_le_norm_eigenvalues_sub_add_mul_resolventTransform (β := β) hG hD hν hμ,
    (ae_ball_iff hSc).2 fun z hz ↦ ae_tendsto_star_dotProduct_inv_add_smul_gaussianEnsemble_sub
      (β := β) hG hD hν (hS hz) (hμ z (hS hz)) hu hv]
    with ω hω hωsep hωS K hK hKim δ hδ hsep
  refine tendstoUniformlyOn_star_dotProduct_inv_sub (S := S) _ hD hK (fun z hz ↦ hSd (hKim z hz))
    (fun z hz ↦ ?_) hδ (by positivity) hsep (hωsep K hK hKim δ hδ hsep) hu hv hωS
  exact continuousAt_add_mul_resolventTransform _ hω hδ (hsep.mono fun n hn ↦ hn z hz) t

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
`D n + √t gaussianEnsemble β N (G n)`. Eventually `x + t m_μ(x)` is at distance at least `δ / 8`
from the spectrum of `D n` for every `x ∈ K`, and the sesquilinear forms at `u n`, `v n` of the
difference of the two resolvents tend to `0` uniformly on `K`. The distance of `K` from the support
of the limiting law `μ` need not be assumed, since it is at least `δ` by weak convergence. -/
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
      (∀ᶠ n in atTop, ∀ x ∈ K, ∀ j, δ / 8 ≤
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
  refine ⟨(h₁ _ hK' him δ hδ hsep').mono fun n hn x hx ↦ hn x (Set.mem_image_of_mem _ hx), ?_⟩
  exact ((h₂ _ hK' him δ hδ hsep').comp ((↑) : ℝ → ℂ)).mono (Set.subset_preimage_image _ K)

end TauCeti.Probability
