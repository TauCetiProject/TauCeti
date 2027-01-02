/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Bernstein
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LittlewoodPaley.Reconstruction
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Annulus
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# The critical homogeneous Besov space `\dot B^{n/2}_{2,1}` lies in `L^∞`

Let `V` be a nontrivial real inner product space of dimension `n` and let `Pⱼ`, `j ∈ ℤ`, be the
homogeneous Littlewood–Paley blocks built from a bump function `φ`, acting on `L²(V, F)` as the
Fourier multipliers with the cutoffs `ψⱼ` (`ContDiffBump.littlewoodPaley`). For `f ∈ L²(V, F)`,

`‖f‖_∞ ≤ C ∑ⱼ 2^{jn/2} ‖Pⱼ f‖₂`

with `C` depending only on `φ`
(`ContDiffBump.exists_eLpNorm_top_le_tsum_fourierMultiplierCLM_littlewoodPaley`). The right-hand
side is the norm of `f` in the homogeneous Besov space `\dot B^{n/2}_{2,1}`, so an `L²` function
of that space is essentially bounded
(`TemperedDistribution.MemHomogeneousBesov.memLp_top`).

This is the embedding behind the Strichartz estimates at the spatial exponent `r = ∞`, such as the
bound `‖cos(tD) f‖_{L^∞_t L^∞_x} ≤ C ‖f‖_{\dot B^{n/2}_{2,1}}` for the wave equation. The space
`\dot B^{n/2}_{2,1}` cannot be replaced there by the homogeneous Sobolev space
`\dot H^{n/2} = \dot B^{n/2}_{2,2}`, which is not contained in `L^∞`; see
`TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.LogLogExample`.

More generally, for `1 ≤ p ≤ ∞` and `q > 1` the space `\dot B^{n/p}_{p,q}` does not embed in `L^∞`:
its norm does not control the value at a point, even for real Schwartz functions
(`TauCeti.HomogeneousBesovSpace.not_exists_norm_apply_zero_le`).

## The argument

Bernstein's inequality (`ContDiffBump.eLpNorm_dyadicMultiplier_le_of_le`) bounds each block,
`‖Pⱼ f‖_∞ ≤ C 2^{jn/2} ‖Pⱼ f‖₂`: some dyadic multiplier `Qⱼ` reproduces `Pⱼ`, and its kernel has
`L²` norm `2^{jn/2}` times that of `Q₀`. Since the partial sums of the blocks converge to `f` in
`L²`, `‖f‖_∞ ≤ ∑ⱼ ‖Pⱼ f‖_∞`
(`TauCeti.IsHomogeneousDyadicPartition.eLpNorm_apply_le_tsum_eLpNorm_apply_fourierMultiplierCLM`).

For `q > 1` the function `g = ∑_{0 ≤ j < N} 2^{-jn} 𝓕⁻ ψⱼ` has `g 0 = N ∫ ψ₀`, while its norm in
`\dot B^{n/p}_{p,q}` is at most a multiple of `N^{1/q}`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapter 2 (the
  embedding of `\dot B^{n/p}_{p,1}` into the bounded continuous functions).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal FourierTransform SchwartzMap

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace ContDiffBump

variable (φ : ContDiffBump (0 : V))

/-- **The critical homogeneous Besov space `\dot B^{n/2}_{2,1}` lies in `L^∞`.** Let `V` be a
nontrivial real inner product space of dimension `n` and let `Pⱼ` be the `L²` Fourier multiplier
with the homogeneous Littlewood–Paley cutoff `ψⱼ` built from `φ`. There is `C` such that every
`f ∈ L²(V, F)` satisfies

`‖f‖_∞ ≤ C ∑ⱼ 2^{jn/2} ‖Pⱼ f‖₂`.

The right-hand side may be infinite. -/
theorem exists_eLpNorm_top_le_tsum_fourierMultiplierCLM_littlewoodPaley [Nontrivial V] :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure V),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp F 2 (volume : Measure V),
        eLpNorm f ∞ volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2 * j)) *
            ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ := by
  obtain ⟨σ, hσ⟩ := φ.exists_fourierMultiplierCLM_dyadicMultiplier_eq (F := F)
  set B := eLpNorm (𝓕⁻ ⇑(φ.dyadicDilate σ 0)) (1 + (∞ : ℝ≥0∞)⁻¹ - 2⁻¹)⁻¹ volume
  have hB : ((B.toNNReal : ℝ≥0) : ℝ≥0∞) = B :=
    ENNReal.coe_toNNReal (φ.eLpNorm_fourierInv_dyadicDilate_ne_top σ 0 _)
  refine ⟨B.toNNReal, fun m hm f ↦ ?_⟩
  set P : ℤ → Lp F 2 (volume : Measure V) := fun j ↦ Lp.fourierMultiplierCLM F (m j) f
  -- Bernstein's inequality for each block: `‖Pⱼ f‖_∞ ≤ B 2^{jn/2} ‖Pⱼ f‖₂`.
  have hblock (j : ℤ) : eLpNorm (P j) ∞ volume ≤
      B * (ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2 * j)) * ‖P j‖ₑ) := by
    have hQP : φ.dyadicMultiplier F σ j (P j) = P j := by
      rw [dyadicMultiplier_def, Lp.fourierMultiplierCLM_fourierMultiplierCLM_comm,
        ← dyadicMultiplier_def, hσ j (m j) (hm j)]
    have h := φ.eLpNorm_dyadicMultiplier_le_of_le σ j (P j) one_le_two le_top
    rw [hQP] at h
    have hexp : ((2 : ℝ) ^ j) ^ ((Module.finrank ℝ V : ℝ) *
        ((2 : ℝ≥0∞).toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹)) =
        (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2 * j) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]
      congr 1
      simp only [ENNReal.toReal_ofNat, ENNReal.toReal_top, inv_zero, sub_zero]
      ring
    rw [hexp] at h
    rw [Lp.eNorm_def]
    exact h.trans_eq (by ring)
  -- Summing the blocks: `‖f‖_∞ ≤ ∑ⱼ ‖Pⱼ f‖_∞`.
  calc eLpNorm f ∞ volume
      ≤ ∑' j, eLpNorm (P j) ∞ volume :=
        φ.isHomogeneousDyadicPartition_littlewoodPaley
          |>.eLpNorm_apply_le_tsum_eLpNorm_apply_fourierMultiplierCLM hm
            (ContinuousLinearMap.id ℂ _) f le_top
    _ ≤ ∑' j : ℤ, B * (ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2 * j)) *
          ‖P j‖ₑ) :=
        tsum_le_tsum hblock
    _ = _ := by rw [ENNReal.tsum_mul_left, hB]

end ContDiffBump

namespace TemperedDistribution

/-- **An `L²` function in `\dot B^{n/2}_{2,1}` is essentially bounded.** On a nontrivial real
inner product space `V` of dimension `n`, if the tempered distribution of `f ∈ L²(V, F)` lies in
the homogeneous Besov space `\dot B^{n/2}_{2,1}`, then `f ∈ L^∞`. The norm bound is
`ContDiffBump.exists_eLpNorm_top_le_tsum_fourierMultiplierCLM_littlewoodPaley`. -/
theorem MemHomogeneousBesov.memLp_top [Nontrivial V]
    {φ : ContDiffBump (0 : V)} {f : Lp F 2 (volume : Measure V)}
    (hf : (f : 𝓢'(V, F)).MemHomogeneousBesov φ ((Module.finrank ℝ V : ℝ) / 2) 2 1) :
    MemLp f ∞ volume := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_top_le_tsum_fourierMultiplierCLM_littlewoodPaley (F := F)
  set m : ℤ → Lp ℂ ∞ (volume : Measure V) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  -- The homogeneous blocks of `f` are the `L²` blocks `Pⱼ f`, and their weighted norms are
  -- summable.
  have hsum := (memHomogeneousBesov_iff_memℓp (f := fun j ↦ Lp.fourierMultiplierCLM F (m j) f)
    fun j ↦ homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hm j) f).1 hf
  replace hsum : Summable fun j : ℤ ↦
      (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2 * j) * ‖Lp.fourierMultiplierCLM F (m j) f‖ := by
    simpa using hsum.summable_of_one
  refine (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 <|
    (hC m hm f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)
  have hfin := ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum
  refine (le_of_eq ?_).trans_lt (hfin ▸ ENNReal.ofReal_lt_top)
  refine tsum_congr fun j ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]

end TemperedDistribution

namespace TauCeti

open Module TemperedDistribution

/-! ### Normalised Littlewood–Paley kernels -/

/-- The kernel `2^{-jn} 𝓕⁻ ψⱼ`, as a Schwartz function. -/
private def normalizedKernel (φ : ContDiffBump (0 : V)) (j : ℤ) : 𝓢(V, ℂ) :=
  𝓕⁻ ((((2 : ℝ) ^ j) ^ finrank ℝ V)⁻¹ • φ.littlewoodPaleySchwartz j)

section normalizedKernel

variable (φ : ContDiffBump (0 : V))

private theorem normalizedKernel_eq_smul (j : ℤ) :
    normalizedKernel φ j = (((2 : ℝ) ^ j) ^ finrank ℝ V)⁻¹ • 𝓕⁻ (φ.littlewoodPaleySchwartz j) := by
  rw [normalizedKernel, ← Complex.coe_smul, ← Complex.coe_smul, FourierTransform.fourierInv_smul]

/-- The kernels are real, because the cutoffs `ψⱼ` are real and even. -/
private theorem im_normalizedKernel (j : ℤ) (x : V) : (normalizedKernel φ j x).im = 0 := by
  have h : (𝓕⁻ (φ.littlewoodPaleySchwartz j) x).im = 0 := by
    rw [SchwartzMap.fourierInv_coe, φ.coe_littlewoodPaleySchwartz, Real.fourierInv_eq_fourier_neg]
    exact fourier_im_eq_zero_of_map_neg_eq_conj _ (fun ξ ↦ by simp [φ.neg]) _
  rw [normalizedKernel_eq_smul, smul_apply, Complex.smul_im, h, smul_zero]

private theorem normalizedKernel_apply_zero (j : ℤ) :
    normalizedKernel φ j 0 = ((∫ ξ, φ.littlewoodPaley 0 ξ : ℝ) : ℂ) := by
  have h : 𝓕⁻ (φ.littlewoodPaleySchwartz j) 0 = ((∫ ξ, φ.littlewoodPaley j ξ : ℝ) : ℂ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_apply_zero, φ.coe_littlewoodPaleySchwartz]
    exact integral_ofReal
  rw [normalizedKernel_eq_smul, smul_apply, h, φ.integral_littlewoodPaley volume j,
    Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel_left₀ (by positivity)]

/-- `2^{jn/p} ‖2^{-jn} 𝓕⁻ ψⱼ‖_p` does not depend on `j`. -/
private theorem two_rpow_mul_norm_toLp_normalizedKernel (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℤ) :
    2 ^ ((finrank ℝ V : ℝ) * p.toReal⁻¹ * j) *
      ‖(normalizedKernel φ j).toLp p (volume : Measure V)‖ =
        ‖(𝓕⁻ (φ.littlewoodPaleySchwartz 0)).toLp p (volume : Measure V)‖ := by
  have h1 : (normalizedKernel φ j).toLp p (volume : Measure V) =
      (((2 : ℝ) ^ j) ^ finrank ℝ V)⁻¹ • (𝓕⁻ (φ.littlewoodPaleySchwartz j)).toLp p volume := by
    rw [normalizedKernel_eq_smul]
    exact map_smul (SchwartzMap.toLpCLM ℝ ℂ p (volume : Measure V)) _ _
  have h2 : ‖(𝓕⁻ (φ.littlewoodPaleySchwartz j)).toLp p (volume : Measure V)‖ =
      ((2 : ℝ) ^ j) ^ ((finrank ℝ V : ℝ) - finrank ℝ V / p.toReal) *
        ‖(𝓕⁻ (φ.littlewoodPaleySchwartz 0)).toLp p (volume : Measure V)‖ := by
    simp only [SchwartzMap.norm_toLp, SchwartzMap.fourierInv_coe, φ.coe_littlewoodPaleySchwartz]
    rw [φ.eLpNorm_fourierInv_littlewoodPaley j p, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have h3 : (2 : ℝ) ^ ((finrank ℝ V : ℝ) * p.toReal⁻¹ * j) =
      ((2 : ℝ) ^ j) ^ ((finrank ℝ V : ℝ) / p.toReal) := by
    rw [← Real.rpow_intCast_mul zero_le_two]
    ring_nf
  rw [h1, norm_smul, h2, h3, Real.norm_of_nonneg (by positivity),
    Real.rpow_sub (by positivity), Real.rpow_natCast]
  field_simp

/-- The spectrum of `2^{-jn} 𝓕⁻ ψⱼ` lies in the annulus `2^{j-1} rIn ≤ ‖ξ‖ ≤ 2^j rOut`. -/
private theorem isVanishingOn_fourier_normalizedKernel (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℤ)
    {S : Set V} (hS : ∀ ξ ∈ S, ‖ξ‖ < 2 ^ j * (φ.rIn / 2) ∨ 2 ^ j * φ.rOut < ‖ξ‖) :
    Distribution.IsVanishingOn
      (𝓕 ((normalizedKernel φ j).toLp p (volume : Measure V) : 𝓢'(V, ℂ)) : 𝓢'(V, ℂ)) S := by
  rw [Lp.toTemperedDistribution_toLp_eq, fourier_toTemperedDistributionCLM_eq, normalizedKernel,
    FourierTransform.fourier_fourierInv_eq]
  refine Distribution.IsVanishingOn.mono ?_
    (SchwartzMap.isVanishingOn_toTemperedDistributionCLM_compl_tsupport volume _)
  intro ξ hξ hmem
  have hcomp : ⇑((((2 : ℝ) ^ j) ^ finrank ℝ V)⁻¹ • φ.littlewoodPaleySchwartz j) =
      (fun t : ℝ ↦ (((2 : ℝ) ^ j) ^ finrank ℝ V)⁻¹ • (t : ℂ)) ∘ φ.littlewoodPaley j := by
    ext1 η
    rw [smul_apply, φ.littlewoodPaleySchwartz_apply, Function.comp_apply]
  rw [hcomp] at hmem
  have h := φ.tsupport_littlewoodPaley_subset j (tsupport_comp_subset (by simp) _ hmem)
  have h' : (2 : ℝ) ^ (j - 1) * φ.rIn = 2 ^ j * (φ.rIn / 2) := by
    rw [zpow_sub_one₀ two_ne_zero]
    ring
  rcases hS ξ hξ with hlt | hlt
  · exact (h'.symm.trans_le h.1).not_gt hlt
  · exact h.2.not_gt hlt

/-- **Sums of normalised kernels.** At the critical order `n/p` the seminorm of a sum of `N`
normalised kernels is at most a multiple of `N^{1/q}`. At every other order the sum still lies in
the homogeneous Besov space. -/
private theorem exists_toDistr_eq_sum_normalizedKernel (s : ℝ) :
    ∃ C : ℝ, ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (t : Finset ℤ) (B : ℝ),
      (∀ j ∈ t, 2 ^ (s * j) * ‖(normalizedKernel φ j).toLp p (volume : Measure V)‖ ≤ B) →
      0 ≤ B →
      ∃ v : HomogeneousBesovSpace ℂ φ s p q,
        v.toDistr = ((∑ j ∈ t, normalizedKernel φ j : 𝓢(V, ℂ)) : 𝓢'(V, ℂ)) ∧
          ‖v‖ ≤ C * (B * (t.card : ℝ) ^ q.toReal⁻¹) := by
  obtain ⟨C, hC₀, hC⟩ := HomogeneousBesovSpace.exists_toDistr_eq_sum_and_norm_le_of_annulus
    (F := ℂ) φ s (half_pos φ.rIn_pos) φ.rOut
  refine ⟨C, fun p q _ _ t B hB hB₀ ↦ ?_⟩
  have hw (j : ℤ) (hj : j ∈ t) : (∑ i ∈ t, lp.single q i B : lp (fun _ : ℤ ↦ ℝ) q) j = B := by
    simp only [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single, hj,
      ite_true]
  have hwn : ‖(∑ i ∈ t, lp.single q i B : lp (fun _ : ℤ ↦ ℝ) q)‖ ≤
      (t.card : ℝ) ^ q.toReal⁻¹ * B :=
    lp.norm_sum_single_le_card_rpow_mul (zero_lt_one.trans_le Fact.out) hB₀
      fun _ _ ↦ (Real.norm_of_nonneg hB₀).le
  obtain ⟨v, hv, hvn⟩ := hC t (fun j ↦ (normalizedKernel φ j).toLp p volume)
    (∑ i ∈ t, lp.single q i B)
    (fun j _ ↦ isVanishingOn_fourier_normalizedKernel φ p j fun ξ hξ ↦ .inr (by simpa using hξ))
    (fun j _ ↦ isVanishingOn_fourier_normalizedKernel φ p j fun ξ hξ ↦ .inl (by simpa using hξ))
    fun j hj ↦ (hB j hj).trans_eq (hw j hj).symm
  refine ⟨v, hv.trans ?_, hvn.trans (by rw [mul_comm B]; gcongr)⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Lp.toTemperedDistribution_toLp_eq _

/-- The kernel `𝓕⁻ ψ₀` lies in every homogeneous Besov space. -/
private theorem memHomogeneousBesov_normalizedKernel_zero (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] : (normalizedKernel φ 0 : 𝓢'(V, ℂ)).MemHomogeneousBesov φ s p q := by
  obtain ⟨C, hC⟩ := exists_toDistr_eq_sum_normalizedKernel φ s
  obtain ⟨v, hv, -⟩ := hC p q {0} _ (fun j hj ↦ by rw [Finset.mem_singleton.1 hj]) (by positivity)
  rw [Finset.sum_singleton] at hv
  exact hv ▸ HomogeneousBesovSpace.memHomogeneousBesov_toDistr v

end normalizedKernel

/-- **A test function in every homogeneous Besov space.** On a space of dimension `n ≥ 1` there is a
real Schwartz function `f` with `f 0 ≠ 0` which lies in `\dot B^s_{p,q}` for every `s : ℝ` and
`1 ≤ p, q ≤ ∞`. The proof takes the kernel `𝓕⁻ ψ₀`, whose spectrum lies in an annulus. -/
theorem exists_forall_memHomogeneousBesov_and_apply_zero_ne_zero [Nontrivial V]
    (φ : ContDiffBump (0 : V)) :
    ∃ f : 𝓢(V, ℂ), (∀ x, (f x).im = 0) ∧ f 0 ≠ 0 ∧
      ∀ (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
        (f : 𝓢'(V, ℂ)).MemHomogeneousBesov φ s p q := by
  refine ⟨normalizedKernel φ 0, im_normalizedKernel φ 0, ?_,
    fun s p q _ _ ↦ memHomogeneousBesov_normalizedKernel_zero φ s p q⟩
  rw [normalizedKernel_apply_zero, Complex.ofReal_ne_zero]
  exact (φ.integral_littlewoodPaley_zero_pos volume).ne'

/-- **`\dot B^{n/p}_{p,q}` does not embed in `L^∞` for `q > 1`.** On a space of dimension `n ≥ 1`,
for `1 ≤ p ≤ ∞` and `1 < q ≤ ∞`, no constant `C` satisfies `|g 0| ≤ C ‖g‖_{\dot B^{n/p}_{p,q}}` for
every real Schwartz function `g` in `\dot B^{n/p}_{p,q}`. For `p = 2` and `q = 1` there is such a
constant (`ContDiffBump.exists_eLpNorm_top_le_tsum_fourierMultiplierCLM_littlewoodPaley`). -/
theorem HomogeneousBesovSpace.not_exists_norm_apply_zero_le [Nontrivial V]
    (φ : ContDiffBump (0 : V)) (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : 1 < q) :
    ¬ ∃ C : ℝ, ∀ (g : 𝓢(V, ℂ)) (v : HomogeneousBesovSpace ℂ φ (finrank ℝ V * p.toReal⁻¹) p q),
      (∀ x, (g x).im = 0) → v.toDistr = g → ‖g 0‖ ≤ C * ‖v‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨K, hK⟩ := exists_toDistr_eq_sum_normalizedKernel φ (finrank ℝ V * p.toReal⁻¹)
  set B := ‖(𝓕⁻ (φ.littlewoodPaleySchwartz 0)).toLp p (volume : Measure V)‖
  set c := ∫ ξ, φ.littlewoodPaley 0 ξ
  have hc : 0 < c := φ.integral_littlewoodPaley_zero_pos volume
  -- `N c ≤ C ‖g_N‖ ≤ A N^{1/q}` for every `N`.
  set A := max C 0 * (K * B)
  have hN (N : ℕ) : N * c ≤ A * (N : ℝ) ^ q.toReal⁻¹ := by
    obtain ⟨v, hv, hvn⟩ := hK p q (Finset.Ico 0 (N : ℤ)) B
      (fun j _ ↦ (two_rpow_mul_norm_toLp_normalizedKernel φ p j).le) (norm_nonneg _)
    rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at hvn
    have hsum : (∑ j ∈ Finset.Ico 0 (N : ℤ), normalizedKernel φ j) 0 = ((N * c : ℝ) : ℂ) := by
      simp [sum_apply, normalizedKernel_apply_zero, c]
    have h := hC _ v (fun x ↦ by
      simp only [sum_apply, Complex.im_sum, im_normalizedKernel, Finset.sum_const_zero]) hv
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
    calc N * c ≤ C * ‖v‖ := h
      _ ≤ max C 0 * (K * (B * (N : ℝ) ^ q.toReal⁻¹)) :=
          mul_le_mul (le_max_left _ _) hvn (norm_nonneg _) (le_max_right _ _)
      _ = A * (N : ℝ) ^ q.toReal⁻¹ := by ring
  have hq' : q.toReal⁻¹ < 1 := by
    rcases eq_or_ne q ∞ with rfl | hq'
    · simp
    · exact inv_lt_one_of_one_lt₀ (by simpa using (ENNReal.toReal_lt_toReal (by simp) hq').2 hq)
  -- So `N^{1 - 1/q}` is bounded, which is false for `q > 1`.
  obtain ⟨N, hN₁, hN₂⟩ := ((((tendsto_rpow_atTop (sub_pos.2 hq')).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop (A / c)).and (eventually_gt_atTop 0)).exists
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.2 hN₂
  rw [Function.comp_apply, Real.rpow_sub hN₀, Real.rpow_one, div_lt_div_iff₀ hc (by positivity)]
    at hN₁
  exact (hN N).not_gt hN₁

end TauCeti
