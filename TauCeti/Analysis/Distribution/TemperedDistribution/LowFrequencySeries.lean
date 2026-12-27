/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import TauCeti.Analysis.Calculus.IteratedFDeriv.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Jet
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Series of bounded functions of low frequency, modulo polynomials

Let `fᵢ` be bounded functions whose Fourier transforms vanish outside the closed balls of radius
`rᵢ`, and suppose that `∑ᵢ rᵢ ^ m ‖fᵢ‖_∞ < ∞` for some `m : ℕ`. If the radii tend to zero, the norms
`‖fᵢ‖_∞` may grow like any power of `rᵢ⁻¹`, and `∑ᵢ fᵢ` need not converge in the tempered
distributions. It does converge after a correction by distributions with spectrum at the origin,
that is by polynomials: there are `Qᵢ` with `𝓕 Qᵢ` vanishing on `E \ {0}` such that `∑ᵢ (fᵢ - Qᵢ)`
converges in the tempered distributions
(`TemperedDistribution.exists_hasSum_sub_of_summable_pow_mul_norm`).

This is the low-frequency half of the summation of a homogeneous Littlewood–Paley series
`∑_{j ∈ ℤ} uⱼ` without a restriction on the regularity.

## The argument

Classically `Qᵢ` is a Taylor polynomial of `fᵢ` at the origin. It is simpler to argue on the
Fourier side. Tested against `𝓕 h`, a function `f` with spectrum in the ball of radius `r` sees only
the part of `h` in a slightly larger ball. If `h` is flat to a high order `N` at the origin, this
part and its rescaled derivatives are `O(r ^ (N + 1))`, so the `L¹` norm of its Fourier transform is
too, and

`‖f (𝓕 h)‖ ≤ r ^ m ‖f‖_∞ q h`

for a continuous function `q` of `h`, independent of `f` and `r`
(`TemperedDistribution.exists_norm_apply_fourier_le_of_iteratedFDeriv_eq_zero`). For a general test
function `ψ`, let `P` be a continuous projection of Schwartz space such that `h - P h` is flat to
order `N` at the origin and `P h` depends only on the jet of `h` there
(`SchwartzMap.exists_continuousLinearMap_iteratedFDeriv_sub_eq_zero`). Then
`Qᵢ ψ = fᵢ (𝓕 (P (𝓕⁻ ψ)))` has spectrum at the origin, and the values
`(fᵢ - Qᵢ) ψ = fᵢ (𝓕 (𝓕⁻ ψ - P (𝓕⁻ ψ)))` are summable with a bound continuous in `ψ`.

## Main declarations

* `TemperedDistribution.exists_hasSum_of_norm_apply_le`: a Weierstrass test for series of tempered
  distributions.
* `TemperedDistribution.exists_norm_apply_fourier_le_of_iteratedFDeriv_eq_zero`: the pairing of a
  bounded function of low frequency with the Fourier transform of a function flat at the origin.
* `TemperedDistribution.exists_hasSum_sub_of_summable_pow_mul_norm`: convergence of low-frequency
  series modulo distributions with spectrum at the origin.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.3.
* G. Bourdaud, *Realizations of homogeneous Besov and Lizorkin–Triebel spaces*, Math. Nachr. 286
  (2013), 476–491.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Metric Module Filter Topology Distribution
  LineDeriv
open scoped ENNReal SchwartzMap

namespace TemperedDistribution

section WeierstrassTest

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **A Weierstrass test for tempered distributions.** If `‖Tᵢ ψ‖ ≤ cᵢ q ψ` for every Schwartz
function `ψ`, where `∑ᵢ cᵢ < ∞` and `q` is continuous, then `∑ᵢ Tᵢ` converges in the tempered
distributions. -/
theorem exists_hasSum_of_norm_apply_le {ι : Type*} {T : ι → 𝓢'(E, F)} {c : ι → ℝ}
    (hc : Summable c) {q : 𝓢(E, ℂ) → ℝ} (hq : Continuous q)
    (hT : ∀ i ψ, ‖T i ψ‖ ≤ c i * q ψ) : ∃ v : 𝓢'(E, F), HasSum T v := by
  have hsum (ψ : 𝓢(E, ℂ)) : Summable fun i ↦ T i ψ := .of_norm_bounded (hc.mul_right _) (hT · ψ)
  let L : 𝓢(E, ℂ) →ₗ[ℂ] F :=
    { toFun ψ := ∑' i, T i ψ
      map_add' ψ₁ ψ₂ := by simp only [map_add, (hsum ψ₁).tsum_add (hsum ψ₂)]
      map_smul' a ψ := by simp only [map_smul, (hsum ψ).tsum_const_smul, RingHom.id_apply] }
  -- `L` is bounded on a neighbourhood of `0`, hence continuous.
  have hLb (ψ : 𝓢(E, ℂ)) : ‖L ψ‖ ≤ (∑' i, c i) * q ψ :=
    tsum_of_norm_bounded (hc.hasSum.mul_right _) (hT · ψ)
  let v : 𝓢'(E, F) := L.clmOfExistsBoundedImage
    ⟨{ψ | (∑' i, c i) * q ψ < (∑' i, c i) * q 0 + 1},
      (continuous_const.mul hq).continuousAt.eventually_lt_const (lt_add_one _),
      NormedSpace.isVonNBounded_iff ℂ |>.2 <| isBounded_iff_forall_norm_le.2
        ⟨(∑' i, c i) * q 0 + 1, by rintro _ ⟨ψ, hψ, rfl⟩; exact (hLb ψ).trans hψ.le⟩⟩
  refine ⟨v, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun ψ ↦ ?_⟩
  have hv : v ψ = ∑' i, T i ψ := rfl
  simpa [HasSum, hv] using (hsum ψ).hasSum

end WeierstrassTest

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable (E) in
/-- A bump function supported in the closed unit ball. -/
private def unitBump : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

variable (E) in
/-- **Fourier transforms of truncations of flat functions.** For every `m` there are `N` and `C`
such that, if `h` is flat to order `N` at the origin, its truncation `χ (ε⁻¹ ·) h` to the ball of
radius `ε ≤ 1` has a Fourier transform of `L¹` norm at most `C ε ^ m` times a seminorm of `h`. -/
private theorem exists_norm_toLp_fourier_smulLeftCLM_le (m : ℕ) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : 𝓢(E, ℂ), (∀ i ≤ N, iteratedFDeriv ℝ i h 0 = 0) →
      ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        ‖(𝓕 (SchwartzMap.smulLeftCLM ℂ ((unitBump E).lowPassSchwartz hε.ne') h)).toLp 1 volume‖ ≤
          C * SchwartzMap.seminorm ℝ 0 (N + 1) h * ε ^ m := by
  set N := finrank ℝ E + m + 1
  set b := stdOrthonormalBasis ℝ E
  obtain ⟨C₁, hC₁, hker⟩ := SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset
    (H := ℂ) b (N := N) (by omega)
  have hsupp : tsupport (unitBump E) ⊆ closedBall 0 1 := (unitBump E).tsupport_eq.subset
  obtain ⟨C₂, hC₂, hcut⟩ := TauCeti.exists_norm_iteratedFDeriv_smul_le_mul (F := ℂ) (r := N)
    (unitBump E).contDiff hsupp
  refine ⟨N, C₁ * C₂, by positivity, fun h hh ε hε hε1 ↦ ?_⟩
  set M := SchwartzMap.seminorm ℝ 0 (N + 1) h
  have hM : 0 ≤ M := apply_nonneg _ _
  set σ := SchwartzMap.smulLeftCLM ℂ ((unitBump E).lowPassSchwartz hε.ne') h
  have hσ : ⇑σ = fun ξ ↦ unitBump E (ε⁻¹ • (ξ - 0)) • h ξ := by
    ext ξ
    simp [σ, SchwartzMap.smulLeftCLM_apply_apply
      ((unitBump E).lowPassSchwartz hε.ne').hasTemperateGrowth]
  have hσs : Function.support σ ⊆ closedBall 0 ε := by
    rw [hσ]
    refine (Function.support_smul_subset_left (fun ξ ↦ unitBump E (ε⁻¹ • (ξ - 0))) h).trans
      ((subset_tsupport _).trans ?_)
    simpa only [mul_one] using TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall hsupp hε 0
  -- The rescaled derivatives of the truncation are `O(ε ^ (N + 1))`.
  have hder (i : ℕ) (hi : i ≤ N) (ξ : E) :
      ‖iteratedFDeriv ℝ i σ ξ‖ ≤ C₂ * M * ε ^ (N + 1) / ε ^ i := by
    rw [hσ, mul_div_assoc, div_eq_mul_inv, ← pow_sub₀ _ hε.ne' (by omega)]
    exact hcut (h.smooth _) hh (fun z _ ↦ h.norm_iteratedFDeriv_le_seminorm ℝ (N + 1) z) ε hε hε1
      i hi ξ
  have hint : ∫ x, ‖𝓕 σ x‖ = ∫ x, ‖𝓕⁻ σ x‖ := by
    simp_rw [SchwartzMap.fourierInv_apply_eq_fourier_neg]
    exact (integral_neg_eq_self (fun x ↦ ‖𝓕 σ x‖) volume).symm
  rw [SchwartzMap.norm_toLp_one, hint]
  calc ∫ x, ‖𝓕⁻ σ x‖ ≤ C₁ * (C₂ * M * ε ^ (N + 1)) := by
        refine hker σ hε hσs (fun ξ ↦ by simpa using hder 0 (Nat.zero_le _) ξ) fun j ξ ↦ ?_
        rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp,
          SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
        refine ((iteratedFDeriv ℝ N σ ξ).le_opNorm _).trans ?_
        simpa using hder N le_rfl ξ
    _ ≤ C₁ * (C₂ * M * ε ^ m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hε.le hε1 (by omega)) (mul_nonneg hC₂ hM)) hC₁
    _ = C₁ * C₂ * M * ε ^ m := by ring

/-- **A function of low frequency is small on Fourier transforms of flat functions.** For every `m`
there are an order `N` and a continuous function `q` on Schwartz space such that
`‖f (𝓕 h)‖ ≤ r ^ m ‖f‖_∞ q h` whenever `f ∈ L^∞` has Fourier transform vanishing outside the closed
ball of radius `r > 0` and `h` is flat to order `N` at the origin. -/
theorem exists_norm_apply_fourier_le_of_iteratedFDeriv_eq_zero (m : ℕ) :
    ∃ (N : ℕ) (q : 𝓢(E, ℂ) → ℝ), Continuous q ∧
      ∀ {r : ℝ}, 0 < r → ∀ f : Lp F ∞ (volume : Measure E),
        IsVanishingOn (𝓕 (f : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 r)ᶜ →
        ∀ h : 𝓢(E, ℂ), (∀ i ≤ N, iteratedFDeriv ℝ i h 0 = 0) →
          ‖(f : 𝓢'(E, F)) (𝓕 h)‖ ≤ r ^ m * ‖f‖ * q h := by
  obtain ⟨N, C, hC, hN⟩ := exists_norm_toLp_fourier_smulLeftCLM_le E m
  have hq : Continuous fun h : 𝓢(E, ℂ) ↦ ‖(𝓕 h).toLp 1 (volume : Measure E)‖ :=
    ((SchwartzMap.toLpCLM ℂ ℂ 1 volume).continuous.comp (fourierCLM ℂ 𝓢(E, ℂ)).continuous).norm
  refine ⟨N, fun h ↦ 4 ^ m * (C * SchwartzMap.seminorm ℝ 0 (N + 1) h +
    ‖(𝓕 h).toLp 1 (volume : Measure E)‖), ?_, fun {r} hr f hf h hh ↦ ?_⟩
  · exact (((((schwartz_withSeminorms ℝ E ℂ).continuous_seminorm (0, N + 1)).const_mul C)).add
      hq).const_mul _
  set A := C * SchwartzMap.seminorm ℝ 0 (N + 1) h
  have hA : 0 ≤ A := mul_nonneg hC (apply_nonneg _ _)
  set B := ‖(𝓕 h).toLp 1 (volume : Measure E)‖
  have hB : 0 ≤ B := norm_nonneg _
  have hpair (g : 𝓢(E, ℂ)) : ‖(f : 𝓢'(E, F)) g‖ ≤ ‖f‖ * ‖g.toLp 1 (volume : Measure E)‖ :=
    Lp.norm_toTemperedDistribution_apply_le inferInstance f g
  rcases le_total (4 * r) 1 with hr1 | hr1
  · -- Truncate `h` to the ball of radius `4 r`, which `f` does not notice.
    have hε : 0 < 4 * r := by positivity
    have hself : fourierMultiplierCLM F ((unitBump E).lowPassSchwartz hε.ne') (f : 𝓢'(E, F)) = f :=
      fourierMultiplierCLM_eq_self_of_isVanishingOn hf
        ((unitBump E).lowPassSchwartz hε.ne').hasTemperateGrowth <| by
        have hsub : Function.support (⇑((unitBump E).lowPassSchwartz hε.ne') - 1) ⊆
            (ball 0 (2 * r))ᶜ := ?_
        · exact (closure_minimal hsub isOpen_ball.isClosed_compl).trans
            (Set.compl_subset_compl.2 (closedBall_subset_ball (by linarith)))
        refine fun ξ hξ hball ↦ hξ ?_
        have : (4 * r)⁻¹ • ξ ∈ closedBall (0 : E) (unitBump E).rIn := by
          rw [mem_ball_zero_iff] at hball
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
            inv_mul_le_iff₀ hε]
          simp only [unitBump]
          linarith
        rw [Pi.sub_apply, ContDiffBump.lowPassSchwartz_apply,
          (unitBump E).one_of_mem_closedBall this, Complex.ofReal_one, Pi.one_apply, sub_self]
    have heq : (f : 𝓢'(E, F)) (𝓕 h) = (f : 𝓢'(E, F))
        (𝓕 (SchwartzMap.smulLeftCLM ℂ ((unitBump E).lowPassSchwartz hε.ne') h)) := by
      conv_lhs => rw [← hself, fourierMultiplierCLM_apply_apply, fourierInv_fourier_eq]
    calc ‖(f : 𝓢'(E, F)) (𝓕 h)‖ ≤ ‖f‖ * (A * (4 * r) ^ m) := by
          rw [heq]
          exact (hpair _).trans (by gcongr; exact hN h hh _ hε hr1)
      _ ≤ ‖f‖ * ((A + B) * (4 * r) ^ m) := by gcongr; linarith
      _ = r ^ m * ‖f‖ * (4 ^ m * (A + B)) := by ring
  · calc ‖(f : 𝓢'(E, F)) (𝓕 h)‖ ≤ ‖f‖ * B := hpair _
      _ ≤ ‖f‖ * ((A + B) * (4 * r) ^ m) := by
          gcongr
          exact (le_add_of_nonneg_left hA).trans
            (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr1))
      _ = r ^ m * ‖f‖ * (4 ^ m * (A + B)) := by ring

/-- **Low-frequency series converge modulo polynomials.** Let `fᵢ ∈ L^∞` have Fourier transforms
vanishing outside the closed balls of radius `rᵢ > 0`, and let `∑ᵢ rᵢ ^ m ‖fᵢ‖_∞ < ∞` for some
`m : ℕ`. Then there are tempered distributions `Qᵢ` whose Fourier transforms vanish on `E \ {0}`
such that `∑ᵢ (fᵢ - Qᵢ)` converges in the tempered distributions. -/
theorem exists_hasSum_sub_of_summable_pow_mul_norm {ι : Type*} (m : ℕ)
    {f : ι → Lp F ∞ (volume : Measure E)} {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hf : ∀ i, IsVanishingOn (𝓕 (f i : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (r i))ᶜ)
    (hsum : Summable fun i ↦ r i ^ m * ‖f i‖) :
    ∃ Q : ι → 𝓢'(E, F), (∀ i, IsVanishingOn (𝓕 (Q i) : 𝓢'(E, F)) {0}ᶜ) ∧
      ∃ v : 𝓢'(E, F), HasSum (fun i ↦ (f i : 𝓢'(E, F)) - Q i) v := by
  obtain ⟨N, q, hq, hN⟩ :=
    exists_norm_apply_fourier_le_of_iteratedFDeriv_eq_zero (E := E) (F := F) m
  obtain ⟨P, hPflat, hP0⟩ := SchwartzMap.exists_continuousLinearMap_iteratedFDeriv_sub_eq_zero ℂ
    (F := ℂ) (0 : E) N
  -- `Qᵢ` tests `fᵢ` against the part of `𝓕⁻ ψ` carried by its jet at the origin.
  set Q : ι → 𝓢'(E, F) := fun i ↦ PointwiseConvergenceCLM.precomp F
    (fourierCLM ℂ 𝓢(E, ℂ) ∘L P ∘L fourierInvCLM ℂ 𝓢(E, ℂ)) (f i : 𝓢'(E, F))
  have hQ (i : ι) (ψ : 𝓢(E, ℂ)) : Q i ψ = (f i : 𝓢'(E, F)) (𝓕 (P (𝓕⁻ ψ))) := rfl
  refine ⟨Q, fun i ψ hψ ↦ ?_, exists_hasSum_of_norm_apply_le hsum
    (q := fun ψ ↦ q (𝓕⁻ ψ - P (𝓕⁻ ψ))) ?_ fun i ψ ↦ ?_⟩
  · -- A test function supported away from the origin has zero jet there.
    have hψ0 : P ψ = 0 := hP0 ψ fun i _ ↦ Function.notMem_support.1 fun h ↦
      hψ (support_iteratedFDeriv_subset i h) rfl
    rw [fourier_apply, hQ, fourierInv_fourier_eq, hψ0]
    simp
  · have h𝓕 : Continuous fun ψ : 𝓢(E, ℂ) ↦ 𝓕⁻ ψ := (fourierInvCLM ℂ 𝓢(E, ℂ)).continuous
    exact hq.comp (h𝓕.sub (P.continuous.comp h𝓕))
  · have hval : ((f i : 𝓢'(E, F)) - Q i) ψ = (f i : 𝓢'(E, F)) (𝓕 (𝓕⁻ ψ - P (𝓕⁻ ψ))) := by
      rw [_root_.sub_apply, hQ, FourierTransform.fourier_sub, map_sub, fourier_fourierInv_eq]
    rw [hval]
    exact hN (hr i) (f i) (hf i) _ (hPflat _)

end TemperedDistribution
