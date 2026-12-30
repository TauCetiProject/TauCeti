/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction.ProjectionFamily
public import TauCeti.Analysis.Fourier.LittlewoodPaley.Whitney
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.SteinhausSeries
public import TauCeti.Probability.Distributions.Steinhaus.InfinitePi
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.MeasureTheory.Function.Lp.Curry

/-!
# The homogeneous sharp shell series on Bochner spaces

The half-open dyadic frequency shells give unconditional reconstruction on every
complex UMD space. With one independent phase per shell the series converges over
all finite sets of scales in the product `Lᵖ` space. Its norm and the input norm
control each other with constant `9 N h^d β`, where `N = 2^d (2^d - 1)` is the
number of Whitney shapes, `h` is the line Hilbert multiplier norm and `β` is the
complex UMD constant.

The finite analysis estimate applies to unrestricted frequency data. Synthesis
controls the selected shell sum, so it passes to the whole input by density of
the finite sums of ranges. No particular order of summation is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.5.
-/

public section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal FourierTransform Topology

namespace TauCeti

variable {d X : Type*} [Fintype d] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {B C : ℝ≥0}

open fourierInvLpDomain in
private theorem shell_core_bounds [DecidableEq d]
    (h : FourierMultiplierBound (.ofReal p)
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hB : UMD.CubeBound ℂ X (.ofReal p) B) (hp : 1 < p)
    {n : ℕ} (k : Fin n → ℤ) (hk : Injective k)
    (a : fourierInvLpDomain (EuclideanSpace ℝ d) X (.ofReal p))
    (f : Fin n → Lp X (.ofReal p) (volume : Measure (EuclideanSpace ℝ d)))
    (hf : ∀ i, ⇑(f i) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X (k i) ξ (a.val ξ))) :
    let K : ℝ≥0 := (dyadicWhitneyShapes (ι := d)).card * (9 * C ^ Fintype.card d * B)
    steinhausMoment p f ≤ K * ‖toLp a‖ ∧ ‖∑ i, f i‖ ≤ K * steinhausMoment p f := by
  let g (i : Fin n) (ξ : EuclideanSpace ℝ d) :=
    dyadicFrequencyShellProjectionSymbol X (k i) ξ (a.val ξ)
  have hg (i) : Integrable (g i) :=
    (isFourierSymbol_dyadicFrequencyShellProjectionSymbol _).integrable_apply (integrable a)
  have he (i) : (WithLp.ofLp ⁻¹' dyadicFrequencyShell (k i)).indicator a.val = g i := by
    funext ξ
    by_cases hξ : WithLp.ofLp ξ ∈ dyadicFrequencyShell (k i) <;> simp [g, hξ]
  have hu := h.eLpNorm_steinhausMoment_biUnion_dyadicWhitney_le hB hp.le k
    (fun _ ↦ dyadicWhitneyShapes) (fun _ ↦ Finset.Subset.refl _) (fun _ _ ↦ hk.injOn)
    (integrable a) (memLp a)
  have hl := h.eLpNorm_sum_fourierInv_le_steinhausMoment_of_biUnion_dyadicWhitney hB hp k
    (fun _ ↦ dyadicWhitneyShapes) (fun _ ↦ Finset.Subset.refl _) (fun _ _ ↦ hk.injOn) hg
    (fun i ↦ .of_forall fun ξ hξ ↦ by
      rw [← dyadicFrequencyShell_eq_biUnion] at hξ
      simp [g, hξ]) (fun i ↦ (Lp.memLp (f i)).ae_eq (hf i))
  have hr : ENNReal.ofReal (steinhausMoment p f) =
      eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ 𝓕⁻ (g i) x)) (.ofReal p) volume := by
    rw [ofReal_steinhausMoment_Lp]
    apply eLpNorm_congr_ae
    filter_upwards [ae_all_iff.mpr hf] with x hx
    exact congrArg (steinhausMoment p) (funext hx)
  have hs : ⇑(∑ i, f i) =ᵐ[volume] fun x ↦ ∑ i, 𝓕⁻ (g i) x :=
    (Lp.coeFn_fun_finsetSum _ f).trans <| (ae_all_iff.mpr hf).mono fun _ hx ↦
      Finset.sum_congr rfl fun i _ ↦ hx i
  simp only [← dyadicFrequencyShell_eq_biUnion, he, ← hr, ← eLpNorm_congr_ae (toLp_ae a),
    ← Lp.eNorm_def] at hu
  rw [← hr, ← eLpNorm_congr_ae hs, ← Lp.eNorm_def] at hl
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm,
    ENNReal.toReal_ofReal (steinhausMoment_nonneg _)] using
    And.intro (ENNReal.toReal_mono (by finiteness) hu) (ENNReal.toReal_mono (by finiteness) hl)

/-- **Homogeneous sharp shell Littlewood–Paley theorem.** On a complex UMD space,
the sharp shell projections reconstruct every input unconditionally. Randomizing
them with independent uniform phases gives an unconditionally convergent series on
the product of the infinite torus and Euclidean space, with two-sided norm bounds. -/
theorem exists_unconditional_dyadicFrequencyShell_steinhausSeries [Nonempty d]
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) :
    let P := ENNReal.ofReal p
    let N : ℕ := 2 ^ Fintype.card d * (2 ^ Fintype.card d - 1)
    let K := N * (9 * fourierMultiplierNorm P
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d *
        UMD.beta ℂ X P)
    let ν := Measure.infinitePi fun _ : ℤ ↦ (volume : Measure (AddCircle (1 : ℝ)))
    let μ := (volume : Measure (EuclideanSpace ℝ d))
    ∃ D : ProjectionFamily ℤ ℂ (Lp X P μ),
      (∀ k (a : EuclideanSpace ℝ d → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) P μ),
        ⇑(D.component k (hap.toLp (𝓕⁻ a))) =ᵐ[μ]
          𝓕⁻ (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X k ξ (a ξ))) ∧
      D.Unconditional ∧ ∀ f, ∃ F : Lp X P (ν.prod μ),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun z ↦
          (∑ k ∈ s, AddCircle.fourier (1 : ℤ) (z.1 k) • D.component k f z.2) - F z)
            P (ν.prod μ)) atTop (𝓝 0) ∧ ‖F‖ₑ ≤ K * ‖f‖ₑ ∧ ‖f‖ₑ ≤ K * ‖F‖ₑ := by
  classical
  intro P N K ν μ
  obtain ⟨hβ, hB, hH, h⟩ := cubeBound_and_fourierMultiplierBound_hilbert_of_beta_ne_top
    (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top hX
  obtain ⟨D, -, hD, hd⟩ := exists_dyadicFrequencyShellProjectionFamily (d := d) h
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
  have hr := independentPhases_infinitePi_addCircle (ι := ℤ)
  have hm (i : ℤ) := hr.memLp_comp i (f := fun z ↦ (z : ℂ)) (by fun_prop) P
  have ha (i : ℤ) := (hm i).coeFn_toLp
  let L : ℝ≥0 := (dyadicWhitneyShapes (ι := d)).card * (9 * (fourierMultiplierNorm P
    (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)).toNNReal ^ Fintype.card d *
      (UMD.beta ℂ X P).toNNReal)
  have hL : (L : ℝ≥0∞) = K := by
    simp only [L, K, N, P, card_dyadicWhitneyShapes, ENNReal.coe_mul, ENNReal.coe_pow,
      ENNReal.coe_ofNat, ENNReal.coe_natCast, ENNReal.coe_toNNReal hH, ENNReal.coe_toNNReal hβ]
  obtain ⟨hu, hs⟩ := D.unconditional_and_exists_hasSum_of_steinhausMoment_bounds
    (A := L) (B := L) hr ha hd (fourierInvLpDomain.denseRange_toLp ENNReal.ofReal_ne_top)
    (fun k hk a ↦ shell_core_bounds h hB hp k hk a _ fun i ↦ by
      rw [fourierInvLpDomain.toLp_def]
      exact hD (k i) a (fourierInvLpDomain.integrable a) (fourierInvLpDomain.memLp a))
  refine ⟨D, hD, hu, fun f ↦ ?_⟩
  obtain ⟨G, hG, h₁, h₂⟩ := hs f
  refine ⟨(Lp.curryEquiv ℂ X ν μ ENNReal.ofReal_ne_top).symm G, ?_, ?_⟩
  · simp only [AddCircle.fourier_one]
    exact HasSum.tendsto_eLpNorm_sum_smul_prod (f := fun k ↦ D.component k f)
      (r := fun i (ω : ℤ → AddCircle (1 : ℝ)) ↦ ((ω i).toCircle : ℂ))
      hG ENNReal.ofReal_ne_top ha
  · rw [← hL, LinearIsometryEquiv.eNorm_map]
    simpa only [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ofReal_norm] using
      And.intro (ENNReal.ofReal_le_ofReal h₁) (ENNReal.ofReal_le_ofReal h₂)

end TauCeti
