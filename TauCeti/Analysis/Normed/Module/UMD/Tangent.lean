/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Predictable.Martingale
public import TauCeti.Probability.Martingale.Exchangeable

/-!
# Terminal comparison for exchangeable martingale pairs

Suppose two Banach-valued martingales start at the same value and the pair of their next
increments is conditionally exchangeable through a chosen horizon. Every UMD cube bound
controls predictable scalar transforms of the second path by the first terminal Lᵖ seminorm,
with the same constant, over real or complex scalars. Taking all coefficients equal to one
gives the real-sign terminal comparison; interchanging the paths gives its reverse.

The hypothesis concerns the joint conditional law of the pair, rather than only equality
of the marginal conditional laws. Interleaving half the sum and half the difference of the
increments turns one path into the other by a predictable contraction transform. The initial
value is retained. The result holds on sigma-finite conditioning levels, even if the paths
are only locally integrable and the ambient measure is infinite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, Theorems 4.4.9–4.4.14, pp. 324–328.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Filtration ℕ m} {f g : ℕ → Ω → E} {p : ℝ≥0∞} {C : ℝ≥0}

-- Each original coefficient acts with opposite signs on the two interleaved increments.
private def interleaveCoeff {𝕜 : Type*} [Neg 𝕜] (v : ℕ → Ω → 𝕜)
    (j : ℕ) : Ω → 𝕜 :=
  if j = 0 ∨ j % 2 = 1 then v ((j + 1) / 2) else -v ((j + 1) / 2)

private theorem interleaveCoeff_aestronglyMeasurable {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {G : Filtration ℕ m} {n : ℕ} (hGe : ∀ j ≤ n, G (2 * j) = F j)
    {v : ℕ → Ω → 𝕜} (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (j : ℕ) (hj : j ≤ 2 * n) :
    AEStronglyMeasurable[G (j - 1)] (interleaveCoeff v j) μ := by
  have hk : (j + 1) / 2 ≤ n := by omega
  have hlevel : F ((j + 1) / 2 - 1) ≤ G (j - 1) := by
    rw [← hGe _ (by omega)]
    exact G.mono (by omega)
  have hm := AEStronglyMeasurable.mono hlevel (hv _ hk)
  unfold interleaveCoeff
  split_ifs
  · exact hm
  · exact hm.neg

private theorem interleaveCoeff_bound {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    {n : ℕ} {v : ℕ → Ω → 𝕜} (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1)
    (j : ℕ) (hj : j ≤ 2 * n) : eLpNorm (interleaveCoeff v j) ∞ μ ≤ 1 := by
  have hk : (j + 1) / 2 ≤ n := by omega
  unfold interleaveCoeff
  split_ifs
  · exact hB _ hk
  · simpa only [eLpNorm_neg] using hB _ hk

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem scalarTransform_interleave {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (v : ℕ → Ω → 𝕜) {h : ℕ → Ω → E}
    (he : ∀ j, h (2 * j) = f j)
    (ho : ∀ j, h (2 * j + 1) = fun ω ↦ f j ω + (2 : ℝ)⁻¹ •
      ((f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω))) (n : ℕ) :
    scalarTransform (interleaveCoeff v) h (2 * n) = fun ω ↦
      v 0 ω • (f 0 ω - g 0 ω) + scalarTransform v g n ω := by
  ext ω
  induction n with
  | zero =>
    have he0 : h 0 = f 0 := by simpa using he 0
    simp [he0, interleaveCoeff, smul_sub]
  | succ n ih =>
    have ht : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    have hodd : interleaveCoeff v (2 * n + 1) = v (n + 1) := by
      simp [interleaveCoeff, Nat.add_div]
    have heven : interleaveCoeff v (2 * n + 1 + 1) = -v (n + 1) := by
      have hmod : (2 * n + 1 + 1) % 2 = 0 := by omega
      have hdiv : (2 * n + 1 + 1 + 1) / 2 = n + 1 := by omega
      simp [interleaveCoeff, hmod, hdiv]
    have hstep : (h (2 * n + 1) ω - f n ω) -
        (f (n + 1) ω - h (2 * n + 1) ω) = g (n + 1) ω - g n ω := by
      rw [ho]
      module
    rw [ht, scalarTransform_succ, scalarTransform_succ, ih, hodd, heven,
      ← ht, he, he, scalarTransform_succ]
    simp only [Pi.neg_apply, neg_smul]
    linear_combination (norm := module) v (n + 1) ω • hstep

/-- A UMD cube bound controls predictable scalar contractions of one path in a conditionally
exchangeable martingale pair by the terminal norm of the other path, without multiplying the
constant a second time. This holds over real or complex scalars, including a predictable
initial coefficient, on sigma-finite initial conditioning levels. The hypotheses on the
coefficients and increment laws are required only through the terminal time. -/
theorem CubeBound.eLpNorm_scalarTransform_predictable_le_of_exchangeable_martingaleOnCover
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [SigmaFinite (μ.trim (F.le 0))] (hC : CubeBound 𝕜 E p C)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (n : ℕ) (hswap : ∀ j < n, CondIdentDistrib (F j)
      (fun ω ↦ (f (j + 1) ω - f j ω, g (j + 1) ω - g j ω))
      (fun ω ↦ (g (j + 1) ω - g j ω, f (j + 1) ω - f j ω)) μ)
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (v : ℕ → Ω → 𝕜) (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j ≤ n, eLpNorm (v j) ∞ μ ≤ 1) :
    eLpNorm (scalarTransform v g n) p μ ≤ C * eLpNorm (f n) p μ := by
  have hτ : Monotone (fun j : ℕ ↦ min j n) := fun _ _ hij ↦ min_le_min_right n hij
  let F' := F.comp hτ
  have hF0 : F' 0 = F 0 := by simp [F', Filtration.comp_apply]
  have : SigmaFinite (μ.trim (F'.le 0)) :=
    sigmaFiniteTrim_mono (F'.le 0) (le_of_eq hF0.symm)
  have hswap' : ∀ j, CondIdentDistrib (F' j)
      (fun ω ↦ (f (min (j + 1) n) ω - f (min j n) ω,
        g (min (j + 1) n) ω - g (min j n) ω))
      (fun ω ↦ (g (min (j + 1) n) ω - g (min j n) ω,
        f (min (j + 1) n) ω - f (min j n) ω)) μ := by
    intro j
    by_cases hj : j < n
    · simpa only [F', Filtration.comp_apply, min_eq_left hj.le,
        min_eq_left (Nat.succ_le_iff.2 hj)] using hswap j hj
    · simp only [min_eq_right (Nat.le_of_not_gt hj),
        min_eq_right (by omega : n ≤ j + 1), sub_self]
      exact CondIdentDistrib.refl aemeasurable_const
  obtain ⟨G, h, hh, hGe, -, he, ho⟩ :=
    (hf.comp hτ).exists_exchangeable_interleave (hg.comp hτ) hswap'
  have hG0 : G 0 = F' 0 := by simpa [F', Filtration.comp_apply] using hGe 0
  have : SigmaFinite (μ.trim (G.le 0)) :=
    sigmaFiniteTrim_mono (G.le 0) (le_of_eq hG0.symm)
  have hGe' (j : ℕ) (hj : j ≤ n) : G (2 * j) = F j := by
    simpa only [Filtration.comp_apply, min_eq_left hj] using hGe j
  have hb := hC.eLpNorm_scalarTransform_predictable_le_of_martingaleOnCover hh hp hptop
    (interleaveCoeff v) (interleaveCoeff_aestronglyMeasurable hGe' hv)
    (interleaveCoeff_bound hB)
  rw [scalarTransform_interleave v (g := fun j ↦ g (min j n)) he ho, he] at hb
  have hstop : scalarTransform v (fun j ↦ g (min j n)) n =ᵐ[μ] scalarTransform v g n :=
    scalarTransform_congr_ae v (fun j hj ↦ by rw [min_eq_left hj])
  have heq : (fun ω ↦ v 0 ω • (f (min 0 n) ω - g (min 0 n) ω) +
      scalarTransform v (fun j ↦ g (min j n)) n ω) =ᵐ[μ] scalarTransform v g n := by
    filter_upwards [hstart, hstop] with ω hω hω'
    simp only [Nat.zero_min, hω, sub_self, smul_zero, zero_add, hω']
  simpa only [Nat.min_self, eLpNorm_congr_ae heq] using hb

/-- A real-sign cube bound compares the terminal seminorms of two martingales with the
same initial value and conditionally exchangeable increment pairs. The constant is retained
exactly. Only the initial conditioning level needs to be sigma-finite; neither terminal
value is assumed to belong to Lᵖ. Exchangeability is required only before the terminal time.
Interchanging the paths gives the reverse comparison. -/
theorem CubeBound.eLpNorm_le_of_exchangeable_martingaleOnCover
    [SigmaFinite (μ.trim (F.le 0))] (hC : CubeBound ℝ E p C)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (n : ℕ) (hswap : ∀ j < n, CondIdentDistrib (F j)
      (fun ω ↦ (f (j + 1) ω - f j ω, g (j + 1) ω - g j ω))
      (fun ω ↦ (g (j + 1) ω - g j ω, f (j + 1) ω - f j ω)) μ)
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (g n) p μ ≤ C * eLpNorm (f n) p μ := by
  simpa only [scalarTransform_one] using
    hC.eLpNorm_scalarTransform_predictable_le_of_exchangeable_martingaleOnCover
      hf hg n hswap hstart hp hptop
      (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ aestronglyMeasurable_const)
      (fun _ _ ↦ by
        simpa only [eLpNorm_exponent_top aestronglyMeasurable_const, ENNReal.ofReal_one] using
          eLpNormEssSup_le_of_ae_bound (f := fun _ : Ω ↦ (1 : ℝ)) (μ := μ)
            (.of_forall fun _ ↦ norm_one.le))

end TauCeti.UMD
