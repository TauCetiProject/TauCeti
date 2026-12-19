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
increments is conditionally exchangeable through a chosen horizon. A UMD cube bound
controls every predictable scalar contraction of the second path by the terminal Lᵖ
seminorm of the first, with the same constant. Real and complex coefficients are allowed,
including an initially measurable coefficient on the initial value. Taking all coefficients
equal to one compares the terminal seminorms; interchanging the paths gives the reverse bound.

The hypothesis concerns the joint conditional law of the pair, rather than only equality
of the marginal conditional laws. Interleaving half the sum and half the difference of the
increments turns one path into the other by a deterministic sign transform. Repeating
each predictable coefficient on the first half and negating it on the second gives the
contractive transform estimate. The initial value is retained. The result holds on sigma-finite
conditioning levels, even if the paths are only locally integrable and the ambient measure
is infinite.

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

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]

private def exchangeableTransformCoeff (v : ℕ → Ω → 𝕜) (k : ℕ) : Ω → 𝕜 :=
  if k = 0 ∨ k % 2 = 1 then v ((k + 1) / 2) else -v ((k + 1) / 2)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem scalarTransform_interleave {h : ℕ → Ω → E}
    (he : ∀ j, h (2 * j) = f j)
    (ho : ∀ j, h (2 * j + 1) = fun ω ↦ f j ω + (2 : ℝ)⁻¹ •
      ((f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω)))
    (v : ℕ → Ω → 𝕜) (n : ℕ) :
    scalarTransform (exchangeableTransformCoeff v) h (2 * n) =
      fun ω ↦ v 0 ω • (f 0 ω - g 0 ω) + scalarTransform v g n ω := by
  ext ω
  induction n with
  | zero =>
    have he0 : h 0 = f 0 := by simpa using he 0
    simp [he0, exchangeableTransformCoeff, smul_sub]
  | succ n ih =>
    have ht : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    have hodd : exchangeableTransformCoeff v (2 * n + 1) = v (n + 1) := by
      simp [exchangeableTransformCoeff, Nat.add_div]
    have heven : exchangeableTransformCoeff v (2 * n + 1 + 1) = -v (n + 1) := by
      have hmod : (2 * n + 1 + 1) % 2 = 0 := by omega
      have hdiv : (2 * n + 1 + 1 + 1) / 2 = n + 1 := by omega
      simp [exchangeableTransformCoeff, hmod, hdiv]
    have hstep : (h (2 * n + 1) ω - f n ω) -
        (f (n + 1) ω - h (2 * n + 1) ω) = g (n + 1) ω - g n ω := by
      rw [ho]
      module
    rw [ht, scalarTransform_succ, scalarTransform_succ, ih, hodd, heven,
      ← ht, he, he, scalarTransform_succ]
    simp only [Pi.neg_apply, neg_smul]
    linear_combination (norm := module) v (n + 1) ω • hstep

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem predictable_exchangeableTransformCoeff {G : Filtration ℕ m}
    (he : ∀ j, G (2 * j) = F j) (v : ℕ → Ω → 𝕜) {n : ℕ}
    (hv : ∀ j ≤ n, AEStronglyMeasurable[F (j - 1)] (v j) μ) :
    ∀ k ≤ 2 * n, AEStronglyMeasurable[G (k - 1)] (exchangeableTransformCoeff v k) μ := by
  intro k hk
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · cases j with
    | zero =>
      simp only [exchangeableTransformCoeff, true_or, ite_true]
      exact (hv 0 (Nat.zero_le n)).mono (by simpa using (he 0).symm.le)
    | succ j =>
      have hmod : (2 * (j + 1)) % 2 = 0 := by omega
      have hdiv : (2 * (j + 1) + 1) / 2 = j + 1 := by omega
      have hF : F j ≤ G (2 * (j + 1) - 1) := by
        rw [← he j]
        exact G.mono (by omega)
      simpa [exchangeableTransformCoeff, hmod, hdiv] using
        (hv (j + 1) (by omega)).neg.mono (by simpa using hF)
  · have hsub : 2 * j + 1 - 1 = 2 * j := by omega
    have hmod : (2 * j + 1) % 2 = 1 := by omega
    simp only [exchangeableTransformCoeff, hmod, or_true, ite_true]
    have hdiv : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    rw [hdiv]
    exact (hv (j + 1) (by omega)).mono (by simpa [hsub] using (he j).symm.le)

/-- A predictable scalar contraction of one of two conditionally exchangeable martingale
paths is bounded by the terminal norm of the other with the same UMD cube constant.
Both real and complex coefficients are allowed. The initial coefficient may be initially
measurable. Predictability, contraction and exchangeability are required only through the
terminal time. Only the initial conditioning measure needs to be sigma-finite; the paths
need not be globally integrable and no terminal Lᵖ assumption is imposed. -/
theorem CubeBound.eLpNorm_scalarTransform_predictable_le_of_exchangeable_martingaleOnCover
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
  have hv' : ∀ j ≤ n, AEStronglyMeasurable[F' (j - 1)] (v j) μ := by
    intro j hj
    exact (hv j hj).mono (by
      simp only [F', Filtration.comp_apply, min_eq_left (by omega : j - 1 ≤ n)]
      exact le_rfl)
  have hwB (k : ℕ) (hk : k ≤ 2 * n) :
      eLpNorm (exchangeableTransformCoeff v k) ∞ μ ≤ 1 := by
    have hb := hB ((k + 1) / 2) (by omega)
    unfold exchangeableTransformCoeff
    split_ifs <;> simpa only [eLpNorm_neg] using hb
  have hb := hC.eLpNorm_scalarTransform_predictable_le_of_martingaleOnCover hh hp hptop
    (exchangeableTransformCoeff v) (predictable_exchangeableTransformCoeff hGe v hv') hwB
  rw [scalarTransform_interleave (g := fun j ↦ g (min j n)) he ho, he] at hb
  have ht : (fun ω ↦ v 0 ω • (f 0 ω - g 0 ω) +
      scalarTransform v (fun j ↦ g (min j n)) n ω) =ᵐ[μ] scalarTransform v g n := by
    have hstop := scalarTransform_congr_ae (μ := μ) v (f := fun j ↦ g (min j n)) (g := g)
      (n := n) (fun j hj ↦ by rw [min_eq_left hj])
    filter_upwards [hstart, hstop] with ω hω htω
    simp only [hω, sub_self, smul_zero, zero_add, htω]
  simpa only [Nat.zero_min, Nat.min_self, eLpNorm_congr_ae ht] using hb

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
        simpa only [eLpNorm_exponent_top aestronglyMeasurable_const] using
          eLpNormEssSup_le_of_ae_eNorm_bound
            (μ := μ) (f := fun _ : Ω ↦ (1 : ℝ)) (C := 1) (by simp))

end TauCeti.UMD
