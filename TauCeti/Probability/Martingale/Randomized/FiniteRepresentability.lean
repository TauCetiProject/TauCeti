/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Finite representability and one-sided randomized martingale bounds

A bound holding for every `F`-valued martingale on a fixed filtered measure space transfers
to an `E`-valued martingale whose joint range spans a finite-dimensional subspace when `E`
is finitely representable in `F`. Each upper or lower randomized bound transfers separately,
with the same constant. The measure and filtration are arbitrary. In particular this applies
to finite probability models with arbitrary atom masses, giving stability of the two one-sided
finite UMD tests without identifying them with dyadic tests.

The randomized norm uses independent fair real signs, also for complex fibres. The
unrandomized sum of differences is the terminal value minus the initial value. No assumption
on the initial value is needed, and all extended exponents and constants are allowed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, pp. 307–309.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {𝕜 E F Ω : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [IsScalarTower ℝ 𝕜 F] [CompleteSpace F]
  [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {ℱ : Filtration (Fin (n + 1)) ‹MeasurableSpace Ω›}
  {f : Fin (n + 1) → Ω → E} {p C : ℝ≥0∞}

private theorem martingale_randomized_transfer [SFinite μ]
    (h : FinitelyRepresentable 𝕜 E F) (hf : Martingale f ℱ μ)
    [FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range fun z : Fin (n + 1) × Ω ↦ f z.1 z.2))] :
    ((∀ g : Fin (n + 1) → Ω → F, Martingale g ℱ μ →
      rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ g k.succ ω - g k.castSucc ω) p μ ≤
        C * eLpNorm (fun ω ↦ g (Fin.last n) ω - g 0 ω) p μ) →
      rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ f k.succ ω - f k.castSucc ω) p μ ≤
        C * eLpNorm (fun ω ↦ f (Fin.last n) ω - f 0 ω) p μ) ∧
    ((∀ g : Fin (n + 1) → Ω → F, Martingale g ℱ μ →
      eLpNorm (fun ω ↦ g (Fin.last n) ω - g 0 ω) p μ ≤
        C * rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ g k.succ ω - g k.castSucc ω) p μ) →
      eLpNorm (fun ω ↦ f (Fin.last n) ω - f 0 ω) p μ ≤
        C * rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ f k.succ ω - f k.castSucc ω) p μ) := by
  obtain ⟨S, hS, g, hg, hgf⟩ := hf.exists_finiteDimensional_martingale (𝕜 := 𝕜)
  let := hS
  let d : Fin n → Ω → S := fun k ω ↦ g k.succ ω - g k.castSucc ω
  have hd (k : Fin n) : AEStronglyMeasurable (d k) μ :=
    (hg.integrable k.succ).aestronglyMeasurable.sub
      (hg.integrable k.castSucc).aestronglyMeasurable
  have hsum := aestronglyMeasurable_sum_units_smul_prod d μ hd
  have ht := (hg.integrable (Fin.last n)).aestronglyMeasurable.sub
    (hg.integrable 0).aestronglyMeasurable
  have hr : eLpNorm (fun z : (Fin n → ℤˣ) × Ω ↦ ∑ k, z.1 k • d k z.2)
      p ((uniformOn Set.univ).prod μ) =
      rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ f k.succ ω - f k.castSucc ω) p μ := by
    rw [← rademacherELpNorm_eq_eLpNorm_prod d p μ hd,
      ← S.subtypeₗᵢ.rademacherELpNorm_comp d p μ]
    simp [d, hgf]
  have he : eLpNorm (g (Fin.last n) - g 0) p μ =
      eLpNorm (fun ω ↦ f (Fin.last n) ω - f 0 ω) p μ := by
    rw [← S.subtypeₗᵢ.eLpNorm_comp (g (Fin.last n) - g 0) p μ]
    simp [hgf]
  have hmap (T : S →L[𝕜] F) :
      eLpNorm (T ∘ fun z : (Fin n → ℤˣ) × Ω ↦ ∑ k, z.1 k • d k z.2)
        p ((uniformOn Set.univ).prod μ) =
      rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ T (g k.succ ω) - T (g k.castSucc ω)) p μ := by
    rw [rademacherELpNorm_eq_eLpNorm_prod
      (fun k : Fin n ↦ fun ω ↦ T (g k.succ ω) - T (g k.castSucc ω)) p μ (fun k ↦
      (T.continuous.comp_aestronglyMeasurable (hg.integrable k.succ).aestronglyMeasurable).sub
        (T.continuous.comp_aestronglyMeasurable
          (hg.integrable k.castSucc).aestronglyMeasurable))]
    simp only [Function.comp_def, d, map_sub, map_sum, Units.smul_def, map_zsmul]
  constructor
  · intro hF
    have hb := (h.submodule S).eLpNorm_le_of_forall_comp (p := p) (q := p) (C := C)
      hsum ht (fun T ↦ by
        rw [hmap]
        simpa only [Function.comp_def, Pi.sub_apply, map_sub] using
          hF (fun i ω ↦ T (g i ω)) ((T.restrictScalars ℝ).martingale_comp hg))
    simpa only [hr, he] using hb
  · intro hF
    have hb := (h.submodule S).eLpNorm_le_of_forall_comp (p := p) (q := p) (C := C)
      ht hsum (fun T ↦ by
        rw [hmap]
        simpa only [Function.comp_def, Pi.sub_apply, map_sub] using
          hF (fun i ω ↦ T (g i ω)) ((T.restrictScalars ℝ).martingale_comp hg))
    simpa only [hr, he] using hb

omit [CompleteSpace E] in
private theorem martingale_randomized_norms_zero_of_not_sFinite
    (hf : Martingale f ℱ μ) (hμ : ¬SFinite μ) :
    rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ f k.succ ω - f k.castSucc ω) p μ = 0 ∧
      eLpNorm (fun ω ↦ f (Fin.last n) ω - f 0 ω) p μ = 0 := by
  have hz (i : Fin (n + 1)) : f i =ᵐ[μ] 0 := by
    apply hf.ae_eq_zero_of_not_sigmaFinite
    intro hi
    have : SigmaFinite μ := SigmaFinite.of_trim (μ := μ) (ℱ.le i)
    exact hμ inferInstance
  constructor
  · rw [rademacherELpNorm_congr_ae (d' := 0) _ _ _
      (fun k ↦ by
        simpa only [Pi.sub_def, sub_zero, Pi.zero_apply] using (hz k.succ).sub (hz k.castSucc))]
    simp
  · calc
      _ = eLpNorm (0 : Ω → E) p μ := eLpNorm_congr_ae (by
        simpa only [Pi.sub_def, sub_zero] using (hz (Fin.last n)).sub (hz 0))
      _ = 0 := eLpNorm_zero

/-- An upper randomized difference bound for every `F`-valued martingale on the fixed
filtered measure space transfers to `E` when `E` is finitely representable in `F` and the
joint range of the `E`-valued martingale spans a finite-dimensional subspace. The constant
is unchanged; the measure is arbitrary, including finite probability measures. -/
theorem FinitelyRepresentable.martingale_randomized_upper_bound
    (h : FinitelyRepresentable 𝕜 E F) (hf : Martingale f ℱ μ)
    [FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range fun z : Fin (n + 1) × Ω ↦ f z.1 z.2))]
    (hF : ∀ g : Fin (n + 1) → Ω → F, Martingale g ℱ μ →
      rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ g k.succ ω - g k.castSucc ω) p μ ≤
        C * eLpNorm (fun ω ↦ g (Fin.last n) ω - g 0 ω) p μ) :
    rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ f k.succ ω - f k.castSucc ω) p μ ≤
      C * eLpNorm (fun ω ↦ f (Fin.last n) ω - f 0 ω) p μ := by
  by_cases hμ : SFinite μ
  · exact (martingale_randomized_transfer h hf).1 hF
  · simp only [(martingale_randomized_norms_zero_of_not_sFinite hf hμ (p := p)).1,
      (martingale_randomized_norms_zero_of_not_sFinite hf hμ (p := p)).2, mul_zero, le_refl]

/-- A lower randomized difference bound for every `F`-valued martingale on the fixed
filtered measure space transfers to `E` when `E` is finitely representable in `F` and the
joint range of the `E`-valued martingale spans a finite-dimensional subspace. The measure
is arbitrary, and the same constant transfers independently of any upper randomized bound. -/
theorem FinitelyRepresentable.martingale_randomized_lower_bound
    (h : FinitelyRepresentable 𝕜 E F) (hf : Martingale f ℱ μ)
    [FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range fun z : Fin (n + 1) × Ω ↦ f z.1 z.2))]
    (hF : ∀ g : Fin (n + 1) → Ω → F, Martingale g ℱ μ →
      eLpNorm (fun ω ↦ g (Fin.last n) ω - g 0 ω) p μ ≤
        C * rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ g k.succ ω - g k.castSucc ω) p μ) :
    eLpNorm (fun ω ↦ f (Fin.last n) ω - f 0 ω) p μ ≤
      C * rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ f k.succ ω - f k.castSucc ω) p μ := by
  by_cases hμ : SFinite μ
  · exact (martingale_randomized_transfer h hf).2 hF
  · simp only [(martingale_randomized_norms_zero_of_not_sFinite hf hμ (p := p)).1,
      (martingale_randomized_norms_zero_of_not_sFinite hf hμ (p := p)).2, mul_zero, le_refl]

end TauCeti
