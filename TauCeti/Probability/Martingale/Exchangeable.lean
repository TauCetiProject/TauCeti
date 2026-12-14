/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.IdentDistrib.Exchangeable
import TauCeti.Probability.Process.Filtration.Interleave

/-!
# Interleaving conditionally exchangeable martingale increments

For two martingales whose pairs of increments are conditionally exchangeable, insert
between successive values of the first martingale half the sum of the two increments.
Reveal that sum at the intermediate time. The remaining half-difference is centered
conditionally on this enlarged past, so the resulting process is again a martingale.
Its even values recover the first martingale. Changing the sign of each second increment
recovers the second martingale, provided their initial values agree.

The construction works for martingales on a cover, including on infinite measure spaces,
and for nonseparable real Banach spaces. Only the initial conditioning level needs to be
sigma-finite. The intermediate filtration records exactly the old past and the sum of the
next increments.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, Theorems 4.4.9–4.4.14, pp. 324–328.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {F G : Filtration ℕ m} {f g h : ℕ → Ω → E}

omit [CompleteSpace E] in
private theorem interleave_adapted (hf : StronglyAdapted F f) (hg : StronglyAdapted F g)
    (hGe : ∀ j, G (2 * j) = F j)
    (hGo : ∀ j, G (2 * j + 1) = F j ⊔ MeasurableSpace.comap
      (fun ω ↦ (f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω)) inferInstance)
    (hhe : ∀ j, h (2 * j) = f j)
    (hho : ∀ j, h (2 * j + 1) = fun ω ↦ f j ω + (2 : ℝ)⁻¹ •
      ((f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω))) :
    StronglyAdapted G h := by
  intro k
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [hhe, hGe]
    exact hf j
  · rw [hho, hGo]
    have hs := ((hf (j + 1)).sub ((hf j).mono (F.mono j.le_succ))).add
      ((hg (j + 1)).sub ((hg j).mono (F.mono j.le_succ)))
    have hs' : StronglyMeasurable[MeasurableSpace.comap
        (fun ω ↦ (f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω)) inferInstance]
        (fun ω ↦ (f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω)) :=
      stronglyMeasurable_iff_measurable_separable.2
      ⟨comap_measurable _, (stronglyMeasurable_iff_measurable_separable.1 hs).2⟩
    have hfp : StronglyMeasurable[F j ⊔ MeasurableSpace.comap
        (fun ω ↦ (f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω)) inferInstance] (f j) :=
      (hf j).mono le_sup_left
    have hsp : StronglyMeasurable[F j ⊔ MeasurableSpace.comap
        (fun ω ↦ (f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω)) inferInstance]
        (fun ω ↦ (f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω)) := hs'.mono le_sup_right
    exact hfp.add (hsp.const_smul (2 : ℝ)⁻¹)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem interleave_sigmaIntegrable
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (hGe : ∀ j, G (2 * j) = F j)
    (hhe : ∀ j, h (2 * j) = f j)
    (hho : ∀ j, h (2 * j + 1) = fun ω ↦ f j ω + (2 : ℝ)⁻¹ •
      ((f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω))) :
    ∀ i j, SigmaIntegrable (G i) (h j) μ := by
  intro i k
  have h0 : F 0 ≤ G i := by simpa [hGe 0] using G.mono (Nat.zero_le i)
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [hhe]
    exact (hf.sigmaIntegrable (Nat.zero_le j)).mono_measurableSpace h0
  · rw [hho]
    exact ((hf.sigmaIntegrable (Nat.zero_le j)).add
      ((((hf.sigmaIntegrable (Nat.zero_le (j + 1))).sub
        (hf.sigmaIntegrable (Nat.zero_le j))).add
        ((hg.sigmaIntegrable (Nat.zero_le (j + 1))).sub
          (hg.sigmaIntegrable (Nat.zero_le j)))).smul (2 : ℝ)⁻¹)).mono_measurableSpace h0

private theorem interleave_centered [SigmaFinite (μ.trim (F.le 0))]
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (hswap : ∀ j, CondIdentDistrib (F j)
      (fun ω ↦ (f (j + 1) ω - f j ω, g (j + 1) ω - g j ω))
      (fun ω ↦ (g (j + 1) ω - g j ω, f (j + 1) ω - f j ω)) μ)
    (hGe : ∀ j, G (2 * j) = F j)
    (hGo : ∀ j, G (2 * j + 1) = F j ⊔ MeasurableSpace.comap
      (fun ω ↦ (f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω)) inferInstance)
    (hhe : ∀ j, h (2 * j) = f j)
    (hho : ∀ j, h (2 * j + 1) = fun ω ↦ f j ω + (2 : ℝ)⁻¹ •
      ((f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω))) :
    ∀ k, IsRelativeCondExp (G.le k) μ (h (k + 1) - h k) 0 := by
  intro k
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hc := ((hf.isRelativeCondExp_sub j.le_succ).add
        (hg.isRelativeCondExp_sub j.le_succ)
        ((hf.sigmaIntegrable j.le_succ).sub (hf.sigmaIntegrable le_rfl))
        ((hg.sigmaIntegrable j.le_succ).sub (hg.sigmaIntegrable le_rfl))).smul (2 : ℝ)⁻¹
    have hc' : IsRelativeCondExp (G.le (2 * j)) μ
        ((2 : ℝ)⁻¹ • (f (j + 1) - f j + (g (j + 1) - g j))) 0 := by
      convert hc using 1 <;> simp [hGe]
    exact hc'.congr_left (Filter.Eventually.of_forall fun ω ↦ by simp [hho, hhe])
  · have : SigmaFinite (μ.trim (F.le j)) :=
      sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))
    have hs := (hswap j).sub_neg_sup_comap_add_of_aestronglyMeasurable (F.le j)
      (hf.aestronglyMeasurable_sub (j + 1) j)
    have hc : IsRelativeCondExp (G.le (2 * j + 1)) μ
        (fun ω ↦ (f (j + 1) ω - f j ω) - (g (j + 1) ω - g j ω)) 0 := by
      refine ⟨⟨0, finStronglyMeasurable_zero, .rfl⟩, fun s hsG _ _ ↦ ?_⟩
      rw [hGo] at hsG
      simp only [Pi.zero_apply, integral_zero, hs.setIntegral_eq_zero_of_neg hsG]
    have hnext : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    convert hc.smul (2 : ℝ)⁻¹ using 1
    · ext ω
      simp only [Pi.sub_apply, hnext, hhe, hho, Pi.smul_apply, smul_sub, smul_add]
      module
    · simp

/-- Two martingales with conditionally exchangeable increment pairs admit an interleaved
martingale. At even times it is the first path; at odd times it has additionally taken
half the sum of the next increments. Its filtration reveals exactly that sum between the
original conditioning levels. The paths need not be globally integrable. -/
theorem MartingaleOnCover.exists_exchangeable_interleave
    [SigmaFinite (μ.trim (F.le 0))]
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ)
    (hswap : ∀ j, CondIdentDistrib (F j)
      (fun ω ↦ (f (j + 1) ω - f j ω, g (j + 1) ω - g j ω))
      (fun ω ↦ (g (j + 1) ω - g j ω, f (j + 1) ω - f j ω)) μ) :
    ∃ (G : Filtration ℕ m) (h : ℕ → Ω → E), MartingaleOnCover h G μ ∧
      (∀ j, G (2 * j) = F j) ∧
      (∀ j, G (2 * j + 1) = F j ⊔ MeasurableSpace.comap
        (fun ω ↦ (f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω)) inferInstance) ∧
      (∀ j, h (2 * j) = f j) ∧
      (∀ j, h (2 * j + 1) = fun ω ↦ f j ω + (2 : ℝ)⁻¹ •
        ((f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω))) := by
  let s := fun j ω ↦ (f (j + 1) ω - f j ω) + (g (j + 1) ω - g j ω)
  have hs (j : ℕ) : StronglyMeasurable[F (j + 1)] (s j) :=
    ((hf.stronglyAdapted (j + 1)).sub ((hf.stronglyAdapted j).mono (F.mono j.le_succ))).add
      ((hg.stronglyAdapted (j + 1)).sub ((hg.stronglyAdapted j).mono (F.mono j.le_succ)))
  let G := F.interleave (fun j ↦ MeasurableSpace.comap (s j) inferInstance)
    (fun j ↦ ((hs j).measurable.comap_le).trans (F.le (j + 1)))
  let h := fun k ω ↦ if k % 2 = 0 then f (k / 2) ω
    else f (k / 2) ω + (2 : ℝ)⁻¹ • s (k / 2) ω
  have hGe (j : ℕ) : G (2 * j) = F j := by
    rw [Filtration.interleave_two_mul, sup_eq_left]
    exact iSup₂_le fun i hi ↦ ((hs i).measurable.comap_le).trans (F.mono (by omega))
  have hGo (j : ℕ) : G (2 * j + 1) = F j ⊔ MeasurableSpace.comap (s j) inferInstance := by
    rw [Filtration.interleave_two_mul_add_one, hGe]
  have hhe (j : ℕ) : h (2 * j) = f j := by funext ω; simp [h]
  have hho (j : ℕ) : h (2 * j + 1) = fun ω ↦ f j ω + (2 : ℝ)⁻¹ • s j ω := by
    funext ω
    simp [h, Nat.add_div]
  refine ⟨G, h, ?_, hGe, hGo, hhe, hho⟩
  exact MartingaleOnCover.of_succ_sub
    (interleave_adapted hf.stronglyAdapted hg.stronglyAdapted hGe hGo hhe hho)
    (fun i j _ ↦ interleave_sigmaIntegrable hf hg hGe hhe hho i j)
    (interleave_centered hf hg hswap hGe hGo hhe hho)

end TauCeti
