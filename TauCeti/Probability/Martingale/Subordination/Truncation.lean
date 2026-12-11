/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSeminorm.RadialRetraction
public import TauCeti.Probability.Martingale.Convergence.Backward

/-!
# Backward cutoffs with subordinate initial values

At a lower cutoff `a`, replace the second path's value by its radial retraction to the
ball of radius `‖f a‖`, and retain all subsequent increments. Before `a` the new path is
constant. The resulting process is a martingale for the filtration sampled at `max a j`;
its initial norm is subordinate and every later jump is unchanged.

When two integer-time martingales converge backwards in Lᵖ to limits with ordered norms,
the terminal Lᵖ error of this modification tends to zero as `a` tends to minus infinity.
Thus finite-lower-cutoff estimates pass to the original terminal values. The construction
works in real normed spaces and does not require the two paths to have the same fibre.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 344–347, with the corrected jump comparison in the authors' errata.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

variable {Ω E F ι : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]

/-- Freeze a path below `a`, retract its value at `a` to the norm of the first path, and
retain every increment above `a`. -/
def subordinationCutoff (f : ι → Ω → F) (g : ι → Ω → E) (a j : ι) (ω : Ω) : E :=
  g (max a j) ω - g a ω + radialRetraction ‖f a ω‖ (g a ω)

/-- The formula for the cutoff path. -/
theorem subordinationCutoff_def (f : ι → Ω → F) (g : ι → Ω → E) (a j : ι) (ω : Ω) :
    subordinationCutoff f g a j ω =
      g (max a j) ω - g a ω + radialRetraction ‖f a ω‖ (g a ω) := (rfl)

/-- Below the cutoff the modified path is its retracted initial value. -/
@[simp]
theorem subordinationCutoff_of_le (f : ι → Ω → F) (g : ι → Ω → E) {a j : ι}
    (h : j ≤ a) (ω : Ω) :
    subordinationCutoff f g a j ω = radialRetraction ‖f a ω‖ (g a ω) := by
  simp [subordinationCutoff_def, max_eq_left h]

/-- The cutoff has the required subordinate initial norm. -/
theorem norm_subordinationCutoff_le (f : ι → Ω → F) (g : ι → Ω → E) {a j : ι}
    (h : j ≤ a) (ω : Ω) : ‖subordinationCutoff f g a j ω‖ ≤ ‖f a ω‖ := by
  rw [subordinationCutoff_of_le f g h, norm_radialRetraction (norm_nonneg _)]
  exact min_le_right _ _

/-- The modification preserves the difference between any two times at or above the cutoff. -/
theorem subordinationCutoff_sub (f : ι → Ω → F) (g : ι → Ω → E) {a i j : ι}
    (hi : a ≤ i) (hj : a ≤ j) (ω : Ω) :
    subordinationCutoff f g a j ω - subordinationCutoff f g a i ω = g j ω - g i ω := by
  simp only [subordinationCutoff_def, max_eq_right hi, max_eq_right hj]
  abel

/-- At any terminal time above the cutoff, the error is the initial clipping error. -/
theorem sub_subordinationCutoff (f : ι → Ω → F) (g : ι → Ω → E) {a j : ι}
    (h : a ≤ j) (ω : Ω) :
    g j ω - subordinationCutoff f g a j ω = g a ω - radialRetraction ‖f a ω‖ (g a ω) := by
  simp only [subordinationCutoff_def, max_eq_right h]
  abel

/-- The terminal error is exactly the positive part of the excess initial norm. -/
theorem norm_sub_subordinationCutoff (f : ι → Ω → F) (g : ι → Ω → E) {a j : ι}
    (h : a ≤ j) (ω : Ω) :
    ‖g j ω - subordinationCutoff f g a j ω‖ = max (‖g a ω‖ - ‖f a ω‖) 0 := by
  rw [sub_subordinationCutoff f g h, norm_sub_radialRetraction (norm_nonneg _)]

variable {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ι m}
  {f : ι → Ω → F} {g : ι → Ω → E}

/-- The cutoff preserves strong adaptation for the filtration frozen below `a`. -/
theorem _root_.MeasureTheory.StronglyAdapted.subordinationCutoff (hf : StronglyAdapted ℱ f)
    (hg : StronglyAdapted ℱ g) (a : ι) :
    StronglyAdapted (ℱ.comp (τ := fun j ↦ max a j) (monotone_const.max monotone_id))
      (TauCeti.subordinationCutoff f g a) := by
  intro j
  rw [Filtration.comp_apply]
  exact ((hg _).sub ((hg a).mono (ℱ.mono (le_max_left a j)))).add
    (((hf a).norm.radialRetraction (hg a)).mono (ℱ.mono (le_max_left a j)))

/-- A cutoff level is in Lᵖ whenever the original terminal and initial levels are in Lᵖ
and the radius is almost everywhere strongly measurable. -/
theorem _root_.MeasureTheory.MemLp.subordinationCutoff {p : ℝ≥0∞} {a j : ι}
    (hg : MemLp (g (max a j)) p μ) (hga : MemLp (g a) p μ)
    (hf : AEStronglyMeasurable (f a) μ) :
    MemLp (TauCeti.subordinationCutoff f g a j) p μ := by
  rw [funext (subordinationCutoff_def f g a j)]
  exact (hg.sub hga).add (hga.radialRetraction hf.norm (ae_of_all μ fun _ ↦ norm_nonneg _))

/-- The terminal Lᵖ error equals the Lᵖ seminorm of the positive part of the excess
initial norm, with no restriction on the exponent. -/
theorem eLpNorm_sub_subordinationCutoff_eq {p : ℝ≥0∞} {a j : ι}
    (hf : AEStronglyMeasurable (f a) μ) (hg : AEStronglyMeasurable (g a) μ) (h : a ≤ j) :
    eLpNorm (g j - subordinationCutoff f g a j) p μ =
      eLpNorm (fun ω ↦ max (‖g a ω‖ - ‖f a ω‖) 0) p μ := by
  calc
    _ = eLpNorm (fun ω ↦ g a ω - radialRetraction ‖f a ω‖ (g a ω)) p μ :=
      eLpNorm_congr_ae (ae_of_all μ fun ω ↦ sub_subordinationCutoff f g h ω)
    _ = eLpNorm (fun ω ↦ ‖g a ω - radialRetraction ‖f a ω‖ (g a ω)‖) p μ :=
      (eLpNorm_norm _ (hg.sub (hf.norm.radialRetraction_real hg))).symm
    _ = _ := eLpNorm_congr_ae (ae_of_all μ fun _ ↦ norm_sub_radialRetraction (norm_nonneg _) _)

variable [CompleteSpace E]

/-- Clipping the initial value and retaining later increments preserves the martingale
property on a cover, even when the measure and the path are not integrable globally. -/
theorem MartingaleOnCover.subordinationCutoff (hg : MartingaleOnCover g ℱ μ)
    (hf : StronglyAdapted ℱ f) (a : ι) :
    MartingaleOnCover (TauCeti.subordinationCutoff f g a)
      (ℱ.comp (τ := fun j ↦ max a j) (monotone_const.max monotone_id)) μ := by
  have hle (j : ι) : ℱ a ≤
      (ℱ.comp (τ := fun j ↦ max a j) (monotone_const.max monotone_id)) j := by
    simpa only [Filtration.comp_apply] using ℱ.mono (le_max_left a j)
  have hconstant (c : Ω → E) (hc : StronglyMeasurable[ℱ a] c)
      (hcσ : SigmaIntegrable (ℱ a) c μ) :
      MartingaleOnCover (fun _ ↦ c) (ℱ.comp (τ := fun j ↦ max a j)
        (monotone_const.max monotone_id)) μ := by
    refine ⟨fun j ↦ hc.mono (hle j), fun i _ _ ↦ ?_, fun i _ _ ↦ ?_⟩
    · exact hcσ.mono_measurableSpace (hle i)
    · exact (hcσ.mono_measurableSpace (hle i)).isRelativeCondExp_self
        (hc.mono (hle i)).aestronglyMeasurable
  have hga := hconstant (g a) (hg.stronglyAdapted a) (hg.sigmaIntegrable le_rfl)
  have hc := (hf a).norm.radialRetraction (hg.stronglyAdapted a)
  have hcσ : SigmaIntegrable (ℱ a) (fun ω ↦ radialRetraction ‖f a ω‖ (g a ω)) μ := by
    apply (hg.sigmaIntegrable le_rfl).norm.mono' (hc.mono (ℱ.le a)).aestronglyMeasurable
    exact ae_of_all μ fun ω ↦ by
      rw [norm_radialRetraction (norm_nonneg _)]
      exact min_le_left _ _
  exact ((hg.comp (monotone_const.max monotone_id)).sub hga).add (hconstant _ hc hcσ)

end TauCeti

namespace TauCeti

variable {Ω E F : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  {p : ℝ≥0∞} {f : ℤ → Ω → F} {g : ℤ → Ω → E} {u : Ω → F} {v : Ω → E}

/-- Ordered backward limits in Lᵖ make the error at each fixed terminal time vanish as
the lower cutoff tends to minus infinity. -/
theorem tendsto_eLpNorm_sub_subordinationCutoff
    (hf : ∀ a, AEStronglyMeasurable (f a) μ)
    (hg : ∀ a, AEStronglyMeasurable (g a) μ)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hvu : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ ‖u ω‖) (hp : 1 ≤ p)
    (hflim : Tendsto (fun a ↦ eLpNorm (f a - u) p μ) atBot (𝓝 0))
    (hglim : Tendsto (fun a ↦ eLpNorm (g a - v) p μ) atBot (𝓝 0)) (j : ℤ) :
    Tendsto (fun a ↦ eLpNorm (g j - TauCeti.subordinationCutoff f g a j) p μ)
      atBot (𝓝 0) := by
  refine (tendsto_eLpNorm_sub_radialRetraction_norm hf hg hu hv hvu hp hflim hglim).congr' ?_
  filter_upwards [eventually_le_atBot j] with a ha
  exact eLpNorm_congr_ae (ae_of_all μ fun ω ↦ (sub_subordinationCutoff f g ha ω).symm)

variable [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  {ℱ : Filtration ℤ m} [SigmaFinite (μ.trim (iInf_le_of_le 0 (ℱ.le 0)))]

/-- For martingales on a cover, an ordered pair of relative tail expectations suffices
for the clipped finite-cutoff paths to approximate every terminal value in Lᵖ. -/
theorem MartingaleOnCover.tendsto_eLpNorm_sub_subordinationCutoff
    (hf : MartingaleOnCover f ℱ μ) (hg : MartingaleOnCover g ℱ μ)
    {n k : ℤ} (hfn : MemLp (f n) p μ) (hgk : MemLp (g k) p μ)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hu : IsRelativeCondExp (iInf_le_of_le 0 (ℱ.le 0)) μ (f n) u)
    (hv : IsRelativeCondExp (iInf_le_of_le 0 (ℱ.le 0)) μ (g k) v)
    (hvu : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ ‖u ω‖) (j : ℤ) :
    Tendsto (fun a ↦ eLpNorm (g j - TauCeti.subordinationCutoff f g a j) p μ)
      atBot (𝓝 0) := by
  exact TauCeti.tendsto_eLpNorm_sub_subordinationCutoff
    (fun a ↦ ((hf.stronglyAdapted a).mono (ℱ.le a)).aestronglyMeasurable)
    (fun a ↦ ((hg.stronglyAdapted a).mono (ℱ.le a)).aestronglyMeasurable)
    (hu.memLp hp hfn).aestronglyMeasurable (hv.memLp hp hgk).aestronglyMeasurable hvu hp
    (hf.tendsto_eLpNorm_atBot_of_isRelativeCondExp hfn hp hp_top hu)
    (hg.tendsto_eLpNorm_atBot_of_isRelativeCondExp hgk hp hp_top hv) j

end TauCeti
