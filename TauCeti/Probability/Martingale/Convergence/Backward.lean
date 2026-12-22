/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Order.Filter.AtTopBot.Group
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable

/-!
# Backward convergence for relative conditional expectations

On a decreasing sequence of σ-algebras with σ-finite tail, relative conditional expectations of
one Banach-valued function converge almost everywhere to its relative tail expectation, provided
the function is σ-integrable over the tail. For an input in `Lᵖ`, `1 ≤ p < ∞`, the convergence
also holds in `Lᵖ`. Neither the measure nor the input need be finite or integrable.

The almost everywhere assertion localizes to finite-measure tail sets on which the input is
integrable. There `MeasureTheory.tendsto_ae_condExp_iInf`, together with the scalar-to-Banach
theorem `MeasureTheory.tendsto_ae_condExp_of_tendsto`, gives almost everywhere convergence.
Uniform integrability and tightness then give norm convergence.

For an integer-indexed martingale on a cover, these results identify its backward limit with the
relative tail expectation of any fixed level, and give a backward limit in `Lᵖ` of a martingale
with one level in `Lᵖ`, which is the relative tail expectation of every level σ-integrable over
the tail. In particular, they supply the backward values used when stopping a martingale at a
time that can equal `−∞`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorems 3.3.1–3.3.3 (pp. 200–202).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace TauCeti

/-- **Lévy's downward theorem for relative conditional expectations.** On a decreasing sequence
of σ-algebras with σ-finite tail, relative conditional expectations of a function σ-integrable
over the tail converge almost everywhere to its relative tail expectation. -/
theorem SigmaIntegrable.tendsto_ae_of_isRelativeCondExp_of_antitone
    {𝔽 : ℕ → MeasurableSpace Ω} (h𝔽 : Antitone 𝔽) (h0 : 𝔽 0 ≤ mΩ)
    [SigmaFinite (μ.trim ((iInf_le 𝔽 0).trans h0))] {u g : Ω → E} {f : ℕ → Ω → E}
    (hu : SigmaIntegrable (⨅ n, 𝔽 n) u μ)
    (hf : ∀ n, IsRelativeCondExp ((h𝔽 (Nat.zero_le n)).trans h0) μ u (f n))
    (hg : IsRelativeCondExp ((iInf_le 𝔽 0).trans h0) μ u g) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) := by
  have hle : ⨅ n, 𝔽 n ≤ mΩ := (iInf_le 𝔽 0).trans h0
  obtain ⟨A, hA, hAU, huA⟩ := sigmaIntegrable_def.1 hu
  let S := spanningSets (μ.trim hle)
  have hS (i : ℕ) : MeasurableSet[⨅ n, 𝔽 n] (S i) := measurableSet_spanningSets _ i
  suffices h : ∀ᵐ ω ∂μ.restrict (⋃ i, S i),
      Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) by
    simpa only [S, iUnion_spanningSets, Measure.restrict_univ] using h
  refine (ae_restrict_iUnion_iff _ _).2 fun i ↦ ?_
  suffices h : ∀ᵐ ω ∂(μ.restrict (S i)).restrict (⋃ j, A j),
      Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) by
    simpa only [hAU, Measure.restrict_univ] using h
  refine (ae_restrict_iUnion_iff _ _).2 fun j ↦ ?_
  rw [Measure.restrict_restrict (hle _ (hA j)), inter_comm]
  have hB := (hS i).inter (hA j)
  have : IsFiniteMeasure (μ.restrict (S i ∩ A j)) := isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top (measure_spanningSets_trim_lt_top hle μ i).ne
      (measure_mono inter_subset_left))
  have hui : Integrable u (μ.restrict (S i ∩ A j)) :=
    (huA j).mono_set inter_subset_right
  have hlim := tendsto_ae_condExp_of_tendsto (μ := μ.restrict (S i ∩ A j))
    (fun v ↦ tendsto_ae_condExp_iInf h𝔽 h0 v) u
  filter_upwards [hlim, ae_all_iff.2 fun n ↦
    ((hf n).restrict (iInf_le 𝔽 n _ hB)).ae_eq_condExp hui,
    (hg.restrict hB).ae_eq_condExp hui] with ω hω hfn hgn
  simpa only [← hfn, ← hgn] using hω

end TauCeti

namespace MeasureTheory.MemLp

open TauCeti

/-- **Lévy's downward theorem in `Lᵖ` for relative conditional expectations.** On a decreasing
sequence of σ-algebras with σ-finite tail, relative conditional expectations of an `Lᵖ` input
converge in `Lᵖ` to its relative tail expectation, for `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_of_isRelativeCondExp_of_antitone
    {𝔽 : ℕ → MeasurableSpace Ω} (h𝔽 : Antitone 𝔽) (h0 : 𝔽 0 ≤ mΩ)
    [SigmaFinite (μ.trim ((iInf_le 𝔽 0).trans h0))] {u g : Ω → E} {f : ℕ → Ω → E}
    {p : ℝ≥0∞} (hu : MemLp u p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : ∀ n, IsRelativeCondExp ((h𝔽 (Nat.zero_le n)).trans h0) μ u (f n))
    (hg : IsRelativeCondExp ((iInf_le 𝔽 0).trans h0) μ u g) :
    Tendsto (fun n ↦ eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  have hle (n : ℕ) : 𝔽 n ≤ mΩ := (h𝔽 (Nat.zero_le n)).trans h0
  have (n : ℕ) : SigmaFinite (μ.trim (hle n)) := sigmaFiniteTrim_mono _ (iInf_le 𝔽 n)
  have ht : ⨅ n, 𝔽 n ≤ mΩ := (iInf_le 𝔽 0).trans h0
  exact tendsto_Lp_of_tendsto_ae hp hp_top (fun n ↦ (hf n).aestronglyMeasurable.mono (hle n))
    (hg.memLp hp hu) (uniformIntegrable_of_isRelativeCondExp hle hf hu hp hp_top).unifIntegrable
    (unifTight_of_isRelativeCondExp ht hle (fun n ↦ iInf_le 𝔽 n) hf hu hp hp_top)
    ((hu.sigmaIntegrable ht hp).tendsto_ae_of_isRelativeCondExp_of_antitone h𝔽 h0 hf hg)

end MeasureTheory.MemLp

namespace TauCeti.MartingaleOnCover

variable {ℱ : Filtration ℤ mΩ} {f : ℤ → Ω → E} {u : Ω → E}
  [SigmaFinite (μ.trim (iInf_le_of_le 0 (ℱ.le 0)))]

/-- A Banach-valued martingale on a cover converges almost everywhere backwards to the relative
tail expectation of a fixed level that is σ-integrable over the tail. -/
theorem ae_tendsto_atBot_of_isRelativeCondExp (hf : MartingaleOnCover f ℱ μ) {n : ℤ}
    (hσ : SigmaIntegrable (⨅ j, ℱ j) (f n) μ)
    (hu : IsRelativeCondExp (iInf_le_of_le 0 (ℱ.le 0)) μ (f n) u) :
    ∀ᵐ ω ∂μ, Tendsto (fun j ↦ f j ω) atBot (𝓝 (u ω)) := by
  obtain ⟨hanti, htail, _⟩ := ℱ.antitone_sub_natCast_iInf (μ := μ) n
  have hσ' : SigmaIntegrable (⨅ k : ℕ, ℱ (n - k)) (f n) μ := by
    simpa only [htail] using hσ
  have hlim := hσ'.tendsto_ae_of_isRelativeCondExp_of_antitone (𝔽 := fun k : ℕ ↦ ℱ (n - k))
    (f := fun k : ℕ ↦ f (n - k)) (g := u) hanti (ℱ.le (n - 0))
    (fun k ↦ hf.isRelativeCondExp (sub_le_self n (Int.natCast_nonneg k))) (by
      -- Transport the inclusion proof along the equality of the two tail σ-algebras.
      convert hu using 1)
  filter_upwards [hlim] with ω hω
  rwa [← TauCeti.map_sub_natCast_atTop_eq n, tendsto_map'_iff]

/-- A Banach-valued martingale on a cover whose fixed level lies in `Lᵖ` converges backwards in
`Lᵖ`, `1 ≤ p < ∞`, to that level's relative tail expectation, when the tail is σ-finite. -/
theorem tendsto_eLpNorm_atBot_of_isRelativeCondExp (hf : MartingaleOnCover f ℱ μ) {n : ℤ}
    {p : ℝ≥0∞} (hn : MemLp (f n) p μ) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hu : IsRelativeCondExp (iInf_le_of_le 0 (ℱ.le 0)) μ (f n) u) :
    Tendsto (fun j ↦ eLpNorm (f j - u) p μ) atBot (𝓝 0) := by
  obtain ⟨hanti, htail, _⟩ := ℱ.antitone_sub_natCast_iInf (μ := μ) n
  have hlim := hn.tendsto_eLpNorm_of_isRelativeCondExp_of_antitone (𝔽 := fun k : ℕ ↦ ℱ (n - k))
    (f := fun k : ℕ ↦ f (n - k)) (g := u) hanti (ℱ.le (n - 0)) hp hp_top
    (fun k ↦ hf.isRelativeCondExp (sub_le_self n (Int.natCast_nonneg k))) (by
      -- Transport the inclusion proof along the equality of the two tail σ-algebras.
      convert hu using 1)
  rwa [← TauCeti.map_sub_natCast_atTop_eq n, tendsto_map'_iff]

/-- On a σ-finite tail, a martingale on a cover with a level in `Lᵖ` has a backward limit in `Lᵖ`,
almost everywhere and in norm, which is the relative tail expectation of every level that is
σ-integrable over the tail. -/
theorem exists_tendsto_atBot_of_sigmaFinite (hf : MartingaleOnCover f ℱ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {n : ℤ} (hn : MemLp (f n) p μ) :
    ∃ u, MemLp u p μ ∧
      (∀ j, SigmaIntegrable (⨅ i, ℱ i) (f j) μ →
        IsRelativeCondExp (iInf_le_of_le 0 (ℱ.le 0)) μ (f j) u) ∧
      (∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (u ω))) ∧
      Tendsto (fun j ↦ eLpNorm (f j - u) p μ) atBot (𝓝 0) := by
  have hσ := hn.sigmaIntegrable (iInf_le_of_le 0 (ℱ.le 0)) hp
  obtain ⟨u, hu⟩ := hσ.exists_isRelativeCondExp (iInf_le_of_le 0 (ℱ.le 0))
  have hlim := hf.ae_tendsto_atBot_of_isRelativeCondExp hσ hu
  refine ⟨u, hu.memLp hp hn, fun j hj ↦ ?_, hlim,
    hf.tendsto_eLpNorm_atBot_of_isRelativeCondExp hn hp hp_top hu⟩
  -- The tail expectation of `f j` is the backward limit too, so it agrees with `u`.
  obtain ⟨v, hv⟩ := hj.exists_isRelativeCondExp (iInf_le_of_le 0 (ℱ.le 0))
  refine hv.congr_right ?_
  filter_upwards [hf.ae_tendsto_atBot_of_isRelativeCondExp hj hv, hlim] with ω h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

end TauCeti.MartingaleOnCover
