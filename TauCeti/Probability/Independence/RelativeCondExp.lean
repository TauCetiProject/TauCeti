/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.Probability.Independence.Integration

/-!
# Adjoining independent information to a relative conditional expectation

Let `m₁` and `m₂` be sub-σ-algebras of the ambient σ-algebra that are independent under `μ`, and
let `m ≤ m₁`. If `f` is known to `m₁` and σ-integrable with respect to `m`, then a relative
conditional expectation (`TauCeti.IsRelativeCondExp`) of `f` with respect to `m` is also one with
respect to `m ⊔ m₂`. This is the analogue, for functions that are only integrable on the pieces of
a countable `m`-measurable cover, of `ProbabilityTheory.Indep.condExp_sup_eq`. On each piece it
follows from the comparison of set integrals
`ProbabilityTheory.Indep.setIntegral_eq_of_measurableSet_sup`.

## Main declarations

* `TauCeti.IsRelativeCondExp.sup_of_indep`: adjoining independent information does not change a
  relative conditional expectation.

## References

* D. Williams, *Probability with Martingales*, Cambridge University Press, 1991, §9.7(k)
  (dropping an independent σ-algebra from the conditioning).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Chapter 2 (conditional expectations of Banach-valued functions).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.IsRelativeCondExp

variable {Ω E : Type*} {m m₁ m₂ mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Adjoining independent information to a relative conditional expectation.** Let `m₁` and
`m₂` be sub-σ-algebras of the ambient σ-algebra that are independent under `μ`, and let
`m ≤ m₁`. Let `f` be σ-integrable with respect to `m` and almost everywhere strongly
`m₁`-measurable, with relative conditional expectation `g` with respect to `m`. Then `g` is also a
relative conditional expectation of `f` with respect to `m ⊔ m₂`. One may take `m₁ = σ(f₀) ⊔ m`
for a strongly measurable representative `f₀` of `f`. -/
theorem sup_of_indep {hm : m ≤ mΩ} {f g : Ω → E}
    (h : IsRelativeCondExp hm μ f g) (hf : SigmaIntegrable m f μ) (hind : Indep m₁ m₂ μ)
    (hm₁ : m ≤ m₁) (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (hfm : AEStronglyMeasurable[m₁] f μ) :
    IsRelativeCondExp (sup_le hm h₂) μ f g := by
  obtain ⟨A, hA, hAd, hAU, hfgA⟩ :=
    hf.exists_pairwise_disjoint_integrableOn h.sigmaIntegrable
  have hAΩ (n : ℕ) : MeasurableSet (A n) := hm _ (hA n)
  have hgm : AEStronglyMeasurable[m₁] g μ := h.aestronglyMeasurable.mono hm₁
  refine ⟨?_, fun s hs hfs hgs ↦ ?_⟩
  · by_cases hμ : μ Set.univ = ∞
    · -- Under a measure of infinite total mass, `g` vanishes on every piece `A n`.
      have hg0 (n : ℕ) : (A n).indicator g =ᵐ[μ] 0 :=
        hind.ae_eq_zero_of_measure_univ_eq_top hμ ((hfgA n).2.integrable_indicator (hAΩ n))
          (hgm.indicator' (hm₁ _ (hA n)))
      refine ⟨0, finStronglyMeasurable_zero, ?_⟩
      filter_upwards [ae_all_iff.2 hg0] with x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hAU ▸ Set.mem_univ x)
      simpa only [Set.indicator_of_mem hn] using hx n
    · have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.2 hμ⟩
      obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
      exact ⟨g₀, (hg₀.stronglyMeasurable.mono (le_sup_left : m ≤ m ⊔ m₂)).finStronglyMeasurable _,
        hgg₀⟩
  -- On each piece `A n`, the restrictions of `f` and `g` are integrable, known to `m₁`, and have
  -- the same integrals over the events of `m`; so they have the same integral over `s`.
  have hpiece (n : ℕ) : ∫ x in s ∩ A n, g x ∂μ = ∫ x in s ∩ A n, f x ∂μ := by
    rw [← setIntegral_indicator (hAΩ n), ← setIntegral_indicator (hAΩ n)]
    refine hind.setIntegral_eq_of_measurableSet_sup hm₁ h₁ h₂
      ((hfgA n).2.integrable_indicator (hAΩ n)) ((hfgA n).1.integrable_indicator (hAΩ n))
      (hgm.indicator' (hm₁ _ (hA n))) (hfm.indicator' (hm₁ _ (hA n))) (fun t ht ↦ ?_) hs
    rw [setIntegral_indicator (hAΩ n), setIntegral_indicator (hAΩ n)]
    exact h.setIntegral_eq (ht.inter (hA n)) ((hfgA n).1.mono_set Set.inter_subset_right)
      ((hfgA n).2.mono_set Set.inter_subset_right)
  have hsU : s = ⋃ n, s ∩ A n := by rw [← Set.inter_iUnion, hAU, Set.inter_univ]
  have hmeas (n : ℕ) : MeasurableSet (s ∩ A n) := sup_le hm h₂ s hs |>.inter (hAΩ n)
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ s ∩ A n) :=
    pairwise_disjoint_mono hAd fun _ ↦ Set.inter_subset_right
  rw [hsU, integral_iUnion hmeas hdisj (hsU ▸ hgs), integral_iUnion hmeas hdisj (hsU ▸ hfs)]
  exact tsum_congr hpiece

end TauCeti.IsRelativeCondExp
