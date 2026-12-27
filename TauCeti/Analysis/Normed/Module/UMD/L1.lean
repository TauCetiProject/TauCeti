/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.NonUMD
public import TauCeti.MeasureTheory.Function.Lp.DisjointIndicator

/-!
# Infinite-dimensional L¹ spaces fail UMD

Every infinite-dimensional real or complex scalar L¹ space has infinite UMD cube
constant at every exponent from one through infinity. No assumption on the measure
is needed. In particular, arbitrarily large finite families of disjoint measurable
sets of finite positive mass obstruct UMD.

The disjoint-indicator embedding realizes scalar ℓ¹ inside any infinite-dimensional
scalar L¹ space. Its infinite cube constant therefore transfers without loss.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, Theorem 4.2.19 and Remark 4.2.4.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.UMD

variable {𝕜 α : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}
  {p : ℝ≥0∞}

/-- Every infinite-dimensional scalar L¹ space fails the finite UMD cube test,
over real or complex scalars, for every exponent at least one. -/
theorem beta_bochner_one_eq_top_of_not_finiteDimensional (hp : 1 ≤ p)
    (h : ¬ FiniteDimensional 𝕜 (Lp 𝕜 1 μ)) :
    beta 𝕜 (Lp 𝕜 1 μ) p = ∞ := by
  obtain ⟨T⟩ := exists_linearIsometry_lp_Lp_of_not_finiteDimensional
    (𝕜 := 𝕜) (μ := μ) (E := 𝕜) (ι := ℕ) (by simp : (1 : ℝ≥0∞) ≠ ∞) h
  exact top_unique ((beta_lp_one_eq_top (𝕜 := 𝕜) (ι := ℕ) hp).symm.trans_le
    (T.beta_le p))

/-- Arbitrarily large finite families of disjoint measurable sets of finite positive
mass force the scalar L¹ space to have infinite UMD constant. The families need not
be compatible as their sizes increase, and the measure need not be σ-finite. -/
theorem beta_bochner_one_eq_top_of_disjoint_sets (hp : 1 ≤ p)
    (h : ∀ n : ℕ, ∃ s : Fin n → Set α,
      (∀ i, MeasurableSet (s i)) ∧ (∀ i, μ (s i) ≠ 0) ∧
        (∀ i, μ (s i) ≠ ∞) ∧ Pairwise (Function.onFun Disjoint s)) :
    beta 𝕜 (Lp 𝕜 1 μ) p = ∞ := by
  apply beta_bochner_one_eq_top_of_not_finiteDimensional hp
  intro hfin
  let := hfin
  obtain ⟨s, hs, hs₀, hstop, hd⟩ := h (Module.finrank 𝕜 (Lp 𝕜 1 μ) + 1)
  have hlin := linearIndependent_indicatorConstLp (𝕜 := 𝕜) (p := 1)
    hs hstop hs₀ hd (one_ne_zero (α := 𝕜))
  have hcard := hlin.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

end TauCeti.UMD
