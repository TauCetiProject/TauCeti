/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.NonUMD
public import TauCeti.MeasureTheory.Function.Lp.DisjointIndicator
import TauCeti.Analysis.Normed.Module.UMD.Bochner

/-!
# Infinite-dimensional L¹ spaces fail UMD

Every infinite-dimensional real or complex scalar L¹ space has infinite UMD cube
constant at every exponent from one through infinity. No assumption on the measure
is needed. In particular, arbitrarily large finite families of disjoint measurable
sets of finite positive mass obstruct UMD.

The disjoint-indicator embedding realizes scalar ℓ¹ inside any infinite-dimensional
scalar L¹ space. Its infinite cube constant therefore transfers without loss.

A cube bound at exponent one on a space with a vector of nonzero norm would pass to the
scalar field and then to scalar L¹ spaces. So no such space has a finite cube constant at
exponent one (`beta_one_eq_top`), nor, by duality, at exponent infinity
(`beta_top_eq_top`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, Theorem 4.2.19 and Remark 4.2.4.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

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

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every space with a vector of nonzero norm has infinite UMD cube constant at exponent one. -/
@[simp] theorem beta_one_eq_top [NontrivialTopology E] : beta 𝕜 E 1 = ∞ := by
  by_contra hfin
  obtain ⟨C, hC⟩ := beta_ne_top_iff.mp hfin
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  -- A bound passes to a scalar line, and from there to a scalar `L¹` space.
  have hL : CubeBound 𝕜 (Lp 𝕜 1 (Measure.count : Measure ℕ)) 1 C :=
    (hC.of_linearIsometry (LinearIsometry.toSpanSingleton 𝕜 E he)).bochner ENNReal.one_ne_top
  refine beta_ne_top_iff.mpr ⟨C, hL⟩ (beta_bochner_one_eq_top_of_disjoint_sets le_rfl fun n ↦
    ⟨fun i ↦ {(i : ℕ)}, fun i ↦ .of_discrete, fun i ↦ by simp, fun i ↦ by simp, fun i j hij ↦ ?_⟩)
  simpa [Function.onFun, Fin.val_inj] using hij

/-- Every space with a vector of nonzero norm has infinite UMD cube constant at exponent
infinity. -/
@[simp] theorem beta_top_eq_top [NontrivialTopology E] : beta 𝕜 E ∞ = ∞ := by
  have : Nontrivial (StrongDual 𝕜 𝕜) := ⟨1, 0, one_ne_zero⟩
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨e, he⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  refine top_unique (le_trans ?_ ((LinearIsometry.toSpanSingleton 𝕜 E he).beta_le ∞))
  rw [← beta_dual (q := 1), beta_one_eq_top]

/-- A finite cube bound at an exponent from one through infinity, on a space with a vector of
nonzero norm, forces the exponent to lie strictly between one and infinity. -/
theorem CubeBound.one_lt_and_lt_top [NontrivialTopology E] {C : ℝ≥0} (h : CubeBound 𝕜 E p C)
    (hp : 1 ≤ p) : 1 < p ∧ p < ∞ := by
  have hfin := beta_ne_top_iff.mpr ⟨C, h⟩
  refine ⟨hp.lt_of_ne' fun h1 ↦ hfin ?_, lt_top_iff_ne_top.2 fun h1 ↦ hfin ?_⟩ <;> simp [h1]

end TauCeti.UMD
