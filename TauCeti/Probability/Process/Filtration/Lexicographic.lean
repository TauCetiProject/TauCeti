/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.CondExp
public import Mathlib.Probability.Process.Filtration
import TauCeti.Probability.Independence.Sup

/-!
# Lexicographic revelation of independent experiments

An outer filtration is refined by running a finite window of an inner filtration at each
outer time. Earlier inner experiments are fully revealed before the next experiment starts.
The resulting filtration orders the pairs of outer and inner times lexicographically.

When the inner experiments and the outer information are independent, conditioning a
bilinear product of an outer observable and the active inner observable factors into their
separate conditional expectations. This calculation allows coordinate conditioning tests
to be combined on tensor products, with increasing conditioning σ-algebras.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*, J. Funct. Anal.
  263 (2012), 2409–2429, Theorem 3.5, equation (11).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 315–317.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Filtration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- At time `(N + 1) * i + j`, for `j ≤ N`, reveal outer level `ℱ i`, all inner
experiments before `i`, and level `j` of inner filtration `𝒢 i`. Each block has `N + 1`
levels, so the construction also includes blocks of length one. -/
def lexicographic (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → Filtration ℕ mΩ)
    (𝓛 : ℕ → MeasurableSpace Ω) (h𝓛 : ∀ i, 𝓛 i ≤ mΩ)
    (h𝒢 : ∀ i j, 𝒢 i j ≤ 𝓛 i) (N : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (k / (N + 1)) ⊔ (⨆ i < k / (N + 1), 𝓛 i) ⊔
    𝒢 (k / (N + 1)) (k % (N + 1))
  mono' k l hkl := by
    have hdiv := Nat.div_le_div_right hkl (c := N + 1)
    apply sup_le
    · exact le_sup_of_le_left (sup_le_sup (ℱ.mono hdiv)
        (biSup_mono fun i hi ↦ hi.trans_le hdiv))
    · rcases hdiv.lt_or_eq with hlt | heq
      · exact le_sup_of_le_left (le_sup_of_le_right
          (le_iSup₂_of_le _ hlt (h𝒢 _ _)))
      · rw [heq]
        apply le_sup_of_le_right
        apply (𝒢 _).mono
        have hk := Nat.mod_add_div k (N + 1)
        have hl := Nat.mod_add_div l (N + 1)
        rw [heq] at hk
        omega
  le' k := sup_le (sup_le (ℱ.le _) (iSup₂_le fun i _ ↦ h𝓛 i)) ((𝒢 _).le _)

variable {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → Filtration ℕ mΩ}
  {𝓛 : ℕ → MeasurableSpace Ω} {h𝓛 : ∀ i, 𝓛 i ≤ mΩ}
  {h𝒢 : ∀ i j, 𝒢 i j ≤ 𝓛 i} {N : ℕ}

/-- The level of the lexicographic filtration at an arbitrary natural time. -/
theorem lexicographic_apply (k : ℕ) :
    ℱ.lexicographic 𝒢 𝓛 h𝓛 h𝒢 N k =
      ℱ (k / (N + 1)) ⊔ (⨆ i < k / (N + 1), 𝓛 i) ⊔
        𝒢 (k / (N + 1)) (k % (N + 1)) := (rfl)

/-- At a time inside a block, the outer index and active inner index are the prescribed pair. -/
@[simp]
theorem lexicographic_block (i j : ℕ) (hj : j ≤ N) :
    ℱ.lexicographic 𝒢 𝓛 h𝓛 h𝒢 N ((N + 1) * i + j) =
      ℱ i ⊔ (⨆ k < i, 𝓛 k) ⊔ 𝒢 i j := by
  have hd : ((N + 1) * i + j) / (N + 1) = i := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hm : ((N + 1) * i + j) % (N + 1) = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [lexicographic_apply, hd, hm]

/-- The outer information at a block is contained in the lexicographic level. -/
theorem le_lexicographic_block (i j : ℕ) (hj : j ≤ N) :
    ℱ i ≤ ℱ.lexicographic 𝒢 𝓛 h𝓛 h𝒢 N ((N + 1) * i + j) := by
  rw [lexicographic_block i j hj]
  exact le_sup_of_le_left le_sup_left

/-- A lexicographic level is contained in a σ-algebra exactly when the outer level,
the earlier experiments and the active inner level are all contained in it. -/
theorem lexicographic_block_le_iff (i j : ℕ) (hj : j ≤ N) {m : MeasurableSpace Ω} :
    ℱ.lexicographic 𝒢 𝓛 h𝓛 h𝒢 N ((N + 1) * i + j) ≤ m ↔
      (ℱ i ≤ m ∧ ∀ k < i, 𝓛 k ≤ m) ∧ 𝒢 i j ≤ m := by
  rw [lexicographic_block i j hj, sup_le_iff, sup_le_iff, iSup₂_le_iff]

/-- Conditioning at the active inner experiment factors a bilinear product into the two
conditional expectations. Previously revealed independent experiments have no effect.
The outer observable is integrable; the inner observable is essentially bounded. -/
theorem condExp_lexicographic_bilin_ae_eq (ℱ : Filtration ℕ mΩ)
    (𝒢 : ℕ → Filtration ℕ mΩ) (𝓛 : ℕ → MeasurableSpace Ω)
    (h𝓛 : ∀ i, 𝓛 i ≤ mΩ) (h𝒢 : ∀ i j, 𝒢 i j ≤ 𝓛 i) (N : ℕ)
    {μ : Measure Ω} {ℬ : MeasurableSpace Ω} {i j : ℕ} (hℬ : ℬ ≤ mΩ)
    (hℱ : ℱ i ≤ ℬ) (hind : iIndep (fun o : Option ℕ ↦ o.elim ℬ 𝓛) μ)
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (B : E →L[ℝ] F →L[ℝ] G) (hj : j ≤ N)
    {f : Ω → E} {g : Ω → F} (hf : AEStronglyMeasurable[ℬ] f μ) (hfi : Integrable f μ)
    (hg : AEStronglyMeasurable[𝓛 i] g μ) (hgb : MemLp g ∞ μ) :
    μ[fun ω ↦ B (f ω) (g ω) |
      ℱ.lexicographic 𝒢 𝓛 h𝓛 h𝒢 N ((N + 1) * i + j)] =ᵐ[μ]
        fun ω ↦ B (μ[f | ℱ i] ω) (μ[g | 𝒢 i j] ω) := by
  have := hind.isProbabilityMeasure
  rw [lexicographic_block i j hj]
  have hprod := (hind.indep_sup_iSup_lt_elim_some hℬ h𝓛 i).condExp_bilin_sup_eq
    (sup_le_sup_right hℱ _) (h𝒢 i j)
    (sup_le hℬ (iSup₂_le fun k _ ↦ h𝓛 k)) (h𝓛 i) B
    (hf.mono le_sup_left) hfi hg hgb
  have hforget := (hind.indep_elim_none_iSup_lt hℬ h𝓛 i).condExp_sup_eq
    hℱ hℬ (iSup₂_le fun k _ ↦ h𝓛 k) hf
  filter_upwards [hprod, hforget] with ω hp hfω
  rw [hp, hfω]

end MeasureTheory.Filtration
