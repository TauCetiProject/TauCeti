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
outer time. From its first level onward, each block includes the full information of all
earlier inner experiments. The resulting filtration orders the pairs of outer and inner
times lexicographically.

When the inner experiments and the outer information are independent, conditioning a
bilinear product of an outer observable and the active inner observable factors into their
separate conditional expectations. This calculation allows coordinate conditioning tests
to be combined on tensor products, with increasing conditioning σ-algebras.

This construction follows `MeasureTheory.Filtration.interleave` and its conditioning
identity `MeasureTheory.Filtration.condExp_interleave_sub_ae_eq`, generalizing the revelation
of one complete experiment at each step to finite inner windows with partially conditioned
active observables.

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
    (N : ℕ) (h𝒢 : ∀ i, 𝒢 i N ≤ 𝓛 i) : Filtration ℕ mΩ where
  seq k := ℱ (k / (N + 1)) ⊔ (⨆ i < k / (N + 1), 𝓛 i) ⊔
    𝒢 (k / (N + 1)) (k % (N + 1))
  mono' k l hkl := by
    have hdiv := Nat.div_le_div_right hkl (c := N + 1)
    apply sup_le
    · exact le_sup_of_le_left (sup_le_sup (ℱ.mono hdiv)
        (biSup_mono fun i hi ↦ hi.trans_le hdiv))
    · rcases hdiv.lt_or_eq with hlt | heq
      · exact le_sup_of_le_left (le_sup_of_le_right
          (le_iSup₂_of_le _ hlt
            (((𝒢 _).mono (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos N)))).trans (h𝒢 _))))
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
  {N : ℕ} {h𝒢 : ∀ i, 𝒢 i N ≤ 𝓛 i}

/-- The level of the lexicographic filtration at an arbitrary natural time. -/
@[simp low]
theorem lexicographic_apply (k : ℕ) :
    ℱ.lexicographic 𝒢 𝓛 h𝓛 N h𝒢 k =
      ℱ (k / (N + 1)) ⊔ (⨆ i < k / (N + 1), 𝓛 i) ⊔
        𝒢 (k / (N + 1)) (k % (N + 1)) := (rfl)

/-- At a time inside a block, the outer index and active inner index are the prescribed pair. -/
@[simp]
theorem lexicographic_block (i j : ℕ) (hj : j ≤ N) :
    ℱ.lexicographic 𝒢 𝓛 h𝓛 N h𝒢 ((N + 1) * i + j) =
      ℱ i ⊔ (⨆ k < i, 𝓛 k) ⊔ 𝒢 i j := by
  obtain ⟨hd, hm⟩ := (Nat.div_mod_unique (Nat.succ_pos N)).mpr
    ⟨Nat.add_comm j ((N + 1) * i), Nat.lt_succ_of_le hj⟩
  rw [lexicographic_apply, hd, hm]

/-- The outer information at a block is contained in the lexicographic level. -/
theorem le_lexicographic_block (i j : ℕ) (hj : j ≤ N) :
    ℱ i ≤ ℱ.lexicographic 𝒢 𝓛 h𝓛 N h𝒢 ((N + 1) * i + j) := by
  rw [lexicographic_block i j hj]
  exact le_sup_of_le_left le_sup_left

/-- The active inner level is contained in the lexicographic level. -/
theorem inner_le_lexicographic_block (i j : ℕ) (hj : j ≤ N) :
    𝒢 i j ≤ ℱ.lexicographic 𝒢 𝓛 h𝓛 N h𝒢 ((N + 1) * i + j) := by
  rw [lexicographic_block i j hj]
  exact le_sup_right

/-- Every earlier inner experiment is contained in each level of the current block. -/
theorem le_lexicographic_block_of_lt {k i j : ℕ} (hk : k < i) (hj : j ≤ N) :
    𝓛 k ≤ ℱ.lexicographic 𝒢 𝓛 h𝓛 N h𝒢 ((N + 1) * i + j) := by
  rw [lexicographic_block i j hj]
  exact le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le k hk le_rfl))

/-- A lexicographic level is contained in a σ-algebra exactly when the outer level,
the earlier experiments and the active inner level are all contained in it. -/
theorem lexicographic_block_le_iff (i j : ℕ) (hj : j ≤ N) {m : MeasurableSpace Ω} :
    ℱ.lexicographic 𝒢 𝓛 h𝓛 N h𝒢 ((N + 1) * i + j) ≤ m ↔
      (ℱ i ≤ m ∧ ∀ k < i, 𝓛 k ≤ m) ∧ 𝒢 i j ≤ m := by
  rw [lexicographic_block i j hj, sup_le_iff, sup_le_iff, iSup₂_le_iff]

/-- Conditioning at the active inner experiment factors a bilinear product into the two
conditional expectations. Previously revealed independent experiments have no effect.
Both observables are integrable. -/
theorem condExp_lexicographic_bilin_ae_eq (ℱ : Filtration ℕ mΩ)
    (𝒢 : ℕ → Filtration ℕ mΩ) (𝓛 : ℕ → MeasurableSpace Ω)
    (h𝓛 : ∀ i, 𝓛 i ≤ mΩ) (N : ℕ) (h𝒢 : ∀ i, 𝒢 i N ≤ 𝓛 i)
    {μ : Measure Ω} {ℬ : MeasurableSpace Ω} {i j : ℕ} (hℬ : ℬ ≤ mΩ)
    (hℱ : ℱ i ≤ ℬ) (hind : iIndep (fun o : Option ℕ ↦ o.elim ℬ 𝓛) μ)
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (B : E →L[ℝ] F →L[ℝ] G) (hj : j ≤ N)
    {f : Ω → E} {g : Ω → F} (hf : AEStronglyMeasurable[ℬ] f μ) (hfi : Integrable f μ)
    (hg : AEStronglyMeasurable[𝓛 i] g μ) (hgi : Integrable g μ) :
    μ[fun ω ↦ B (f ω) (g ω) |
      ℱ.lexicographic 𝒢 𝓛 h𝓛 N h𝒢 ((N + 1) * i + j)] =ᵐ[μ]
        fun ω ↦ B (μ[f | ℱ i] ω) (μ[g | 𝒢 i j] ω) := by
  have := hind.isProbabilityMeasure
  rw [lexicographic_block i j hj]
  have hprod := (hind.indep_sup_iSup_lt_elim_some hℬ h𝓛 i).condExp_bilin_sup_eq
    (sup_le_sup_right hℱ _) (((𝒢 i).mono hj).trans (h𝒢 i))
    (sup_le hℬ (iSup₂_le fun k _ ↦ h𝓛 k)) (h𝓛 i) B
    (hf.mono le_sup_left) hfi hg (fun _ ↦ hgi)
  have hforget := (hind.indep_elim_none_iSup_lt hℬ h𝓛 i).condExp_sup_eq
    hℱ hℬ (iSup₂_le fun k _ ↦ h𝓛 k) hf
  filter_upwards [hprod, hforget] with ω hp hfω
  rw [hp, hfω]

end MeasureTheory.Filtration
