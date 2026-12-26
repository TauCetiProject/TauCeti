/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Fast subsequences for doubly indexed families

Let `Q j n m` be functions whose tails `{x | e j ≤ Q j n m x}` have measure tending to `0` as
`n, m → ∞`, for each `j`. By the Borel--Cantelli lemma there is a strictly increasing `φ` such
that, for almost every `x`, `Q j (φ (j + 1)) (φ j) x < e j` for all large `j`. A typical `Q j n m`
measures the size of `V n - V m` for a sequence `V` which is Cauchy in some topology of convergence
in measure, seen up to a horizon depending on `j`; the subsequence `V (φ j)` then has consecutive
differences which are almost everywhere eventually below any prescribed positive thresholds.

The results hold for countably many families `Q k` at once, with a single `φ`. Choose
`φ j` so large that, for each of the first `j + 1` families, the exceptional set at rank `j` has
measure at most `2⁻ʲ`: every family is then controlled for all large `j`. No measurability of the
functions and no finiteness of the measure are needed, so the results are stated for outer
measures.

## Main statements

* `TauCeti.MeasureTheory.exists_strictMono_ae_forall_eventually_notMem`: the statement for
  countably many families of sets.
* `TauCeti.MeasureTheory.exists_strictMono_ae_forall_eventually_lt`: thresholds for countably many
  families of functions.
* `TauCeti.MeasureTheory.exists_strictMono_ae_eventually_lt`: thresholds for one family.
* `TauCeti.MeasureTheory.exists_strictMono_ae_forall_tsum_ne_top`: if the functions are almost
  everywhere finite and tend to `0` in measure, the series
  `∑ⱼ Q k j (φ (j + 1)) (φ j)` converge almost everywhere, for every `k`.

## Provenance

The statement for one family of functions is adapted from
`BrownianMotion/SemimartingaleIntegral/Closedness.lean` in
<https://github.com/RemyDegenne/brownian-motion> at commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5` (Copyright (c) 2026 Rémy Degenne, Apache 2.0),
where it is used for the closedness of spaces of stochastic integrals.

## References

* J. Mémin, *Espaces de semi martingales et changement de probabilité*, Z. Wahrsch. Verw. Gebiete
  52, 1980.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

variable {α κ F : Type*} [FunLike F (Set α) ℝ≥0∞] [OuterMeasureClass F α] {μ : F}

/-- **Extraction of a fast subsequence**, for countably many families of sets. If for all `k` and
`j` the outer measure of `A k j n m` tends to `0` as `n, m → ∞`, then there is one strictly
increasing `φ` such that almost every point is, for every `k`, outside `A k j (φ (j + 1)) (φ j)`
for all large `j`. -/
theorem exists_strictMono_ae_forall_eventually_notMem [Countable κ]
    {A : κ → ℕ → ℕ → ℕ → Set α}
    (hA : ∀ k j, Tendsto (fun p : ℕ × ℕ ↦ μ (A k j p.1 p.2)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, ∀ k, ∀ᶠ j in atTop, x ∉ A k j (φ (j + 1)) (φ j) := by
  obtain ⟨c, hc⟩ := exists_injective_nat κ
  -- At rank `j`, control the finitely many families `k` with `c k ≤ j`.
  have hN (j : ℕ) : ∃ N, ∀ i ≥ N, ∀ n m, i ≤ n → i ≤ m →
      ∀ k ∈ c ⁻¹' Iic j, μ (A k j n m) ≤ 2⁻¹ ^ j := by
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 <|
      (eventually_all_finite ((finite_Iic j).preimage hc.injOn)).2 fun k _ ↦
        (hA k j).eventually (ge_mem_nhds (ENNReal.pow_pos (a := 2⁻¹) (by simp) j))
    exact ⟨N, fun i hi n m hn hm ↦ hN n m (hi.trans hn) (hi.trans hm)⟩
  obtain ⟨φ, hφ, hφN⟩ := extraction_forall_of_eventually' hN
  refine ⟨φ, hφ, ae_all_iff.2 fun k ↦ ?_⟩
  refine ae_eventually_notMem_of_eventually_measure_le (b := fun j ↦ 2⁻¹ ^ j) (by simp) ?_
  filter_upwards [eventually_ge_atTop (c k)] with j hj
  exact hφN j _ _ (hφ.monotone j.le_succ) le_rfl k hj

/-- **Extraction of a fast subsequence**, for countably many families of functions and prescribed
thresholds. If for all `k` and `j` the outer measure of `{x | e k j ≤ Q k j n m x}` tends to `0` as
`n, m → ∞`, then there is one strictly increasing `φ` such that for almost every `x` and every `k`,
`Q k j (φ (j + 1)) (φ j) x < e k j` for all large `j`. -/
theorem exists_strictMono_ae_forall_eventually_lt [Countable κ] {β : Type*} [LinearOrder β]
    {Q : κ → ℕ → ℕ → ℕ → α → β} {e : κ → ℕ → β}
    (hQ : ∀ k j, Tendsto (fun p : ℕ × ℕ ↦ μ {x | e k j ≤ Q k j p.1 p.2 x}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, ∀ k, ∀ᶠ j in atTop, Q k j (φ (j + 1)) (φ j) x < e k j := by
  simpa only [mem_ofPred_eq, not_le] using exists_strictMono_ae_forall_eventually_notMem
    (A := fun k j n m ↦ {x | e k j ≤ Q k j n m x}) hQ

/-- **Extraction of a fast subsequence.** If for every `j` the outer measure of
`{x | e j ≤ Q j n m x}` tends to `0` as `n, m → ∞`, then there is a strictly increasing `φ` such
that for almost every `x`, `Q j (φ (j + 1)) (φ j) x < e j` for all large `j`. The thresholds `e j`
are arbitrary; in particular they need not be summable. -/
theorem exists_strictMono_ae_eventually_lt {β : Type*} [LinearOrder β]
    {Q : ℕ → ℕ → ℕ → α → β} {e : ℕ → β}
    (hQ : ∀ j, Tendsto (fun p : ℕ × ℕ ↦ μ {x | e j ≤ Q j p.1 p.2 x}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, ∀ᶠ j in atTop, Q j (φ (j + 1)) (φ j) x < e j := by
  simpa using exists_strictMono_ae_forall_eventually_lt (κ := Unit) fun _ ↦ hQ

/-- **A subsequence with summable increments**, for countably many families of functions. If the
functions `Q k j n m` are almost everywhere finite and tend to `0` in measure as `n, m → ∞`, for
all `k` and `j`, then there is one strictly increasing `φ` such that for almost every `x` the series
`∑ⱼ Q k j (φ (j + 1)) (φ j) x` converges for every `k`. -/
theorem exists_strictMono_ae_forall_tsum_ne_top [Countable κ]
    {Q : κ → ℕ → ℕ → ℕ → α → ℝ≥0∞} (hfin : ∀ k j n m, ∀ᵐ x ∂μ, Q k j n m x ≠ ∞)
    (hQ : ∀ k j, ∀ ε : ℝ≥0∞, ε ≠ 0 →
      Tendsto (fun p : ℕ × ℕ ↦ μ {x | ε ≤ Q k j p.1 p.2 x}) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, ∀ k, ∑' j, Q k j (φ (j + 1)) (φ j) x ≠ ∞ := by
  obtain ⟨φ, hφ, hlt⟩ := exists_strictMono_ae_forall_eventually_lt (e := fun _ j ↦ 2⁻¹ ^ j)
    fun k j ↦ hQ k j _ (ENNReal.pow_pos (by simp) j).ne'
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hlt, ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ hfin k j (φ (j + 1)) (φ j)]
    with x hx hx_fin k
  exact (EventuallyLE.ennreal_tsum_lt_top (b := fun j ↦ 2⁻¹ ^ j)
    (Nat.cofinite_eq_atTop ▸ (hx k).mono fun _ hj ↦ hj.le) (hx_fin k) (by simp)).ne

end TauCeti.MeasureTheory
