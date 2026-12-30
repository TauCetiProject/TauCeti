/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Dynamics.BirkhoffSum.BowenProperty
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Expansive.EntropyExpansive
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Dynamics.Entropy.Pressure.LowerBound
import TauCeti.Dynamics.TopologicalEntropy.NetCover
import TauCeti.Dynamics.TopologicalEntropy.OrbitTracking

/-!
# Pressure of entropy-expansive maps at a single scale

Let `T` be a continuous map of a compact pseudometric space which is entropy-expansive at a
positive scale `ε₀`, and let `φ` be a continuous potential with the Bowen property. At every
sufficiently small scale `ε > 0`, the topological pressure of `φ` is attained by the growth rate of
the pressure sums at the closed entourage `{p | dist p.1 p.2 ≤ ε}`
(`TauCeti.IsEntropyExpansive.exists_forall_topologicalPressure_eq_netPressureEntourage`).

Consequently, on a nonempty space the pressure sums satisfy the exponential lower bound
`exp (n * P) ≤ C * Z_n(ε)` at every sufficiently small scale
(`TauCeti.IsEntropyExpansive.exists_le_pressureNetSum`). This generalizes
`TauCeti.IsExpansive.exists_le_pressureNetSum` from expansive homeomorphisms to entropy-expansive
maps, and in particular applies to the time-one map of an expansive flow equipped with its
dynamical distance.

## References

* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803, Section 4.
-/

public section

open Dynamics ExpGrowth Set
open scoped ENNReal Uniformity

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {T : X → X}

omit [CompactSpace X] in
private theorem sum_filter_le_mul_exp_pow [DecidableEq X] (φ : C(X, ℝ)) {ε r K_B : ℝ} {b : EReal}
    {C n : ℕ}
    (hB : ∀ (n : ℕ) ⦃x y : X⦄, (∀ k < n, dist (T^[k] x) (T^[k] y) ≤ 2 * ε) →
      |birkhoffSum T φ n x - birkhoffSum T φ n y| ≤ K_B)
    {s : Finset X}
    (hs : IsDynNetIn T univ {p | dist p.1 p.2 ≤ r} n s)
    {c : X → X} (x : X)
    (hcdist : ∀ w, ∀ k < n, dist (T^[k] (c w)) (T^[k] w) ≤ 2 * ε)
    (hcov : (coverMincard T {w | ∀ k < n, dist (T^[k] x) (T^[k] w) ≤ 2 * ε}
      {p | dist p.1 p.2 < r} n : ℝ≥0∞) ≤ C * EReal.exp b ^ n) :
    ∑ w ∈ s with c w = x, ENNReal.ofReal (Real.exp (birkhoffSum T φ n w)) ≤
      (C * ENNReal.ofReal (Real.exp K_B)) * EReal.exp b ^ n *
        ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) := by
  classical
  set A := {w ∈ s | c w = x}
  have hAnet : IsDynNetIn T {w | ∀ k < n, dist (T^[k] x) (T^[k] w) ≤ 2 * ε}
      {p | dist p.1 p.2 < r} n A :=
    ⟨fun w hw ↦ (Finset.mem_filter.1 hw).2 ▸ hcdist w,
      (hs.2.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))).mono
        fun _ ↦ SetRel.ball_mono (fun _ hp ↦
          SetRel.mem_inv.2 (dynEntourage_monotone T n
            (show {p : X × X | dist p.1 p.2 < r} ⊆ {p | dist p.1 p.2 ≤ r} from
              fun _ h ↦ le_of_lt (by simpa using h))
            (SetRel.mem_inv.1 hp))) _⟩
  have hAcard : (A.card : ℝ≥0∞) ≤ C * EReal.exp b ^ n :=
    (by simpa using ENat.toENNReal_le.2 (hAnet.card_le_netMaxcard.trans
      (netMaxcard_le_coverMincard T _ n)) : (A.card : ℝ≥0∞) ≤ _).trans hcov
  calc ∑ w ∈ A, ENNReal.ofReal (Real.exp (birkhoffSum T φ n w))
      ≤ ∑ _w ∈ A, ENNReal.ofReal (Real.exp K_B) *
          ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) := Finset.sum_le_sum fun w hw ↦ by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hdist := (Finset.mem_filter.1 hw).2 ▸ hcdist w
        linarith [le_of_abs_le (hB n fun k hk ↦ dist_comm (T^[k] x) _ ▸ hdist k hk)]
    _ = (A.card : ℝ≥0∞) * (ENNReal.ofReal (Real.exp K_B) *
          ENNReal.ofReal (Real.exp (birkhoffSum T φ n x))) := by simp
    _ ≤ _ := by
        calc _ ≤ (C * EReal.exp b ^ n) * (ENNReal.ofReal (Real.exp K_B) *
                ENNReal.ofReal (Real.exp (birkhoffSum T φ n x))) := by gcongr
          _ = _ := by ring

/-- Bound the pressure sum at scale `r` by the pressure sum at scale `ε` times a covering bound for
balls of radius `2 * ε` when `φ` has distortion at most `K_B` on `2 * ε`-close orbit segments. -/
private theorem pressureNetSum_le_mul_exp_pow (hT : Continuous T) (φ : C(X, ℝ))
    {ε r K_B : ℝ} {b : EReal} {C : ℕ} (hε : 0 < ε)
    (hB : ∀ (n : ℕ) ⦃x y : X⦄, (∀ k < n, dist (T^[k] x) (T^[k] y) ≤ 2 * ε) →
      |birkhoffSum T φ n x - birkhoffSum T φ n y| ≤ K_B)
    (hcov : ∀ n x, (coverMincard T {w | ∀ k < n, dist (T^[k] x) (T^[k] w) ≤ 2 * ε}
      {p | dist p.1 p.2 < r} n : ℝ≥0∞) ≤ C * EReal.exp b ^ n)
    (n : ℕ) :
    pressureNetSum T φ {p | dist p.1 p.2 ≤ r} n ≤
      (C * ENNReal.ofReal (Real.exp K_B)) * EReal.exp b ^ n *
        pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n := by
  classical
  set U : SetRel X X := {p | dist p.1 p.2 ≤ ε}
  have : U.IsRefl := ⟨fun _ ↦ by simpa [U] using hε.le⟩
  have : U.IsSymm := ⟨fun _ _ h ↦ by simpa [U, dist_comm] using h⟩
  have hfin : netMaxcard T univ U n < ⊤ := (netMaxcard_le_coverMincard T univ n).trans_lt
    (coverMincard_finite_of_isCompact_uniformContinuous isCompact_univ
      (CompactSpace.uniformContinuous_of_continuous hT)
      (Metric.uniformity_basis_dist_le.mem_of_mem hε) n)
  obtain ⟨t, htnet, htcard⟩ := (netMaxcard_finite_iff T univ U n).1 hfin
  have htcov := htnet.isDynCoverOf_comp htcard
  refine pressureNetSum_le_iff.2 fun s hs ↦ ?_
  have hmem (w : X) : ∃ x ∈ t, ∀ k < n, dist (T^[k] x) (T^[k] w) ≤ 2 * ε := by
    obtain ⟨x, hx, hwx⟩ := htcov (mem_univ w)
    refine ⟨x, hx, fun k hk ↦ ?_⟩
    obtain ⟨z, hwz, hzx⟩ := mem_dynEntourage.1 hwx k hk
    simp only [U, mem_ofPred_eq] at hwz hzx
    linarith [dist_triangle_left (T^[k] x) (T^[k] w) z, dist_comm (T^[k] w) z]
  choose c hc hcdist using hmem
  calc ∑ w ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum T φ n w))
      = ∑ x ∈ t, ∑ w ∈ s with c w = x, ENNReal.ofReal (Real.exp (birkhoffSum T φ n w)) := by
        rw [Finset.sum_fiberwise_of_maps_to fun w _ ↦ hc w]
    _ ≤ ∑ x ∈ t, (C * ENNReal.ofReal (Real.exp K_B)) * EReal.exp b ^ n *
          ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) :=
        Finset.sum_le_sum fun x _ ↦ sum_filter_le_mul_exp_pow φ hB hs x hcdist (hcov n x)
    _ = (C * ENNReal.ofReal (Real.exp K_B)) * EReal.exp b ^ n *
          ∑ x ∈ t, ENNReal.ofReal (Real.exp (birkhoffSum T φ n x)) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_right htnet.sum_le_pressureNetSum _

private theorem ereal_le_of_forall_pos_le_add {a b : EReal} (ha : a ≠ ⊥)
    (h : ∀ c : ℝ, 0 < c → b ≤ a + (c : EReal)) : b ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | htop
  · simp
  rw [← EReal.coe_toReal htop ha] at h ⊢
  rcases eq_or_ne b ⊥ with rfl | hb
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb'
  · have := h 1 one_pos
    rw [← EReal.coe_add, top_le_iff] at this
    exact (EReal.coe_ne_top _ this).elim
  rw [← EReal.coe_toReal hb' hb] at h ⊢
  refine EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun c hc ↦ ?_)
  have := h c hc; rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at this

private theorem netPressureEntourage_dist_le_ne_bot [Nonempty X] (φ : C(X, ℝ)) {ε : ℝ} :
    netPressureEntourage T φ {p | dist p.1 p.2 ≤ ε} ≠ ⊥ := by
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-‖φ‖)) ?_
  rw [netPressureEntourage_def, ← expGrowthSup_exp (a := ((-‖φ‖ : ℝ) : EReal))]
  refine expGrowthSup_monotone fun n ↦ ?_
  rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
  let x₀ : X := Classical.arbitrary X
  have hnet : IsDynNetIn T univ {p | dist p.1 p.2 ≤ ε} n ({x₀} : Finset X) :=
    ⟨subset_univ _, by simp⟩
  refine le_trans ?_ hnet.sum_le_pressureNetSum
  simp only [Finset.sum_singleton]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
    simpa [neg_mul, mul_comm] using nsmul_le_birkhoffSum (f := T) φ.neg_norm_le_apply n x₀))

/-- **Pressure of an entropy-expansive map at a single scale.** If `T` is a continuous map of a
compact pseudometric space that is entropy-expansive at a positive scale `ε₀` and `φ` is a
continuous potential with the Bowen property, then at every sufficiently small positive scale `ε`
the topological pressure equals the growth rate of the pressure sums at `{p | dist p.1 p.2 ≤ ε}`. -/
theorem IsEntropyExpansive.exists_forall_topologicalPressure_eq_netPressureEntourage
    {ε₀ : ℝ} (h : IsEntropyExpansive T ε₀) (hε₀ : 0 < ε₀) (hT : Continuous T)
    (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ →
      topologicalPressure T φ = netPressureEntourage T φ {p | dist p.1 p.2 ≤ ε} := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact ⟨1, one_pos, fun ε hε _ ↦ le_antisymm
      (topologicalPressure_le_iff.2 fun U _ ↦ by
        rw [netPressureEntourage_def, netPressureEntourage_def]
        exact expGrowthSup_monotone fun n ↦
          pressureNetSum_le_iff.2 fun s _ ↦ by simp [Finset.eq_empty_of_isEmpty s])
      (netPressureEntourage_le_topologicalPressure (Metric.uniformity_basis_dist_le.mem_of_mem hε))⟩
  obtain ⟨εB, hεB, KB, -, hB⟩ := hasBowenProperty_iff.1 hφ
  refine ⟨min ε₀ εB / 2, by positivity, fun ε hε hle ↦ le_antisymm ?_
    (netPressureEntourage_le_topologicalPressure (Metric.uniformity_basis_dist_le.mem_of_mem hε))⟩
  have h2ε₀ : 2 * ε ≤ ε₀ := by linarith [min_le_left ε₀ εB]
  have h2εB : 2 * ε ≤ εB := by linarith [min_le_right ε₀ εB]
  have hbot : netPressureEntourage T φ {p | dist p.1 p.2 ≤ ε} ≠ ⊥ :=
    netPressureEntourage_dist_le_ne_bot φ
  rw [topologicalPressure_eq_iSup_basis Metric.uniformity_basis_dist_le]
  refine iSup₂_le fun r hr ↦ ereal_le_of_forall_pos_le_add hbot fun b hb ↦ ?_
  obtain ⟨C, -, hcov⟩ := exists_forall_coverMincard_le_mul_exp_pow hT (ε := 2 * ε) (by positivity)
    (b := (b : EReal)) (fun y ↦ by
      rw [isEntropyExpansive_def.1 (h.mono (by positivity) h2ε₀) y]
      exact EReal.coe_pos.2 hb) hr
  have hbot' : expGrowthSup (pressureNetSum T φ {p | dist p.1 p.2 ≤ ε}) ≠ ⊥ := by
    rwa [netPressureEntourage_def] at hbot
  rw [netPressureEntourage_def, netPressureEntourage_def]
  calc expGrowthSup (pressureNetSum T φ {p | dist p.1 p.2 ≤ r})
      ≤ expGrowthSup ((fun n ↦ EReal.exp (b : EReal) ^ n) *
          pressureNetSum T φ {p | dist p.1 p.2 ≤ ε}) :=
        expGrowthSup_le_of_eventually_le (b := C * ENNReal.ofReal (Real.exp KB))
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top C) ENNReal.ofReal_ne_top)
          (.of_forall fun n ↦ (pressureNetSum_le_mul_exp_pow hT φ hε
            (fun n x y hxy ↦ hB n fun k hk ↦ (hxy k hk).trans h2εB) hcov n).trans_eq
            (by dsimp only [Pi.mul_apply]; ring))
    _ ≤ expGrowthSup (fun n ↦ EReal.exp (b : EReal) ^ n) +
          expGrowthSup (pressureNetSum T φ {p | dist p.1 p.2 ≤ ε}) :=
        expGrowthSup_mul_le (.inl (by
          rw [expGrowthSup_pow, EReal.log_exp]; exact EReal.coe_ne_bot b)) (.inr hbot')
    _ = expGrowthSup (pressureNetSum T φ {p | dist p.1 p.2 ≤ ε}) + (b : EReal) := by
        rw [expGrowthSup_pow, EReal.log_exp, add_comm]

/-- **Lower bound for pressure sums of entropy-expansive maps.** Let `T` be a continuous map of a
nonempty compact pseudometric space which is entropy-expansive at a positive scale `ε₀`, and `φ` a
continuous potential with the Bowen property and pressure `P`. At every sufficiently small scale
`ε > 0`, the pressure sums over the `(n, ε)`-nets are at least `C⁻¹ exp (n P)`, with `C`
independent of `n` and `ε`. -/
theorem IsEntropyExpansive.exists_le_pressureNetSum [Nonempty X] {ε₀ : ℝ}
    (h : IsEntropyExpansive T ε₀) (hε₀ : 0 < ε₀) (hT : Continuous T)
    (φ : C(X, ℝ)) (hφ : HasBowenProperty T φ) :
    ∃ ε₁ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal)) ≤
        ENNReal.ofReal C * pressureNetSum T φ {p | dist p.1 p.2 ≤ ε} n := by
  obtain ⟨δ, hδ, hsingle⟩ :=
    h.exists_forall_topologicalPressure_eq_netPressureEntourage hε₀ hT φ hφ
  exact exists_le_pressureNetSum_of_forall_eq_netPressureEntourage hT φ hφ
    (h.coverEntropy_lt_top hT hε₀) hδ hsingle

end TauCeti
