/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.Analysis.Convex.Minimax
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.LowerSemicontinuous
import TauCeti.InformationTheory.KullbackLeibler.Pi
import TauCeti.MeasureTheory.Measure.TotalVariation.Limit
import TauCeti.MeasureTheory.Measure.TotalVariation.RNDeriv
import TauCeti.Topology.Order.OrderClosed

/-!
# The probability measure closest to several measures in relative entropy

For finite measures `μ` and `ν` on an arbitrary measurable space, this file studies
`⨅ ξ, max (klDiv ξ μ) (klDiv ξ ν)`, the infimum over all probability measures `ξ`. For probability
measures `μ` and `ν` it is their Chernoff divergence, or Chernoff information. It is the
exponential rate at which the smallest total error probability of a test between `μ` and `ν`
decreases with the number of independent observations.

On a nonempty space the infimum is attained, at a unique `ξ` if it is finite, and on every space it
satisfies the minimax identity
`⨅ ξ, max (klDiv ξ μ) (klDiv ξ ν) = ⨆ a ∈ (0, 1), ⨅ ξ, a * klDiv ξ μ + (1 - a) * klDiv ξ ν`.
For probability measures, the inner infimum on the right is `(1 - a)` times the Rényi divergence of
order `a` of `μ` and `ν` (van Erven and Harremoës, Theorem 30), so the identity reduces Chernoff's
formula to the computation of that infimum. Chernoff's formula itself is
`MeasureTheory.Measure.iInf_max_klDiv_eq_iSup_one_sub_mul_renyiDiv`. The first results are stated
for a family of measures `P i` in place of the pair; uniqueness and the minimax identity need the
family to be nonempty.

The infimum is computed for Bernoulli laws in
`TauCeti.InformationTheory.KullbackLeibler.Bernoulli` and for Gaussian laws in
`TauCeti.InformationTheory.KullbackLeibler.Gaussian`.

## Main statements

* `TauCeti.exists_isProbabilityMeasure_iSup_klDiv_eq_iInf`: on a nonempty measurable space, the
  infimum of `⨆ i, klDiv ξ (P i)` over probability measures `ξ` is attained, for every family of
  finite measures.
* `TauCeti.existsUnique_isProbabilityMeasure_iSup_klDiv_eq_iInf`: for a nonempty family, if the
  infimum is finite, it is attained at exactly one probability measure.
* `TauCeti.iInf_iSup_klDiv_eq_iSup_iInf_sum_mul`: the minimax identity for a finite nonempty family,
  with a supremum over positive weights of sum `1`.
* `MeasureTheory.Measure.exists_isProbabilityMeasure_max_klDiv_eq_iInf`,
  `TauCeti.existsUnique_isProbabilityMeasure_max_klDiv_eq_iInf` and
  `MeasureTheory.Measure.iInf_max_klDiv_eq_iSup_iInf`: the same three statements for two measures.
* `MeasureTheory.Measure.iInf_max_klDiv_eq_top_iff`: for finite measures `μ` and `ν`, the infimum
  for the two measures is `∞` exactly when they are mutually singular.
* `MeasureTheory.Measure.iInf_max_klDiv_eq_zero_iff`: for a probability measure `μ` and a finite
  measure `ν`, the infimum for the two measures is `0` exactly when `μ = ν`.
* `TauCeti.iInf_max_klDiv_pi_le`: the infimum for two finite products of probability measures is at
  most the sum of the infima for the factors.

## References

* H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
  observations*, Ann. Math. Statist. 23 (1952), 493–507.
* I. Csiszár, *I-divergence geometry of probability distributions and minimization problems*,
  Ann. Probability 3 (1975), 146–158: the existence proof follows that of his Theorem 2.1.
* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, Theorems 30 and 32.

## Provenance

The statement on products and its proof are adapted from Statlib
(<https://github.com/stat-lib/statlib>, commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne), file `Statlib/Divergence/Chernoff/Prod.lean`
(`ProbabilityTheory.chernoffDiv_pi_le`) by Rémy Degenne.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

section Family

variable {ι : Type*} {P : ι → Measure X} [∀ i, IsFiniteMeasure (P i)]

/-- Two probability measures that both almost attain the infimum of `⨆ i, klDiv ξ (P i)` are close
in total variation: an excess of at most `t ^ 2` gives a distance of at most `6 t`. -/
private theorem tvDist_le_of_forall_klDiv_le [Nonempty ι] {m : ℝ≥0∞} (hm : m ≠ ∞)
    (hmin : ∀ ξ : Measure X, IsProbabilityMeasure ξ → m ≤ ⨆ i, klDiv ξ (P i)) {t : ℝ≥0}
    (ht : 0 < t) {ξ ξ' : Measure X} [IsProbabilityMeasure ξ] [IsProbabilityMeasure ξ']
    (hξ : ∀ i, klDiv ξ (P i) ≤ m + t ^ 2) (hξ' : ∀ i, klDiv ξ' (P i) ≤ m + t ^ 2) :
    tvDist ξ ξ' ≤ 6 * t := by
  set ζ := (2⁻¹ : ℝ≥0) • ξ + (2⁻¹ : ℝ≥0) • ξ'
  have hζ : IsProbabilityMeasure ζ := ⟨by simp [ζ, ENNReal.inv_two_add_inv_two]⟩
  -- The maximum at the midpoint is at least `m`, so it exceeds `m - t ^ 2` for some index `i`.
  obtain ⟨i, hi⟩ : ∃ i, m < klDiv ζ (P i) + t ^ 2 := by
    rw [← lt_iSup_iff, ← ENNReal.iSup_add]
    exact (ENNReal.lt_add_right hm (by simpa using ht.ne')).trans_le
      (add_le_add_left (hmin ζ hζ) _)
  have hfin (η : Measure X) (hη : klDiv η (P i) ≤ m + t ^ 2) : klDiv η (P i) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) hη
  have hac := (klDiv_ne_top_iff.1 (hfin ξ (hξ i))).1
  have hac' := (klDiv_ne_top_iff.1 (hfin ξ' (hξ' i))).1
  have hE := lintegral_enorm_toReal_rnDeriv_sub_le_of_klDiv_le (c := 1) hm (hξ i) (hξ' i)
    (by simpa using hi.le)
  simp only [measure_univ, ENNReal.coe_one] at hE
  rw [tvDist_eq_integral_abs_rnDeriv_sub_rnDeriv hac hac']
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_eNorm (by fun_prop)]
  refine (ENNReal.toReal_mono (by finiteness) hE).trans_eq ?_
  norm_num [mul_comm]

/-- **Existence of a closest probability measure.** For every family of finite measures `P i` on a
nonempty measurable space, some probability measure attains the infimum of `⨆ i, klDiv ξ (P i)`
over all probability measures `ξ`. -/
theorem exists_isProbabilityMeasure_iSup_klDiv_eq_iInf [Nonempty X] (P : ι → Measure X)
    [∀ i, IsFiniteMeasure (P i)] :
    ∃ ξ : Measure X, IsProbabilityMeasure ξ ∧
      ⨆ i, klDiv ξ (P i) = ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), ⨆ i, klDiv ξ (P i) := by
  set m := ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), ⨆ i, klDiv ξ (P i)
  have hmin (ξ : Measure X) (hξ : IsProbabilityMeasure ξ) : m ≤ ⨆ i, klDiv ξ (P i) :=
    iInf₂_le ξ hξ
  suffices h : ∃ ξ : Measure X, IsProbabilityMeasure ξ ∧ ⨆ i, klDiv ξ (P i) ≤ m from
    h.imp fun ξ hξ ↦ ⟨hξ.1, hξ.2.antisymm (hmin ξ hξ.1)⟩
  have hdirac := Measure.dirac.isProbabilityMeasure (x := Classical.arbitrary X)
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨_, hdirac, by simp⟩
  rcases eq_or_ne m ∞ with hm | hm
  · exact ⟨_, hdirac, hm ▸ le_top⟩
  -- A minimizing sequence is summable in total variation, since `⨆ i, klDiv ξ (P i)` is
  -- quantitatively strictly convex. The limit is a minimizer by lower semicontinuity.
  set t : ℕ → ℝ≥0 := fun n ↦ 2⁻¹ ^ n
  have ht (n : ℕ) : 0 < t n := by positivity
  have hseq (n : ℕ) : ∃ ξ : Measure X, IsProbabilityMeasure ξ ∧ ⨆ i, klDiv ξ (P i) < m + t n ^ 2 :=
    by simpa only [m, iInf_lt_iff, exists_prop] using
      ENNReal.lt_add_right hm (by simpa using (ht n).ne' : (t n : ℝ≥0∞) ^ 2 ≠ 0)
  choose ξ hξ hξm using hseq
  have hle (n : ℕ) (i : ι) : klDiv (ξ n) (P i) ≤ m + t n ^ 2 :=
    (le_iSup (fun i ↦ klDiv (ξ n) (P i)) i).trans (hξm n).le
  have htn (n : ℕ) : t (n + 1) ≤ t n := pow_le_pow_of_le_one zero_le (by norm_num) n.le_succ
  have hsum : Summable fun n ↦ tvDist (ξ n) (ξ (n + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ tvDist_nonneg) (fun n ↦
      tvDist_le_of_forall_klDiv_le hm hmin (ht n) (hle n) fun i ↦ (hle (n + 1) i).trans ?_)
      ((summable_geometric_of_lt_one (r := 2⁻¹) (by norm_num) (by norm_num)).mul_left 6 |>.congr
        fun n ↦ by simp [t])
    gcongr
    exact htn n
  obtain ⟨ξ₀, hξ₀, hlim⟩ := exists_isProbabilityMeasure_tendsto_tvDist_of_summable hsum
  refine ⟨ξ₀, hξ₀, iSup_le fun i ↦
    (hlim.klDiv_le_liminf_of_tvDist (q := fun _ ↦ P i) (by simp)).trans ?_⟩
  have htlim : Tendsto (fun n ↦ m + (t n : ℝ≥0∞) ^ 2) atTop (𝓝 m) := by
    have h0 : Tendsto t atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one zero_le (by norm_num)
    simpa using tendsto_const_nhds.add (ENNReal.tendsto_coe.2 (h0.pow 2))
  exact (liminf_le_liminf (Eventually.of_forall fun n ↦ hle n i)).trans_eq htlim.liminf_eq

/-- **Existence and uniqueness of the closest probability measure.** For a nonempty family of finite
measures `P i`, if the infimum of `⨆ i, klDiv ξ (P i)` over all probability measures `ξ` is finite,
then exactly one probability measure attains it. -/
theorem existsUnique_isProbabilityMeasure_iSup_klDiv_eq_iInf [Nonempty ι]
    (h : ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), ⨆ i, klDiv ξ (P i) ≠ ∞) :
    ∃! ξ : Measure X, IsProbabilityMeasure ξ ∧
      ⨆ i, klDiv ξ (P i) = ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), ⨆ i, klDiv ξ (P i) := by
  obtain ⟨ξ₁, hξ₁, -⟩ : ∃ ξ : Measure X, IsProbabilityMeasure ξ ∧ ⨆ i, klDiv ξ (P i) < ∞ := by
    simpa only [iInf_lt_iff, exists_prop] using h.lt_top
  have : Nonempty X := nonempty_of_isProbabilityMeasure ξ₁
  obtain ⟨ξ, hξ, hξm⟩ := exists_isProbabilityMeasure_iSup_klDiv_eq_iInf P
  refine ⟨ξ, ⟨hξ, hξm⟩, fun ξ' ⟨hξ', hξm'⟩ ↦ tvDist_eq_zero_iff.1 (le_antisymm ?_ tvDist_nonneg)⟩
  have hle {η : Measure X} (hη : ⨆ i, klDiv η (P i) =
      ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), ⨆ i, klDiv ξ (P i)) (t : ℝ≥0) (i : ι) :
      klDiv η (P i) ≤
        (⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), ⨆ i, klDiv ξ (P i)) + t ^ 2 :=
    ((le_iSup (fun i ↦ klDiv η (P i)) i).trans_eq hη).trans le_self_add
  refine le_of_forall_pos_le_add_smul (𝕜 := ℝ≥0) (z := (6 : ℝ)) fun t ht ↦ ?_
  simpa [NNReal.smul_def, mul_comm] using
    tvDist_le_of_forall_klDiv_le h (fun ξ hξ ↦ iInf₂_le ξ hξ) ht (hle hξm' t) (hle hξm t)

/-- **Minimax identity for relative entropy.** For a finite nonempty family of finite measures
`P i`, the infimum over probability measures `ξ` of the largest `klDiv ξ (P i)` is the supremum,
over the positive weights `w` of sum `1`, of the infimum of `∑ i, w i * klDiv ξ (P i)`. -/
theorem iInf_iSup_klDiv_eq_iSup_iInf_sum_mul [Fintype ι] [Nonempty ι] (P : ι → Measure X)
    [∀ i, IsFiniteMeasure (P i)] :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), ⨆ i, klDiv ξ (P i) =
      ⨆ w ∈ {w : ι → ℝ≥0 | (∀ i, 0 < w i) ∧ ∑ i, w i = 1},
        ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), ∑ i, w i * klDiv ξ (P i) :=
  iInf₂_iSup_eq_iSup₂_iInf₂_sum_mul fun i ↦ Measure.convexOn_klDiv_left_isProbabilityMeasure (P i)

end Family

section Pair

variable {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- For finite measures `μ` and `ν` on a nonempty measurable space, some probability measure attains
the infimum of `max (klDiv ξ μ) (klDiv ξ ν)` over all probability measures `ξ`. -/
theorem _root_.MeasureTheory.Measure.exists_isProbabilityMeasure_max_klDiv_eq_iInf [Nonempty X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ ξ : Measure X, IsProbabilityMeasure ξ ∧ max (klDiv ξ μ) (klDiv ξ ν) =
      ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ ν) := by
  have (b : Bool) : IsFiniteMeasure (cond b μ ν) := by cases b <;> assumption
  simpa only [iSup_bool_eq, Bool.cond_true, Bool.cond_false] using
    exists_isProbabilityMeasure_iSup_klDiv_eq_iInf fun b : Bool ↦ cond b μ ν

/-- For finite measures `μ` and `ν`, if the infimum of `max (klDiv ξ μ) (klDiv ξ ν)` over all
probability measures `ξ` is finite, then exactly one probability measure attains it. -/
theorem existsUnique_isProbabilityMeasure_max_klDiv_eq_iInf
    (h : ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ ν) ≠ ∞) :
    ∃! ξ : Measure X, IsProbabilityMeasure ξ ∧ max (klDiv ξ μ) (klDiv ξ ν) =
      ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ ν) := by
  have (b : Bool) : IsFiniteMeasure (cond b μ ν) := by cases b <;> assumption
  have key := existsUnique_isProbabilityMeasure_iSup_klDiv_eq_iInf (P := fun b : Bool ↦ cond b μ ν)
  simp only [iSup_bool_eq, Bool.cond_true, Bool.cond_false] at key
  exact key h

/-- **Minimax identity for the Chernoff divergence.** For finite measures `μ` and `ν`, the infimum
over probability measures `ξ` of `max (klDiv ξ μ) (klDiv ξ ν)` is the supremum over `a ∈ (0, 1)` of
the infimum of `a * klDiv ξ μ + (1 - a) * klDiv ξ ν`. -/
theorem _root_.MeasureTheory.Measure.iInf_max_klDiv_eq_iSup_iInf (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ ν) =
      ⨆ a ∈ Ioo (0 : ℝ) 1, ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ),
        ENNReal.ofReal a * klDiv ξ μ + ENNReal.ofReal (1 - a) * klDiv ξ ν :=
  (Measure.convexOn_klDiv_left_isProbabilityMeasure μ).iInf₂_max_eq_iSup₂_iInf₂
    (Measure.convexOn_klDiv_left_isProbabilityMeasure ν)

/-- For finite measures `μ` and `ν`, the infimum over probability measures `ξ` of
`max (klDiv ξ μ) (klDiv ξ ν)` is `∞` exactly when `μ` and `ν` are mutually singular. -/
theorem _root_.MeasureTheory.Measure.iInf_max_klDiv_eq_top_iff (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ ν) = ∞ ↔
      μ ⟂ₘ ν := by
  refine ⟨fun h ↦ by_contra fun hs ↦ ?_, fun hs ↦ iInf₂_eq_top.2 fun ξ _ ↦ by_contra fun h ↦ ?_⟩
  · -- The normalization of `μ ⊓ ν` is dominated by a multiple of `μ` and of `ν`.
    have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
    have : NeZero (μ ⊓ ν) :=
      ⟨fun h0 ↦ hs <| Measure.mutuallySingular_iff_disjoint.2 <| disjoint_iff.2 h0⟩
    have hfin (m : Measure X) [IsFiniteMeasure m] (hm : μ ⊓ ν ≤ m) :
        klDiv (((μ ⊓ ν) univ)⁻¹ • (μ ⊓ ν)) m < ∞ := by
      refine (klDiv_ne_top_of_le_smul (c := ((μ ⊓ ν) univ)⁻¹.toNNReal) ?_).lt_top
      rw [← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 (NeZero.ne _))]
      exact Measure.le_iff'.2 fun s ↦ by
        simp only [smul_apply, smul_eq_mul]
        gcongr
    exact (max_lt (hfin μ inf_le_left) (hfin ν inf_le_right)).ne
      (iInf₂_eq_top.1 h _ inferInstance)
  · obtain ⟨hμ, hν⟩ := max_lt_iff.1 (lt_top_iff_ne_top.2 h)
    have hξμ := (klDiv_ne_top_iff.1 hμ.ne).1
    have hξν := (klDiv_ne_top_iff.1 hν.ne).1
    exact IsProbabilityMeasure.ne_zero ξ <|
      Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hξν (hs.mono_ac hξμ .rfl)

/-- For a probability measure `μ` and a finite measure `ν`, the infimum over probability measures
`ξ` of `max (klDiv ξ μ) (klDiv ξ ν)` is `0` exactly when `μ = ν`. -/
theorem _root_.MeasureTheory.Measure.iInf_max_klDiv_eq_zero_iff (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsFiniteMeasure ν] :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ ν) = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have := nonempty_of_isProbabilityMeasure μ
    obtain ⟨ξ, _, hξ⟩ := μ.exists_isProbabilityMeasure_max_klDiv_eq_iInf ν
    obtain ⟨hμ, hν⟩ := max_le_iff.1 (hξ.trans h).le
    exact (klDiv_eq_zero_iff.1 (nonpos_iff_eq_zero.1 hμ)).symm.trans
      (klDiv_eq_zero_iff.1 (nonpos_iff_eq_zero.1 hν))
  · rintro rfl
    exact nonpos_iff_eq_zero.1 <| iInf₂_le_of_le μ inferInstance (by simp)

end Pair

/-- **Subadditivity on products.** For finite families of probability measures `P i` and `Q i`, the
infimum of `max (klDiv ξ (⨂ P i)) (klDiv ξ (⨂ Q i))` over probability measures `ξ` is at most the
sum over `i` of the infima for `P i` and `Q i`. -/
theorem iInf_max_klDiv_pi_le {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    ⨅ (ξ : Measure (∀ i, X i)) (_ : IsProbabilityMeasure ξ),
        max (klDiv ξ (Measure.pi P)) (klDiv ξ (Measure.pi Q)) ≤
      ∑ i, ⨅ (ξ : Measure (X i)) (_ : IsProbabilityMeasure ξ),
        max (klDiv ξ (P i)) (klDiv ξ (Q i)) := by
  have (i : ι) : Nonempty (X i) := nonempty_of_isProbabilityMeasure (P i)
  choose ξ hξ hmin using fun i ↦
    (P i).exists_isProbabilityMeasure_max_klDiv_eq_iInf (Q i)
  refine iInf₂_le_of_le (Measure.pi ξ) inferInstance ?_
  simp_rw [← hmin, klDiv_pi]
  exact max_le (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _)
    (Finset.sum_le_sum fun _ _ ↦ le_max_right _ _)

end TauCeti
