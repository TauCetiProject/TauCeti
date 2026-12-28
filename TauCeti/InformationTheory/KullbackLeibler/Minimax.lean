/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
import TauCeti.Analysis.Convex.Minimax
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.LowerSemicontinuous
import TauCeti.InformationTheory.KullbackLeibler.Pi
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.TotalVariation.Limit
import TauCeti.MeasureTheory.Measure.TotalVariation.RNDeriv

/-!
# The probability measure closest to several measures in relative entropy

For finite measures `μ` and `ν` on an arbitrary measurable space, this file studies
`⨅ ξ, max (klDiv ξ μ) (klDiv ξ ν)`, the infimum over all probability measures `ξ`. For probability
measures `μ` and `ν` it is their Chernoff divergence, or Chernoff information. It is the
exponential rate at which the smallest total error probability of a test between `μ` and `ν`
decreases with the number of independent observations.

The infimum is attained, at a unique `ξ` if it is finite, and it satisfies the minimax identity
`⨅ ξ, max (klDiv ξ μ) (klDiv ξ ν) = ⨆ a ∈ (0, 1), ⨅ ξ, a * klDiv ξ μ + (1 - a) * klDiv ξ ν`.
For probability measures, the inner infimum on the right is `(1 - a)` times the Rényi divergence of
order `a` of `μ` and `ν` (van Erven and Harremoës, Theorem 30), so the identity reduces Chernoff's
formula to the computation of that infimum. The first results are stated for a family of
measures `P i` in place of the pair.

## Main statements

* `TauCeti.exists_isProbabilityMeasure_iSup_klDiv_eq_iInf`: the infimum of `⨆ i, klDiv ξ (P i)` over
  probability measures `ξ` is attained, for every family of finite measures.
* `TauCeti.existsUnique_isProbabilityMeasure_iSup_klDiv_eq_iInf`: if it is finite, it is attained at
  exactly one probability measure.
* `TauCeti.iInf_iSup_klDiv_eq_iSup_iInf_sum_mul`: the minimax identity for a finite family, with
  a supremum over positive weights of sum `1`.
* `TauCeti.exists_isProbabilityMeasure_max_klDiv_eq_iInf`,
  `TauCeti.existsUnique_isProbabilityMeasure_max_klDiv_eq_iInf` and
  `TauCeti.iInf_max_klDiv_eq_iSup_iInf`: the same three statements for two measures.
* `TauCeti.iInf_max_klDiv_pi_le`: the infimum for two finite products of probability measures is at
  most the sum of the infima for the factors.
* `TauCeti.iInf_max_klDiv_bernoulliMeasure`: for the Bernoulli laws of parameters `p < q` the
  infimum is `klBin r p = klBin r q`, with an explicit `r` between `p` and `q`.
* `TauCeti.iInf_max_klDiv_gaussianReal`: for the Gaussian laws `N(a, v)` and `N(b, v)` it is
  `(a - b) ^ 2 / (8 v)`.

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

/-- Relative entropy with respect to a finite measure is convex on the set of probability
measures. -/
private theorem convexOn_klDiv_isProbabilityMeasure (ρ : Measure X) [IsFiniteMeasure ρ] :
    ConvexOn ℝ≥0 {ξ : Measure X | IsProbabilityMeasure ξ} fun ξ ↦ klDiv ξ ρ := by
  refine (convexOn_klDiv_left ρ).subset (fun ξ (_ : IsProbabilityMeasure ξ) ↦
    (inferInstance : IsFiniteMeasure ξ)) ?_
  intro ξ (_ : IsProbabilityMeasure ξ) ξ' (_ : IsProbabilityMeasure ξ') a b _ _ hab
  exact ⟨by simp [← ENNReal.coe_add, hab]⟩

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
  have hζ : IsProbabilityMeasure ζ :=
    (convexOn_klDiv_isProbabilityMeasure (0 : Measure X)).1 ‹_› ‹_› zero_le zero_le
      (by rw [← two_mul, mul_inv_cancel₀ two_ne_zero])
  -- The maximum at the midpoint is at least `m`, so it exceeds `m - t ^ 2` for some index `i`.
  obtain ⟨i, hi⟩ : ∃ i, m < klDiv ζ (P i) + t ^ 2 := by
    rw [← lt_iSup_iff, ← ENNReal.iSup_add]
    exact (ENNReal.lt_add_right hm (by simpa using ht.ne')).trans_le
      (add_le_add_left (hmin ζ hζ) _)
  have hfin (η : Measure X) (hη : klDiv η (P i) ≤ m + t ^ 2) : klDiv η (P i) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) hη
  have hac := (klDiv_ne_top_iff.1 (hfin ξ (hξ i))).1
  have hac' := (klDiv_ne_top_iff.1 (hfin ξ' (hξ' i))).1
  have hkey := mul_lintegral_enorm_sub_add_two_mul_klDiv_le (μ := ξ) (ν := ξ') (ρ := P i) t
  set E := ∫⁻ x, ‖(ξ.rnDeriv (P i) x).toReal - (ξ'.rnDeriv (P i) x).toReal‖ₑ ∂(P i)
  have hE : (t : ℝ≥0∞) * E + 2 * m ≤ t * (6 * t) + 2 * m :=
    calc (t : ℝ≥0∞) * E + 2 * m ≤ t * E + 2 * (klDiv ζ (P i) + t ^ 2) := by gcongr
      _ = t * E + 2 * klDiv ζ (P i) + 2 * t ^ 2 := by ring
      _ ≤ t ^ 2 * (1 + 1) + (m + t ^ 2) + (m + t ^ 2) + 2 * t ^ 2 := by
          simp only [measure_univ] at hkey
          exact add_le_add_left (hkey.trans (by gcongr; exacts [hξ i, hξ' i])) _
      _ = t * (6 * t) + 2 * m := by ring
  have hE' : E ≤ 6 * t := (ENNReal.mul_le_mul_iff_right (by simpa using ht.ne') (by simp)).1
    (ENNReal.le_of_add_le_add_right (by finiteness) hE)
  rw [tvDist_eq_integral_abs_rnDeriv_sub_rnDeriv hac hac']
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_eNorm (by fun_prop)]
  simpa using ENNReal.toReal_mono (by finiteness) hE'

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
  refine ⟨ξ₀, hξ₀, iSup_le fun i ↦ (klDiv_le_liminf_of_tendsto_tvDist hlim).trans ?_⟩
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
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  lift ε to ℝ≥0 using hε.le
  have hε' : 0 < ε / 6 := div_pos (by exact_mod_cast hε) (by norm_num)
  have hle {η : Measure X} (hη : ⨆ i, klDiv η (P i) =
      ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), ⨆ i, klDiv ξ (P i)) (i : ι) :
      klDiv η (P i) ≤ (⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), ⨆ i, klDiv ξ (P i)) +
        ((ε / 6 : ℝ≥0) : ℝ≥0∞) ^ 2 :=
    ((le_iSup (fun i ↦ klDiv η (P i)) i).trans_eq hη).trans le_self_add
  refine (tvDist_le_of_forall_klDiv_le h (fun ξ hξ ↦ iInf₂_le ξ hξ) hε' (hle hξm')
    (hle hξm)).trans_eq ?_
  push_cast
  ring

/-- **Minimax identity for relative entropy.** For finitely many finite measures `P i`, the infimum
over probability measures `ξ` of the largest `klDiv ξ (P i)` is the supremum, over the positive
weights `w` of sum `1`, of the infimum of `∑ i, w i * klDiv ξ (P i)`. -/
theorem iInf_iSup_klDiv_eq_iSup_iInf_sum_mul [Fintype ι] [Nonempty ι] (P : ι → Measure X)
    [∀ i, IsFiniteMeasure (P i)] :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), ⨆ i, klDiv ξ (P i) =
      ⨆ w ∈ {w : ι → ℝ≥0 | (∀ i, 0 < w i) ∧ ∑ i, w i = 1},
        ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), ∑ i, w i * klDiv ξ (P i) :=
  iInf₂_iSup_eq_iSup₂_iInf₂_sum_mul fun i ↦ convexOn_klDiv_isProbabilityMeasure (P i)

end Family

section Pair

variable {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- For finite measures `μ` and `ν` on a nonempty measurable space, some probability measure attains
the infimum of `max (klDiv ξ μ) (klDiv ξ ν)` over all probability measures `ξ`. -/
theorem exists_isProbabilityMeasure_max_klDiv_eq_iInf [Nonempty X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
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
theorem iInf_max_klDiv_eq_iSup_iInf (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ ν) =
      ⨆ a ∈ Ioo (0 : ℝ) 1, ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ),
        ENNReal.ofReal a * klDiv ξ μ + ENNReal.ofReal (1 - a) * klDiv ξ ν :=
  (convexOn_klDiv_isProbabilityMeasure μ).iInf₂_max_eq_iSup₂_iInf₂
    (convexOn_klDiv_isProbabilityMeasure ν)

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
  choose ξ hξ hmin using fun i ↦ exists_isProbabilityMeasure_max_klDiv_eq_iInf (P i) (Q i)
  refine iInf₂_le_of_le (Measure.pi ξ) inferInstance ?_
  simp_rw [← hmin, klDiv_pi]
  exact max_le (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _)
    (Finset.sum_le_sum fun _ _ ↦ le_max_right _ _)

/-! ### Bernoulli and Gaussian laws -/

/-- **Bernoulli laws.** Let `0 < p < q < 1`, and let `r` be the point where the binary divergences
from `p` and from `q` agree, `r = log ((1 - p) / (1 - q)) / (log (q / p) + log ((1 - p) / (1 - q)))`
(`TauCeti.klBin_eq_klBin_iff_of_lt`). If a measurable set contains `x` but not `y`, the infimum
of `max (klDiv ξ Ber(x, y, p)) (klDiv ξ Ber(x, y, q))` over probability measures `ξ` is
`klBin r p`. -/
theorem iInf_max_klDiv_bernoulliMeasure {x y : X} {s : Set X} (hs : MeasurableSet s) (hx : x ∈ s)
    (hy : y ∉ s) {p q r : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hpq : p < q)
    (hr : klBin r p = klBin r q) :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ),
        max (klDiv ξ (bernoulliMeasure x y ⟨p, Ioo_subset_Icc_self hp⟩))
          (klDiv ξ (bernoulliMeasure x y ⟨q, Ioo_subset_Icc_self hq⟩)) =
      ENNReal.ofReal (klBin r p) := by
  have hrpq : r ∈ Ioo p q := by
    rw [(klBin_eq_klBin_iff_of_lt hp.1 hpq hq.2).1 hr]
    exact log_div_log_add_log_mem_Ioo hp.1 hpq hq.2
  have hr₀₁ : r ∈ Icc 0 1 := ⟨(hp.1.trans hrpq.1).le, (hrpq.2.trans hq.2).le⟩
  refine le_antisymm (iInf₂_le_of_le (bernoulliMeasure x y ⟨r, hr₀₁⟩) inferInstance ?_)
    (le_iInf₂ fun ξ _ ↦ ?_)
  · rw [klDiv_bernoulliMeasure hs hx hy hr₀₁ hp, klDiv_bernoulliMeasure hs hx hy hr₀₁ hq, ← hr,
      max_self]
  -- For every `ξ`, one of the two divergences of the law of the indicator of `s` is large enough.
  have hreal {c : ℝ} (hc : c ∈ Icc 0 1) : (bernoulliMeasure x y ⟨c, hc⟩).real s = c := by
    simp [bernoulliMeasure_real_apply_of_mem_of_notMem _ hs hx hy]
  rcases le_total r (ξ.real s) with h | h
  · refine le_max_of_le_left (le_trans ?_ (Measure.ofReal_klBin_le_klDiv ξ _ s))
    rw [hreal]
    exact ENNReal.ofReal_le_ofReal (monotoneOn_klBin_left hp ⟨hrpq.1.le, hr₀₁.2⟩
      ⟨hrpq.1.le.trans h, measureReal_le_one⟩ h)
  · refine le_max_of_le_right (le_trans ?_ (Measure.ofReal_klBin_le_klDiv ξ _ s))
    rw [hreal, hr]
    exact ENNReal.ofReal_le_ofReal (antitoneOn_klBin_left hq ⟨measureReal_nonneg, h.trans hrpq.2.le⟩
      ⟨hr₀₁.1, hrpq.2.le⟩ h)

/-- The Donsker–Varadhan lower bound for a linear function and a Gaussian reference law. -/
private theorem mul_integral_sub_le_toReal_klDiv_gaussianReal {ξ : Measure ℝ}
    [IsProbabilityMeasure ξ] {a : ℝ} {v : ℝ≥0} (h : klDiv ξ (gaussianReal a v) ≠ ∞)
    (hξ : Integrable id ξ) (c : ℝ) :
    c * ∫ x, x ∂ξ - (a * c + v * c ^ 2 / 2) ≤ (klDiv ξ (gaussianReal a v)).toReal := by
  have hmgf := congrFun (mgf_id_gaussianReal (μ := a) (v := v)) c
  simp only [mgf, id_eq] at hmgf
  have hle := ofReal_integral_sub_log_integral_exp_le_klDiv (hξ.const_mul c)
    (integrable_exp_mul_gaussianReal (μ := a) (v := v) c)
  simp only [id_eq] at hle
  rw [hmgf, log_exp, integral_const_mul] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal h).1 hle

/-- **Gaussian laws.** For a variance `v ≠ 0`, the infimum of
`max (klDiv ξ N(a, v)) (klDiv ξ N(b, v))` over probability measures `ξ` is `(a - b) ^ 2 / (8 v)`. It
is attained at the midpoint `N((a + b) / 2, v)`. -/
theorem iInf_max_klDiv_gaussianReal (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ⨅ (ξ : Measure ℝ) (_ : IsProbabilityMeasure ξ),
        max (klDiv ξ (gaussianReal a v)) (klDiv ξ (gaussianReal b v)) =
      ENNReal.ofReal ((a - b) ^ 2 / (8 * v)) := by
  refine le_antisymm (iInf₂_le_of_le (gaussianReal ((a + b) / 2) v) inferInstance ?_)
    (le_iInf₂ fun ξ _ ↦ ?_)
  · rw [Real.klDiv_gaussianReal _ _ hv, Real.klDiv_gaussianReal _ _ hv]
    refine max_le ?_ ?_ <;> refine (congrArg ENNReal.ofReal ?_).le <;> field_simp <;> ring
  by_cases htop : max (klDiv ξ (gaussianReal a v)) (klDiv ξ (gaussianReal b v)) = ∞
  · exact htop ▸ le_top
  have ha : klDiv ξ (gaussianReal a v) ≠ ∞ := ne_top_of_le_ne_top htop (le_max_left _ _)
  have hb : klDiv ξ (gaussianReal b v) ≠ ∞ := ne_top_of_le_ne_top htop (le_max_right _ _)
  -- A finite relative entropy with respect to a Gaussian law gives a finite first moment.
  have hexp : Integrable (fun x : ℝ ↦ rexp |x|) (gaussianReal a v) := by
    simpa using integrable_exp_mul_abs (X := id) (t := 1)
      (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1))
  have hξ : Integrable id ξ := (integrable_norm_iff (by fun_prop)).1
    (integrable_of_integrable_exp_of_klDiv_ne_top (ae_of_all _ fun x ↦ abs_nonneg x) hexp ha)
  rw [ENNReal.ofReal_le_iff_le_toReal htop, ENNReal.toReal_max ha hb]
  -- Average the two lower bounds, for the slopes `c` and `-c`.
  set c : ℝ := (b - a) / (2 * v)
  have h₁ := mul_integral_sub_le_toReal_klDiv_gaussianReal ha hξ c
  have h₂ := mul_integral_sub_le_toReal_klDiv_gaussianReal hb hξ (-c)
  have hc : (a - b) ^ 2 / (8 * v) = ((b - a) * c - v * c ^ 2) / 2 := by
    simp only [c]
    field_simp
    ring
  linarith [le_max_left (klDiv ξ (gaussianReal a v)).toReal (klDiv ξ (gaussianReal b v)).toReal,
    le_max_right (klDiv ξ (gaussianReal a v)).toReal (klDiv ξ (gaussianReal b v)).toReal]

end TauCeti
