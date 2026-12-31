/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Topology
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UrysohnsLemma

/-!
# The vague topology is Polish

Let `S` be a locally compact, second countable Hausdorff space with its Borel σ-algebra. The space
of locally finite measures on `S`, equipped with the vague topology, is itself Polish: it is second
countable and completely metrizable.

The argument uses a countable family of compactly supported continuous tests that includes cut-offs
along a compact exhaustion and a dense sequence in `C(S, ℝ)`. Integrals against this family separate
measures and determine the vague topology, so locally finite measures embed into `ℕ → ℝ`. A Cauchy
sequence of measures yields a positive linear functional on `C_c(S, ℝ)` by taking limits of
integrals; the Riesz–Markov–Kakutani theorem produces the vague limit.

## References

* O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, Lemma 4.5.
* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*,
  Vol. II, 2nd ed., Springer, 2008, Proposition 9.1.IV.
-/

public section

noncomputable section

open CompactlySupportedContinuousMap Filter Function MeasureTheory Metric Set Topology
open TopologicalSpace
open scoped CompactlySupported ENNReal Uniformity

namespace TauCeti.LocallyFiniteMeasure

variable {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S]

/-! ### A countable determining family of tests -/
private def exhaustion : CompactExhaustion S := default
private theorem exists_cutoff (m : ℕ) :
    ∃ χ : C(S, ℝ), EqOn χ 1 (exhaustion m) ∧ IsCompact (tsupport χ) ∧
      ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨χ, h1, hK, -, hχ⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen ((exhaustion (S := S)).isCompact m)
      isOpen_univ (subset_univ _)
  exact ⟨χ, h1, hK, hχ⟩

private def cutoff (m : ℕ) : C(S, ℝ) := (exists_cutoff (S := S) m).choose

private theorem isCompact_tsupport_cutoff (m : ℕ) :
  IsCompact (tsupport (cutoff (S := S) m)) := (exists_cutoff (S := S) m).choose_spec.2.1

private theorem cutoff_eqOn_one (m : ℕ) : EqOn (cutoff (S := S) m) 1 (exhaustion m) :=
  (exists_cutoff (S := S) m).choose_spec.1

private theorem cutoff_nonneg (m : ℕ) (x : S) : 0 ≤ cutoff (S := S) m x :=
  ((exists_cutoff (S := S) m).choose_spec.2.2 x).1

private theorem cutoff_le_one (m : ℕ) (x : S) : cutoff (S := S) m x ≤ 1 :=
  ((exists_cutoff (S := S) m).choose_spec.2.2 x).2

/-- The cut-off of the `m`-th set of a compact exhaustion of `S`, as a compactly supported continuous function. -/
def cutoffCc (m : ℕ) : C_c(S, ℝ) := ⟨cutoff m, (exists_cutoff (S := S) m).choose_spec.2.1⟩

/-- The cut-off of the `m`-th set of a compact exhaustion of `S`, multiplied by the continuous function `g`, as a compactly supported continuous function. -/
def cutoffMul (m : ℕ) (g : C(S, ℝ)) : C_c(S, ℝ) :=
  ⟨cutoff m * g, HasCompactSupport.mul_right (f := cutoff m)
      (exists_cutoff (S := S) m).choose_spec.2.1⟩

/-- The `n`-th test of a countable family of compactly supported continuous functions on `S`.
Writing `n` as the Cantor pair `(m, j)`, the case `j = 0` gives a cut-off equal to `1` on the
`m`-th set of a compact exhaustion of `S` and with values in `[0, 1]`; the case `j ≥ 1` multiplies
that cut-off by the `(j - 1)`-st term of a dense sequence in `C(S, ℝ)`, where the shift by one
leaves `j = 0` for the cut-off itself. Integrals against this family determine locally finite
measures and their vague topology. -/
def vagueTestSeq (n : ℕ) : C_c(S, ℝ) :=
  let m := n.unpair.1
  let j := n.unpair.2
  if j = 0 then cutoffCc m
  else cutoffMul m (denseSeq C(S, ℝ) (j - 1))

/-- The coercion of `cutoffCc m` to a function on `S`. -/
theorem cutoffCc_apply (m : ℕ) :
    ((cutoffCc (S := S) m : C_c(S, ℝ)) : S → ℝ) = cutoffCc (S := S) m :=
  rfl

/-- The coercion of `cutoffMul m g` to a function on `S`. -/
theorem cutoffMul_apply (m : ℕ) (g : C(S, ℝ)) :
    ((cutoffMul (S := S) m g : C_c(S, ℝ)) : S → ℝ) = cutoffMul (S := S) m g :=
  rfl

/-- Unfolding of `vagueTestSeq`: writing `n` as the Cantor pair `(m, j)`, the test is the cut-off
of the `m`-th exhaustion set when `j = 0`, and otherwise that cut-off multiplied by the `(j - 1)`-st
term of a dense sequence in `C(S, ℝ)`. -/
theorem vagueTestSeq_def (n : ℕ) :
    vagueTestSeq (S := S) n =
      if n.unpair.2 = 0 then cutoffCc n.unpair.1
      else cutoffMul n.unpair.1 (denseSeq C(S, ℝ) (n.unpair.2 - 1)) :=
  rfl

private theorem vagueTestSeq_pair_zero (m : ℕ) :
    vagueTestSeq (S := S) (Nat.pair m 0) = cutoffCc m := by simp [vagueTestSeq]

private theorem vagueTestSeq_pair_succ (m j : ℕ) : vagueTestSeq (S := S) (Nat.pair m (j + 1)) =
      cutoffMul m (denseSeq C(S, ℝ) j) := by
  simp [vagueTestSeq]

variable [MeasurableSpace S] [BorelSpace S]

/-- The coordinates of a locally finite measure `μ` on `S`: the integral of each
`vagueTestSeq n` against `μ`. These coordinates give a countable family of real functions that
embeds the vague topology into `ℕ → ℝ`. -/
def vagueCoords (μ : LocallyFiniteMeasure S) : ℕ → ℝ :=
  fun n ↦ ∫ x, vagueTestSeq n x ∂(μ : Measure S)

omit [BorelSpace S] in
/-- Evaluation of `vagueCoords μ` at `n`: the integral over `S` of the `n`-th compactly supported
test `vagueTestSeq n` against the locally finite measure `μ`. -/
@[simp]
theorem vagueCoords_apply (μ : LocallyFiniteMeasure S) (n : ℕ) :
    vagueCoords μ n = ∫ x, vagueTestSeq n x ∂(μ : Measure S) :=
  (rfl)

omit [BorelSpace S] in
/-- The map `vagueCoords` is continuous for the vague topology on locally finite measures over
`S`, since each coordinate integrates a fixed compactly supported continuous function. -/
theorem continuous_vagueCoords : Continuous (vagueCoords (S := S)) :=
  continuous_pi fun n ↦ continuous_integral (vagueTestSeq n)

/-! ### Integral comparison on a compact set -/

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- If two compactly supported functions differ by at most `C` and agree off a compact set `K`,
their integrals differ by at most `C` times the mass of `K`. -/
private theorem abs_integral_sub_le {μ : Measure S} [IsFiniteMeasureOnCompacts μ]
    {f g : C_c(S, ℝ)} {C : ℝ} {K : Set S} (hK : IsCompact K)
    (hC : ∀ x, |f x - g x| ≤ C) (hfg : ∀ x ∉ K, f x = g x) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ C * μ.real K := by
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hsub : Integrable (fun x ↦ f x - g x) μ := f.integrable.sub g.integrable
  have habs : Integrable (fun x ↦ |f x - g x|) μ := hsub.abs
  have hzero : ∀ x ∉ K, |f x - g x| = 0 := fun x hx ↦ by simp [hfg x hx]
  calc
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| = |∫ x, (f x - g x) ∂μ| := by
      rw [integral_sub f.integrable g.integrable]
    _ ≤ ∫ x, |f x - g x| ∂μ := abs_integral_le_integral_abs
    _ = ∫ x in K, |f x - g x| ∂μ := by
      rw [← integral_indicator hKmeas]
      congr 1
      ext x
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, hzero x hx]
    _ ≤ ∫ _ in K, C ∂μ :=
      setIntegral_mono_on habs.integrableOn (integrableOn_const hK.measure_lt_top.ne) hKmeas
        fun x _ ↦ hC x
    _ = C * μ.real K := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- The mass of a set contained in the `m`-th exhaustion set is at most the integral of the
corresponding cut-off. -/
private theorem measureReal_le_integral_cutoff {μ : Measure S} [IsFiniteMeasureOnCompacts μ]
    {m : ℕ} {K : Set S} (hK : K ⊆ exhaustion m) :
    μ.real K ≤ ∫ x, cutoffCc (S := S) m x ∂μ := by
  have hKm : MeasurableSet (exhaustion (S := S) m) := (exhaustion.isCompact m).measurableSet
  have hfin : μ (exhaustion m) ≠ ∞ := (exhaustion.isCompact m).measure_lt_top.ne
  have h1 : μ.real K ≤ μ.real (exhaustion m) := measureReal_mono hK hfin
  have h2 : μ.real (exhaustion m) = ∫ _ in exhaustion m, (1 : ℝ) ∂μ := by
    simp
  have h3 : ∫ _ in exhaustion m, (1 : ℝ) ∂μ ≤ ∫ x in exhaustion m, cutoffCc m x ∂μ :=
    setIntegral_mono_on (integrableOn_const hfin) (cutoffCc m).integrable.integrableOn hKm
      fun x hx ↦ (cutoff_eqOn_one m hx).symm.le
  have h4 : ∫ x in exhaustion m, cutoffCc m x ∂μ ≤ ∫ x, cutoffCc m x ∂μ :=
    setIntegral_le_integral (cutoffCc m).integrable
      (Eventually.of_forall fun x ↦ cutoff_nonneg m x)
  exact h1.trans (h2.trans_le (h3.trans h4))

omit [T2Space S] [MeasurableSpace S] [BorelSpace S] in
/-- On a compact set, a continuous function is uniformly approximated by the dense sequence. -/
private theorem exists_denseSeq_approx (f : C(S, ℝ)) {K : Set S} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∃ j, ∀ x ∈ K, |denseSeq C(S, ℝ) j x - f x| < ε := by
  have : Nonempty C(S, ℝ) := ⟨0⟩
  have hnhds : {g : C(S, ℝ) | ∀ x ∈ K, |g x - f x| < ε} ∈ 𝓝 f := by
    have hU : {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ 𝓤 ℝ := dist_mem_uniformity hε
    have hent :
        {fg : C(S, ℝ) × C(S, ℝ) | ∀ x ∈ K, dist (fg.1 x) (fg.2 x) < ε} ∈ 𝓤 C(S, ℝ) :=
      ContinuousMap.hasBasis_compactConvergenceUniformity.mem_of_mem
        (i := (K, {p : ℝ × ℝ | dist p.1 p.2 < ε})) ⟨hK, hU⟩
    refine mem_of_superset (mem_nhds_left f hent) ?_
    intro g hg x hx
    simpa [Real.dist_eq, abs_sub_comm] using hg x hx
  have hcl : f ∈ closure (range (denseSeq C(S, ℝ))) := by
    rw [(denseRange_denseSeq C(S, ℝ)).closure_eq]
    exact mem_univ f
  obtain ⟨g, hg, j, rfl⟩ := mem_closure_iff_nhds.1 hcl _ hnhds
  exact ⟨j, hg⟩

omit [MeasurableSpace S] [BorelSpace S] in
/-- Multiplying by a cut-off and a uniform approximation yields a nearby test function. -/
private theorem abs_cutoff_mul_sub_le {m : ℕ} {f g : C(S, ℝ)} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : tsupport f ⊆ exhaustion m)
    (hg : ∀ x ∈ tsupport (cutoff (S := S) m), |g x - f x| ≤ ε) :
    ∀ x, |cutoff m x * g x - f x| ≤ ε := by
  intro x
  by_cases hx : x ∈ tsupport (cutoff (S := S) m)
  · have hmul : cutoff m x * f x = f x := by
      by_cases hxf : x ∈ tsupport f
      · simp [cutoff_eqOn_one m (hf hxf)]
      · simp [image_eq_zero_of_notMem_tsupport hxf]
    have habs : |cutoff m x * g x - f x| = |cutoff m x| * |g x - f x| := by
      conv_lhs => rw [← hmul]
      rw [← mul_sub, abs_mul]
    rw [habs]
    have hcut : |cutoff (S := S) m x| ≤ 1 := by
      rw [abs_of_nonneg (cutoff_nonneg m x)]
      exact cutoff_le_one m x
    exact (mul_le_mul hcut (hg x hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have hf0 : f x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hxf ↦
        hx (subset_tsupport _ (by
          have : cutoff (S := S) m x = 1 := cutoff_eqOn_one m (hf hxf)
          simp [this]))
    have hg0 : cutoff m x * g x = 0 := by
      simp [image_eq_zero_of_notMem_tsupport hx]
    simp [hf0, hg0, hε]

omit [MeasurableSpace S] [BorelSpace S] in
/-- If `f` is supported in the `m`-th exhaustion set, then `f` and the corresponding cut-off
multiple of a nearby continuous function agree off the support of the cut-off. -/
private theorem eq_cutoffMul_of_notMem_tsupport {m : ℕ} {f : C_c(S, ℝ)} (g : C(S, ℝ))
    (hf : tsupport f ⊆ exhaustion m) {x : S} (hx : x ∉ tsupport (cutoff (S := S) m)) :
    f x = cutoffMul m g x := by
  have hf0 : f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hxf ↦
      hx (subset_tsupport _ (by
        have : cutoff (S := S) m x = 1 := cutoff_eqOn_one m (hf hxf)
        simp [this]))
  have hg0 : cutoffMul m g x = 0 := by
    simp [cutoffMul, image_eq_zero_of_notMem_tsupport hx]
  simp [hf0, hg0]

/-! ### The countable family determines integrals -/

/-- If the countable test integrals converge, masses of a fixed compact set are eventually
bounded by a constant depending only on the limit. -/
private theorem exists_bound_measureReal_of_tendsto_vagueCoords {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteMeasure S} {μ : LocallyFiniteMeasure S}
    (h : Tendsto (vagueCoords ∘ μs) l (𝓝 (vagueCoords μ))) {K : Set S} (hK : IsCompact K) :
    ∃ M, 0 < M ∧ (μ : Measure S).real K ≤ M ∧
      ∀ᶠ i in l, (μs i : Measure S).real K ≤ M := by
  have hcoord (n : ℕ) :
      Tendsto (fun i ↦ ∫ x, vagueTestSeq n x ∂(μs i : Measure S)) l
        (𝓝 (∫ x, vagueTestSeq n x ∂(μ : Measure S))) :=
    (tendsto_pi_nhds.1 h) n
  obtain ⟨p, hp⟩ := exhaustion.exists_superset_of_isCompact hK
  have htend := hcoord (Nat.pair p 0)
  simp only [vagueTestSeq_pair_zero] at htend
  have hmass_ev : ∀ᶠ i in l, (μs i : Measure S).real K ≤
      ∫ x, cutoffCc p x ∂(μ : Measure S) + 1 := by
    have := htend.eventually
      (Metric.ball_mem_nhds (∫ x, cutoffCc p x ∂(μ : Measure S)) zero_lt_one)
    filter_upwards [this] with i hi
    have hle : (μs i : Measure S).real K ≤ ∫ x, cutoffCc p x ∂(μs i : Measure S) :=
      measureReal_le_integral_cutoff hp
    have : |∫ x, cutoffCc p x ∂(μs i : Measure S) -
        ∫ x, cutoffCc p x ∂(μ : Measure S)| < 1 := by
      simpa [Real.dist_eq] using hi
    linarith [abs_sub_lt_iff.1 this]
  refine ⟨max (∫ x, cutoffCc p x ∂(μ : Measure S) + 1) ((μ : Measure S).real K) + 1,
    by positivity, (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one), ?_⟩
  filter_upwards [hmass_ev] with i hi
  exact hi.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))

omit [MeasurableSpace S] [BorelSpace S] in
/-- If `f` is supported in the `m`-th exhaustion set, it is uniformly close to a member of
`vagueTestSeq` that agrees with it off the support of the corresponding cut-off. -/
private theorem exists_vagueTestSeq_approx (f : C_c(S, ℝ)) {m : ℕ}
    (hm : tsupport (f : S → ℝ) ⊆ exhaustion m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j, (∀ x, |f x - vagueTestSeq (Nat.pair m (j + 1)) x| ≤ δ) ∧
      ∀ x ∉ tsupport (cutoff (S := S) m), f x = vagueTestSeq (Nat.pair m (j + 1)) x := by
  obtain ⟨j, hj⟩ :=
    exists_denseSeq_approx f.toContinuousMap (isCompact_tsupport_cutoff (S := S) m) hδ
  refine ⟨j, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have := abs_cutoff_mul_sub_le (S := S) (m := m) (f := f.toContinuousMap)
      (g := denseSeq C(S, ℝ) j) hδ.le hm (fun y hy ↦ (hj y hy).le)
    simpa [vagueTestSeq_pair_succ, cutoffMul, abs_sub_comm] using this x
  · simpa [vagueTestSeq_pair_succ] using
      eq_cutoffMul_of_notMem_tsupport (denseSeq C(S, ℝ) j) hm hx

/-- If the integrals of the countable test family converge, then every compactly supported
integral converges. -/
private theorem tendsto_integral_of_tendsto_vagueCoords {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteMeasure S} {μ : LocallyFiniteMeasure S}
    (h : Tendsto (vagueCoords ∘ μs) l (𝓝 (vagueCoords μ))) (f : C_c(S, ℝ)) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure S)) l (𝓝 (∫ x, f x ∂(μ : Measure S))) := by
  have hcoord (n : ℕ) :
      Tendsto (fun i ↦ ∫ x, vagueTestSeq n x ∂(μs i : Measure S)) l
        (𝓝 (∫ x, vagueTestSeq n x ∂(μ : Measure S))) :=
    (tendsto_pi_nhds.1 h) n
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exhaustion.exists_superset_of_isCompact f.hasCompactSupport.isCompact
  obtain ⟨M, hMpos, hμM, hmass_ev⟩ :=
    exists_bound_measureReal_of_tendsto_vagueCoords h (isCompact_tsupport_cutoff (S := S) m)
  let δ := ε / (3 * M)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hMpos)
  obtain ⟨j, happrox, hfg⟩ := exists_vagueTestSeq_approx f hm hδ
  let g : C_c(S, ℝ) := vagueTestSeq (Nat.pair m (j + 1))
  have hcmp (ν : LocallyFiniteMeasure S)
      (hν : (ν : Measure S).real (tsupport (cutoff (S := S) m)) ≤ M) :
      |∫ x, f x ∂(ν : Measure S) - ∫ x, g x ∂(ν : Measure S)| ≤ δ * M := by
    refine (abs_integral_sub_le (isCompact_tsupport_cutoff m) happrox hfg).trans ?_
    exact mul_le_mul_of_nonneg_left hν hδ.le
  have hδM : δ * M = ε / 3 := by
    simp only [δ]
    field_simp [hMpos.ne']
  filter_upwards [hmass_ev, (hcoord (Nat.pair m (j + 1))).eventually
      (Metric.ball_mem_nhds (∫ x, g x ∂(μ : Measure S))
        (div_pos hε (by norm_num : (0 : ℝ) < 3)))] with i hi hgi
  have h1 := hcmp (μs i) hi
  have h2 := hcmp μ hμM
  have h3 : |∫ x, g x ∂(μs i : Measure S) - ∫ x, g x ∂(μ : Measure S)| < ε / 3 := by
    simpa [g, Real.dist_eq] using hgi
  have : |∫ x, f x ∂(μs i : Measure S) - ∫ x, f x ∂(μ : Measure S)| < ε := by
    calc
      |∫ x, f x ∂(μs i : Measure S) - ∫ x, f x ∂(μ : Measure S)|
          ≤ |∫ x, f x ∂(μs i : Measure S) - ∫ x, g x ∂(μs i : Measure S)| +
            |∫ x, g x ∂(μs i : Measure S) - ∫ x, g x ∂(μ : Measure S)| +
            |∫ x, g x ∂(μ : Measure S) - ∫ x, f x ∂(μ : Measure S)| := by
              linarith [abs_sub_le (∫ x, f x ∂(μs i : Measure S))
                (∫ x, g x ∂(μs i : Measure S)) (∫ x, f x ∂(μ : Measure S)),
                abs_sub_le (∫ x, g x ∂(μs i : Measure S))
                  (∫ x, g x ∂(μ : Measure S)) (∫ x, f x ∂(μ : Measure S))]
      _ < δ * M + ε / 3 + δ * M := by
            have := abs_sub_comm (∫ x, g x ∂(μ : Measure S)) (∫ x, f x ∂(μ : Measure S))
            linarith
      _ = ε := by rw [hδM]; ring
  simpa [Real.dist_eq] using this

/-- A family `μs` of locally finite measures on `S`, indexed along the filter `l`, converges
vaguely to `μ` if and only if `vagueCoords ∘ μs` converges to `vagueCoords μ`, that is, if and only
if the integrals of every member of the countable test family `vagueTestSeq` converge. -/
theorem tendsto_iff_forall_vagueTestSeq_integral_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteMeasure S} {μ : LocallyFiniteMeasure S} :
    Tendsto μs l (𝓝 μ) ↔ Tendsto (vagueCoords ∘ μs) l (𝓝 (vagueCoords μ)) := by
  refine ⟨fun h ↦ (continuous_vagueCoords.tendsto μ).comp h, fun h ↦ ?_⟩
  exact tendsto_iff_forall_integral_tendsto.2 fun f ↦
    tendsto_integral_of_tendsto_vagueCoords h f

/-- The vague topology on locally finite measures over `S` is induced by `vagueCoords`. -/
theorem isInducing_vagueCoords : IsInducing (vagueCoords (S := S)) := by
  refine isInducing_iff_nhds.2 fun μ ↦ le_antisymm ?_ ?_
  · exact (continuous_vagueCoords.tendsto μ).le_comap
  · intro s hs
    have htend : Tendsto id (comap (vagueCoords (S := S)) (𝓝 (vagueCoords μ))) (𝓝 μ) :=
      (tendsto_iff_forall_vagueTestSeq_integral_tendsto (μs := id) (μ := μ)).2 tendsto_comap
    exact htend.eventually hs

/-- A locally finite measure on `S` is determined by its coordinates `vagueCoords`. -/
theorem injective_vagueCoords : Injective (vagueCoords (S := S)) := by
  intro μ ν h
  refine ext (Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_)
  have hμ : Tendsto (fun _ : ℕ ↦ ∫ x, f x ∂(μ : Measure S)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure S))) := tendsto_const_nhds
  have hν : Tendsto (fun _ : ℕ ↦ ∫ x, f x ∂(μ : Measure S)) atTop
      (𝓝 (∫ x, f x ∂(ν : Measure S))) := by
    refine tendsto_integral_of_tendsto_vagueCoords (ι := ℕ) (l := atTop)
      (μs := fun _ ↦ μ) (μ := ν) ?_ f
    rw [show vagueCoords ∘ (fun _ : ℕ ↦ μ) = fun _ ↦ vagueCoords μ from rfl, h]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hμ hν

/-- The coordinates `vagueCoords` embed the locally finite measures on `S`, with the vague
topology, into `ℕ → ℝ` with the product topology. -/
theorem isEmbedding_vagueCoords : IsEmbedding (vagueCoords (S := S)) :=
  ⟨isInducing_vagueCoords, injective_vagueCoords⟩

/-- On a locally compact second countable Hausdorff space `S` with its Borel σ-algebra, the
vague topology on locally finite measures is second countable. -/
instance : SecondCountableTopology (LocallyFiniteMeasure S) :=
  isEmbedding_vagueCoords.secondCountableTopology

/-! ### Completeness -/

/-- Masses of a fixed compact set remain bounded along a sequence whose test coordinates are
Cauchy. -/
private theorem exists_bound_measureReal_of_cauchySeq_vagueCoords
    {μs : ℕ → LocallyFiniteMeasure S} (hμs : CauchySeq (vagueCoords ∘ μs)) (m : ℕ) :
    ∃ M, ∀ k, (μs k : Measure S).real (tsupport (cutoff (S := S) m)) ≤ M := by
  have hcoord (n : ℕ) : CauchySeq fun k ↦ ∫ x, vagueTestSeq n x ∂(μs k : Measure S) :=
    (Pi.uniformContinuous_proj (fun _ : ℕ ↦ ℝ) n).comp_cauchySeq hμs
  obtain ⟨p, hp⟩ := exhaustion.exists_superset_of_isCompact (isCompact_tsupport_cutoff (S := S) m)
  have hcut : CauchySeq fun k ↦ ∫ x, cutoffCc p x ∂(μs k : Measure S) := by
    simpa [vagueCoords, vagueTestSeq_pair_zero] using hcoord (Nat.pair p 0)
  obtain ⟨R, _, hR⟩ := cauchySeq_bdd hcut
  refine ⟨|∫ x, cutoffCc p x ∂(μs 0 : Measure S)| + R, fun k ↦ ?_⟩
  have hmass : (μs k : Measure S).real (tsupport (cutoff m)) ≤
      ∫ x, cutoffCc p x ∂(μs k : Measure S) :=
    measureReal_le_integral_cutoff hp
  have hdist : |∫ x, cutoffCc p x ∂(μs k : Measure S) -
      ∫ x, cutoffCc p x ∂(μs 0 : Measure S)| < R := by
    simpa [Real.dist_eq] using hR k 0
  have : ∫ x, cutoffCc p x ∂(μs k : Measure S) ≤
      |∫ x, cutoffCc p x ∂(μs 0 : Measure S)| + R := by
    linarith [abs_sub_lt_iff.1 hdist, le_abs_self (∫ x, cutoffCc p x ∂(μs 0 : Measure S))]
  exact hmass.trans this

/-- If the countable test integrals form a Cauchy sequence, then every compactly supported
integral is Cauchy. -/
private theorem cauchySeq_integral_of_cauchySeq_vagueCoords {μs : ℕ → LocallyFiniteMeasure S}
    (hμs : CauchySeq (vagueCoords ∘ μs)) (f : C_c(S, ℝ)) :
    CauchySeq fun k ↦ ∫ x, f x ∂(μs k : Measure S) := by
  have hcoord (n : ℕ) : CauchySeq fun k ↦ ∫ x, vagueTestSeq n x ∂(μs k : Measure S) :=
    (Pi.uniformContinuous_proj (fun _ : ℕ ↦ ℝ) n).comp_cauchySeq hμs
  obtain ⟨m, hm⟩ := exhaustion.exists_superset_of_isCompact f.hasCompactSupport.isCompact
  obtain ⟨M0, hM0⟩ := exists_bound_measureReal_of_cauchySeq_vagueCoords hμs m
  let M := max M0 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
  let δ := ε / (3 * M)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hMpos)
  obtain ⟨j, happrox, hfg⟩ := exists_vagueTestSeq_approx f hm hδ
  let g : C_c(S, ℝ) := vagueTestSeq (Nat.pair m (j + 1))
  have hcmp (k : ℕ) :
      |∫ x, f x ∂(μs k : Measure S) - ∫ x, g x ∂(μs k : Measure S)| ≤ δ * M := by
    refine (abs_integral_sub_le (isCompact_tsupport_cutoff m) happrox hfg).trans ?_
    exact mul_le_mul_of_nonneg_left ((hM0 k).trans (le_max_left _ _)) hδ.le
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hcoord (Nat.pair m (j + 1))) (ε / 3)
    (div_pos hε (by norm_num))
  refine ⟨N, fun a ha b hb ↦ ?_⟩
  have hδM : δ * M = ε / 3 := by
    simp only [δ]
    field_simp [hMpos.ne']
  have hmid : |∫ x, g x ∂(μs a : Measure S) - ∫ x, g x ∂(μs b : Measure S)| < ε / 3 := by
    simpa [g, Real.dist_eq] using hN a ha b hb
  have : |∫ x, f x ∂(μs a : Measure S) - ∫ x, f x ∂(μs b : Measure S)| < ε := by
    calc
      |∫ x, f x ∂(μs a : Measure S) - ∫ x, f x ∂(μs b : Measure S)|
          ≤ |∫ x, f x ∂(μs a : Measure S) - ∫ x, g x ∂(μs a : Measure S)| +
            |∫ x, g x ∂(μs a : Measure S) - ∫ x, g x ∂(μs b : Measure S)| +
            |∫ x, g x ∂(μs b : Measure S) - ∫ x, f x ∂(μs b : Measure S)| := by
              linarith [abs_sub_le (∫ x, f x ∂(μs a : Measure S))
                (∫ x, g x ∂(μs a : Measure S)) (∫ x, f x ∂(μs b : Measure S)),
                abs_sub_le (∫ x, g x ∂(μs a : Measure S))
                  (∫ x, g x ∂(μs b : Measure S)) (∫ x, f x ∂(μs b : Measure S))]
      _ < δ * M + ε / 3 + δ * M := by
            have := abs_sub_comm (∫ x, g x ∂(μs b : Measure S)) (∫ x, f x ∂(μs b : Measure S))
            linarith [hcmp a, hcmp b]
      _ = ε := by rw [hδM]; ring
  simpa [Real.dist_eq] using this

/-- A Cauchy sequence of locally finite measures, read in test coordinates, converges vaguely. -/
private theorem exists_tendsto_of_cauchySeq_vagueCoords {μs : ℕ → LocallyFiniteMeasure S}
    (hμs : CauchySeq (vagueCoords ∘ μs)) :
    ∃ μ : LocallyFiniteMeasure S, Tendsto μs atTop (𝓝 μ) := by
  have hcauchy_int (f : C_c(S, ℝ)) : CauchySeq fun k ↦ ∫ x, f x ∂(μs k : Measure S) :=
    cauchySeq_integral_of_cauchySeq_vagueCoords hμs f
  let Λf (f : C_c(S, ℝ)) : ℝ := limUnder atTop fun k ↦ ∫ x, f x ∂(μs k : Measure S)
  have hΛtendsto (f : C_c(S, ℝ)) :
      Tendsto (fun k ↦ ∫ x, f x ∂(μs k : Measure S)) atTop (𝓝 (Λf f)) :=
    (hcauchy_int f).tendsto_limUnder
  let Λlin : C_c(S, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := Λf
      map_add' := fun f g ↦ by
        have hadd : (fun k ↦ ∫ x, (f + g) x ∂(μs k : Measure S)) =
            fun k ↦ ∫ x, f x ∂(μs k : Measure S) + ∫ x, g x ∂(μs k : Measure S) := by
          ext k; exact integral_add f.integrable g.integrable
        have := ((hΛtendsto f).add (hΛtendsto g)).congr (fun k ↦ (congrFun hadd k).symm)
        exact tendsto_nhds_unique (hΛtendsto (f + g)) this
      map_smul' := fun c f ↦ by
        have hsmul : (fun k ↦ ∫ x, (c • f) x ∂(μs k : Measure S)) =
            fun k ↦ c • ∫ x, f x ∂(μs k : Measure S) := by
          ext k; exact integral_smul c f
        have := ((hΛtendsto f).const_smul c).congr (fun k ↦ (congrFun hsmul k).symm)
        exact tendsto_nhds_unique (hΛtendsto (c • f)) this }
  have hΛpos : ∀ f, 0 ≤ f → 0 ≤ Λf f := fun f hf ↦
    ge_of_tendsto (hΛtendsto f) (Eventually.of_forall fun k ↦ integral_nonneg hf)
  let Λ : C_c(S, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λlin hΛpos
  let μmeas : Measure S := RealRMK.rieszMeasure Λ
  let μ : LocallyFiniteMeasure S := mk μmeas
  refine ⟨μ, (tendsto_iff_forall_integral_tendsto).2 fun f ↦ ?_⟩
  have hΛeq : (Λ f : ℝ) = Λf f := rfl
  have : ∫ x, f x ∂μmeas = Λf f := by
    rw [RealRMK.integral_rieszMeasure, hΛeq]
  simpa [μ, this] using hΛtendsto f

/-- On a locally compact second countable Hausdorff space `S` with its Borel σ-algebra, the
vague topology on locally finite measures is completely metrizable, by pulling back the uniform
structure of `ℕ → ℝ` along `vagueCoords`. -/
instance : IsCompletelyMetrizableSpace (LocallyFiniteMeasure S) := by
  let : UniformSpace (LocallyFiniteMeasure S) :=
    Topology.IsEmbedding.comapUniformSpace (vagueCoords (S := S)) isEmbedding_vagueCoords
  have : (𝓤 (LocallyFiniteMeasure S)).IsCountablyGenerated := by
    have hU : 𝓤 (LocallyFiniteMeasure S) =
        comap (Prod.map (vagueCoords (S := S)) (vagueCoords (S := S))) (𝓤 (ℕ → ℝ)) :=
      rfl
    rw [hU]
    infer_instance
  have : T0Space (LocallyFiniteMeasure S) := isEmbedding_vagueCoords.t0Space
  have : CompleteSpace (LocallyFiniteMeasure S) := by
    refine UniformSpace.complete_of_cauchySeq_tendsto fun μs hμs ↦ ?_
    have hu := Embedding.to_isUniformEmbedding (vagueCoords (S := S)) isEmbedding_vagueCoords
    exact exists_tendsto_of_cauchySeq_vagueCoords (hu.uniformContinuous.comp_cauchySeq hμs)
  infer_instance

/-- **The space of locally finite measures is Polish** in the vague topology, on a locally compact
second countable Hausdorff space `S` with its Borel σ-algebra [Kallenberg, Lemma 4.5]. -/
instance polishSpace_locallyFiniteMeasure : PolishSpace (LocallyFiniteMeasure S) :=
  inferInstance

end TauCeti.LocallyFiniteMeasure
