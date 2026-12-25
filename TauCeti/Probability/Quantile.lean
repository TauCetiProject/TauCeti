/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.MeasureTheory.Function.Monotone
public import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
public import TauCeti.Probability.Cdf
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Topology.Order.Monotone.GeneralizedInverse

/-!
# The quantile function of a real law

The *quantile function*, or generalized inverse cumulative distribution function, of a measure
`μ` on `ℝ` sends a level `t` to the least point at which `ProbabilityTheory.cdf μ` reaches `t`:

`μ.quantile t = sInf {x | t ≤ cdf μ x}`.

Because `cdf μ` is monotone and right continuous with limits `0` at `-∞` and `1` at `+∞`, that
infimum is attained for every level `t` strictly between `0` and `1`, and the defining set is
exactly the closed ray to the right of the quantile. The quantile is therefore characterized by
the Galois property `μ.quantile t ≤ x ↔ t ≤ cdf μ x`. At levels `t ≤ 0` and `1 < t` the infimum
ranges over all of `ℝ` or over the empty set, so the value there is the junk value `0`. The
endpoint level `t = 1` is not junk: the quantile there is the least point of full cumulative mass
when such a point exists (for instance `(dirac a).quantile 1 = a`), and `0` when the law has
unbounded support to the right. The Galois characterization and its set-level and strict forms
hold at every positive level that the cumulative distribution function reaches: every level in
`Ioo 0 1`, and also the endpoint level `1` for a law reaching full cumulative mass, such as a law
carried by a finite set. The remaining inverse characterizations below use levels in `Ioo 0 1`,
which is also the interval the uniform law of inverse transform sampling is taken on.

The *upper quantile* `μ.upperQuantile t = sInf {x | t < cdf μ x}` uses the strict inequality
instead. Where `cdf μ` has a plateau at the level `t`, the lower and upper quantiles are the two
ends of that plateau; elsewhere they agree. The upper quantile is characterized through the left
limit of the cumulative distribution function: for a probability measure `μ` and a level
`0 < t < 1`, `x ≤ μ.upperQuantile t ↔ μ.real (Iio x) ≤ t`, which is why the quantiles of a law
pushed forward along a decreasing map are expressed through the upper quantile of the original
law. At interior levels the lower quantile is left continuous and the upper quantile right
continuous, and at both of them the level lies between the left limit and the value of the
cumulative distribution function.

The main result is **inverse transform sampling**: for a probability measure `μ` the quantile
function pushes the uniform law on the open unit interval forward to `μ`. It presents every real
law as the law of one explicit measurable function of a single uniform variable, and it is what
makes the monotone rearrangement of two real laws a transport plan between them.

## Main definitions

* `MeasureTheory.Measure.quantile` — the generalized inverse of the cumulative distribution
  function;
* `MeasureTheory.Measure.upperQuantile` — the upper generalized inverse, the right end of each
  plateau of the cumulative distribution function.

## Main statements

* `MeasureTheory.Measure.quantile_le_iff` — the Galois characterization of the quantile, with
  `MeasureTheory.Measure.setOf_le_cdf_eq_Ici` its set-level form and
  `MeasureTheory.Measure.lt_quantile_iff` its strict-inequality form, and
  `MeasureTheory.Measure.quantile_le_iff_of_nonempty`,
  `MeasureTheory.Measure.setOf_le_cdf_eq_Ici_of_nonempty` and
  `MeasureTheory.Measure.lt_quantile_iff_of_nonempty` their extensions to every positive level
  that the cumulative distribution function reaches;
* `MeasureTheory.Measure.cdf_le_iff_quantile_le` — reversed pointwise comparison of two cdfs is
  equivalent to pointwise comparison of their interior quantiles;
* `MeasureTheory.Measure.tendsto_of_mem_Icc_quantile_upperQuantile` — a family squeezed
  eventually between the approximating lower and upper quantiles converges when the limiting
  lower and upper quantiles agree;
* `MeasureTheory.Measure.tendsto_quantile_of_continuousWithinAt`,
  `MeasureTheory.Measure.tendsto_upperQuantile_of_continuousWithinAt`,
  `MeasureTheory.Measure.ae_tendsto_quantile_of_tendsto_cdf` and
  `MeasureTheory.Measure.ae_tendsto_upperQuantile_of_tendsto_cdf` — deduce lower- and
  upper-quantile convergence along an arbitrary filter from pointwise cdf convergence on a dense
  set, either at a continuity point of the limiting quantile or at almost every interior level;
* `MeasureTheory.Measure.tendsto_cdf_of_tendsto_quantile_of_continuousAt` and
  `MeasureTheory.Measure.tendsto_cdf_of_tendsto_upperQuantile_of_continuousAt` — conversely,
  lower- or upper-quantile convergence at a set of levels dense in `(0, 1)` gives cdf convergence
  at the continuity points of the limiting cdf; both are cases of
  `MeasureTheory.Measure.tendsto_cdf_of_mem_Icc_quantile_upperQuantile`, for points chosen between
  the lower and upper quantiles;
* `MeasureTheory.Measure.cdf_quantile` and `MeasureTheory.Measure.quantile_cdf` — the exact
  inverse laws, when the cumulative distribution function is continuous, respectively strictly
  increasing where its values lie strictly between `0` and `1`; together they give
  `MeasureTheory.Measure.quantile_lt_iff`, while `MeasureTheory.Measure.strictMonoOn_quantile`
  follows from the first and `MeasureTheory.Measure.continuousOn_quantile` from the second
  alone, so that it also covers laws with atoms;
* `MeasureTheory.Measure.cdf_quantile_of_noAtoms` and
  `MeasureTheory.Measure.strictMonoOn_quantile_of_noAtoms` — the same two statements for an
  atomless law, without a continuity hypothesis;
* `MeasureTheory.Measure.quantile_eq_of_cdf_eq` and
  `MeasureTheory.Measure.upperQuantile_eq_of_cdf_eq` — invert an interior cdf value under strict
  monotonicity;
* `MeasureTheory.Measure.quantile_eq_of_le_cdf_iff` — two quantiles agree when their defining cdf
  level sets agree;
* `MeasureTheory.Measure.tendsto_quantile_nhdsGT_zero_of_cdf_pos` and
  `MeasureTheory.Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one` — the infinite endpoint
  limits when the cdf is everywhere positive or everywhere less than one, respectively;
* `MeasureTheory.Measure.tendsto_quantile_nhdsGT_zero` and
  `MeasureTheory.Measure.tendsto_quantile_nhdsLT_one` — the one-sided limits are the infimum and
  supremum of the topological support, including unbounded supports;
* `MeasureTheory.Measure.tendsto_quantile_nhdsGT_zero_of_ae_le_of_cdf_pos` and
  `MeasureTheory.Measure.tendsto_quantile_nhdsLT_one_of_ae_le_of_cdf_lt_one` — the finite endpoint
  limits from almost-sure bounds and strict cdf inequalities toward the support interior;
* `MeasureTheory.Measure.tendsto_upperQuantile_nhdsGT_zero` and
  `MeasureTheory.Measure.tendsto_upperQuantile_nhdsLT_one` — the upper quantile has the infimum
  and supremum of the topological support as its one-sided endpoint limits;
* `MeasureTheory.Measure.quantile_map_abs` — the quantile of the image of a symmetric law under
  absolute value;
* `MeasureTheory.Measure.le_upperQuantile_iff` and `MeasureTheory.Measure.upperQuantile_lt_iff`
  — the characterization of the upper quantile through the mass strictly to the left of a point;
* `MeasureTheory.Measure.measureReal_Iio_quantile_le` and `MeasureTheory.Measure.le_cdf_quantile`
  — the level lies between the left limit and the value of the cumulative distribution function
  at the quantile, with the same bounds at the upper quantile; for an atomless law
  `MeasureTheory.Measure.cdf_quantile_of_noAtoms` gives equality;
* `Set.OrdConnected.quantile_mem` and `Set.OrdConnected.upperQuantile_mem` — interior quantiles
  lie in every interval carrying the full mass of the measure;
* `MeasureTheory.Measure.quantile_le_upperQuantile` and
  `MeasureTheory.Measure.upperQuantile_le_quantile` — the two quantile functions interleave, and
  `MeasureTheory.Measure.upperQuantile_eq_quantile_of_continuousWithinAt` and
  `MeasureTheory.Measure.upperQuantile_eq_quantile_of_continuousWithinAt_Iio` — they agree where
  the lower quantile is right continuous or the upper quantile is left continuous;
* `MeasureTheory.Measure.upperQuantile_ae_eq_quantile` — the two quantiles agree almost
  everywhere on `(0, 1)`;
* `MeasureTheory.Measure.upperQuantile_zero_of_tendsto_quantile` and
  `MeasureTheory.Measure.quantile_one_of_tendsto_upperQuantile` — the right limit of the lower
  quantile at `0` determines the upper quantile there, and the left limit of the upper quantile
  at `1` determines the lower quantile there;
* `MeasureTheory.Measure.mem_Icc_quantile_upperQuantile_iff` — a point lies between the lower and
  upper quantiles exactly when the corresponding closed rays carry the prescribed masses;
* `MeasureTheory.Measure.continuousWithinAt_Iio_quantile` and
  `MeasureTheory.Measure.continuousWithinAt_Ioi_upperQuantile` — left continuity of the lower
  and right continuity of the upper quantile;
* `MeasureTheory.Measure.measurable_quantile` — the quantile function is measurable;
* `MeasureTheory.Measure.measurable_uncurry_quantile_probabilityMeasure` — joint measurability of
  the quantile in a probability law and an arbitrary level, with
  `MeasureTheory.Measure.measurable_quantile_cdf_family` its parameterized-family form;
* `MeasureTheory.Measure.measurable_upperQuantile_probabilityMeasure` — joint measurability of
  the upper quantile in a probability law and an interior level, with
  `MeasureTheory.Measure.measurable_upperQuantile_cdf_family` its parameterized-family form;
* `MeasureTheory.Measure.map_quantile_volume_Ioo` — inverse transform sampling: the quantile
  function pushes the uniform law on `Ioo 0 1` forward to the original law, packaged as
  `MeasureTheory.Measure.measurePreserving_quantile`, with
  `MeasureTheory.Measure.measurePreserving_quantile_unitInterval` its form on `unitInterval`, and
  `MeasureTheory.Measure.map_pi_quantile_volume_Ioo` its version for a sample of independent
  coordinates;
* `MeasureTheory.Measure.setIntegral_comp_quantile_eq_integral` — the integral over the levels of
  a function composed with the quantile function is its integral against the law;
* `MeasureTheory.Measure.setIntegral_quantile_eq_integral` — the average of the quantile function
  over the levels is the mean, with integrability characterized by
  `MeasureTheory.Measure.integrableOn_quantile_iff`. For an integrable law,
  `MeasureTheory.Measure.integrableOn_quantile_Icc` gives integrability on the closed interval
  `[0, 1]`. If only the negative part of the law is
  integrable, `MeasureTheory.Measure.integrableOn_quantile_Ioo_zero` still gives integrability on
  the levels `Ioo 0 t` for `t < 1`;
* `MeasureTheory.Measure.setIntegral_quantile_add_setIntegral_quantile_eq_integral` — the lower
  quantile integral `∫ u in Ioo 0 p, μ.quantile u` and the upper one at the same level add up to
  the mean, so for laws with equal means comparing either one compares the other;
* `MeasureTheory.Measure.quantile_map_volume_Ioo_ae` — conversely, the law of a monotone function
  of a uniform variable has that function as its quantile function, almost everywhere;
* `MeasureTheory.Measure.cdf_map_eq_volume_restrict` — the probability integral transform for an
  atomless real law;
* `MeasureTheory.Measure.cdf_quantile_ae` and
  `MeasureTheory.Measure.quantile_cdf_ae` — the two almost-everywhere inverse laws, the first
  for an atomless law and the second for every law;
* `MeasureTheory.Measure.realMod0MeasureIso` — for an atomless real law, the pair
  (`cdf ν`, `ν.quantile`) as a `TauCeti.Mod0MeasureIso` between `ν` and Lebesgue measure
  restricted to `[0, 1]`.

## References

* R. B. Nelsen, *An Introduction to Copulas*, Springer 2006, §2.3, for the generalized inverse
  and its Galois property.
* P. Embrechts and M. Hofert, *A note on generalized inverses*, Mathematical Methods of
  Operations Research 77 (2013), 423--432.

## Adapted from

The probability integral transform `cdf_map_eq_volume_restrict`, the inverse laws
`cdf_quantile_ae` and `quantile_cdf_ae`, the inverse transform sampling theorem
`map_quantile_volume_Ioo` and the resulting `realMod0MeasureIso` instance are adapted from
Cameron Freer's independent implementation in `Graphon/MeasureIso.lean` at commit
`9f7be59fa754d260a544b4cfd83d6a5b94f7552e`:
<https://github.com/cameronfreer/graphon/commit/9f7be59fa754d260a544b4cfd83d6a5b94f7552e>,
where they appear as `cdf_map_eq_volume_restrict`, `cdf_cdfQuantile_ae`,
`cdfQuantile_cdf_ae`, `map_cdfQuantile_volume_restrict` and `realMod0MeasureIso`, with the
generalized inverse called `cdfQuantile` rather than `quantile`; the graphon-specific packaging
was removed. The original work is copyright Cameron Freer and licensed under Apache 2.0.

The dense-CDF quantile convergence criteria
`tendsto_of_mem_Icc_quantile_upperQuantile`, `tendsto_quantile_of_continuousWithinAt` and
`ae_tendsto_quantile_of_tendsto_cdf`, and their upper-quantile adaptations, are adapted from
`BGW.Probability.RealCoupling.tendsto_quantile_of_continuousWithinAt` and its use in
`exists_real_coupling` in Igor Kortchemski's
`BGW/Probability/SkorokhodRepresentationReal.lean` in random-trees-lean v1.0.1 (commit
`3fe0ebb65a83f140bcdc288df6a00d659476cba3`).

The measure-preserving equivalence that this file realizes on the real line is the classical
transport of an atomless standard-Borel space to the unit interval, proved as Theorem A.7 in
S. Janson, *Graphons, cut norm and distance, couplings and rearrangements*, Arkiv för
Matematik 52 (2014); see also `TauCeti.MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval`
in `TauCeti.MeasureTheory.Measure.AtomlessStandardBorel`, which composes it with
`MeasurableEmbedding.mod0MeasureIso` along `embeddingReal`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function Topology

namespace MeasureTheory.Measure

/-- The **quantile function** of a measure on `ℝ`: the least point at which its cumulative
distribution function reaches the level `t`.

This is the honest generalized inverse of `ProbabilityTheory.cdf μ` for `t` in `Set.Ioo 0 1`. At
levels `t ≤ 0` and `1 < t` the defining infimum ranges over all of `ℝ` or over the empty set, and
the value is the junk value `0` (`quantile_of_nonpos`, `quantile_of_one_lt`). At the endpoint
level `t = 1` the value is the least point where the cumulative distribution function reaches `1`
if there is one, and `0` otherwise. -/
def quantile (μ : Measure ℝ) (t : ℝ) : ℝ := sInf {x : ℝ | t ≤ cdf μ x}

/-- The quantile function is the infimum of the points at which the cumulative distribution
function reaches the level. The definition's body is not exposed, so this is the lemma downstream
modules should rewrite with. -/
theorem quantile_def (μ : Measure ℝ) (t : ℝ) :
    μ.quantile t = sInf {x : ℝ | t ≤ cdf μ x} := (rfl)

/-- Quantiles of two measures at two levels agree when the corresponding cdf level sets agree. -/
theorem quantile_eq_of_le_cdf_iff (ν μ : Measure ℝ) {u t : ℝ}
    (h : ∀ x, u ≤ cdf ν x ↔ t ≤ cdf μ x) : ν.quantile u = μ.quantile t := by
  rw [quantile_def, quantile_def]
  apply congrArg sInf
  ext x
  exact h x

variable {t x : ℝ}

/-- At a nonpositive level the quantile function takes the junk value `0`: every point has
cumulative mass at least the level. -/
@[simp]
theorem quantile_of_nonpos (μ : Measure ℝ) (ht : t ≤ 0) : μ.quantile t = 0 := by
  have hset : {x : ℝ | t ≤ cdf μ x} = univ := eq_univ_of_forall fun x ↦ ht.trans (cdf_nonneg μ x)
  rw [quantile_def, hset, Real.sInf_univ]

/-- Above the level `1` the quantile function takes the junk value `0`: no point has cumulative
mass that large. -/
@[simp]
theorem quantile_of_one_lt (μ : Measure ℝ) (ht : 1 < t) : μ.quantile t = 0 := by
  have hset : {x : ℝ | t ≤ cdf μ x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ absurd (hx.trans (cdf_le_one μ x)) (not_le.2 ht)
  rw [quantile_def, hset, Real.sInf_empty]

/-- The zero measure has quantile zero at every level, including the endpoint levels. -/
@[simp]
theorem quantile_zero (t : ℝ) : (0 : Measure ℝ).quantile t = 0 := by
  rcases le_or_gt t 0 with h0 | h0
  · exact quantile_of_nonpos 0 h0
  rcases le_or_gt t 1 with h1 | h1
  · have hset : {x : ℝ | t ≤ cdf (0 : Measure ℝ) x} = Ici 0 := by
      ext x
      by_cases hx : 0 ≤ x <;> simp [cdf_zero, hx, h0, h1]
    rw [quantile_def, hset, csInf_Ici]
  · exact quantile_of_one_lt 0 h1

/-- **The quantile of a symmetric fold.** At a positive level `u`, the quantile of the image of a
symmetric law `μ` (of mass `1`, or the zero measure) under absolute value is the quantile of `μ`
at level `(1 + u) / 2`. -/
theorem quantile_map_abs (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] [μ.IsNegInvariant]
    {u : ℝ} (hu : 0 < u) : (μ.map (|·|)).quantile u = μ.quantile ((1 + u) / 2) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | h
  · simp
  refine quantile_eq_of_le_cdf_iff _ _ fun x => ?_
  rcases le_or_gt 0 x with hx | hx
  · rw [μ.cdf_map_abs_of_isNegInvariant hx]
    constructor <;> intro h <;> linarith
  · rw [μ.cdf_map_abs_of_neg hx]
    -- Below `0`, the cdf of a symmetric law is at most `1 / 2`.
    have hle : cdf μ x ≤ 1 - cdf μ x := by
      rw [← μ.measureReal_Iio_neg x, cdf_eq_real]
      exact measureReal_mono (Iic_subset_Iio.2 (by linarith))
    constructor <;> intro h <;> linarith

/-- The Galois characterization of the quantile at a positive level that some point reaches. This
covers the endpoint level `1` for a law reaching full cumulative mass, such as a law carried by a
finite set. -/
theorem quantile_le_iff_of_nonempty (μ : Measure ℝ) (h0 : 0 < t)
    (hne : {x : ℝ | t ≤ cdf μ x}.Nonempty) : μ.quantile t ≤ x ↔ t ≤ cdf μ x := by
  rw [quantile_def]
  exact (monotone_cdf μ).csInf_setOf_le_le_iff
    (isRightContinuous_iff_continuousWithinAt_Ici.2 (cdf μ).right_continuous) hne
    (bddBelow_setOf_le_cdf μ h0)

/-- The cumulative distribution function at the quantile reaches the level whenever some point
reaches it, the endpoint level `1` included. -/
theorem le_cdf_quantile_of_nonempty (μ : Measure ℝ) (hne : {x : ℝ | t ≤ cdf μ x}.Nonempty) :
    t ≤ cdf μ (μ.quantile t) := by
  rcases le_or_gt t 0 with h0 | h0
  · exact h0.trans (cdf_nonneg μ _)
  · exact (quantile_le_iff_of_nonempty μ h0 hne).1 le_rfl

/-- The cumulative distribution function at the quantile reaches every level strictly below
`1`. -/
theorem le_cdf_quantile (μ : Measure ℝ) (h1 : t < 1) : t ≤ cdf μ (μ.quantile t) :=
  le_cdf_quantile_of_nonempty μ (nonempty_setOf_le_cdf μ h1)

/-- **The Galois characterization of the quantile.** For a level strictly between `0` and `1`,
the quantile lies below a point exactly when the cumulative distribution function at that point
reaches the level. -/
@[simp]
theorem quantile_le_iff (μ : Measure ℝ) (h0 : 0 < t) (h1 : t < 1) :
    μ.quantile t ≤ x ↔ t ≤ cdf μ x :=
  quantile_le_iff_of_nonempty μ h0 (nonempty_setOf_le_cdf μ h1)

/-- Reversed pointwise comparison of the cdfs of two real measures is equivalent to pointwise
comparison of their quantiles at every level strictly between zero and one. -/
theorem cdf_le_iff_quantile_le (μ ν : Measure ℝ) :
    (∀ x, cdf ν x ≤ cdf μ x) ↔
      ∀ u, 0 < u → u < 1 → μ.quantile u ≤ ν.quantile u := by
  refine ⟨fun hcdf u hu0 hu1 ↦ ?_, fun hquant x ↦ le_of_not_gt fun hlt ↦ ?_⟩
  · rw [Measure.quantile_le_iff μ hu0 hu1]
    exact (Measure.le_cdf_quantile ν hu1).trans (hcdf _)
  · obtain ⟨u, hμu, huν⟩ := exists_between hlt
    have hu0 : 0 < u := (cdf_nonneg μ x).trans_lt hμu
    have hu1 : u < 1 := huν.trans_le (cdf_le_one ν x)
    exact hμu.not_ge ((Measure.quantile_le_iff μ hu0 hu1).1
      ((hquant u hu0 hu1).trans ((Measure.quantile_le_iff ν hu0 hu1).2 huν.le)))

/-- The set of points whose cumulative mass reaches a positive level that some point reaches is
the closed ray to the right of the quantile at that level, the endpoint level `1` included. -/
theorem setOf_le_cdf_eq_Ici_of_nonempty (μ : Measure ℝ) (h0 : 0 < t)
    (hne : {x : ℝ | t ≤ cdf μ x}.Nonempty) : {x : ℝ | t ≤ cdf μ x} = Ici (μ.quantile t) := by
  ext x
  exact (quantile_le_iff_of_nonempty μ h0 hne).symm

/-- The set of points whose cumulative mass reaches a level strictly between `0` and `1` is the
closed ray to the right of the quantile at that level. -/
theorem setOf_le_cdf_eq_Ici (μ : Measure ℝ) (h0 : 0 < t) (h1 : t < 1) :
    {x : ℝ | t ≤ cdf μ x} = Ici (μ.quantile t) :=
  setOf_le_cdf_eq_Ici_of_nonempty μ h0 (nonempty_setOf_le_cdf μ h1)

/-- At a positive level that some point reaches, the endpoint level `1` included, a point lies
strictly below the quantile exactly when its cumulative mass has not yet reached that level. -/
theorem lt_quantile_iff_of_nonempty (μ : Measure ℝ) (h0 : 0 < t)
    (hne : {x : ℝ | t ≤ cdf μ x}.Nonempty) : x < μ.quantile t ↔ cdf μ x < t := by
  simpa only [not_le] using (quantile_le_iff_of_nonempty (x := x) μ h0 hne).not

/-- A point lies strictly below the quantile at a level exactly when its cumulative mass has not
yet reached that level. -/
@[simp]
theorem lt_quantile_iff (μ : Measure ℝ) (h0 : 0 < t) (h1 : t < 1) :
    x < μ.quantile t ↔ cdf μ x < t :=
  lt_quantile_iff_of_nonempty μ h0 (nonempty_setOf_le_cdf μ h1)

/-- For a probability measure, a point lies strictly below the quantile at the level `1 - t` exactly
when the mass to its right is larger than `t`. -/
theorem lt_quantile_one_sub_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : 0 < t)
    (h1 : t < 1) : x < μ.quantile (1 - t) ↔ t < μ.real (Ioi x) := by
  rw [measureReal_Ioi_eq_one_sub_cdf, lt_quantile_iff μ (by linarith) (by linarith), lt_sub_comm]

/-- If the cdf is everywhere positive, quantiles tend to minus infinity as the level decreases
to zero. -/
theorem tendsto_quantile_nhdsGT_zero_of_cdf_pos (μ : Measure ℝ)
    (hpos : ∀ x, 0 < cdf μ x) :
    Tendsto (fun u ↦ (μ.quantile u : EReal)) (𝓝[>] 0) (𝓝 ⊥) := by
  apply EReal.tendsto_coe_nhds_bot_iff.mpr
  refine tendsto_atBot.mpr fun b ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT (hpos b)] with u hu
  exact (quantile_le_iff μ hu.1 (hu.2.trans_le (cdf_le_one μ b))).mpr hu.2.le

/-- If the cdf is strictly increasing, quantiles tend to minus infinity as the level decreases
to zero. -/
theorem tendsto_quantile_nhdsGT_zero_of_strictMono_cdf (μ : Measure ℝ)
    (hμ : StrictMono (cdf μ)) :
    Tendsto (fun u ↦ (μ.quantile u : EReal)) (𝓝[>] 0) (𝓝 ⊥) :=
  tendsto_quantile_nhdsGT_zero_of_cdf_pos μ fun x ↦
    (cdf_nonneg μ (x - 1)).trans_lt (hμ (by linarith))

/-- If the cdf is everywhere less than one, quantiles tend to plus infinity as the level increases
to one. -/
theorem tendsto_quantile_nhdsLT_one_of_cdf_lt_one (μ : Measure ℝ)
    (hlt : ∀ x, cdf μ x < 1) :
    Tendsto (fun u ↦ (μ.quantile u : EReal)) (𝓝[<] 1) (𝓝 ⊤) := by
  apply EReal.tendsto_coe_nhds_top_iff.mpr
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [Ioo_mem_nhdsLT (hlt b)] with u hu
  exact ((lt_quantile_iff μ ((cdf_nonneg μ b).trans_lt hu.1) hu.2).mpr hu.1).le

/-- If the cdf is strictly increasing, quantiles tend to plus infinity as the level increases
to one. -/
theorem tendsto_quantile_nhdsLT_one_of_strictMono_cdf (μ : Measure ℝ)
    (hμ : StrictMono (cdf μ)) :
    Tendsto (fun u ↦ (μ.quantile u : EReal)) (𝓝[<] 1) (𝓝 ⊤) :=
  tendsto_quantile_nhdsLT_one_of_cdf_lt_one μ fun x ↦
    (hμ (by linarith : x < x + 1)).trans_le (cdf_le_one μ (x + 1))

/-- The quantile function is monotone on the positive levels that the cumulative distribution
function reaches, which include the endpoint level `1` for a law reaching full cumulative mass. -/
theorem monotoneOn_quantile_of_nonempty (μ : Measure ℝ) :
    MonotoneOn μ.quantile {t | 0 < t ∧ {x : ℝ | t ≤ cdf μ x}.Nonempty} := by
  rintro s ⟨hs0, hs⟩ t ⟨_, ht⟩ hst
  exact (quantile_le_iff_of_nonempty μ hs0 hs).mpr (hst.trans (le_cdf_quantile_of_nonempty μ ht))

/-- The quantile function is monotone on the levels where it is the honest generalized
inverse. -/
theorem monotoneOn_quantile (μ : Measure ℝ) : MonotoneOn μ.quantile (Ioo 0 1) :=
  (monotoneOn_quantile_of_nonempty μ).mono fun _ ht ↦ ⟨ht.1, nonempty_setOf_le_cdf μ ht.2⟩

/-- The mass strictly to the left of the quantile does not exceed the level: every point below
the quantile has cumulative mass below the level. For `0 < t < 1`, together with
`le_cdf_quantile` this traps the level between the left limit and the value of the cumulative
distribution function at the quantile; the mass bound itself holds for every positive level. -/
theorem measureReal_Iio_quantile_le (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] (h0 : 0 < t) :
    μ.real (Iio (μ.quantile t)) ≤ t := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | h
  · simpa using h0.le
  rcases lt_or_ge t 1 with h1 | h1
  · exact (measureReal_Iio_le_iff_forall_cdf_le μ).mpr fun _ hy ↦
      ((lt_quantile_iff μ h0 h1).mp hy).le
  · exact measureReal_le_one.trans h1

/-- The cumulative distribution function at the quantile is exactly the level when the law has no
atom at the quantile. -/
theorem cdf_quantile' (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : 0 < t) (h1 : t < 1)
    (h : μ {μ.quantile t} = 0) : cdf μ (μ.quantile t) = t := by
  refine le_antisymm ?_ (le_cdf_quantile μ h1)
  rw [cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' h)]
  exact measureReal_Iio_quantile_le μ h0

/-- For a law with continuous cumulative distribution function, the quantile is an exact right
inverse of the cumulative distribution function at every level strictly between `0` and `1`. -/
@[simp]
theorem cdf_quantile (μ : Measure ℝ) (hμ : Continuous (cdf μ)) (h0 : 0 < t) (h1 : t < 1) :
    cdf μ (μ.quantile t) = t := by
  refine le_antisymm ?_ (le_cdf_quantile μ h1)
  -- To the left of the quantile the cumulative distribution function stays below `t`, so by
  -- continuity it is at most `t` at the quantile itself.
  refine le_of_tendsto ((hμ.tendsto _).mono_left (nhdsWithin_le_nhds (s := Iio (μ.quantile t))))
    ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ((lt_quantile_iff μ h0 h1).1 hy).le

/-- For a law with continuous cumulative distribution function, the quantile function is strictly
increasing on the levels strictly between `0` and `1`. -/
theorem strictMonoOn_quantile (μ : Measure ℝ) (hμ : Continuous (cdf μ)) :
    StrictMonoOn μ.quantile (Ioo 0 1) := fun s hs t ht hst => by
  rwa [lt_quantile_iff μ ht.1 ht.2, cdf_quantile μ hμ hs.1 hs.2]

/-- For an atomless law the quantile is an exact right inverse of the cumulative distribution
function at every level strictly between `0` and `1`. -/
@[simp]
theorem cdf_quantile_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h0 : 0 < t) (h1 : t < 1) : cdf μ (μ.quantile t) = t :=
  cdf_quantile' μ h0 h1 (measure_singleton _)

/-- For an atomless law the quantile function is strictly increasing on the levels strictly
between `0` and `1`. -/
theorem strictMonoOn_quantile_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : StrictMonoOn μ.quantile (Ioo 0 1) :=
  strictMonoOn_quantile μ (continuous_cdf_of_noAtoms μ)

/-- If the cumulative distribution function is strictly increasing where its values lie strictly
between `0` and `1`, the quantile is a left inverse of it there. -/
@[simp]
theorem quantile_cdf (μ : Measure ℝ) (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1))
    (hx : cdf μ x ∈ Ioo 0 1) : μ.quantile (cdf μ x) = x := by
  refine le_antisymm ((quantile_le_iff μ hx.1 hx.2).2 le_rfl) (not_lt.1 fun h => ?_)
  have hle := le_cdf_quantile μ hx.2
  have hq : cdf μ (μ.quantile (cdf μ x)) ∈ Ioo 0 1 :=
    ⟨hx.1.trans_le hle, (monotone_cdf μ h.le).trans_lt hx.2⟩
  exact (hmono hq hx h).not_ge hle

/-- A point whose cumulative mass is an interior level is the quantile at that level, when
its cumulative distribution function is strictly increasing on interior levels. -/
theorem quantile_eq_of_cdf_eq (μ : Measure ℝ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1))
    (hx : cdf μ x = t) (ht : t ∈ Ioo 0 1) : μ.quantile t = x :=
  (congrArg μ.quantile hx).symm.trans (quantile_cdf μ hmono (by rw [hx]; exact ht))

/-- The strict form of `MeasureTheory.Measure.quantile_le_iff`, for a law whose cumulative
distribution function is continuous, and strictly increasing where its values lie strictly between
`0` and `1`. -/
theorem quantile_lt_iff (μ : Measure ℝ) (hμ : Continuous (cdf μ))
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) (h0 : 0 < t) (h1 : t < 1) :
    μ.quantile t < x ↔ t < cdf μ x := by
  have hq := cdf_quantile μ hμ h0 h1
  refine ⟨fun h => ?_, fun h => not_le.1 fun hx => ?_⟩
  · rcases lt_or_ge (cdf μ x) 1 with hx1 | hx1
    · have hle : t ≤ cdf μ x := hq ▸ monotone_cdf μ h.le
      rw [← hq]
      exact hmono (by rw [mem_preimage, hq]; exact ⟨h0, h1⟩) ⟨h0.trans_le hle, hx1⟩ h
    · exact h1.trans_le hx1
  · exact (hq ▸ monotone_cdf μ hx).not_gt h

/-- If the cdf is strictly increasing on an interval containing all interior quantiles,
the quantile is continuous on the interior levels, even when the law has atoms. -/
theorem continuousOn_quantile_of_strictMonoOn (μ : Measure ℝ) {s : Set ℝ}
    (hs : s.OrdConnected) (hmono : StrictMonoOn (cdf μ) s)
    (hq : MapsTo μ.quantile (Ioo 0 1) s) : ContinuousOn μ.quantile (Ioo 0 1) := by
  intro u hu
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha' := (lt_quantile_iff μ hu.1 hu.2).1 ha
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ha')] with v hv hav
    exact (lt_quantile_iff μ hv.1 hv.2).2 hav
  · by_cases hbound : ∀ v ∈ Ioo 0 1, μ.quantile v < b
    · filter_upwards [self_mem_nhdsWithin] with v hv using hbound v hv
    push Not at hbound
    obtain ⟨v, hv, hbv⟩ := hbound
    obtain ⟨c, hqc, hcb⟩ := exists_between hb
    have hcs : c ∈ s := hs.out (hq hu) (hq hv) ⟨hqc.le, hcb.le.trans hbv⟩
    have hc : u < cdf μ c := (le_cdf_quantile μ hu.2).trans_lt (hmono (hq hu) hcs hqc)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc)] with w hw hwc
    exact ((quantile_le_iff μ hw.1 hw.2).2 hwc.le).trans_lt hcb

/-- For a law whose cumulative distribution function is strictly increasing where its values lie
strictly between `0` and `1`, the quantile function is continuous on the levels strictly between
`0` and `1`, even when the law has atoms. -/
theorem continuousOn_quantile (μ : Measure ℝ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) :
    ContinuousOn μ.quantile (Ioo 0 1) := by
  intro u hu
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha' := (lt_quantile_iff μ hu.1 hu.2).1 ha
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ha')] with v hv hav
    exact (lt_quantile_iff μ hv.1 hv.2).2 hav
  · obtain ⟨c, hqc, hcb⟩ := exists_between hb
    have hc : u < cdf μ c := by
      refine ((le_cdf_quantile μ hu.2).trans (monotone_cdf μ hqc.le)).lt_of_ne fun h ↦ ?_
      have hq : cdf μ (μ.quantile u) = u :=
        ((monotone_cdf μ hqc.le).trans_eq h.symm).antisymm (le_cdf_quantile μ hu.2)
      exact (hmono (by rwa [mem_preimage, hq]) (by rwa [mem_preimage, ← h]) hqc).ne (hq.trans h)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hc)] with w hw hwc
    exact ((quantile_le_iff μ hw.1 hw.2).2 hwc.le).trans_lt hcb

/-- The quantile function is left continuous at every level below `1`: at levels `t ≤ 0` it is the
constant junk value `0` to the left of `t`. -/
theorem continuousWithinAt_Iio_quantile (μ : Measure ℝ) (h1 : t < 1) :
    ContinuousWithinAt μ.quantile (Iio t) t := by
  rcases le_or_gt t 0 with h0 | h0
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s hs ↦ ?_) ?_
    · exact quantile_of_nonpos μ (hs.out.le.trans h0)
    · exact quantile_of_nonpos μ h0
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- Below the quantile at `t` the cumulative mass is below `t`, so every level strictly between
    -- that mass and `t` already has its quantile above `a`.
    have ha' : max (cdf μ a) 0 < t := max_lt ((lt_quantile_iff μ h0 h1).mp ha) h0
    filter_upwards [Ioo_mem_nhdsLT ha'] with s hs
    exact (lt_quantile_iff μ ((le_max_right _ _).trans_lt hs.1) (hs.2.trans h1)).mpr
      ((le_max_left _ _).trans_lt hs.1)
  · filter_upwards [Ioo_mem_nhdsLT h0] with s hs
    exact (monotoneOn_quantile μ ⟨hs.1, hs.2.trans h1⟩ ⟨h0, h1⟩ hs.2.le).trans_lt hb

/-! ### The upper quantile -/

/-- The **upper quantile function** of a measure on `ℝ`: the infimum of the points at which its
cumulative distribution function strictly exceeds the level `t`.

At a level `t` strictly between `0` and `1` the lower quantile `MeasureTheory.Measure.quantile`
and the upper quantile are the left and right ends of the set of points whose cumulative mass
is `t` when the cumulative distribution function has a plateau at that level, and they coincide
otherwise. Quantiles of a law pushed forward along a decreasing map are expressed through the
upper quantile.
At a level `t < 0` the defining infimum ranges over all of `ℝ`, and at `1 ≤ t` over the empty set,
so the value is the junk value `0` (`upperQuantile_of_neg`, `upperQuantile_of_one_le`). At `t = 0`
the set is all of `ℝ` exactly when the cumulative distribution function is everywhere positive, and
the value is then the junk value `0` too; otherwise it is the infimum of the points of positive
cumulative mass. -/
def upperQuantile (μ : Measure ℝ) (t : ℝ) : ℝ := sInf {x : ℝ | t < cdf μ x}

/-- The upper quantile function is the infimum of the points at which the cumulative distribution
function strictly exceeds the level. The definition's body is not exposed, so this is the lemma
downstream modules should rewrite with. -/
theorem upperQuantile_def (μ : Measure ℝ) (t : ℝ) :
    μ.upperQuantile t = sInf {x : ℝ | t < cdf μ x} := (rfl)

/-- At a negative level the upper quantile function takes the junk value `0`: every point has
cumulative mass strictly above the level. -/
@[simp]
theorem upperQuantile_of_neg (μ : Measure ℝ) (ht : t < 0) : μ.upperQuantile t = 0 := by
  have hset : {x : ℝ | t < cdf μ x} = univ :=
    eq_univ_of_forall fun x ↦ ht.trans_le (cdf_nonneg μ x)
  rw [upperQuantile_def, hset, Real.sInf_univ]

/-- At a level of at least `1` the upper quantile function takes the junk value `0`: no point has
cumulative mass strictly above the level. -/
@[simp]
theorem upperQuantile_of_one_le (μ : Measure ℝ) (ht : 1 ≤ t) : μ.upperQuantile t = 0 := by
  have hset : {x : ℝ | t < cdf μ x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ absurd (hx.trans_le (cdf_le_one μ x)) (not_lt.2 ht)
  rw [upperQuantile_def, hset, Real.sInf_empty]

/-- A point whose cumulative mass strictly exceeds a positive level lies above the upper quantile
at that level. -/
theorem upperQuantile_le_of_lt_cdf (μ : Measure ℝ) (h0 : 0 < t) (h : t < cdf μ x) :
    μ.upperQuantile t ≤ x :=
  csInf_le (bddBelow_setOf_lt_cdf μ h0) h

/-- Strictly above the upper quantile at a level below `1` the cumulative mass strictly exceeds
the level. -/
theorem lt_cdf_of_upperQuantile_lt (μ : Measure ℝ) (h1 : t < 1) (h : μ.upperQuantile t < x) :
    t < cdf μ x := by
  obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt (nonempty_setOf_lt_cdf μ h1) h
  exact hy.trans_le (monotone_cdf μ hyx.le)

/-- A point lies below the upper quantile exactly when every point strictly to its left has
cumulative mass at most the level. -/
private theorem le_upperQuantile_iff_forall_cdf_le (μ : Measure ℝ) (h0 : 0 < t) (h1 : t < 1) :
    x ≤ μ.upperQuantile t ↔ ∀ y < x, cdf μ y ≤ t := by
  refine ⟨fun h y hy ↦ le_of_not_gt fun hty ↦
    (upperQuantile_le_of_lt_cdf μ h0 hty).not_gt (hy.trans_le h), fun h ↦ ?_⟩
  exact le_csInf (nonempty_setOf_lt_cdf μ h1) fun z hz ↦ le_of_not_gt fun hzx ↦
    (h z hzx).not_gt hz

/-- **The characterization of the upper quantile.** For a level strictly between `0` and `1`, a
point lies below the upper quantile exactly when the mass strictly to its left is at most the
level. This is the counterpart of `MeasureTheory.Measure.quantile_le_iff`, with the left limit
of the cumulative distribution function in place of its value. -/
@[simp]
theorem le_upperQuantile_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : 0 < t) (h1 : t < 1) :
    x ≤ μ.upperQuantile t ↔ μ.real (Iio x) ≤ t := by
  rw [le_upperQuantile_iff_forall_cdf_le μ h0 h1, measureReal_Iio_le_iff_forall_cdf_le]

/-- The upper quantile lies strictly below a point exactly when the mass strictly to the left of
that point exceeds the level. -/
@[simp]
theorem upperQuantile_lt_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : 0 < t) (h1 : t < 1) :
    μ.upperQuantile t < x ↔ t < μ.real (Iio x) := by
  simpa only [not_le] using (le_upperQuantile_iff (x := x) μ h0 h1).not

/-- The lower quantile does not exceed the upper quantile. -/
theorem quantile_le_upperQuantile (μ : Measure ℝ) (h0 : 0 < t) (h1 : t < 1) :
    μ.quantile t ≤ μ.upperQuantile t :=
  csInf_le_csInf (bddBelow_setOf_le_cdf μ h0) (nonempty_setOf_lt_cdf μ h1)
    (ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)

/-- For a level strictly between `0` and `1`, a point lies between the lower and the upper
quantile at that level exactly when the closed ray to its left carries mass at least the level and
the closed ray to its right carries mass at least one minus the level. -/
theorem mem_Icc_quantile_upperQuantile_iff [IsProbabilityMeasure μ] (h0 : 0 < t) (h1 : t < 1) :
    x ∈ Icc (μ.quantile t) (μ.upperQuantile t) ↔
      t ≤ μ.real (Iic x) ∧ 1 - t ≤ μ.real (Ici x) := by
  rw [mem_Icc, quantile_le_iff μ h0 h1, le_upperQuantile_iff μ h0 h1, cdf_eq_real, ← compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio, sub_le_sub_iff_left]

/-- The upper quantile at a level does not exceed the lower quantile at any strictly larger
level, so the two quantile functions interleave. -/
theorem upperQuantile_le_quantile (μ : Measure ℝ) {s : ℝ} (hs0 : 0 < s) (hst : s < t)
    (ht1 : t < 1) : μ.upperQuantile s ≤ μ.quantile t :=
  upperQuantile_le_of_lt_cdf μ hs0 (hst.trans_le (le_cdf_quantile μ ht1))

/-- If the lower quantile tends to a limit `a` as the level decreases to `0`, then the upper
quantile at `0` is `a`. -/
theorem upperQuantile_zero_of_tendsto_quantile (μ : Measure ℝ) {a : ℝ}
    (h : Tendsto μ.quantile (𝓝[>] 0) (𝓝 a)) : μ.upperQuantile 0 = a := by
  have hle : ∀ y ∈ {x : ℝ | 0 < cdf μ x}, a ≤ y := fun y hy ↦ by
    refine le_of_tendsto h ?_
    filter_upwards [Ioo_mem_nhdsGT hy, Ioo_mem_nhdsGT zero_lt_one] with s hs hs'
    exact (quantile_le_iff μ hs.1 hs'.2).2 hs.2.le
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_)
    (le_csInf (nonempty_setOf_lt_cdf μ zero_lt_one) hle)
  obtain ⟨s, hs, hs'⟩ := ((h.eventually (eventually_lt_nhds hc)).and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact csInf_le ⟨a, hle⟩ (hs'.1.trans_le ((quantile_le_iff μ hs'.1 hs'.2).1 hs.le))

/-- If the upper quantile tends to a limit `a` as the level increases to `1`, then the lower
quantile at `1` is `a`. -/
theorem quantile_one_of_tendsto_upperQuantile (μ : Measure ℝ) {a : ℝ}
    (h : Tendsto μ.upperQuantile (𝓝[<] 1) (𝓝 a)) : μ.quantile 1 = a := by
  have hcdf : ∀ c > a, (1 : ℝ) ≤ cdf μ c := fun c hc ↦ by
    refine le_of_tendsto
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
      h.eventually (Iio_mem_nhds hc)] with s hs hsc
    exact (lt_cdf_of_upperQuantile_lt μ hs.2 hsc).le
  have hne : {x : ℝ | (1 : ℝ) ≤ cdf μ x}.Nonempty := ⟨a + 1, hcdf (a + 1) (lt_add_one a)⟩
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    rw [quantile_le_iff_of_nonempty μ zero_lt_one hne]
    exact hcdf c hc
  · refine le_of_tendsto h ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    exact upperQuantile_le_of_lt_cdf μ hs.1
      (hs.2.trans_le (le_cdf_quantile_of_nonempty μ hne))

/-- Where the lower quantile is right continuous, the upper quantile agrees with it. -/
theorem upperQuantile_eq_quantile_of_continuousWithinAt (μ : Measure ℝ)
    (h : ContinuousWithinAt μ.quantile (Ioi t) t) : μ.upperQuantile t = μ.quantile t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [upperQuantile_of_neg μ ht, quantile_of_nonpos μ ht.le]
  · exact upperQuantile_zero_of_tendsto_quantile μ h.tendsto
  · rcases lt_or_ge t 1 with h1 | h1
    · refine le_antisymm (ge_of_tendsto h ?_) (quantile_le_upperQuantile μ ht h1)
      filter_upwards [Ioo_mem_nhdsGT h1] with s hs
      exact upperQuantile_le_quantile μ ht hs.1 hs.2
    · rw [upperQuantile_of_one_le μ h1]
      have h0 : Tendsto μ.quantile (𝓝[>] t) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (quantile_of_one_lt μ (h1.trans_lt hs)).symm
      exact tendsto_nhds_unique h0 h

/-- Where the upper quantile is left continuous, it agrees with the lower quantile. -/
theorem upperQuantile_eq_quantile_of_continuousWithinAt_Iio (μ : Measure ℝ)
    (h : ContinuousWithinAt μ.upperQuantile (Iio t) t) : μ.upperQuantile t = μ.quantile t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [upperQuantile_of_neg μ ht, quantile_of_nonpos μ ht.le]
  · rw [quantile_of_nonpos μ le_rfl]
    exact h.eq_const_of_mem_closure (by simp) (fun _ hs ↦ upperQuantile_of_neg μ hs)
  · rcases lt_or_ge t 1 with h1 | h1
    · refine le_antisymm ?_ (quantile_le_upperQuantile μ ht h1)
      refine le_of_tendsto h.tendsto ?_
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      exact upperQuantile_le_quantile μ hs.1 hs.2 h1
    · rcases h1.eq_or_lt with rfl | h1
      · exact (quantile_one_of_tendsto_upperQuantile μ h.tendsto).symm
      · rw [upperQuantile_of_one_le μ h1.le, quantile_of_one_lt μ h1]

/-- The upper and lower quantiles agree at almost every level in `(0, 1)`, since the lower
quantile has only countably many discontinuities there. -/
theorem upperQuantile_ae_eq_quantile (μ : Measure ℝ) :
    μ.upperQuantile =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] μ.quantile := by
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [(monotoneOn_quantile μ).countable_not_continuousWithinAt.ae_notMem volume]
    with t hct ht
  have hc : ContinuousWithinAt μ.quantile (Ioo 0 1) t := by_contra fun h ↦ hct ⟨ht, h⟩
  exact upperQuantile_eq_quantile_of_continuousWithinAt μ
    (hc.continuousAt (Ioo_mem_nhds ht.1 ht.2)).continuousWithinAt

/-- The upper quantile function is monotone on the levels where it is an honest generalized
inverse. -/
theorem monotoneOn_upperQuantile (μ : Measure ℝ) : MonotoneOn μ.upperQuantile (Ioo 0 1) := by
  rintro s ⟨hs0, _⟩ t ⟨_, ht1⟩ hst
  exact csInf_le_csInf (bddBelow_setOf_lt_cdf μ hs0) (nonempty_setOf_lt_cdf μ ht1)
    fun _ hx ↦ hst.trans_lt hx

/-- If the cumulative distribution functions converge on a dense set, the limiting lower and upper
quantiles agree at an interior level, and `X i` eventually lies between the corresponding
approximating quantiles, then `X` converges to the limiting quantile. -/
theorem tendsto_of_mem_Icc_quantile_upperQuantile {ι : Type*} {l : Filter ι}
    (μ : ι → Measure ℝ) (ν : Measure ℝ) {D : Set ℝ} (hD : Dense D)
    (hcdf : ∀ x ∈ D, Tendsto (fun i ↦ cdf (μ i) x) l (𝓝 (cdf ν x)))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (heq : ν.upperQuantile u = ν.quantile u)
    {X : ι → ℝ} (hX : ∀ᶠ i in l, X i ∈ Icc ((μ i).quantile u) ((μ i).upperQuantile u)) :
    Tendsto X l (𝓝 (ν.quantile u)) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨z, hzD, hxz, hzq⟩ := hD.exists_between hx
    have hF : cdf ν z < u := (ν.lt_quantile_iff hu.1 hu.2).mp hzq
    filter_upwards [(hcdf z hzD).eventually (gt_mem_nhds hF), hX] with i hi hXi
    exact hxz.trans (((μ i).lt_quantile_iff hu.1 hu.2).mpr hi |>.trans_le hXi.1)
  · intro y hy
    obtain ⟨z, hzD, hqz, hzy⟩ := hD.exists_between hy
    have hF : u < cdf ν z := ν.lt_cdf_of_upperQuantile_lt hu.2 (heq.symm ▸ hqz)
    filter_upwards [(hcdf z hzD).eventually (lt_mem_nhds hF), hX] with i hi hXi
    exact hXi.2.trans_lt (((μ i).upperQuantile_le_of_lt_cdf hu.1 hi).trans_lt hzy)

/-- Pointwise CDF convergence on a dense set gives quantile convergence along an arbitrary filter
at an interior continuity point of the limiting quantile. -/
theorem tendsto_quantile_of_continuousWithinAt {ι : Type*} {l : Filter ι}
    (μ : ι → Measure ℝ) (ν : Measure ℝ) {D : Set ℝ} (hD : Dense D)
    (hcdf : ∀ x ∈ D, Tendsto (fun i ↦ cdf (μ i) x) l (𝓝 (cdf ν x)))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousWithinAt ν.quantile (Ioo 0 1) u) :
    Tendsto (fun i ↦ (μ i).quantile u) l (𝓝 (ν.quantile u)) := by
  have heq := ν.upperQuantile_eq_quantile_of_continuousWithinAt
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hu)).continuousWithinAt
  exact tendsto_of_mem_Icc_quantile_upperQuantile μ ν hD hcdf hu heq
    (Filter.Eventually.of_forall fun i ↦ ⟨le_rfl, (μ i).quantile_le_upperQuantile hu.1 hu.2⟩)

/-- Pointwise CDF convergence on a dense set gives quantile convergence along an arbitrary filter
at almost every level in the open unit interval, for any level measure whose
restriction to that interval has null singletons. -/
theorem ae_tendsto_quantile_of_tendsto_cdf {ι : Type*} {l : Filter ι}
    (ρ : Measure ℝ) [NullSingletonClass (ρ.restrict (Ioo (0 : ℝ) 1))]
    (μ : ι → Measure ℝ) (ν : Measure ℝ) {D : Set ℝ}
    (hD : Dense D) (hcdf : ∀ x ∈ D, Tendsto (fun i ↦ cdf (μ i) x) l (𝓝 (cdf ν x))) :
    ∀ᵐ u ∂(ρ.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun i ↦ (μ i).quantile u) l (𝓝 (ν.quantile u)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (Measure.monotoneOn_quantile ν).ae_continuousWithinAt ρ
      measurableSet_Ioo.nullMeasurableSet] with u hu hcont
  exact tendsto_quantile_of_continuousWithinAt μ ν hD hcdf hu hcont

/-- Let `D` be a set of levels that is dense in `(0, 1)`. If, at each level of `D` in `(0, 1)`,
points `X i u` lying eventually between the lower and upper quantiles of `μ i` converge to a point
`Y u` between those of `ν`, then the cdfs converge, along an arbitrary filter, at every continuity
point of the limiting cdf. -/
theorem tendsto_cdf_of_mem_Icc_quantile_upperQuantile {ι : Type*} {l : Filter ι}
    (μ : ι → Measure ℝ) (ν : Measure ℝ) {D : Set ℝ} (hD : Ioo (0 : ℝ) 1 ⊆ closure D)
    {X : ι → ℝ → ℝ} {Y : ℝ → ℝ}
    (hX : ∀ u ∈ D, u ∈ Ioo (0 : ℝ) 1 →
      ∀ᶠ i in l, X i u ∈ Icc ((μ i).quantile u) ((μ i).upperQuantile u))
    (hY : ∀ u ∈ D, u ∈ Ioo (0 : ℝ) 1 → Y u ∈ Icc (ν.quantile u) (ν.upperQuantile u))
    (hXY : ∀ u ∈ D, u ∈ Ioo (0 : ℝ) 1 → Tendsto (fun i ↦ X i u) l (𝓝 (Y u)))
    {x : ℝ} (hx : ContinuousAt (cdf ν) x) :
    Tendsto (fun i ↦ cdf (μ i) x) l (𝓝 (cdf ν x)) := by
  have hbetween {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) : ∃ u ∈ D, a < u ∧ u < b := by
    obtain ⟨w, haw, hwb⟩ := exists_between hab
    obtain ⟨u, hu, huD⟩ := mem_closure_iff.1 (hD ⟨ha.trans_lt haw, hwb.trans_le hb⟩) (Ioo a b)
      isOpen_Ioo ⟨haw, hwb⟩
    exact ⟨u, huD, hu⟩
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rcases lt_or_ge c 0 with hc0 | hc0
    · exact .of_forall fun i ↦ hc0.trans_le (cdf_nonneg _ x)
    -- By continuity, `cdf ν` exceeds `c` at some `y < x`; take a level between.
    obtain ⟨y, hyx, hcy⟩ := (hx.eventually_const_lt hc).exists_lt
    obtain ⟨u, huD, hcu, huy⟩ := hbetween hc0 (cdf_le_one ν y) hcy
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨hc0.trans_lt hcu, huy.trans_le (cdf_le_one ν y)⟩
    have hYx : Y u < x :=
      ((hY u huD hu).2.trans (ν.upperQuantile_le_of_lt_cdf hu.1 huy)).trans_lt hyx
    filter_upwards [(hXY u huD hu).eventually_lt_const hYx, hX u huD hu] with i hi hXi
    exact hcu.trans_le (((μ i).quantile_le_iff hu.1 hu.2).1 (hXi.1.trans hi.le))
  · rcases lt_or_ge 1 c with hc1 | hc1
    · exact .of_forall fun i ↦ (cdf_le_one _ x).trans_lt hc1
    obtain ⟨u, huD, hxu, huc⟩ := hbetween (cdf_nonneg ν x) hc1 hc
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨(cdf_nonneg ν x).trans_lt hxu, huc.trans_le hc1⟩
    have hxY : x < Y u := ((ν.lt_quantile_iff hu.1 hu.2).2 hxu).trans_le (hY u huD hu).1
    filter_upwards [(hXY u huD hu).eventually_const_lt hxY, hX u huD hu] with i hi hXi
    exact (not_lt.1 fun h ↦ (hi.trans_le hXi.2).not_ge
      ((μ i).upperQuantile_le_of_lt_cdf hu.1 h)).trans_lt huc

/-- Quantile convergence at the levels in `(0, 1)` of a set that is dense in `(0, 1)` gives cdf
convergence along an arbitrary filter at every continuity point of the limiting cdf. -/
theorem tendsto_cdf_of_tendsto_quantile_of_continuousAt {ι : Type*} {l : Filter ι}
    (μ : ι → Measure ℝ) (ν : Measure ℝ) {D : Set ℝ} (hD : Ioo (0 : ℝ) 1 ⊆ closure D)
    (hq : ∀ u ∈ D, u ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun i ↦ (μ i).quantile u) l (𝓝 (ν.quantile u)))
    {x : ℝ} (hx : ContinuousAt (cdf ν) x) :
    Tendsto (fun i ↦ cdf (μ i) x) l (𝓝 (cdf ν x)) :=
  tendsto_cdf_of_mem_Icc_quantile_upperQuantile μ ν hD
    (fun _ _ hu ↦ .of_forall fun i ↦ ⟨le_rfl, (μ i).quantile_le_upperQuantile hu.1 hu.2⟩)
    (fun _ _ hu ↦ ⟨le_rfl, ν.quantile_le_upperQuantile hu.1 hu.2⟩) hq hx

/-- Upper-quantile convergence at the levels in `(0, 1)` of a set that is dense in `(0, 1)` gives
cdf convergence along an arbitrary filter at every continuity point of the limiting cdf. -/
theorem tendsto_cdf_of_tendsto_upperQuantile_of_continuousAt {ι : Type*} {l : Filter ι}
    (μ : ι → Measure ℝ) (ν : Measure ℝ) {D : Set ℝ} (hD : Ioo (0 : ℝ) 1 ⊆ closure D)
    (hq : ∀ u ∈ D, u ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun i ↦ (μ i).upperQuantile u) l (𝓝 (ν.upperQuantile u)))
    {x : ℝ} (hx : ContinuousAt (cdf ν) x) :
    Tendsto (fun i ↦ cdf (μ i) x) l (𝓝 (cdf ν x)) :=
  tendsto_cdf_of_mem_Icc_quantile_upperQuantile μ ν hD
    (fun _ _ hu ↦ .of_forall fun i ↦ ⟨(μ i).quantile_le_upperQuantile hu.1 hu.2, le_rfl⟩)
    (fun _ _ hu ↦ ⟨ν.quantile_le_upperQuantile hu.1 hu.2, le_rfl⟩) hq hx

/-- Pointwise CDF convergence on a dense set gives upper-quantile convergence along an arbitrary
filter at an interior continuity point of the limiting upper quantile. -/
theorem tendsto_upperQuantile_of_continuousWithinAt {ι : Type*} {l : Filter ι}
    (μ : ι → Measure ℝ) (ν : Measure ℝ) {D : Set ℝ} (hD : Dense D)
    (hcdf : ∀ x ∈ D, Tendsto (fun i ↦ cdf (μ i) x) l (𝓝 (cdf ν x)))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousWithinAt ν.upperQuantile (Ioo 0 1) u) :
    Tendsto (fun i ↦ (μ i).upperQuantile u) l (𝓝 (ν.upperQuantile u)) := by
  have heq := ν.upperQuantile_eq_quantile_of_continuousWithinAt_Iio
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hu)).continuousWithinAt
  rw [heq]
  exact tendsto_of_mem_Icc_quantile_upperQuantile μ ν hD hcdf hu heq
    (Filter.Eventually.of_forall fun i ↦
      ⟨(μ i).quantile_le_upperQuantile hu.1 hu.2, le_rfl⟩)

/-- Pointwise CDF convergence on a dense set gives upper-quantile convergence along an arbitrary
filter at almost every level in the open unit interval, for any level measure
whose restriction to that interval has null singletons. -/
theorem ae_tendsto_upperQuantile_of_tendsto_cdf {ι : Type*} {l : Filter ι}
    (ρ : Measure ℝ) [NullSingletonClass (ρ.restrict (Ioo (0 : ℝ) 1))]
    (μ : ι → Measure ℝ) (ν : Measure ℝ) {D : Set ℝ}
    (hD : Dense D) (hcdf : ∀ x ∈ D, Tendsto (fun i ↦ cdf (μ i) x) l (𝓝 (cdf ν x))) :
    ∀ᵐ u ∂(ρ.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun i ↦ (μ i).upperQuantile u) l (𝓝 (ν.upperQuantile u)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (Measure.monotoneOn_upperQuantile ν).ae_continuousWithinAt ρ
      measurableSet_Ioo.nullMeasurableSet] with u hu hcont
  exact tendsto_upperQuantile_of_continuousWithinAt μ ν hD hcdf hu hcont

/-- The cumulative distribution function at the upper quantile reaches the level. -/
theorem le_cdf_upperQuantile (μ : Measure ℝ) (h1 : t < 1) :
    t ≤ cdf μ (μ.upperQuantile t) := by
  rcases le_or_gt t 0 with h0 | h0
  · exact h0.trans (cdf_nonneg μ _)
  · exact (le_cdf_quantile μ h1).trans (monotone_cdf μ (quantile_le_upperQuantile μ h0 h1))

/-- The mass strictly to the left of the upper quantile does not exceed the level. -/
theorem measureReal_Iio_upperQuantile_le (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ]
    (h0 : 0 < t) : μ.real (Iio (μ.upperQuantile t)) ≤ t := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | h
  · simpa using h0.le
  rcases lt_or_ge t 1 with h1 | h1
  · exact (le_upperQuantile_iff μ h0 h1).mp le_rfl
  · exact measureReal_le_one.trans h1

/-- A point whose cumulative mass is an interior level is the upper quantile at that level, when
its cumulative distribution function is strictly increasing on interior levels. -/
theorem upperQuantile_eq_of_cdf_eq (μ : Measure ℝ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1))
    (hx : cdf μ x = t) (ht : t ∈ Ioo 0 1) : μ.upperQuantile t = x := by
  subst hx
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_) ?_
  · refine upperQuantile_le_of_lt_cdf μ ht.1 ?_
    rcases lt_or_ge (cdf μ y) 1 with hy1 | hy1
    · exact hmono ht ⟨ht.1.trans_le (monotone_cdf μ hy.le), hy1⟩ hy
    · exact ht.2.trans_le hy1
  · calc x = μ.quantile (cdf μ x) := (quantile_cdf μ hmono ht).symm
      _ ≤ μ.upperQuantile (cdf μ x) := quantile_le_upperQuantile μ ht.1 ht.2

end MeasureTheory.Measure

namespace Set.OrdConnected

/-- **Interior quantiles lie in every interval of full mass.** -/
theorem quantile_mem {μ : Measure ℝ} {s : Set ℝ} {t : ℝ} [IsProbabilityMeasure μ]
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s) (h0 : 0 < t) (h1 : t < 1) :
    μ.quantile t ∈ s :=
  hs.mem_of_measureReal_Iio_le_of_le_cdf hμs (μ.measureReal_Iio_quantile_le h0)
    (μ.le_cdf_quantile h1) h0 h1

/-- **Interior upper quantiles lie in every interval of full mass.** -/
theorem upperQuantile_mem {μ : Measure ℝ} {s : Set ℝ} {t : ℝ} [IsProbabilityMeasure μ]
    (hs : s.OrdConnected) (hμs : ∀ᵐ x ∂μ, x ∈ s) (h0 : 0 < t) (h1 : t < 1) :
    μ.upperQuantile t ∈ s :=
  hs.mem_of_measureReal_Iio_le_of_le_cdf hμs (μ.measureReal_Iio_upperQuantile_le h0)
    (μ.le_cdf_upperQuantile h1) h0 h1

end Set.OrdConnected

namespace MeasureTheory.Measure

/-- For a law with continuous cdf, strictly increasing on an interval of full mass, the
quantile is the unique point of that interval at the requested interior cdf level. -/
theorem quantile_eq_iff_of_ae_mem_of_strictMonoOn (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s : Set ℝ} {u x : ℝ} (hs : s.OrdConnected) (hμs : ∀ᵐ y ∂μ, y ∈ s)
    (hμ : Continuous (cdf μ)) (hmono : StrictMonoOn (cdf μ) s) (hu : u ∈ Ioo 0 1) :
    μ.quantile u = x ↔ x ∈ s ∧ cdf μ x = u := by
  have hq := hs.quantile_mem hμs hu.1 hu.2
  have hroot := cdf_quantile μ hμ hu.1 hu.2
  constructor
  · rintro rfl
    exact ⟨hq, hroot⟩
  · rintro ⟨hx, hxu⟩
    exact hmono.injOn hq hx (hroot.trans hxu.symm)

/-- For a law carried by `[c, ∞)` whose cdf is positive above `c`, quantiles tend to `c` as
the level decreases to zero. An atom at `c` is allowed. -/
theorem tendsto_quantile_nhdsGT_zero_of_ae_le_of_cdf_pos (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {c : ℝ} (hbound : ∀ᵐ x ∂μ, c ≤ x)
    (hpos : ∀ x, c < x → 0 < cdf μ x) :
    Tendsto (fun u ↦ (μ.quantile u : EReal)) (𝓝[>] 0) (𝓝 (c : EReal)) := by
  apply EReal.tendsto_coe.2
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    exact ha.trans_le (ordConnected_Ici.quantile_mem hbound hu.1 hu.2)
  · obtain ⟨x, hcx, hxb⟩ := exists_between hb
    filter_upwards [Ioo_mem_nhdsGT (hpos x hcx)] with u hu
    exact ((quantile_le_iff μ hu.1 (hu.2.trans_le (cdf_le_one μ x))).2 hu.2.le).trans_lt hxb

/-- For a law carried by `(-∞, c]` whose cdf is less than one below `c`, quantiles tend to `c`
as the level increases to one. An atom at `c` is allowed. -/
theorem tendsto_quantile_nhdsLT_one_of_ae_le_of_cdf_lt_one (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {c : ℝ} (hbound : ∀ᵐ x ∂μ, x ≤ c)
    (hlt : ∀ x, x < c → cdf μ x < 1) :
    Tendsto (fun u ↦ (μ.quantile u : EReal)) (𝓝[<] 1) (𝓝 (c : EReal)) := by
  apply EReal.tendsto_coe.2
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT (hlt a ha)] with u hu
    exact (lt_quantile_iff μ ((cdf_nonneg μ a).trans_lt hu.1) hu.2).2 hu.1
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    exact (ordConnected_Iic.quantile_mem hbound hu.1 hu.2).trans_lt hb

/-- The upper quantile tends at zero to the infimum of the topological support. The infimum is
taken in `EReal`, so this also states convergence to minus infinity for support unbounded below. -/
theorem tendsto_upperQuantile_nhdsGT_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun u ↦ (μ.upperQuantile u : EReal)) (𝓝[>] 0)
      (𝓝 (⨅ x : μ.support, (x.val : EReal))) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨c, hac, hc⟩ := EReal.exists_between_coe_real ha
    have hbound : ∀ᵐ x ∂μ, c < x := by
      filter_upwards [μ.support_mem_ae] with x hx
      exact EReal.coe_lt_coe_iff.mp
        (hc.trans_le (iInf_le (fun y : μ.support ↦ (y.val : EReal)) ⟨x, hx⟩))
    have hcdf : cdf μ c = 0 := cdf_eq_zero_of_ae_lt μ hbound
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hq : c < μ.quantile u :=
      (lt_quantile_iff μ hu.1 hu.2).2 (hcdf.symm ▸ hu.1)
    exact hac.trans (EReal.coe_lt_coe_iff.2
      (hq.trans_le (quantile_le_upperQuantile μ hu.1 hu.2)))
  · obtain ⟨y, hy⟩ := iInf_lt_iff.mp hb
    obtain ⟨c, hyc, hcb⟩ := EReal.exists_between_coe_real hy
    have hcdf : 0 < cdf μ c :=
      cdf_pos_of_mem_support_of_lt μ y.property (EReal.coe_lt_coe_iff.mp hyc)
    filter_upwards [Ioo_mem_nhdsGT hcdf] with u hu
    exact EReal.coe_le_coe_iff.2 (upperQuantile_le_of_lt_cdf μ hu.1 hu.2) |>.trans_lt hcb

/-- The upper quantile tends at one to the supremum of the topological support. The supremum is
taken in `EReal`, so this also states convergence to plus infinity for support unbounded above. -/
theorem tendsto_upperQuantile_nhdsLT_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun u ↦ (μ.upperQuantile u : EReal)) (𝓝[<] 1)
      (𝓝 (⨆ x : μ.support, (x.val : EReal))) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨y, hy⟩ := lt_iSup_iff.mp ha
    obtain ⟨c, hac, hcy⟩ := EReal.exists_between_coe_real hy
    have hcdf : cdf μ c < 1 :=
      cdf_lt_one_of_mem_support_of_lt μ y.property (EReal.coe_lt_coe_iff.mp hcy)
    filter_upwards [Ioo_mem_nhdsLT hcdf] with u hu
    have hq : c < μ.quantile u :=
      (lt_quantile_iff μ ((cdf_nonneg μ c).trans_lt hu.1) hu.2).2 hu.1
    exact hac.trans (EReal.coe_lt_coe_iff.2
      (hq.trans_le (quantile_le_upperQuantile μ ((cdf_nonneg μ c).trans_lt hu.1) hu.2)))
  · obtain ⟨c, hc, hcb⟩ := EReal.exists_between_coe_real hb
    have hbound : ∀ᵐ x ∂μ, x ≤ c := by
      filter_upwards [μ.support_mem_ae] with x hx
      exact EReal.coe_le_coe_iff.mp
        ((le_iSup (fun y : μ.support ↦ (y.val : EReal)) ⟨x, hx⟩).trans hc.le)
    have hcdf : cdf μ c = 1 := cdf_eq_one_of_ae_le μ hbound
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    exact EReal.coe_le_coe_iff.2
      (upperQuantile_le_of_lt_cdf μ hu.1 (hcdf.symm ▸ hu.2)) |>.trans_lt hcb

/-- The lower quantile tends at zero to the infimum of the topological support. The infimum is
taken in `EReal`, so this also states convergence to minus infinity for support unbounded below. -/
theorem tendsto_quantile_nhdsGT_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun u ↦ (μ.quantile u : EReal)) (𝓝[>] 0)
      (𝓝 (⨅ x : μ.support, (x.val : EReal))) := by
  have hU := Measure.tendsto_upperQuantile_nhdsGT_zero μ
  have hhalf : Tendsto (fun u : ℝ ↦ u / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with u hu using half_pos (mem_Ioi.mp hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hU.comp hhalf) hU ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  · exact EReal.coe_le_coe_iff.2
      (Measure.upperQuantile_le_quantile μ (half_pos hu.1) (half_lt_self hu.1) hu.2)
  · exact EReal.coe_le_coe_iff.2 (Measure.quantile_le_upperQuantile μ hu.1 hu.2)

/-- The lower quantile tends at one to the supremum of the topological support. The supremum is
taken in `EReal`, so this also states convergence to plus infinity for support unbounded above. -/
theorem tendsto_quantile_nhdsLT_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun u ↦ (μ.quantile u : EReal)) (𝓝[<] 1)
      (𝓝 (⨆ x : μ.support, (x.val : EReal))) := by
  have hU := Measure.tendsto_upperQuantile_nhdsLT_one μ
  have htwo : Tendsto (fun u : ℝ ↦ 2 * u - 1) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun u : ℝ ↦ 2 * u - 1) (𝓝 1) (𝓝 (2 * 1 - 1)) :=
        ((continuous_const.mul continuous_id).sub continuous_const).tendsto 1
      norm_num at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [mem_Iio] at hu ⊢
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hU.comp htwo) hU ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with u hu
  · exact EReal.coe_le_coe_iff.2
      (Measure.upperQuantile_le_quantile μ (by linarith [hu.1]) (by linarith [hu.2]) hu.2)
  · exact EReal.coe_le_coe_iff.2
      (Measure.quantile_le_upperQuantile μ (by linarith [hu.1]) hu.2)

/-- The cumulative distribution function at the upper quantile is exactly the level when the law
has no atom at the upper quantile. -/
theorem cdf_upperQuantile' (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : 0 < t) (h1 : t < 1)
    (h : μ {μ.upperQuantile t} = 0) : cdf μ (μ.upperQuantile t) = t := by
  refine le_antisymm ?_ (le_cdf_upperQuantile μ h1)
  rw [cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' h)]
  exact measureReal_Iio_upperQuantile_le μ h0

/-- For an atomless law the cumulative distribution function at the upper quantile is exactly the
level. -/
@[simp]
theorem cdf_upperQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h0 : 0 < t) (h1 : t < 1) : cdf μ (μ.upperQuantile t) = t :=
  cdf_upperQuantile' μ h0 h1 (measure_singleton _)

/-- The upper quantile function is right continuous at every positive level: at levels `t ≥ 1` it is
the constant junk value `0` to the right of `t`. -/
theorem continuousWithinAt_Ioi_upperQuantile (μ : Measure ℝ) (h0 : 0 < t) :
    ContinuousWithinAt μ.upperQuantile (Ioi t) t := by
  rcases lt_or_ge t 1 with h1 | h1
  swap
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s hs ↦ ?_) ?_
    · exact upperQuantile_of_one_le μ (h1.trans hs.out.le)
    · exact upperQuantile_of_one_le μ h1
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT h1] with s hs
    exact ha.trans_le (monotoneOn_upperQuantile μ ⟨h0, h1⟩ ⟨h0.trans hs.1, hs.2⟩ hs.1.le)
  · -- Some point `y < b` already has cumulative mass above `t`; every level strictly between `t`
    -- and that mass then has its upper quantile at most `y`.
    obtain ⟨y, hy, hyb⟩ := exists_lt_of_csInf_lt (nonempty_setOf_lt_cdf μ h1) hb
    filter_upwards [Ioo_mem_nhdsGT hy] with s hs
    exact (upperQuantile_le_of_lt_cdf μ (h0.trans hs.1) hs.2).trans_lt hyb

/-- The quantile function is measurable. -/
@[fun_prop]
theorem measurable_quantile (μ : Measure ℝ) : Measurable μ.quantile :=
  (monotoneOn_quantile μ).measurable_of_eq_const fun _ hs ↦
    hs.elim (fun h ↦ quantile_of_nonpos μ h.le) (quantile_of_one_lt μ)

/-- The upper quantile function is measurable. -/
@[fun_prop]
theorem measurable_upperQuantile (μ : Measure ℝ) : Measurable μ.upperQuantile :=
  (monotoneOn_upperQuantile μ).measurable_of_eq_const fun _ hs ↦
    hs.elim (upperQuantile_of_neg μ) fun h ↦ upperQuantile_of_one_le μ h.le

/-! ### Measurability in the law and the level -/

/-- The lower quantile is jointly measurable in a probability measure and an arbitrary level, the
endpoint level `1` and the junk levels included. -/
@[fun_prop]
theorem measurable_uncurry_quantile_probabilityMeasure :
    Measurable (Function.uncurry fun (P : ProbabilityMeasure ℝ) (t : ℝ) ↦
      (P : Measure ℝ).quantile t) := by
  -- The Giry measurable structure is generated by evaluation on measurable sets. At a positive
  -- level that the cdf reaches, which can be tested at the natural numbers,
  -- `quantile_le_iff_of_nonempty` expresses each sublevel set using evaluation on a closed ray;
  -- at the other levels the quantile is the junk value `0`.
  have hcdf (x : ℝ) : Measurable fun P : ProbabilityMeasure ℝ ↦ cdf (P : Measure ℝ) x := by
    simp only [cdf_eq_real, Measure.real]
    exact ((Measure.measurable_coe measurableSet_Iic).comp
      measurable_subtypeVal).ennreal_toReal
  let R : Set (ProbabilityMeasure ℝ × ℝ) :=
    {q | 0 < q.2 ∧ ∃ n : ℕ, q.2 ≤ cdf (q.1 : Measure ℝ) n}
  have hR : MeasurableSet R := by
    simp only [R, ofPred_and, ofPred_exists]
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (MeasurableSet.iUnion fun n : ℕ ↦
        measurableSet_le measurable_snd ((hcdf n).comp measurable_fst))
  have hreach (q : ProbabilityMeasure ℝ × ℝ) :
      {x : ℝ | q.2 ≤ cdf (q.1 : Measure ℝ) x}.Nonempty ↔ ∃ n : ℕ, q.2 ≤ cdf (q.1 : Measure ℝ) n :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨⌈x⌉₊, hx.trans (monotone_cdf _ (Nat.le_ceil x))⟩,
      fun ⟨n, hn⟩ ↦ ⟨n, hn⟩⟩
  refine measurable_of_Iic fun x ↦ ?_
  have hset : Function.uncurry (fun (P : ProbabilityMeasure ℝ) (t : ℝ) ↦
      (P : Measure ℝ).quantile t) ⁻¹' Iic x =
      R ∩ {q | q.2 ≤ cdf (q.1 : Measure ℝ) x} ∪ Rᶜ ∩ {_q | 0 ≤ x} := by
    ext q
    simp only [mem_preimage, Function.uncurry, mem_Iic, mem_union, mem_inter_iff,
      mem_compl_iff, mem_ofPred_eq]
    by_cases hq : q ∈ R
    · simp only [hq, true_and, not_true_eq_false, false_and, or_false]
      exact quantile_le_iff_of_nonempty _ hq.1 ((hreach q).2 hq.2)
    · have h0 : (q.1 : Measure ℝ).quantile q.2 = 0 := by
        rcases le_or_gt q.2 0 with hq0 | hq0
        · exact quantile_of_nonpos _ hq0
        · have hempty : {y : ℝ | q.2 ≤ cdf (q.1 : Measure ℝ) y} = ∅ :=
            not_nonempty_iff_eq_empty.1 fun hne ↦ hq ⟨hq0, (hreach q).1 hne⟩
          rw [quantile_def, hempty, Real.sInf_empty]
      simp only [hq, h0, false_and, not_false_eq_true, true_and, false_or]
  rw [hset]
  exact (hR.inter (measurableSet_le measurable_snd ((hcdf x).comp measurable_fst))).union
    (hR.compl.inter (MeasurableSet.const _))

/-- The upper quantile is jointly measurable in a probability measure and a level in `(0, 1)`. -/
@[fun_prop]
theorem measurable_upperQuantile_probabilityMeasure :
    Measurable fun q : ProbabilityMeasure ℝ × Ioo (0 : ℝ) 1 ↦
      (q.1 : Measure ℝ).upperQuantile q.2 := by
  -- `upperQuantile_lt_iff` expresses each strict sublevel set using the mass that the varying law
  -- assigns to a fixed open ray.
  apply measurable_of_Iio
  intro x
  have hleft : Measurable fun P : ProbabilityMeasure ℝ ↦
      (P : Measure ℝ).real (Iio x) := by
    simp only [Measure.real]
    exact ((Measure.measurable_coe measurableSet_Iio).comp
      measurable_subtypeVal).ennreal_toReal
  have hset :
      (fun q : ProbabilityMeasure ℝ × Ioo (0 : ℝ) 1 ↦
        (q.1 : Measure ℝ).upperQuantile q.2) ⁻¹' Iio x =
        {q | (q.2 : ℝ) < (q.1 : Measure ℝ).real (Iio x)} := by
    ext q
    exact upperQuantile_lt_iff (q.1 : Measure ℝ) q.2.property.1 q.2.property.2
  rw [hset]
  exact measurableSet_lt (measurable_subtypeVal.comp measurable_snd)
    (hleft.comp measurable_fst)

/-- Quantiles of a measurable family of probability measures are jointly measurable in the
family parameter and the level. -/
@[fun_prop]
theorem measurable_quantile_cdf_family {α : Type*} [MeasurableSpace α]
    (μ : α → Measure ℝ) (hμ : Measurable μ) (hprob : ∀ a, IsProbabilityMeasure (μ a)) :
    Measurable fun q : α × ℝ ↦ (μ q.1).quantile q.2 := by
  let P : α → ProbabilityMeasure ℝ := fun a ↦ ⟨μ a, hprob a⟩
  have hP : Measurable P := hμ.subtype_mk
  exact measurable_uncurry_quantile_probabilityMeasure.comp
    ((hP.comp measurable_fst).prodMk measurable_snd)

/-- Upper quantiles of a measurable family of probability measures are jointly measurable in the
family parameter and an interior level. -/
@[fun_prop]
theorem measurable_upperQuantile_cdf_family {α : Type*} [MeasurableSpace α]
    (μ : α → Measure ℝ) (hμ : Measurable μ) (hprob : ∀ a, IsProbabilityMeasure (μ a)) :
    Measurable fun q : α × Ioo (0 : ℝ) 1 ↦ (μ q.1).upperQuantile q.2 := by
  let P : α → ProbabilityMeasure ℝ := fun a ↦ ⟨μ a, hprob a⟩
  have hP : Measurable P := hμ.subtype_mk
  exact measurable_upperQuantile_probabilityMeasure.comp
    ((hP.comp measurable_fst).prodMk measurable_snd)

/-- **Inverse transform sampling.** The quantile function of a probability law on `ℝ` pushes the
uniform law on the open unit interval forward to that law. -/
theorem map_quantile_volume_Ioo (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map μ.quantile = μ := by
  have _ : IsProbabilityMeasure ((volume.restrict (Ioo (0 : ℝ) 1)).map μ.quantile) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quantile μ).aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply (measurable_quantile μ) measurableSet_Iic,
    Measure.restrict_apply (measurable_quantile μ measurableSet_Iic), ← ofReal_cdf μ x]
  have hsub : μ.quantile ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) (cdf μ x) \ {(1 : ℝ)} := by
    ext s
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, Set.mem_sdiff, mem_Ioc,
      mem_singleton_iff]
    constructor
    · rintro ⟨hq, hs0, hs1⟩
      exact ⟨⟨hs0, (quantile_le_iff μ hs0 hs1).mp hq⟩, hs1.ne⟩
    · rintro ⟨⟨hs0, hsc⟩, hs1⟩
      have hlt : s < 1 := lt_of_le_of_ne (hsc.trans (cdf_le_one μ x)) hs1
      exact ⟨(quantile_le_iff μ hs0 hlt).mpr hsc, hs0, hlt⟩
  rw [hsub, measure_sdiff_null (measure_singleton _), Real.volume_Ioc, sub_zero]

/-- **Inverse transform sampling for a sample.** Applying the quantile function of a probability
law `P` on `ℝ` to every coordinate pushes the product of uniform laws on the open unit interval
forward to the product law `P ^ κ`.

Adapted from B. Braams, [lean-CKSD](https://github.com/bjbraams/lean-CKSD),
`CKSD/Nonparametric/GoodnessOfFit.lean`, `CKSD.pi_eq_map_pi_quantile`. -/
theorem map_pi_quantile_volume_Ioo (P : Measure ℝ) [IsProbabilityMeasure P] (κ : Type*)
    [Fintype κ] :
    (Measure.pi fun _ : κ ↦ volume.restrict (Ioo (0 : ℝ) 1)).map
      (fun u i ↦ P.quantile (u i)) = Measure.pi fun _ : κ ↦ P := by
  rw [Measure.pi_map_pi fun _ ↦ (measurable_quantile P).aemeasurable]
  simp only [map_quantile_volume_Ioo P]

/-- Inverse transform sampling, as a measure-preserving map from the uniform law on the open unit
interval. -/
theorem measurePreserving_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving μ.quantile (volume.restrict (Ioo (0 : ℝ) 1)) μ :=
  ⟨measurable_quantile μ, map_quantile_volume_Ioo μ⟩

/-- Inverse transform sampling on the unit interval: the quantile function of a probability law on
`ℝ`, as a function on `unitInterval` with its Lebesgue measure, has that law. -/
theorem measurePreserving_quantile_unitInterval (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun u : unitInterval ↦ μ.quantile u) volume μ := by
  have h := measurePreserving_quantile μ
  rw [restrict_Ioo_eq_restrict_Icc] at h
  exact h.comp unitInterval.measurePreserving_subtypeVal

/-- **Integrals over the levels.** The integral over the levels `Ioo 0 1` of a function composed
with the quantile function of a real probability law is its integral against the law. -/
theorem setIntegral_comp_quantile_eq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : AEStronglyMeasurable f μ) :
    ∫ u in Ioo 0 1, f (μ.quantile u) = ∫ t, f t ∂μ := by
  rw [← integral_map (measurable_quantile μ).aemeasurable
    (by rwa [map_quantile_volume_Ioo]), map_quantile_volume_Ioo]

/-- The quantile function of a real probability law (or the zero measure) is integrable on the
levels `Ioo 0 1` exactly when the law has a finite first moment. -/
theorem integrableOn_quantile_iff (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] :
    IntegrableOn μ.quantile (Ioo 0 1) ↔ Integrable id μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | h
  · have h0 : (0 : Measure ℝ).quantile = fun _ ↦ 0 := funext Measure.quantile_zero
    simp [IntegrableOn, h0]
  exact (measurePreserving_quantile μ).integrable_comp aestronglyMeasurable_id

/-- The quantile function of an integrable law is integrable on the closed interval `[0, 1]`. -/
theorem integrableOn_quantile_Icc (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ]
    (hμ : Integrable id μ) : IntegrableOn μ.quantile (Icc 0 1) :=
  (integrableOn_Icc_iff_integrableOn_Ioo).2 ((integrableOn_quantile_iff μ).2 hμ)

/-- If the negative part of a real probability law (or the zero measure) is integrable, its quantile
function is integrable on the levels `Ioo 0 t` for every `t < 1`: there it is bounded above by
its value at `t`. -/
theorem integrableOn_quantile_Ioo_zero (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ max (-x) 0) μ) (h1 : t < 1) :
    IntegrableOn μ.quantile (Ioo 0 t) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | h
  · have h0 : (0 : Measure ℝ).quantile = fun _ ↦ 0 := funext Measure.quantile_zero
    simp [IntegrableOn, h0]
  have hneg : IntegrableOn (fun s ↦ max (-μ.quantile s) 0) (Ioo 0 t) :=
    IntegrableOn.mono_set ((measurePreserving_quantile μ).integrable_comp_of_integrable hμ)
      (Ioo_subset_Ioo_right h1.le)
  refine (hneg.add (integrableOn_const (C := |μ.quantile t|) (by simp))).mono'
    (measurable_quantile μ).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo ?_)
  intro s hs
  have hst := monotoneOn_quantile μ ⟨hs.1, hs.2.trans h1⟩ ⟨hs.1.trans hs.2, h1⟩ hs.2.le
  rw [Pi.add_apply, Real.norm_eq_abs, abs_le]
  constructor
  · linarith [le_max_left (-μ.quantile s) 0, abs_nonneg (μ.quantile t)]
  · linarith [le_max_right (-μ.quantile s) 0, le_abs_self (μ.quantile t)]

/-- **The mean as the average quantile.** The average over the levels
`Ioo 0 1` of the quantile function of a real probability law (or the zero measure) is its mean.
Both sides vanish when the law has no finite first moment. -/
theorem setIntegral_quantile_eq_integral (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] :
    ∫ t in Ioo 0 1, μ.quantile t = ∫ x, x ∂μ := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | h
  · simp
  exact setIntegral_comp_quantile_eq_integral μ aestronglyMeasurable_id

/-- **Lower and upper quantile integrals add up to the mean.** For a law with finite first moment
and every level `p`, `(∫ u in Ioo 0 p, μ.quantile u) + ∫ u in Ioo p 1, μ.quantile u = ∫ x dμ`. The
levels outside `(0, 1)` contribute nothing, since there the quantile function takes the value `0`
except at the single level `1`. -/
theorem setIntegral_quantile_add_setIntegral_quantile_eq_integral {μ : Measure ℝ}
    [IsZeroOrProbabilityMeasure μ] (hμ : Integrable id μ) (p : ℝ) :
    (∫ u in Ioo 0 p, μ.quantile u) + ∫ u in Ioo p 1, μ.quantile u = ∫ x, x ∂μ := by
  have hint : IntegrableOn μ.quantile (Ioo 0 1) := (integrableOn_quantile_iff μ).2 hμ
  rw [← setIntegral_quantile_eq_integral μ]
  rcases le_or_gt p 0 with hp0 | hp0
  · -- No level lies in `Ioo 0 p`, and the quantile function vanishes on `Ioc p 0`.
    rw [Ioo_eq_empty (not_lt.2 hp0), setIntegral_empty, zero_add]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo_left hp0) fun u hu ↦
        μ.quantile_of_nonpos (not_lt.1 fun h ↦ hu.2 ⟨h, hu.1.2⟩)
  rcases le_or_gt 1 p with hp1 | hp1
  · -- No level lies in `Ioo p 1`, and the quantile function vanishes on `Ioo 1 p`.
    rw [Ioo_eq_empty (not_lt.2 hp1), setIntegral_empty, add_zero]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
      (Ioo_subset_Ioo_right hp1) ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with u hu1 hu
    exact μ.quantile_of_one_lt (lt_of_le_of_ne (not_lt.1 fun h ↦ hu.2 ⟨hu.1.1, h⟩) hu1.symm)
  · -- Split `Ioo 0 1` at `p`; the level `p` itself is a null set.
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← Ioc_union_Ioo_eq_Ioo hp0.le hp1,
      setIntegral_union (Ioc_disjoint_Ioi_same.mono_right Ioo_subset_Ioi_self) measurableSet_Ioo
        (hint.mono_set (Ioc_subset_Ioo_right hp1)) (hint.mono_set (Ioo_subset_Ioo_left hp0.le))]

/-- **The quantile of a monotone rearrangement.** The law of `f (U)`, for `U` uniform on the open
unit interval and `f` monotone there, has quantile function `f` at almost every level: they can
differ only at the countably many levels where `f` jumps. -/
theorem quantile_map_volume_Ioo_ae {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo 0 1)) :
    ((volume.restrict (Ioo (0 : ℝ) 1)).map f).quantile =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
  set U := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hfm : AEMeasurable f U := aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hf
  set ν := U.map f
  -- The cumulative mass of `ν` below `x` is the length of the levels sent at most to `x`.
  have hcdf (x : ℝ) : ENNReal.ofReal (cdf ν x) = volume (f ⁻¹' Iic x ∩ Ioo 0 1) := by
    rw [ofReal_cdf, map_apply_of_aemeasurable hfm measurableSet_Iic,
      restrict_apply' measurableSet_Ioo]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    hf.ae_continuousWithinAt volume measurableSet_Ioo.nullMeasurableSet] with t ht hcont
  have hc : ContinuousAt f t := hcont.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  refine le_antisymm ((quantile_le_iff ν ht.1 ht.2).2 ?_) (le_of_forall_lt fun x hx ↦ ?_)
  · -- Every level in `(0, t]` is sent at most to `f t`.
    rw [← ENNReal.ofReal_le_ofReal_iff (cdf_nonneg ν _), hcdf]
    calc ENNReal.ofReal t = volume (Ioc 0 t) := by simp
      _ ≤ volume (f ⁻¹' Iic (f t) ∩ Ioo 0 1) := measure_mono fun s hs ↦
          ⟨hf ⟨hs.1, hs.2.trans_lt ht.2⟩ ht hs.2, hs.1, hs.2.trans_lt ht.2⟩
  · -- Below `f t`, continuity at `t` produces a level `s₀ < t` already sent above `x`.
    obtain ⟨s₀, ⟨hs₀x, hs₀⟩, hs₀t⟩ : ∃ s₀, (x < f s₀ ∧ s₀ ∈ Ioo 0 1) ∧ s₀ < t :=
      (((hc.eventually (eventually_gt_nhds hx)).and (Ioo_mem_nhds ht.1 ht.2)).filter_mono
        nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[<] t)
    rw [lt_quantile_iff ν ht.1 ht.2, ← ENNReal.ofReal_lt_ofReal_iff ht.1, hcdf]
    calc volume (f ⁻¹' Iic x ∩ Ioo 0 1) ≤ volume (Ioo 0 s₀) := measure_mono fun s hs ↦
          ⟨hs.2.1, lt_of_not_ge fun h ↦ (hs₀x.trans_le (hf hs₀ hs.2 h)).not_ge hs.1⟩
      _ < ENNReal.ofReal t := by simpa using (ENNReal.ofReal_lt_ofReal_iff ht.1).2 hs₀t

/-- **The probability integral transform.** The CDF of an atomless probability measure on
`ℝ` pushes the measure forward to Lebesgue measure restricted to `[0, 1]`. -/
@[simp]
theorem cdf_map_eq_volume_restrict (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    Measure.map (cdf ν) ν = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hmeas : Measurable (cdf ν) := (cdf ν).mono.measurable
  refine Measure.ext_of_Iic _ _ (fun y => ?_)
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge y 1 with hy1 | hy1
  · have hrset : Iic y ∩ Icc (0 : ℝ) 1 = Icc 0 y := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨hxy, hx0, _⟩; exact ⟨hx0, hxy⟩
      · rintro ⟨hx0, hxy⟩; exact ⟨hxy, hx0, le_of_lt (lt_of_le_of_lt hxy hy1)⟩
    rw [hrset, Real.volume_Icc, sub_zero]
    exact cdf_sublevel_measure ν y hy1
  · have hset : cdf ν ⁻¹' Iic y = univ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact le_trans (cdf_le_one ν x) hy1
    have hrset : Iic y ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, and_iff_right_iff_imp]
      rintro ⟨_, hx1⟩; exact le_trans hx1 hy1
    rw [hset, hrset, measure_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- For an atomless probability law, the cumulative distribution function is a left inverse of the
quantile function at almost every level of the closed unit interval. -/
theorem cdf_quantile_ae (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    (fun u => cdf ν (ν.quantile u)) =ᵐ[volume.restrict (Set.Icc 0 1)] id := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact Measure.cdf_quantile_of_noAtoms ν hu.1 hu.2

/-- The quantile of the CDF is the identity almost everywhere, for every real probability
measure (or the zero measure). The cumulative distribution function of a law with atoms has
plateaus, but the part of a plateau strictly to the right of a point whose cumulative mass is
below `1` is null, so almost every point is the least point reaching its own level. -/
theorem quantile_cdf_ae (ν : Measure ℝ) [IsZeroOrProbabilityMeasure ν] :
    (fun x => ν.quantile (cdf ν x)) =ᵐ[ν] id := by
  filter_upwards [ν.ae_cdf_le_cdf_iff] with x hx
  have hset : {z | cdf ν x ≤ cdf ν z} = Ici x := Set.ext hx
  rw [quantile_def, hset, csInf_Ici, id_eq]

/-- **The CDF/quantile transport of an atomless real law.** The cumulative distribution function
and the quantile function of an atomless probability measure `ν` on `ℝ` push `ν` and Lebesgue
measure restricted to `[0, 1]` forward onto one another, and are mutually inverse almost
everywhere; together they are a mod-zero isomorphism between `ν` and the unit interval. -/
def realMod0MeasureIso (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : TauCeti.Mod0MeasureIso ℝ ℝ ν (volume.restrict (Set.Icc 0 1)) where
  toFun := cdf ν
  invFun := ν.quantile
  measurable_toFun := (cdf ν).mono.measurable
  measurable_invFun := measurable_quantile ν
  map_toFun := cdf_map_eq_volume_restrict ν
  map_invFun := by
    simpa only [MeasureTheory.restrict_Ioo_eq_restrict_Icc] using (map_quantile_volume_Ioo ν)
  left_inv_ae := quantile_cdf_ae ν
  right_inv_ae := cdf_quantile_ae ν

/-- The forward map of `realMod0MeasureIso` is the cumulative distribution function. -/
@[simp]
theorem realMod0MeasureIso_toFun (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : (realMod0MeasureIso ν).toFun = cdf ν :=
  (rfl)

/-- The inverse map of `realMod0MeasureIso` is the quantile function. -/
@[simp]
theorem realMod0MeasureIso_invFun (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : (realMod0MeasureIso ν).invFun = ν.quantile :=
  (rfl)

/-- For a finite measure `μ` on `ℝ` and `0 < m`, the strict lower ray below the normalized
`(m / μ.real univ)`-quantile has real mass at most `m`. -/
theorem measureReal_Iio_quantile_inv_univ_smul_le {μ : Measure ℝ} [IsFiniteMeasure μ] {m : ℝ}
    (hm0 : 0 < m) :
    μ.real (Set.Iio (((μ Set.univ)⁻¹ • μ).quantile (m / μ.real Set.univ))) ≤ m := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simpa using hm0.le
  have htot : 0 < μ.real Set.univ := ENNReal.toReal_pos (by simp [hμ]) (measure_ne_top μ _)
  have : NeZero μ := ⟨hμ⟩
  have h := ((μ Set.univ)⁻¹ • μ).measureReal_Iio_quantile_le (div_pos hm0 htot)
  rwa [measureReal_inv_univ_smul_apply, div_le_div_iff_of_pos_right htot] at h

/-- For a measure `μ` on `ℝ` and `m < μ.real univ`, the closed lower ray up to the
normalized `(m / μ.real univ)`-quantile has real mass at least `m`. -/
theorem le_measureReal_Iic_quantile_inv_univ_smul {μ : Measure ℝ} {m : ℝ}
    (hm1 : m < μ.real Set.univ) :
    m ≤ μ.real (Set.Iic (((μ Set.univ)⁻¹ • μ).quantile (m / μ.real Set.univ))) := by
  rcases le_or_gt m 0 with hm0 | hm0
  · exact hm0.trans measureReal_nonneg
  have htot : 0 < μ.real Set.univ := hm0.trans hm1
  have : NeZero μ := neZero_of_measureReal_pos htot
  have : IsFiniteMeasure μ := isFiniteMeasure_of_measureReal_univ_pos htot
  have h := ((μ Set.univ)⁻¹ • μ).le_cdf_quantile ((div_lt_one htot).2 hm1)
  rwa [cdf_eq_real, measureReal_inv_univ_smul_apply, div_le_div_iff_of_pos_right htot] at h

/-- For a finite measure `μ` on `ℝ`, `0 < m`, and every `x` strictly below the normalized
`(m / μ.real univ)`-quantile, we have `μ.real (Iic x) < m`. -/
theorem measureReal_Iic_lt_of_lt_quantile_inv_univ_smul {μ : Measure ℝ} [IsFiniteMeasure μ]
    {m x : ℝ} (hm0 : 0 < m)
    (hx : x < ((μ Set.univ)⁻¹ • μ).quantile (m / μ.real Set.univ)) :
    μ.real (Set.Iic x) < m := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simpa using hm0
  have htot : 0 < μ.real Set.univ := ENNReal.toReal_pos (by simp [hμ]) (measure_ne_top μ _)
  have : NeZero μ := ⟨hμ⟩
  by_contra! hle
  have hcdf : m / μ.real Set.univ ≤ cdf ((μ Set.univ)⁻¹ • μ) x := by
    rw [cdf_eq_real, measureReal_inv_univ_smul_apply, div_le_div_iff_of_pos_right htot]
    exact hle
  have hq : ((μ Set.univ)⁻¹ • μ).quantile (m / μ.real Set.univ) ≤ x :=
    (quantile_le_iff_of_nonempty _ (div_pos hm0 htot) ⟨x, hcdf⟩).2 hcdf
  exact hx.not_ge hq

end MeasureTheory.Measure
