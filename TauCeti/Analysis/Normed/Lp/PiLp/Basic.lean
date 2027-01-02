/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Algebra.BigOperators.Finset.WeightedCauchySchwarz
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.Topology.UniformSpace.Pi
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Comparisons of finite product norms and distances

The finite `Lᵖ` norm is nonnegative for every exponent and respects coordinatewise bounds on
norms, including when the two families have different target spaces. This compares scalar
evaluations of a vector family with the vector family's `Lᵖ` norm. Weighted Hölder gives the
cardinality factor for decreasing the exponent (`PiLp.norm_toLp_ofLp_le_card_rpow_mul_norm`).
For a nonempty index type with scalar fibres, the constant vector attains this factor for the
coordinate identity (`ContinuousLinearMap.norm_id_piLp`).
For constant fibres we deduce the bound for the image of a family under a map of bounded growth,
the norm of a family
of multiples of one vector (for `p ≠ 0`), and the invariance of the norm under reindexing. For
`p ≥ 1`, a linear combination `∑ i, s i • v i` with the coordinates of `s` as coefficients has
norm at most `‖s‖ * ∑ i, ‖v i‖`. For constant fibres and `p = 2`, a difference `v i - v j` of two
coordinates has norm at most `√2 * ‖v‖` (`PiLp.norm_sub_le_sqrt_two_mul_norm`), so
`v ↦ v i - v j` is `√2`-Lipschitz (`PiLp.lipschitzWith_apply_sub_apply`). A vector with a
coordinate of positive norm has positive `Lᵖ` norm for every `p`
(`PiLp.norm_pos_of_norm_apply_pos`), so only the zero vector has norm zero
(`PiLp.norm_eq_zero_iff`), and for
`0 < q < ∞` and `p ≠ 0`, rescaling a nonnegative family `c` to
`(‖c‖_q (c i / ‖c‖_q) ^ (q / p))_i` moves it from `ℓ^q` to `ℓ^p` without changing its norm
(`PiLp.norm_toLp_mul_div_rpow`).

For `p ≥ 1`, the `Lᵖ` distance dominates the sup distance, and the `Lᵖ` norm the sup norm
(`PiLp.norm_ofLp_le`); hence the closed unit ball of the real space `ℓᵖ(ι)` has finite nets for
the coordinatewise distance (`PiLp.exists_finset_forall_abs_sub_le`). In the other direction,
the `L²` distance is at most the square root of the number of coordinates times the sup distance.
These estimates give inclusions between balls in the two metrics. The corresponding
Cauchy–Schwarz estimate bounds the sum of coordinate norms by `√(card ι)` times the `L²` norm;
splitting off a coordinate of largest norm first refines it to
`‖x‖₁ ≤ ‖x‖∞ + √((card ι - 1) (‖x‖₂² - ‖x‖∞²))` (`PiLp.norm_toLp_one_le_norm_add_sqrt`);
conversely, for `p ≥ 1` the `Lᵖ` norm is at most the sum of coordinate norms
(`PiLp.norm_le_sum_norm`), which is in turn at most `card ι` times the `Lᵖ` norm
(`PiLp.sum_norm_le_card_mul_norm`). By Hölder's inequality, the sum of coordinate norms over a
finite set `S` is at most `#S ^ (1 - 1/p)` times the `Lᵖ` norm
(`PiLp.sum_norm_le_card_rpow_mul_norm`). Together, a bound between sums of coordinate norms gives a
bound between an `Lᵖ` norm and an `L²` norm (`PiLp.exists_norm_le_mul_norm_of_sum_norm_le`).
The coordinate spaces may be different seminormed groups, or pseudometric spaces for the
distance comparisons. A squared-norm bound of `(k + 1) * t²` for a vector of `L²`
also bounds the number of coordinates with norm exceeding a nonnegative `t` by `k`
(`PiLp.card_filter_lt_norm_le`). For `0 < p < ∞`, bounds `‖x i‖ ^ p F ≤ G i` on the coordinate
shares of `‖x‖ ^ p F` add up to `‖x‖ ^ p F ≤ ∑ i, G i` (`PiLp.norm_rpow_mul_le_sum`).

Extending a vector of `Lᵖ(ι, E)` by zero along an embedding `f : ι ↪ ι'` places its coordinate `i`
in the slot `f i`, and the vectors so obtained are those whose coordinates outside the range of
`f` vanish. In particular, extending a vector of `Lᵖ(Fin k, E)` by zero onto the first `k`
coordinates of `Lᵖ(Fin n, E)`, for `k ≤ n`, places its coordinates in the slots `j < k`; the
vectors so obtained are those whose coordinates `j ≥ k` vanish.
The finite sum against a zero-extended vector reduces to the sum over its original coordinates.
Consequently, a finite supremum-norm product embeds linearly isometrically into any such product
with at least as many coordinates (`TauCeti.nonempty_linearIsometry_pi_of_card_le`).
Over an index type with at most one element and for `p ≠ 0`, the `Lᵖ` norm is the norm of the
coordinate.
Reindexing the coordinates along the identity bijection is the identity.
Maps into `PiLp p β` converge uniformly exactly when each coordinate does. A product
`PiLp p E` of nonempty uniform spaces is complete if and only if every factor `E i` is
(`PiLp.completeSpace_iff`).

We also record `PiLp.univ_sum_single` (and its one-coordinate case `PiLp.unique_single`), the norm
congruence `PiLp.norm_eq_of_forall_norm_eq` (and
`PiLp.norm_toLp_comp_separationQuotient`), its case `PiLp.norm_toLp_star` for the entrywise star,
the scaled comparison
`PiLp.norm_le_mul_of_forall_norm_le_mul`, the `ℓᵖ` norm `n ^ (1 / p)` of `n` vectors spanning
`ℓʳₙ` isometrically (`PiLp.ofReal_norm_toLp_eq_of_norm_sum_smul_eq`), the coordinatewise mask
`PiLp.coordIndicator`, the coordinate isometry `PiLp.singleLI` (and the continuous coordinate
inclusion `PiLp.singleCLM`), the power identity `PiLp.norm_rpow_eq_sum` and its extended-real
form `PiLp.ofReal_norm_eq_sum`, the `Lᵖ` bound `#T ^ (1 / p) * c` for a vector supported on
`T` with coordinate norms at most `c` (`PiLp.ofReal_norm_le_card_rpow_mul`), coordinatewise
decomposition `ContinuousLinearMap.sum_comp_piLpSingleCLM`, and coordinatewise submodule restriction
`LinearIsometryEquiv.submodulePiLp`. A continuous linear map scales its value on a unit coordinate
vector (`ContinuousLinearMap.apply_piLpSingle`).

For a family of operators `T i : E i →L[𝕜] F i`, the block-diagonal operator
`PiLp.piMap p T : PiLp p E →L[𝕜] PiLp p F` acts coordinatewise; it is
`ContinuousLinearMap.piMap T` transported along `PiLp.continuousLinearEquiv`. For `p = 2` and
Hilbert spaces this is the orthogonal direct sum of the `T i` on a finite Hilbert sum. Its
coordinates and its action on coordinate inclusions are computed blockwise
(`PiLp.proj_comp_piMap`, `PiLp.piMap_comp_singleCLM`), and for `p ≥ 1` its operator norm is at
most any common bound on the norms of the blocks (`PiLp.norm_piMap_le`).
For `p ≥ 1`, each coordinate projection `PiLp.proj p β i` has operator norm at most `1`
(`PiLp.norm_proj_le_one`, `PiLp.nnNorm_proj_le_one`, `PiLp.eNorm_proj_le_one`).

## Source

The coordinate-norm estimate is adapted from
`ForTauCeti/Analysis/Matrix/EntrywiseOpNorm.lean` in the
[AIQ-Kitware DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization).
Original copyright (c) 2026 Kitware, Inc.; Apache-2.0.
-/

public section

open scoped ENNReal

namespace PiLp

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {E F : ι → Type*}

/-- Every finite `PiLp` vector is the sum of its coordinate `PiLp.single` vectors; compare
`Finset.univ_sum_single`. -/
theorem univ_sum_single [DecidableEq ι] [∀ i, AddCommGroup (E i)] (x : PiLp p E) :
    ∑ i, single p i (x i) = x :=
  WithLp.ofLp_injective p <| by simp [WithLp.ofLp_sum, Finset.univ_sum_single]

omit [Fintype ι] in
/-- Over a one-element index type, every `PiLp` vector is the `PiLp.single` vector of its unique
coordinate; compare `Finsupp.unique_single`. -/
theorem unique_single [Unique ι] [DecidableEq ι] [∀ i, Zero (E i)] (x : PiLp p E) :
    x = single p default (x default) :=
  WithLp.ofLp_injective p <| funext fun i ↦ by
    rw [Unique.eq_default i, ofLp_single, Pi.single_eq_same]

/-- Coordinatewise domination of norms implies domination of finite `Lᵖ` norms.
The dominating family only needs a norm: the coordinate bounds ensure its nonnegativity. -/
theorem norm_mono [∀ i, SeminormedAddGroup (E i)] [∀ i, Norm (F i)]
    {x : PiLp p E} {y : PiLp p F}
    (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : ‖x‖ ≤ ‖y‖ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [norm_eq_card, norm_eq_card]
    exact Nat.cast_le.mpr <| Finset.card_le_card <| Set.Finite.toFinset_mono fun i hi hzero ↦
      hi (le_antisymm (by simpa only [hzero] using h i) (norm_nonneg _))
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [norm_eq_ciSup, norm_eq_ciSup]
    exact ciSup_mono (Set.finite_range _).bddAbove h
  · simp only [norm_eq_sum (ENNReal.toReal_pos hp0 hp)]
    gcongr
    · exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    · exact h _

/-- Changing a finite `PiLp` vector from exponent `q` to a smaller nonzero exponent `p`
costs at most `(Fintype.card ι : ℝ) ^ (1 / p.toReal - 1 / q.toReal)` in norm, provided the
coordinate norms are nonnegative. The reciprocal is zero for exponent `∞`. -/
theorem norm_toLp_ofLp_le_card_rpow_mul_norm [∀ i, Norm (E i)] {q : ℝ≥0∞}
    (x : PiLp q E) (hp₀ : p ≠ 0) (hpq : p ≤ q) (hn : ∀ i, 0 ≤ ‖x i‖) :
    ‖WithLp.toLp p (WithLp.ofLp x)‖ ≤
      (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1 / q.toReal) * ‖x‖ := by
  rcases eq_or_ne q ∞ with rfl | hq'
  · rcases eq_or_ne p ∞ with rfl | hp'
    · simpa only [WithLp.toLp_ofLp, sub_self, Real.rpow_zero, one_mul] using le_rfl (a := ‖x‖)
    have hp : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp'
    have hnorm : 0 ≤ ‖x‖ := by simpa only [norm_eq_ciSup] using Real.iSup_nonneg hn
    have hbound (i : ι) : ‖x i‖ ≤ ‖x‖ := by
      simpa only [norm_eq_ciSup] using le_ciSup (f := fun j : ι ↦ ‖x j‖) (Finite.bddAbove_range _) i
    rw [norm_eq_sum hp]
    have h := Real.Lp_le_mul_Lp_of_nonneg (g := fun _ ↦ 1) Finset.univ hp hnorm
      (fun i _ ↦ hn i) (fun i _ ↦ by simpa only [mul_one] using hbound i)
    rw [Real.Lp_const_of_nonneg _ zero_le_one hp.ne'] at h
    simpa only [mul_one, Finset.card_univ, ENNReal.toReal_top, div_zero, sub_zero, mul_comm ‖x‖]
      using h
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp₀ (ne_top_of_le_ne_top hq' hpq)
  have hpq' : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq' hpq
  rw [norm_eq_sum hp, norm_eq_sum (hp.trans_le hpq')]
  simpa only [Finset.card_univ] using
    Real.Lp_le_card_rpow_mul_Lq_of_nonneg Finset.univ (fun i _ ↦ hn i) hp hpq'

end PiLp

namespace ContinuousLinearMap

/-- The coordinate identity from finite-dimensional `ℓ^q` to `ℓ^p`, for `1 ≤ p ≤ q`, has
operator norm `(Fintype.card ι : ℝ) ^ (1 / p.toReal - 1 / q.toReal)` when the index
type is nonempty. The reciprocal is zero for exponent `∞`. -/
theorem norm_id_piLp {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [Nonempty ι]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ‖((PiLp.continuousLinearEquiv q 𝕜 (fun _ : ι ↦ 𝕜)).trans
      (PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι ↦ 𝕜)).symm).toContinuousLinearMap‖ =
      (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1 / q.toReal) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let f := ((PiLp.continuousLinearEquiv q 𝕜 (fun _ : ι ↦ 𝕜)).trans
    (PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι ↦ 𝕜)).symm).toContinuousLinearMap
  have hf (x : PiLp q (fun _ : ι ↦ 𝕜)) : f x = WithLp.toLp p (WithLp.ofLp x) := by
    simp only [f, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      PiLp.coe_continuousLinearEquiv, PiLp.coe_symm_continuousLinearEquiv]
  have hupper : ‖f‖ ≤ (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1 / q.toReal) :=
    f.opNorm_le_bound (Real.rpow_nonneg hcard.le _) fun x ↦ by
      rw [hf]
      exact x.norm_toLp_ofLp_le_card_rpow_mul_norm
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hpq (fun i ↦ norm_nonneg (x i))
  have hone (r : ℝ≥0∞) [Fact (1 ≤ r)] :
      ‖WithLp.toLp r (Function.const ι (1 : 𝕜))‖ =
        (Fintype.card ι : ℝ) ^ (1 / r.toReal) := by
    simpa only [NNReal.coe_rpow, NNReal.coe_natCast, ENNReal.toReal_div, ENNReal.toReal_one,
      norm_one, mul_one] using PiLp.norm_toLp_const' (p := r) (ι := ι) (1 : 𝕜)
  have hlower : (Fintype.card ι : ℝ) ^ (1 / p.toReal - 1 / q.toReal) ≤ ‖f‖ := by
    let u : ι → 𝕜 := Function.const ι 1
    have h : ‖f (WithLp.toLp q u)‖ ≤ ‖f‖ * ‖WithLp.toLp q u‖ := f.le_opNorm (WithLp.toLp q u)
    rw [hf, WithLp.ofLp_toLp, hone p, hone q] at h
    rw [Real.rpow_sub hcard]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hcard _)).2 h
  exact le_antisymm hupper hlower

end ContinuousLinearMap

namespace PiLp

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {E F : ι → Type*}

/-- Coordinatewise equality of norms implies equality of finite `Lᵖ` norms. -/
theorem norm_eq_of_forall_norm_eq [∀ i, SeminormedAddGroup (E i)]
    [∀ i, SeminormedAddGroup (F i)] {x : PiLp p E} {y : PiLp p F}
    (h : ∀ i, ‖x i‖ = ‖y i‖) : ‖x‖ = ‖y‖ :=
  le_antisymm (norm_mono fun i ↦ (h i).le) (norm_mono fun i ↦ (h i).ge)

/-- An isometric entrywise star, such as complex conjugation, preserves the finite `Lᵖ` norm. -/
@[simp]
theorem norm_toLp_star [∀ i, SeminormedAddCommGroup (E i)] [∀ i, StarAddMonoid (E i)]
    [∀ i, NormedStarGroup (E i)] (x : ∀ i, E i) :
    ‖WithLp.toLp p (star x)‖ = ‖WithLp.toLp p x‖ :=
  norm_eq_of_forall_norm_eq fun i ↦ by
    rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Pi.star_apply, norm_star]

/-- The finite `Lᵖ` norm is nonnegative for every exponent, including `p < 1`, where `PiLp p E`
carries a norm but no seminormed group structure. -/
protected theorem norm_nonneg' [∀ i, SeminormedAddGroup (E i)] (x : PiLp p E) : 0 ≤ ‖x‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [norm_eq_card]
    positivity
  · rw [norm_eq_ciSup]
    exact Real.iSup_nonneg fun i ↦ norm_nonneg _
  · rw [norm_eq_sum hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- A vector with a coordinate of positive norm has positive `Lᵖ` norm, for every exponent `p`. -/
theorem norm_pos_of_norm_apply_pos [∀ i, SeminormedAddGroup (E i)] {x : PiLp p E} {i : ι}
    (hi : 0 < ‖x i‖) : 0 < ‖x‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [norm_eq_card]
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, by simpa using hi.ne'⟩)
  · rw [norm_eq_ciSup]
    exact hi.trans_le (le_ciSup (Set.finite_range fun j ↦ ‖x j‖).bddAbove i)
  · rw [norm_eq_sum hp]
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le
      (Real.rpow_pos_of_pos hi _)
      (Finset.single_le_sum (f := fun j ↦ ‖x j‖ ^ p.toReal) (fun j _ ↦ by positivity)
        (Finset.mem_univ i))) _

/-- If every coordinate of a vector in `PiLp p E` has norm zero, then the `Lᵖ` norm is zero,
for every exponent including `p < 1`. -/
theorem norm_eq_zero_of_forall_norm_eq_zero [∀ i, SeminormedAddGroup (E i)] {x : PiLp p E}
    (h : ∀ i, ‖x i‖ = 0) : ‖x‖ = 0 := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp [norm_eq_card, h]
  · simp [norm_eq_ciSup, h]
  · simp [norm_eq_sum hp, h, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- A vector in `PiLp p E` has `Lᵖ` norm zero exactly when it is zero, for every exponent
including `p < 1`. -/
theorem norm_eq_zero_iff [∀ i, NormedAddCommGroup (E i)] {x : PiLp p E} : ‖x‖ = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ norm_eq_zero_of_forall_norm_eq_zero fun i ↦ by simp [h]⟩
  ext i
  by_contra hi
  exact (norm_pos_of_norm_apply_pos (norm_pos_iff.mpr hi)).ne' h

/-- For `0 < p < ∞`, the `p`-th power of the finite `PiLp` norm equals the sum of the `p`-th powers
of the coordinate norms. -/
theorem norm_rpow_eq_sum [∀ i, SeminormedAddGroup (E i)] (hp : 0 < p.toReal) (x : PiLp p E) :
    ‖x‖ ^ p.toReal = ∑ i, ‖x i‖ ^ p.toReal := by
  rw [norm_eq_sum hp, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- For `0 < p < ∞`, the finite `PiLp` norm, as an extended real, is
`(∑ i, ‖x i‖ₑ ^ p) ^ (1 / p)`. -/
theorem ofReal_norm_eq_sum [∀ i, SeminormedAddGroup (E i)] (hp : 0 < p.toReal) (x : PiLp p E) :
    ENNReal.ofReal ‖x‖ = (∑ i, ‖x i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [norm_eq_sum hp,
    ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- For `0 < p < ∞`, a vector of `Lᵖ` whose coordinates vanish outside a finite set `T` and have
norms at most `c` on `T` has norm at most `#T ^ (1 / p) * c`. -/
theorem ofReal_norm_le_card_rpow_mul [∀ i, SeminormedAddGroup (E i)] (hp : 0 < p.toReal)
    {x : PiLp p E} {T : Finset ι} (hx : ∀ i ∉ T, x i = 0) {c : ℝ≥0∞}
    (hc : ∀ i ∈ T, ‖x i‖ₑ ≤ c) :
    ENNReal.ofReal ‖x‖ ≤ (T.card : ℝ≥0∞) ^ (1 / p.toReal) * c := by
  rw [ofReal_norm_eq_sum hp]
  calc
    _ ≤ ((T.card : ℝ≥0∞) * c ^ p.toReal) ^ (1 / p.toReal) := by
      gcongr
      rw [← Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ by
        simp [hx i hi, ENNReal.zero_rpow_of_pos hp]]
      simpa using Finset.sum_le_card_nsmul T _ _ fun i hi ↦ ENNReal.rpow_le_rpow (hc i hi) hp.le
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- For `0 < p < ∞`, bounds `‖x i‖ ^ p * F ≤ G i` on the coordinate shares of `‖x‖ ^ p * F` add
up to `‖x‖ ^ p * F ≤ ∑ i, G i`. -/
theorem norm_rpow_mul_le_sum [∀ i, SeminormedAddGroup (E i)] (x : PiLp p E) (hp : 0 < p.toReal)
    {F : ℝ} {G : ι → ℝ} (h : ∀ i, ‖x i‖ ^ p.toReal * F ≤ G i) :
    ‖x‖ ^ p.toReal * F ≤ ∑ i, G i := by
  rw [norm_rpow_eq_sum hp, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ h i

/-- Taking coordinate norms preserves the finite `Lᵖ` norm. -/
@[simp]
theorem norm_norm [∀ i, SeminormedAddGroup (E i)] (x : PiLp p E) :
    ‖WithLp.toLp p (fun i ↦ ‖x i‖)‖ = ‖x‖ :=
  le_antisymm (norm_mono fun i ↦ by simp) (norm_mono fun i ↦ by simp)

/-- Over an index type with at most one element, a vector of `Lᵖ`, `p ≠ 0`, has the norm of each of
its coordinates. For `p = 0` the norm instead counts the coordinates of nonzero norm. -/
theorem norm_apply_eq_norm [∀ i, SeminormedAddGroup (E i)] [Subsingleton ι] (hp : p ≠ 0)
    (x : PiLp p E) (i : ι) : ‖x i‖ = ‖x‖ := by
  have : Unique ι := uniqueOfSubsingleton i
  rcases eq_or_ne p ∞ with rfl | hp'
  · rw [norm_eq_ciSup, ciSup_unique, Subsingleton.elim i default]
  · have hp_pos := ENNReal.toReal_pos hp hp'
    rw [← Real.rpow_left_inj (norm_nonneg _) (PiLp.norm_nonneg' x) hp_pos.ne',
      norm_rpow_eq_sum hp_pos, Fintype.sum_subsingleton _ i]

variable [∀ i, SeminormedAddCommGroup (E i)]

/-- At most `k` coordinates have norm exceeding a nonnegative threshold `t` when the squared
norm is at most `(k + 1) * t²`. -/
theorem card_filter_lt_norm_le {x : PiLp 2 E} {k : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hxt : ‖x‖ ^ 2 ≤ (k + 1 : ℝ) * t ^ 2) :
    (Finset.univ.filter fun i ↦ t < ‖x i‖).card ≤ k := by
  classical
  by_contra h
  let s := Finset.univ.filter fun i ↦ t < ‖x i‖
  have hcard : k + 1 ≤ s.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
  have hsum : (s.card : ℝ) * t ^ 2 < ∑ i ∈ s, ‖x i‖ ^ 2 := by
    calc
      _ = ∑ _i ∈ s, t ^ 2 := by simp
      _ < _ := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun i hi ↦
        pow_lt_pow_left₀ ((Finset.mem_filter.mp hi).2) ht (by norm_num : 2 ≠ 0)
  have htotal : ∑ i ∈ s, ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hcard' : (k + 1 : ℝ) ≤ s.card := by exact_mod_cast hcard
  exact (mul_le_mul_of_nonneg_right hcard' (sq_nonneg t)).not_gt
    (hsum.trans_le (htotal.trans hxt))

section SingleLI

variable (p E) [Fact (1 ≤ p)] [DecidableEq ι] {𝕜 : Type*} [Semiring 𝕜] [∀ i, Module 𝕜 (E i)]

/-- Coordinate inclusion `v ↦ PiLp.single p i v` into `PiLp p E` as a linear isometry. -/
noncomputable def singleLI (i : ι) : E i →ₗᵢ[𝕜] PiLp p E where
  toLinearMap := (WithLp.linearEquiv p 𝕜 (∀ j, E j)).symm.toLinearMap ∘ₗ LinearMap.single 𝕜 E i
  norm_map' v := by simp

variable {p E}

/-- `PiLp.singleLI` evaluates as `PiLp.single`. -/
@[simp] theorem singleLI_apply (i : ι) (v : E i) :
    singleLI (𝕜 := 𝕜) p E i v = single p i v := by simp [singleLI]

end SingleLI

/-- Taking coordinatewise separation quotients preserves the finite `Lᵖ` norm. -/
@[simp]
theorem norm_toLp_comp_separationQuotient (x : ∀ i, E i) :
    ‖WithLp.toLp p (fun i ↦ SeparationQuotient.mk (x i))‖ = ‖WithLp.toLp p x‖ :=
  norm_eq_of_forall_norm_eq fun i ↦ by simp [SeparationQuotient.norm_mk]

/-- For `p ≥ 1`, the `Lᵖ` norm of a vector is at most the sum of the norms of its coordinates, by
the triangle inequality for its decomposition into coordinate vectors. -/
theorem norm_le_sum_norm [Fact (1 ≤ p)] (x : PiLp p E) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  classical
  calc ‖x‖ = ‖∑ i, single p i (x i)‖ := by rw [univ_sum_single]
    _ ≤ ∑ i, ‖single p i (x i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ := by simp only [norm_single]

/-- For `p ≥ 1`, the sum of the coordinate norms of a vector is at most `card ι` times its `Lᵖ`
norm, since each coordinate norm is at most the `Lᵖ` norm. -/
theorem sum_norm_le_card_mul_norm [Fact (1 ≤ p)] (x : PiLp p E) :
    ∑ i, ‖x i‖ ≤ Fintype.card ι * ‖x‖ := by
  refine (Finset.sum_le_card_nsmul _ _ ‖x‖ fun i _ ↦ norm_apply_le x i).trans_eq ?_
  rw [nsmul_eq_mul, Finset.card_univ]

/-- **Hölder's inequality on a set of coordinates.** For `p ≥ 1`, the sum of the norms of the
coordinates of a vector in a finite set `S` is at most `#S ^ (1 - 1 / p)` times its `Lᵖ` norm.
The reciprocal is zero for exponent `∞`. -/
theorem sum_norm_le_card_rpow_mul_norm [Fact (1 ≤ p)] (x : PiLp p E) (S : Finset ι) :
    ∑ i ∈ S, ‖x i‖ ≤ (S.card : ℝ) ^ (1 - 1 / p.toReal) * ‖x‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simpa only [ENNReal.toReal_top, div_zero, sub_zero, Real.rpow_one, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul S _ ‖x‖ fun i _ ↦ norm_apply_le x i
  have hp1 : 1 ≤ p.toReal := ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hsum : (∑ i ∈ S, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) ≤ ‖x‖ := by
    rw [norm_eq_sum (zero_lt_one.trans_le hp1)]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_le_sum_of_subset_of_nonneg S.subset_univ fun _ _ _ ↦ by positivity)
      (by positivity)
  have h := Real.Lp_le_card_rpow_mul_Lq_of_nonneg S (fun i _ ↦ norm_nonneg (x i)) one_pos hp1
  simp only [Real.rpow_one, div_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- The sum of coordinate norms of a vector is at most `√(card ι)` times its `L²` norm. -/
theorem sum_norm_le_sqrt_card_mul_norm (x : PiLp 2 E) :
    ∑ i, ‖x i‖ ≤ Real.sqrt (Fintype.card ι) * ‖x‖ := by
  simpa only [PiLp.norm_eq_of_L2, Finset.card_univ, abs_of_nonneg (norm_nonneg _)] using
    Finset.univ.sum_abs_le_sqrt_card_mul_sqrt_sum_sq (fun i ↦ ‖x i‖)

/-- **Splitting off a largest coordinate.** The `L¹` norm of a finite family is at most its sup
norm plus `√(card ι - 1)` times `√(‖x‖₂² - ‖x‖∞²)`, the `L²` norm of the other coordinates: apply
the Cauchy–Schwarz inequality to the `card ι - 1` coordinates other than one of largest norm. -/
theorem norm_toLp_one_le_norm_add_sqrt (x : ∀ i, E i) :
    ‖WithLp.toLp 1 x‖ ≤
      ‖x‖ + √((Fintype.card ι - 1) * (‖WithLp.toLp 2 x‖ ^ 2 - ‖x‖ ^ 2)) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim x 0]
  obtain ⟨k, hk⟩ := Pi.exists_norm_apply_eq_norm x
  have hone : ‖WithLp.toLp 1 x‖ = ‖x k‖ + ∑ i ∈ Finset.univ.erase k, ‖x i‖ := by
    simp only [PiLp.norm_eq_of_L1]
    exact (Finset.add_sum_erase _ (fun i ↦ ‖x i‖) (Finset.mem_univ k)).symm
  have htwo : ‖WithLp.toLp 2 x‖ ^ 2 - ‖x‖ ^ 2 = ∑ i ∈ Finset.univ.erase k, ‖x i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← hk, sub_eq_iff_eq_add']
    exact (Finset.add_sum_erase _ (fun i ↦ ‖x i‖ ^ 2) (Finset.mem_univ k)).symm
  have hcs := (Finset.univ.erase k).sum_abs_le_sqrt_card_mul_sqrt_sum_sq fun i ↦ ‖x i‖
  simp only [abs_norm] at hcs
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one, ← htwo,
    ← Real.sqrt_mul (sub_nonneg.2 (Nat.one_le_cast.2 Fintype.card_pos))] at hcs
  rw [hone, hk]
  linarith

/-- **Comparing norms through sums of coordinate norms.** If the coordinate norms of `f x` add up
to at most `C` times those of `g x`, for every `x`, then for `p ≥ 1` the `Lᵖ` norm of `f x` is at
most a constant times the `L²` norm of `g x`, uniformly in `x`: compare both norms with the sums
of coordinate norms (`PiLp.norm_le_sum_norm`, `PiLp.sum_norm_le_sqrt_card_mul_norm`). -/
theorem exists_norm_le_mul_norm_of_sum_norm_le [Fact (1 ≤ p)] {X κ : Type*} [Fintype κ]
    {β : κ → Type*} [∀ j, SeminormedAddCommGroup (β j)] {f : X → PiLp p β} {g : X → PiLp 2 E}
    {C : ℝ} (h : ∀ x, ∑ j, ‖f x j‖ ≤ C * ∑ i, ‖g x i‖) :
    ∃ C', ∀ x, ‖f x‖ ≤ C' * ‖g x‖ := by
  refine ⟨|C| * Real.sqrt (Fintype.card ι), fun x ↦ ?_⟩
  calc ‖f x‖ ≤ ∑ j, ‖f x j‖ := norm_le_sum_norm _
    _ ≤ |C| * ∑ i, ‖g x i‖ := (h x).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    _ ≤ |C| * (Real.sqrt (Fintype.card ι) * ‖g x‖) :=
      mul_le_mul_of_nonneg_left (sum_norm_le_sqrt_card_mul_norm _) (abs_nonneg C)
    _ = |C| * Real.sqrt (Fintype.card ι) * ‖g x‖ := (mul_assoc ..).symm

/-- Reindexing a finite family along an equivalence preserves its `Lᵖ` norm, for every
exponent. -/
theorem norm_toLp_comp_equiv {E : Type*} [Norm E] {κ : Type*} [Fintype κ]
    (e : κ ≃ ι) (x : ι → E) : ‖WithLp.toLp p (x ∘ e)‖ = ‖WithLp.toLp p x‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp only [norm_eq_card, Set.toFinite_toFinset, Set.toFinset_card]
    exact congrArg Nat.cast (Fintype.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl))
  · simp only [norm_eq_ciSup]
    exact e.iSup_congr fun _ ↦ rfl
  · simp only [norm_eq_sum hp]
    exact congrArg (· ^ _) (Fintype.sum_equiv e _ _ fun _ ↦ rfl)

/-- Extending a finite family by zero along an embedding preserves its `Lᵖ` norm,
for every exponent, including zero and infinity. -/
@[simp]
theorem norm_toLp_extend_zero {E : Type*} [SeminormedAddCommGroup E] {κ : Type*} [Fintype κ]
    (e : ι ↪ κ) (x : ι → E) :
    ‖WithLp.toLp p (Function.extend e x 0)‖ = ‖WithLp.toLp p x‖ := by
  classical
  rcases p.trichotomy with rfl | rfl | hp
  · simp [norm_eq_card, ← Finset.sum_boole,
      Function.apply_extend (fun a : E ↦ if ‖a‖ ≠ 0 then (1 : ℝ) else 0),
      Finset.sum_extend_zero_of_injective _ e.injective]
  · simpa only [PiLp.norm_toLp] using
      (e.injective.factorsThrough x).norm_extend (by simp)
  · simp [norm_eq_sum hp, Function.apply_extend (‖·‖ ^ p.toReal), hp.ne',
      Finset.sum_extend_zero_of_injective _ e.injective]

/-- For `p ≠ 0`, a finite family of multiples of one vector has `Lᵖ` norm equal to the `Lᵖ` norm
of the coefficients times the norm of the vector. -/
theorem norm_toLp_smul_const {F 𝕜 : Type*} [SeminormedAddGroup F] [SeminormedAddGroup 𝕜]
    [SMul 𝕜 F] [NormSMulClass 𝕜 F] (hp : p ≠ 0) (a : ι → 𝕜) (y : F) :
    ‖WithLp.toLp p (fun i ↦ a i • y)‖ = ‖WithLp.toLp p a‖ * ‖y‖ := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · simp only [norm_eq_ciSup, norm_smul]
    exact (Real.iSup_mul_of_nonneg (norm_nonneg y) _).symm
  · have hp_pos := ENNReal.toReal_pos hp hp'
    rw [← Real.rpow_left_inj (PiLp.norm_nonneg' _)
      (mul_nonneg (PiLp.norm_nonneg' _) (norm_nonneg y)) hp_pos.ne',
      Real.mul_rpow (PiLp.norm_nonneg' _) (norm_nonneg y), norm_rpow_eq_sum hp_pos,
      norm_rpow_eq_sum hp_pos, Finset.sum_mul]
    simp only [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg y)]

/-- If `‖x i‖ ≤ C * ‖y i‖` for every coordinate `i`, then `‖x‖ ≤ C * ‖y‖` in `PiLp p`,
for `1 ≤ p`. -/
theorem norm_le_mul_of_forall_norm_le_mul [Fact (1 ≤ p)]
    [∀ i, SeminormedAddCommGroup (F i)] {x : PiLp p E} {y : PiLp p F} {C : ℝ}
    (h : ∀ i, ‖x i‖ ≤ C * ‖y i‖) : ‖x‖ ≤ C * ‖y‖ := by
  by_cases hC : 0 ≤ C
  · calc
      ‖x‖ ≤ ‖C • WithLp.toLp p (fun i ↦ ‖y i‖)‖ :=
        norm_mono fun i ↦ by simpa [abs_of_nonneg hC] using h i
      _ = C * ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, norm_norm y]
  · -- A negative constant forces every norm to vanish.
    have hy0 (i : ι) : ‖y i‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (x i), norm_nonneg (y i), h i]) (norm_nonneg _)
    have hy : ‖y‖ = 0 := le_antisymm
      (by simpa using norm_mono (y := (0 : PiLp p F)) fun i ↦ by simp [hy0])
      (norm_nonneg _)
    rw [hy, mul_zero]
    simpa using norm_mono (y := (0 : PiLp p E)) fun i ↦ by simpa [hy0] using h i

/-- Rescaling a nonnegative family `c` with `N = ‖c‖_{ℓ^q}`, `0 < q < ∞`, to
`(N (c i / N) ^ (q / p))_i` preserves its norm in `ℓ^p` for every `p ≠ 0`. -/
theorem norm_toLp_mul_div_rpow {q : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) (hp : p ≠ 0)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ‖WithLp.toLp p fun i ↦ ‖WithLp.toLp q c‖ * (c i / ‖WithLp.toLp q c‖) ^ (q.toReal / p.toReal)‖
      = ‖WithLp.toLp q c‖ := by
  by_cases hc₀ : ∀ i, c i = 0
  · have hN : ‖WithLp.toLp q c‖ = 0 :=
      norm_eq_zero_of_forall_norm_eq_zero (fun i ↦ by simp [hc₀ i])
    simp only [hN, zero_mul]
    exact norm_eq_zero_of_forall_norm_eq_zero (fun i ↦ by simp)
  obtain ⟨i, hi⟩ := not_forall.mp hc₀
  have : Nonempty ι := ⟨i⟩
  set N := ‖WithLp.toLp q c‖
  have hN : 0 < N := norm_pos_of_norm_apply_pos (x := WithLp.toLp q c)
    (norm_pos_iff.2 hi)
  rcases eq_or_ne p ∞ with rfl | hp'
  · simp [abs_of_pos hN]
  have hp₀ := ENNReal.toReal_pos hp hp'
  -- `∑ᵢ (c i / N) ^ q = 1`
  have hsum : ∑ i, (c i / N) ^ q.toReal = 1 := by
    have h := norm_rpow_eq_sum (ENNReal.toReal_pos hq₀ hq) (WithLp.toLp q c)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hc _)] at h
    simp_rw [Real.div_rpow (hc _) hN.le, ← Finset.sum_div, ← h]
    exact div_self (by positivity)
  rw [← Real.rpow_left_inj (PiLp.norm_nonneg' _) hN.le hp₀.ne', norm_rpow_eq_sum hp₀]
  have hterm (i : ι) : ‖(WithLp.toLp p fun i ↦ N * (c i / N) ^ (q.toReal / p.toReal)) i‖ ^
      p.toReal = N ^ p.toReal * (c i / N) ^ q.toReal := by
    have hb : 0 ≤ c i / N := div_nonneg (hc i) hN.le
    rw [toLp_apply, Real.norm_of_nonneg (by positivity), Real.mul_rpow hN.le (by positivity),
      ← Real.rpow_mul hb, div_mul_cancel₀ _ hp₀.ne']
  simp_rw [hterm, ← Finset.mul_sum, hsum, mul_one]

section Constant

variable [Fact (1 ≤ p)] {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Applying a map with `‖g v‖ ≤ C * ‖v‖` to each member of a finite family multiplies its
`Lᵖ` norm by at most `C`. -/
theorem norm_toLp_comp_le {g : E → F} {C : ℝ} (hg : ∀ v, ‖g v‖ ≤ C * ‖v‖)
    (x : ι → E) : ‖WithLp.toLp p (fun i ↦ g (x i))‖ ≤ C * ‖WithLp.toLp p x‖ :=
  norm_le_mul_of_forall_norm_le_mul fun i ↦ hg (x i)

/-- A linear combination `∑ i, s i • v i` whose coefficients are the coordinates of a vector `s`
of `Lᵖ`, `p ≥ 1`, has norm at most `‖s‖ * ∑ i, ‖v i‖`. -/
theorem norm_sum_smul_le {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 F]
    [IsBoundedSMul 𝕜 F] (s : PiLp p fun _ : ι ↦ 𝕜) (v : ι → F) :
    ‖∑ i, s i • v i‖ ≤ ‖s‖ * ∑ i, ‖v i‖ := by
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (norm_smul_le _ _).trans <| mul_le_mul_of_nonneg_right (norm_apply_le s i) (norm_nonneg _)

end Constant

/-- If `n ≠ 0` vectors `y i` span `ℓʳₙ` isometrically, that is, `‖∑ i, c i • y i‖` is the `ℓʳ`
norm of `c` for every scalar tuple `c`, then every `y i` is a unit vector, so the `ℓᵖ` norm of
the tuple `y` is `n ^ (1 / p)` for every exponent `1 ≤ p ≤ ∞`. -/
theorem ofReal_norm_toLp_eq_of_norm_sum_smul_eq [Fact (1 ≤ p)] {𝕜 F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {y : Fin n → F} (hy : ∀ c : Fin n → 𝕜, ‖∑ i, c i • y i‖ = ‖WithLp.toLp r c‖) (hn : n ≠ 0) :
    ENNReal.ofReal ‖WithLp.toLp p y‖ = (n : ℝ≥0∞) ^ p.toReal⁻¹ := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hy₁ (i : Fin n) : ‖y i‖ = 1 := by
    simpa [Pi.single_apply] using hy (Pi.single i 1)
  rw [norm_eq_of_forall_norm_eq (y := WithLp.toLp p (Function.const (Fin n) (1 : ℝ)))
    fun i ↦ by simp [hy₁], norm_toLp_const']
  simp only [Fintype.card_fin, one_div, ENNReal.toReal_inv, NNReal.coe_natCast, norm_one, mul_one]
  rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_natCast]

section L2

variable {E : Type*} [SeminormedAddCommGroup E]

/-- In `L²`, a difference of two coordinates has norm at most `√2` times the norm of the
vector. -/
theorem norm_sub_le_sqrt_two_mul_norm (v : PiLp 2 fun _ : ι ↦ E) (i j : ι) :
    ‖v i - v j‖ ≤ √2 * ‖v‖ := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · rw [sub_self, norm_zero]
    positivity
  have hpair : ‖v i‖ ^ 2 + ‖v j‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have := Finset.sum_le_univ_sum_of_nonneg (s := {i, j}) fun k ↦ sq_nonneg ‖v k‖
    rwa [Finset.sum_pair hij, ← norm_sq_eq_of_L2] at this
  have hsq : ‖v i - v j‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_sub_le (v i) (v j), norm_nonneg (v i - v j), norm_nonneg (v i),
      norm_nonneg (v j), sq_nonneg (‖v i‖ - ‖v j‖)]
  calc ‖v i - v j‖ = √(‖v i - v j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(2 * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √2 * ‖v‖ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg v)]

/-- In `L²`, the map `v ↦ v i - v j` is `√2`-Lipschitz. -/
theorem lipschitzWith_apply_sub_apply (i j : ι) :
    LipschitzWith (NNReal.sqrt 2) fun v : PiLp 2 (fun _ : ι ↦ E) ↦ v i - v j :=
  LipschitzWith.of_dist_le_mul fun v w ↦ by
    simpa [dist_eq_norm, sub_sub_sub_comm] using norm_sub_le_sqrt_two_mul_norm (v - w) i j

end L2

section PseudoMetricSpace

variable [Fact (1 ≤ p)] {β : ι → Type*} [∀ i, PseudoMetricSpace (β i)]

/-- The sup distance of the coordinate vectors is at most the `Lᵖ` distance, `p ≥ 1`. -/
theorem dist_ofLp_le (x y : PiLp p β) : dist (WithLp.ofLp x) (WithLp.ofLp y) ≤ dist x y := by
  simpa only [NNReal.coe_one, one_mul] using (lipschitzWith_ofLp p β).dist_le_mul x y

/-- The closed ball of radius `r` about `x` lies in the closed sup-metric ball of radius `r`
about `ofLp x`. -/
theorem closedBall_subset_preimage_ofLp_closedBall (x : PiLp p β) (r : ℝ) :
    Metric.closedBall x r ⊆ WithLp.ofLp ⁻¹' Metric.closedBall (WithLp.ofLp x) r := fun y hy ↦
  (dist_ofLp_le y x).trans hy

/-- The open ball of radius `r` about `x` lies in the open sup-metric ball of radius `r`
about `ofLp x`. -/
theorem ball_subset_preimage_ofLp_ball (x : PiLp p β) (r : ℝ) :
    Metric.ball x r ⊆ WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp x) r := fun y hy ↦
  (dist_ofLp_le y x).trans_lt hy

/-- The `L²` distance is at most the square root of the coordinate count times the sup distance
between the coordinate vectors. -/
theorem dist_le_sqrt_card_mul_dist_ofLp (x y : PiLp 2 β) :
    dist x y ≤ Real.sqrt (Fintype.card ι) * dist (WithLp.ofLp x) (WithLp.ofLp y) := by
  simpa [NNReal.coe_rpow, Real.sqrt_eq_rpow] using
    (lipschitzWith_toLp 2 β).dist_le_mul (WithLp.ofLp x) (WithLp.ofLp y)

/-- A sup-metric closed ball of radius `r` pulls back into the `L²` closed ball of radius
`√(card ι) * r`. -/
theorem preimage_ofLp_closedBall_subset_closedBall (x : PiLp 2 β) (r : ℝ) :
    WithLp.ofLp ⁻¹' Metric.closedBall (WithLp.ofLp x) r ⊆
      Metric.closedBall x (Real.sqrt (Fintype.card ι) * r) := fun y hy ↦
  (dist_le_sqrt_card_mul_dist_ofLp y x).trans
    (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _))

/-- A sup-metric open ball of radius `r` pulls back into the `L²` open ball of radius
`√(card ι) * r`. The index type must be nonempty so that this scale factor is positive. -/
theorem preimage_ofLp_ball_subset_ball [Nonempty ι] (x : PiLp 2 β) (r : ℝ) :
    WithLp.ofLp ⁻¹' Metric.ball (WithLp.ofLp x) r ⊆
      Metric.ball x (Real.sqrt (Fintype.card ι) * r) := fun y hy ↦
  (dist_le_sqrt_card_mul_dist_ofLp y x).trans_lt
    (mul_lt_mul_of_pos_left hy (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)))

end PseudoMetricSpace

section SeminormedAddCommGroup

variable {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)]

/-- The sup norm of the coordinate vector is at most the `Lᵖ` norm, `p ≥ 1`. -/
theorem norm_ofLp_le [Fact (1 ≤ p)] (x : PiLp p β) : ‖WithLp.ofLp x‖ ≤ ‖x‖ := by
  simpa only [dist_zero_right, WithLp.ofLp_zero] using dist_ofLp_le x 0

/-- The `L²` norm is at most the square root of the coordinate count times the sup norm of the
coordinate vector. -/
theorem norm_le_sqrt_card_mul_norm_ofLp (x : PiLp 2 β) :
    ‖x‖ ≤ Real.sqrt (Fintype.card ι) * ‖WithLp.ofLp x‖ := by
  simpa only [dist_zero_right, WithLp.ofLp_zero] using dist_le_sqrt_card_mul_dist_ofLp x 0

/-- If every coordinate has norm at most `c`, then the `L²` norm is at most the square root of the
coordinate count times `c`. -/
theorem norm_le_sqrt_card_mul_of_forall_norm_le {x : PiLp 2 β} {c : ℝ} (hx : ∀ i, ‖x i‖ ≤ c) :
    ‖x‖ ≤ Real.sqrt (Fintype.card ι) * c := by
  refine (norm_le_sqrt_card_mul_norm_ofLp x).trans ?_
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · simp
  · gcongr
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hx i))).2 hx

end SeminormedAddCommGroup

section UniformSpace

variable {β : ι → Type*} [∀ i, UniformSpace (β i)]

omit [Fintype ι] in
/-- Maps into `PiLp p β` converge uniformly exactly when each coordinate does. -/
theorem tendstoUniformly_iff {κ α : Type*} {l : Filter κ} {F : κ → α → PiLp p β}
    {g : α → PiLp p β} :
    TendstoUniformly F g l ↔ ∀ i, TendstoUniformly (fun k z ↦ F k z i) (fun z ↦ g z i) l := by
  refine ⟨fun h i ↦ ((Pi.uniformContinuous_proj β i).comp (uniformContinuous_ofLp p β))
    |>.comp_tendstoUniformly h, fun h ↦ ?_⟩
  have hpi : TendstoUniformly (fun k z ↦ WithLp.ofLp (F k z)) (fun z ↦ WithLp.ofLp (g z)) l := by
    simp_rw [tendstoUniformly_iff_tendstoUniformlyOnFilter] at h ⊢
    exact TauCeti.tendstoUniformlyOnFilter_pi_iff.2 h
  exact (uniformContinuous_toLp p β).comp_tendstoUniformly hpi

end UniformSpace

section Single

variable [DecidableEq ι]

omit [Fintype ι] in
/-- Scalar multiplication commutes with `PiLp.single`. -/
@[simp]
theorem single_smul {𝕜 : Type*} {β : ι → Type*} [∀ i, Zero (β i)] [∀ i, SMulZeroClass 𝕜 (β i)]
    (p : ℝ≥0∞) (i : ι) (c : 𝕜) (a : β i) :
    single p i (c • a) = c • single p i a := by
  simp_rw [← toLp_single, ← WithLp.toLp_smul]
  exact congrArg (WithLp.toLp p)
    (Pi.single_op (fun i ↦ (c • · : β i → β i)) (fun _ ↦ smul_zero _) i a)

/-- Changing the signs of coordinate-supported vectors preserves their finite `Lᵖ` norm. -/
@[simp]
theorem norm_sum_units_smul_single (ε : ι → ℤˣ) (x : ∀ i, E i) :
    ‖∑ i, ε i • single p i (x i)‖ = ‖WithLp.toLp p x‖ := by
  calc
    _ = ‖WithLp.toLp p (fun i ↦ ε i • x i)‖ := by
      congr 1
      simpa only [toLp_apply, single_smul] using
        univ_sum_single (WithLp.toLp p (fun i ↦ ε i • x i))
    _ = _ := norm_eq_of_forall_norm_eq fun i ↦ norm_units_zsmul (ε i) (x i)

omit [Fintype ι] in
/-- Inclusion of the `i`-th coordinate into `PiLp p β` as a continuous linear map. -/
def singleCLM (p : ℝ≥0∞) (𝕜 : Type*) [Semiring 𝕜] (β : ι → Type*)
    [∀ i, TopologicalSpace (β i)] [∀ i, AddCommGroup (β i)] [∀ i, Module 𝕜 (β i)] (i : ι) :
    β i →L[𝕜] PiLp p β :=
  (continuousLinearEquiv p 𝕜 β).symm.toContinuousLinearMap.comp (.single 𝕜 β i)

omit [Fintype ι] in
@[simp]
theorem singleCLM_apply {𝕜 : Type*} [Semiring 𝕜] {β : ι → Type*}
    [∀ i, TopologicalSpace (β i)] [∀ i, AddCommGroup (β i)] [∀ i, Module 𝕜 (β i)]
    (i : ι) (a : β i) :
    singleCLM p 𝕜 β i a = single p i a := by
  simp [singleCLM]

@[simp]
theorem toContinuousLinearMap_singleLI [Fact (1 ≤ p)] {𝕜 : Type*} [Semiring 𝕜]
    {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)] [∀ i, Module 𝕜 (β i)] (i : ι) :
    (singleLI (𝕜 := 𝕜) p β i).toContinuousLinearMap = singleCLM p 𝕜 β i := by
  ext a
  simp

/-- The coordinate projections and inclusions decompose the identity on `PiLp p β`. -/
theorem sum_singleCLM_comp_proj [Fact (1 ≤ p)] {𝕜 : Type*} [Semiring 𝕜] {β : ι → Type*}
    [∀ i, NormedAddCommGroup (β i)] [∀ i, Module 𝕜 (β i)] :
    ∑ i, (singleCLM p 𝕜 β i).comp (proj p β i) = ContinuousLinearMap.id 𝕜 (PiLp p β) := by
  ext x j
  simp

/-- The operator norm of `PiLp.singleCLM` is at most `1`. -/
theorem norm_singleCLM_le [Fact (1 ≤ p)] {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)] [∀ i, NormedSpace 𝕜 (β i)] (i : ι) :
    ‖singleCLM p 𝕜 β i‖ ≤ 1 := by
  rw [← toContinuousLinearMap_singleLI]
  exact (singleLI (𝕜 := 𝕜) p β i).norm_toContinuousLinearMap_le

end Single

section coordIndicator

variable {ι' α : Type*}

/-- Coordinatewise masking of a `PiLp` vector onto a set `s : Set α`. -/
noncomputable def coordIndicator [Zero α] (s : Set α) (g : PiLp p fun _ : ι' ↦ α) :
    PiLp p fun _ : ι' ↦ α :=
  WithLp.toLp p fun i ↦ s.indicator id (g i)

@[simp]
theorem coordIndicator_apply [Zero α] (s : Set α) (g : PiLp p fun _ : ι' ↦ α) (i : ι') :
    coordIndicator s g i = s.indicator id (g i) := by
  simp [coordIndicator]

/-- Masking onto `s` and onto `sᶜ` partition a `PiLp` vector into two summands. -/
theorem coordIndicator_add_compl [AddCommGroup α] (s : Set α) (g : PiLp p fun _ : ι' ↦ α) :
    coordIndicator s g + coordIndicator sᶜ g = g := by
  ext i
  exact congrFun (Set.indicator_self_add_compl s id) (g i)

/-- Coordinatewise masking onto a set does not increase the `Lᵖ` norm. -/
theorem norm_coordIndicator_le [Fintype ι'] [SeminormedAddGroup α] (s : Set α)
    (g : PiLp p fun _ : ι' ↦ α) : ‖coordIndicator s g‖ ≤ ‖g‖ :=
  PiLp.norm_mono fun i ↦ norm_indicator_le_norm_self (f := id) (s := s) (a := g i)

end coordIndicator

/-- For `1 ≤ q`, the closed unit ball of the real space `ℓ^q(ι)` has, for every `δ > 0`, a finite
nonempty net inside the ball for the coordinatewise distance `δ`. -/
theorem exists_finset_forall_abs_sub_le (q : ℝ≥0∞) [Fact (1 ≤ q)] {δ : ℝ}
    (hδ : 0 < δ) : ∃ T : Finset (ι → ℝ), T.Nonempty ∧ (∀ c ∈ T, ‖WithLp.toLp q c‖ ≤ 1) ∧
      ∀ b : ι → ℝ, ‖WithLp.toLp q b‖ ≤ 1 → ∃ c ∈ T, ∀ i, |b i - c i| ≤ δ := by
  set B : Set (ι → ℝ) := {b | ‖WithLp.toLp q b‖ ≤ 1}
  have hB : B ⊆ Metric.closedBall 0 1 := fun b hb ↦ by
    simpa [B] using (PiLp.norm_ofLp_le (WithLp.toLp q b)).trans hb
  obtain ⟨t, htB, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded
    ((isCompact_closedBall _ _).totallyBounded.subset hB) δ hδ
  have hcover' (b : ι → ℝ) (hb : b ∈ B) : ∃ c ∈ t, ∀ i, |b i - c i| ≤ δ := by
    obtain ⟨c, hc, hbc⟩ := Set.mem_iUnion₂.1 (hcover hb)
    refine ⟨c, hc, fun i ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hbc
    simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (b - c) i).trans hbc.le)
  obtain ⟨c₀, hc₀, -⟩ := hcover' 0 (by simp [B])
  exact ⟨htfin.toFinset, ⟨c₀, htfin.mem_toFinset.2 hc₀⟩,
    fun c hc ↦ htB (htfin.mem_toFinset.1 hc),
    fun b hb ↦ (hcover' b hb).imp fun c hc ↦ ⟨htfin.mem_toFinset.2 hc.1, hc.2⟩⟩

end PiLp

namespace ContinuousLinearMap

/-- Decomposing a continuous linear map on a finite `PiLp` product along the coordinate
inclusions `PiLp.singleCLM`. -/
theorem sum_comp_piLpSingleCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ≥0∞}
    {𝕜 M : Type*} [Semiring 𝕜] {β : ι → Type*}
    [∀ i, TopologicalSpace (β i)] [∀ i, AddCommGroup (β i)] [∀ i, Module 𝕜 (β i)]
    [TopologicalSpace M] [AddCommMonoid M] [Module 𝕜 M]
    (L : PiLp p β →L[𝕜] M) (v : PiLp p β) :
    ∑ i, L.comp (PiLp.singleCLM p 𝕜 β i) (v i) = L v := by
  simp only [ContinuousLinearMap.comp_apply, PiLp.singleCLM_apply]
  rw [← map_sum, PiLp.univ_sum_single]

/-- A continuous linear map on `PiLp p` with scalar coordinates scales its value on a unit
coordinate vector: `T (c • eᵢ) = c • T eᵢ`. The `PiLp` form of
`ContinuousLinearMap.apply_lp_single`. -/
theorem apply_piLpSingle {ι : Type*} [DecidableEq ι] {p : ℝ≥0∞} {𝕜 M : Type*} [Ring 𝕜]
    [TopologicalSpace 𝕜] [TopologicalSpace M] [AddCommMonoid M] [Module 𝕜 M]
    (T : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] M) (i : ι) (c : 𝕜) :
    T (PiLp.single p i c) = c • T (PiLp.single p i 1) := by
  rw [← map_smul, ← PiLp.single_smul, smul_eq_mul, mul_one]

end ContinuousLinearMap

namespace TauCeti

/-- A finite supremum-norm product embeds linearly isometrically into a product with at least
as many coordinates. -/
theorem nonempty_linearIsometry_pi_of_card_le {𝕜 E ι ι' : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [Fintype ι] [Fintype ι']
    (h : Fintype.card ι ≤ Fintype.card ι') : Nonempty ((ι → E) →ₗᵢ[𝕜] (ι' → E)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨(PiLp.equivₗᵢ (𝕜 := 𝕜) _).toLinearIsometry.comp
    ((LinearIsometry.piLpExtendByZero ∞ 𝕜 E e).comp
      (PiLp.equivₗᵢ (𝕜 := 𝕜) _).symm.toLinearIsometry)⟩

end TauCeti

namespace LinearIsometry

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E]
  [Module 𝕜 E] {ι ι' : Type*} [Fintype ι] [Fintype ι'] {k n : ℕ}

/-- Extending a vector of `Lᵖ(ι, E)` by zero along an embedding `f : ι ↪ ι'` puts its coordinate
`i` in the slot `f i`. -/
theorem piLpExtendByZero_apply_apply (f : ι ↪ ι') (v : PiLp p fun _ : ι ↦ E) (i : ι) :
    piLpExtendByZero p 𝕜 E f v (f i) = v i := by
  simpa using f.injective.extend_apply (fun i ↦ v i) 0 i

/-- The vectors of `Lᵖ(ι', E)` obtained by extending a vector of `Lᵖ(ι, E)` by zero along an
embedding `f : ι ↪ ι'` are those whose coordinates outside the range of `f` vanish. -/
theorem range_piLpExtendByZero (f : ι ↪ ι') :
    Set.range (piLpExtendByZero p 𝕜 E f) =
      {y : PiLp p fun _ : ι' ↦ E | ∀ j ∉ Set.range f, y j = 0} := by
  refine Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨w, rfl⟩ j hj
    exact piLpExtendByZero_apply_eq_zero hj w
  · refine ⟨WithLp.toLp p fun i ↦ y (f i), PiLp.ext fun j ↦ ?_⟩
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hj
      rw [piLpExtendByZero_apply_apply, PiLp.toLp_apply]
    · rw [piLpExtendByZero_apply_eq_zero hj, hy j hj]

/-- Extending a vector of `Lᵖ(Fin k, E)` by zero onto the first `k` coordinates of
`Lᵖ(Fin n, E)` puts its coordinates in the slots `j < k` and zeros elsewhere. -/
theorem piLpExtendByZero_castLEEmb_apply (hk : k ≤ n) (w : PiLp p fun _ : Fin k ↦ E)
    (j : Fin n) :
    piLpExtendByZero p 𝕜 E (Fin.castLEEmb hk) w j = if h : j.val < k then w ⟨j, h⟩ else 0 := by
  split_ifs with h
  · simpa only [Fin.castLEEmb_apply, Fin.castLE_mk, Fin.eta] using
      piLpExtendByZero_apply_apply (Fin.castLEEmb hk) w ⟨j, h⟩
  · exact piLpExtendByZero_apply_eq_zero (by simpa [Fin.range_castLE] using h) w

/-- The vectors of `Lᵖ(Fin n, E)` obtained by extending a vector of `Lᵖ(Fin k, E)` by zero are
those whose coordinates `j ≥ k` vanish. -/
theorem range_piLpExtendByZero_castLEEmb (hk : k ≤ n) :
    Set.range (piLpExtendByZero p 𝕜 E (Fin.castLEEmb hk)) =
      {y : PiLp p fun _ : Fin n ↦ E | ∀ j : Fin n, k ≤ j.val → y j = 0} := by
  simp [range_piLpExtendByZero, Fin.range_castLE]

end LinearIsometry

namespace LinearIsometry

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 : Type*} [SeminormedRing 𝕜]
  {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- A finite sum paired with a vector extended by zero along an embedding reduces to the sum over
the original coordinates. -/
theorem sum_mul_piLpExtendByZero (f : ι ↪ ι') (x : PiLp p fun _ : ι ↦ 𝕜) (h : ι' → 𝕜) :
    ∑ b, h b * piLpExtendByZero p 𝕜 𝕜 f x b = ∑ a, h (f a) * x a :=
  (Fintype.sum_of_injective f f.injective _ _
    (fun b hb ↦ by rw [piLpExtendByZero_apply_eq_zero hb, mul_zero])
    fun a ↦ by rw [piLpExtendByZero_apply_apply]).symm

end LinearIsometry

namespace PiLp

variable {𝕜 ι : Type*} {E F G : ι → Type*} (p : ℝ≥0∞) [Semiring 𝕜]
variable [∀ i, AddCommGroup (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, Module 𝕜 (E i)]
variable [∀ i, AddCommGroup (F i)] [∀ i, TopologicalSpace (F i)] [∀ i, Module 𝕜 (F i)]
variable [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module 𝕜 (G i)]

/-- The block-diagonal operator `x ↦ (T i (x i))ᵢ` between the `Lᵖ` products of two families of
topological modules. For `p = 2` and Hilbert spaces this is the orthogonal direct sum of the
operators `T i` on finite Hilbert sums. -/
noncomputable def piMap (T : ∀ i, E i →L[𝕜] F i) : PiLp p E →L[𝕜] PiLp p F :=
  (PiLp.continuousLinearEquiv p 𝕜 E).symm.arrowCongrEquiv (PiLp.continuousLinearEquiv p 𝕜 F).symm
    (ContinuousLinearMap.piMap T)

@[simp]
theorem piMap_apply (T : ∀ i, E i →L[𝕜] F i) (x : PiLp p E) (i : ι) :
    piMap p T x i = T i (x i) :=
  (rfl)

/-- A block-diagonal operator with injective blocks is injective. -/
theorem piMap_injective {T : ∀ i, E i →L[𝕜] F i} (hT : ∀ i, Function.Injective (T i)) :
    Function.Injective (piMap p T) := fun _ _ h ↦
  WithLp.ofLp_injective p (Function.Injective.piMap hT (congrArg WithLp.ofLp h))

/-- Under the identification `PiLp.continuousLinearEquiv` of `Lᵖ` products with plain products,
the block-diagonal operator `PiLp.piMap p T` is `ContinuousLinearMap.piMap T`. -/
theorem continuousLinearEquiv_comp_piMap (T : ∀ i, E i →L[𝕜] F i) :
    (PiLp.continuousLinearEquiv p 𝕜 F : PiLp p F →L[𝕜] ∀ i, F i) ∘L piMap p T =
      ContinuousLinearMap.piMap T ∘L
        (PiLp.continuousLinearEquiv p 𝕜 E : PiLp p E →L[𝕜] ∀ i, E i) :=
  (rfl)

/-- The block-diagonal operator with identity blocks is the identity. -/
@[simp]
theorem piMap_id : piMap p (fun i ↦ ContinuousLinearMap.id 𝕜 (E i)) = .id 𝕜 (PiLp p E) :=
  (rfl)

/-- Block-diagonal operators compose blockwise. -/
@[simp]
theorem piMap_comp (S : ∀ i, F i →L[𝕜] G i) (T : ∀ i, E i →L[𝕜] F i) :
    piMap p (fun i ↦ S i ∘L T i) = piMap p S ∘L piMap p T :=
  (rfl)

/-- A block-diagonal operator maps the `i`-th coordinate inclusion through its `i`-th block. -/
@[simp]
theorem piMap_comp_singleCLM [DecidableEq ι] (T : ∀ i, E i →L[𝕜] F i) (i : ι) :
    piMap p T ∘L singleCLM p 𝕜 E i = singleCLM p 𝕜 F i ∘L T i := by
  ext x j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

end PiLp

namespace PiLp

variable {𝕜 ι : Type*} {E F : ι → Type*} (p : ℝ≥0∞) [Semiring 𝕜]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, Module 𝕜 (F i)]

/-- The `i`-th coordinate of a block-diagonal operator is its `i`-th block applied to the `i`-th
coordinate. -/
@[simp]
theorem proj_comp_piMap (T : ∀ i, E i →L[𝕜] F i) (i : ι) :
    proj p F i ∘L piMap p T = T i ∘L proj p E i :=
  (rfl)

end PiLp

namespace PiLp

variable {𝕜 ι : Type*} [Fintype ι] {E F : ι → Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]

/-- **The norm of a block-diagonal operator.** For `p ≥ 1`, if every block `T i` has operator norm
at most `C ≥ 0`, then so does the block-diagonal operator `PiLp.piMap p T` on the `Lᵖ` product. -/
theorem norm_piMap_le {T : ∀ i, E i →L[𝕜] F i} {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) :
    ‖piMap p T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  -- Compare coordinatewise with the vector of coordinate norms of `x`, scaled by `C`.
  calc ‖piMap p T x‖ ≤ ‖C • WithLp.toLp p (fun i ↦ ‖x i‖)‖ := norm_mono fun i ↦ by
        simpa [abs_of_nonneg hC] using (T i).le_of_opNorm_le (hT i) (x i)
    _ = C * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hC, norm_norm]

end PiLp

namespace PiLp

variable {𝕜 ι : Type*} [Fintype ι] {β : ι → Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace 𝕜 (β i)]

/-- For `p ≥ 1`, each coordinate projection `PiLp.proj p β i : PiLp p β →L[𝕜] β i` has operator
norm at most `1`. -/
theorem norm_proj_le_one (i : ι) :
    ‖(proj p β i : PiLp p β →L[𝕜] β i)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa only [proj_apply, one_mul] using norm_apply_le v i

/-- For `p ≥ 1`, each coordinate projection `PiLp.proj p β i : PiLp p β →L[𝕜] β i` has `ℝ≥0`
operator norm at most `1`. -/
theorem nnNorm_proj_le_one (i : ι) :
    ‖(proj p β i : PiLp p β →L[𝕜] β i)‖₊ ≤ 1 := by
  exact_mod_cast norm_proj_le_one (𝕜 := 𝕜) (β := β) (p := p) i

/-- For `p ≥ 1`, each coordinate projection `PiLp.proj p β i : PiLp p β →L[𝕜] β i` has extended
operator norm at most `1`. -/
theorem eNorm_proj_le_one (i : ι) :
    ‖(proj p β i : PiLp p β →L[𝕜] β i)‖ₑ ≤ 1 := by
  rw [eNorm_eq_nnNorm]
  exact ENNReal.coe_le_one_iff.mpr (nnNorm_proj_le_one (𝕜 := 𝕜) (β := β) (p := p) i)

end PiLp

namespace LinearIsometryEquiv

section CongrLeft

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E]
  [Module 𝕜 E] {ι : Type*} [Fintype ι]

/-- Reindexing the coordinates of `Lᵖ(ι, E)` along the identity of `ι` is the identity. -/
@[simp]
theorem piLpCongrLeft_refl :
    piLpCongrLeft p 𝕜 E (Equiv.refl ι) = LinearIsometryEquiv.refl 𝕜 (PiLp p fun _ : ι ↦ E) := by
  ext x i
  simp [piLpCongrLeft_apply, Equiv.piCongrLeft'_refl]

/-- Reindexing the coordinates of `Lᵖ(ι, E)` along `e` composes them with `e.symm`. -/
theorem ofLp_piLpCongrLeft {ι' : Type*} [Fintype ι'] (e : ι ≃ ι') (v : PiLp p fun _ : ι ↦ E) :
    (piLpCongrLeft p 𝕜 E e v).ofLp = v.ofLp ∘ e.symm :=
  funext fun _ ↦ by simp [piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- Reindexing the coordinates of `Lᵖ(ι, E)` along `e` moves the coordinate at `i` to `e i`. -/
@[simp, grind =]
theorem piLpCongrLeft_apply_apply {ι' : Type*} [Fintype ι'] (e : ι ≃ ι')
    (v : PiLp p fun _ : ι ↦ E) (i : ι) : piLpCongrLeft p 𝕜 E e v (e i) = v i := by
  simp [piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

end CongrLeft

section SubmodulePiLp
variable {ι 𝕜 X : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] [Ring 𝕜]
  [SeminormedAddCommGroup X] [Module 𝕜 X] {F : ι → Type*} [∀ i, SeminormedAddCommGroup (F i)]
  [∀ i, Module 𝕜 (F i)] (e : X ≃ₗᵢ[𝕜] PiLp p F) (M : Submodule 𝕜 X)
  (N : ∀ i, Submodule 𝕜 (F i)) (hMN : ∀ x, x ∈ M ↔ ∀ i, e x i ∈ N i)

/-- Restrict a linear isometry equivalence `e : X ≃ₗᵢ[𝕜] PiLp p F` to a submodule `M` of `X`
characterized coordinatewise by `x ∈ M ↔ ∀ i, e x i ∈ N i`. -/
noncomputable def submodulePiLp : ↥M ≃ₗᵢ[𝕜] PiLp p (fun i ↦ ↥(N i)) where
  toFun x := WithLp.toLp p fun i ↦ ⟨e x.val i, (hMN x.val).mp x.property i⟩
  invFun g := ⟨e.symm (WithLp.toLp p fun i ↦ (g i : F i)),
    (hMN _).mpr fun i ↦ by rw [e.apply_symm_apply, PiLp.toLp_apply]; exact (g i).property⟩
  map_add' _ _ := by ext i : 2; simp [map_add]
  map_smul' _ _ := by ext i : 2; simp
  left_inv x := Subtype.ext <| by have hx := WithLp.toLp_ofLp p (e x.val); simp [hx]
  right_inv _ := by ext i : 2; simp
  norm_map' x := (le_antisymm (PiLp.norm_mono fun _ ↦ by simp [PiLp.toLp_apply])
    (PiLp.norm_mono fun _ ↦ by simp [PiLp.toLp_apply])).trans
      ((e.norm_map x.val).trans (Submodule.norm_coe x))

/-- Coordinatewise evaluation of `e.submodulePiLp M N hMN` in `F i`. -/
@[simp] theorem coe_submodulePiLp_apply (x : ↥M) (i : ι) :
    (e.submodulePiLp M N hMN x i : F i) = e x.val i := (rfl)

/-- Coordinatewise evaluation of `(e.submodulePiLp M N hMN).symm` under `e`. -/
@[simp] theorem apply_coe_submodulePiLp_symm (g : PiLp p (fun i ↦ ↥(N i))) (i : ι) :
    e ((e.submodulePiLp M N hMN).symm g : X) i = (g i : F i) := by
  rw [← e.coe_submodulePiLp_apply M N hMN, LinearIsometryEquiv.apply_symm_apply]

/-- On `PiLp.single`, `(e.submodulePiLp M N hMN).symm` embeds via `e.symm`. -/
theorem coe_submodulePiLp_symm_single [DecidableEq ι] (j : ι) (h : ↥(N j)) :
    ((e.submodulePiLp M N hMN).symm (PiLp.single p j h) : X) =
      e.symm (PiLp.single p j (h : F j)) :=
  e.injective <| by
    rw [e.apply_symm_apply]; ext k : 1; rw [e.apply_coe_submodulePiLp_symm M N hMN]
    rcases eq_or_ne k j with rfl | hkj <;> simp [*]
end SubmodulePiLp

end LinearIsometryEquiv

namespace PiLp

/-- The squared extended norm of a finite `L²` product is the sum of those of the components. -/
theorem eNorm_sq_eq_of_L2 {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] (x : PiLp 2 E) : ‖x‖ₑ ^ 2 = ∑ i, ‖x i‖ₑ ^ 2 := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_eq_of_L2]
  exact ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity

variable {ι : Type*} {E : ι → Type*} (p : ℝ≥0∞) [∀ i, UniformSpace (E i)] [∀ i, Nonempty (E i)]

/-- Each factor of a complete `L^p` product of nonempty uniform spaces is complete. -/
theorem completeSpace_of_completeSpace [CompleteSpace (PiLp p E)] (i : ι) :
    CompleteSpace (E i) :=
  have := (uniformEquiv p E).completeSpace_iff.1 ‹_›
  .of_pi i

/-- An `L^p` product of nonempty uniform spaces is complete if and only if every factor is
complete. -/
theorem completeSpace_iff : CompleteSpace (PiLp p E) ↔ ∀ i, CompleteSpace (E i) :=
  (uniformEquiv p E).completeSpace_iff.trans completeSpace_pi_iff

end PiLp
