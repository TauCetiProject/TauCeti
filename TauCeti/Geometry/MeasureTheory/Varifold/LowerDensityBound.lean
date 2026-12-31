/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import TauCeti.Geometry.MeasureTheory.Varifold.Density
import TauCeti.Analysis.Distribution.Mass.Basic
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure
import TauCeti.MeasureTheory.Covering.Besicovitch

/-!
# Lower density bounds pass to varifold limits

Let `V_i → V` be a convergent sequence of `k`-varifolds on an open set `W` of a
finite-dimensional real inner product space `E`, with `lim inf_i ‖δV_i‖(U) < ∞` for every open
`U` with compact closure in `W`. If the upper density `Θ^{*k}(‖V_i‖, ·)` is at least `1` at
`‖V_i‖`-almost every point outside sets `B_i` whose mass in each compact set tends to `0`, as for
integral varifolds (with `B_i = ∅`), then the lower density `Θ^k_*(‖V‖, ·)` is at least `1` at
`‖V‖`-almost every point (`Euclidean.ae_one_le_lowerDensity_of_varifoldTendsto`). The limit also
has locally bounded first variation, with `‖δV‖(U) ≤ lim inf_i ‖δV_i‖(U)`, by
`Euclidean.hasLocallyBoundedFirstVariation_of_varifoldTendsto` and
`Euclidean.firstVariationMass_le_liminf`. In the compactness theorems for rectifiable and integral
varifolds, this keeps the density of the limit away from `0`.

The first variation bound is needed: the varifolds of `i` disjoint segments of length `1 / (2i)`
equally spaced in `[0, 1] × {0} ⊆ ℝ²` have density `1` almost everywhere and converge to half the
varifold of `[0, 1] × {0}`, of density `1 / 2`, while their first variations have mass `2i`.

The bad points are controlled by a maximal inequality
(`Euclidean.mul_weight_le_besicovitchMultiplicity_mul_firstVariationMass`): by the Besicovitch
covering theorem, the weight of the set of centres of balls `B` with `Λ ‖V‖(B) ≤ ‖δV‖(B)` is at
most `N / Λ` times the total first variation of a neighbourhood, where `N` is the Besicovitch
constant of `E`.
At the other points of density at least `1`, the monotonicity formula bounds `‖V_i‖(B_ρ(z))` below
by `e^{-Λρ} ω_k ρᵏ` for all small `ρ`, uniformly in `i`, and these bounds pass to the limit.

## Main results

* `Euclidean.mul_weight_le_besicovitchMultiplicity_mul_firstVariationMass`: the maximal inequality
  `Λ ‖V‖(s) ≤ N ‖δV‖(U)` for a set `s` of centres of balls `B ⊆ U` with `Λ ‖V‖(B) ≤ ‖δV‖(B)`.
* `Euclidean.ae_one_le_lowerDensity_of_varifoldTendsto`: lower density bounds `Θ ≥ 1` pass to
  varifold limits (Simon, 40.6).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, 40.6 and its proof.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Real TauCeti TopologicalSpace
open scoped Topology ENNReal NNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E}

/-! ### A maximal inequality for the first variation -/

/-- The maximal inequality
`Euclidean.mul_weight_le_besicovitchMultiplicity_mul_firstVariationMass` when the radii of
the balls are bounded by `R`, as the Besicovitch covering theorem requires. -/
private theorem mul_weight_le_besicovitchMultiplicity_mul_firstVariationMass_of_le
    {V : Measure (W × grassmannian ℝ E k)} {Λ : ℝ≥0∞} {s U : Set E} {R : ℝ}
    (hs : ∀ y ∈ s, ∃ r ∈ Ioc 0 R, ball y r ⊆ U ∧
      Λ * weight V (ball y r) ≤ firstVariationMass V (ball y r)) :
    Λ * weight V s ≤ Besicovitch.multiplicity E * firstVariationMass V U := by
  choose! r hr hrU hrV using hs
  obtain ⟨t, hts, htc, htd, hcov⟩ := Besicovitch.exists_countable_disjoint_covering_families
    (Besicovitch.one_lt_goodτ E) (Besicovitch.isEmpty_satelliteConfig_multiplicity E) s
    (fun y hy ↦ (hr y hy).1) (fun y hy ↦ (hr y hy).2)
  -- The open balls of each family are disjoint, so their total first variations add up to at
  -- most `‖δV‖(U)`.
  have hfam (i : Fin (Besicovitch.multiplicity E)) :
      ∑' y : t i, firstVariationMass V (ball y (r y)) ≤ firstVariationMass V U := by
    simp only [firstVariationMass_eq_localMass]
    refine (Distribution.tsum_localMass_le_localMass_iUnion _ fun y z hyz ↦ ?_).trans
      (Distribution.localMass_mono (iUnion_subset fun y ↦ hrU y (hts i y.property)))
    exact ((htd i).subtype _ _ hyz).mono ball_subset_closedBall ball_subset_closedBall
  calc Λ * weight V s
      ≤ Λ * ∑ i, ∑' y : t i, weight V (ball y (r y)) := by
        gcongr
        exact (measure_mono hcov).trans ((measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun i _ ↦ measure_biUnion_le _ (htc i) _))
    _ = ∑ i, ∑' y : t i, Λ * weight V (ball y (r y)) := by
        simp only [Finset.mul_sum, ENNReal.tsum_mul_left]
    _ ≤ ∑ i, ∑' y : t i, firstVariationMass V (ball y (r y)) := by
        gcongr with i _ y
        exact hrV y (hts i y.property)
    _ ≤ ∑ _i : Fin (Besicovitch.multiplicity E), firstVariationMass V U :=
        Finset.sum_le_sum fun i _ ↦ hfam i
    _ = Besicovitch.multiplicity E * firstVariationMass V U := by simp

/-- **A maximal inequality for the first variation.** Let `Λ ∈ [0, ∞]`. If every point `y` of a set
`s` is the centre of a ball `B_r(y) ⊆ U`, `r > 0`, with `Λ ‖V‖(B_r(y)) ≤ ‖δV‖(B_r(y))`, then
`Λ ‖V‖(s) ≤ N ‖δV‖(U)`, where `N` is the Besicovitch constant `Besicovitch.multiplicity E` of `E`.
No measurability of `s` is assumed. -/
theorem mul_weight_le_besicovitchMultiplicity_mul_firstVariationMass
    {V : Measure (W × grassmannian ℝ E k)} {Λ : ℝ≥0∞} {s U : Set E}
    (hs : ∀ y ∈ s, ∃ r > 0, ball y r ⊆ U ∧
      Λ * weight V (ball y r) ≤ firstVariationMass V (ball y r)) :
    Λ * weight V s ≤ Besicovitch.multiplicity E * firstVariationMass V U := by
  -- Exhaust `s` by the increasing sets of points with such a ball of radius at most `n`.
  set t : ℕ → Set E := fun n ↦ {y ∈ s | ∃ r ∈ Ioc 0 (n : ℝ), ball y r ⊆ U ∧
    Λ * weight V (ball y r) ≤ firstVariationMass V (ball y r)}
  have ht : Monotone t := fun m n hmn y ⟨hy, r, hr, hrU⟩ ↦
    ⟨hy, r, ⟨hr.1, hr.2.trans (by exact_mod_cast hmn)⟩, hrU⟩
  have hst : s = ⋃ n, t n := by
    refine Subset.antisymm (fun y hy ↦ ?_) (iUnion_subset fun n ↦ sep_subset _ _)
    obtain ⟨r, hr, hrU⟩ := hs y hy
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact mem_iUnion.2 ⟨n, hy, r, ⟨hr, hn⟩, hrU⟩
  rw [hst, ht.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n ↦
    mul_weight_le_besicovitchMultiplicity_mul_firstVariationMass_of_le fun y hy ↦ hy.2

/-! ### Lower density bounds under varifold convergence -/

/-- The points `z` at which `‖δV‖ ≤ Λ ‖V‖` on the balls `B_t(z)`, `0 < t < R`, and the density of
`‖V‖` is at least `1`. At these points the monotonicity formula bounds `‖V‖(B_ρ(z))` from below
for `0 < ρ < R`. -/
private def goodSet (V : Measure (W × grassmannian ℝ E k)) (Λ : ℝ≥0) (R : ℝ) : Set E :=
  {z | (∀ t ∈ Ioo 0 R, firstVariationMass V (ball z t) ≤ Λ * weight V (ball z t)) ∧
    1 ≤ (weight V).upperDensity k z}

/-- The function `ρ ↦ e^{-Λρ} ω_k ρᵏ` is continuous. -/
private theorem continuous_ofReal_exp_mul_unitBallVolume_mul (Λ : ℝ≥0) (k : ℕ) :
    Continuous fun ρ : ℝ ↦
      ENNReal.ofReal (exp (-(Λ * ρ))) * (unitBallVolume k * ENNReal.ofReal ρ ^ k) :=
  (ENNReal.continuous_ofReal.comp (by fun_prop)).ennreal_mul
    ((ENNReal.continuous_const_mul (unitBallVolume_ne_top k)).comp
      ((ENNReal.continuous_pow k).comp ENNReal.continuous_ofReal))
    (fun ρ ↦ Or.inr (unitBallVolume_mul_ofReal_pow_ne_top k ρ)) fun _ ↦ Or.inr ENNReal.ofReal_ne_top

/-- Let `V_i → V` and `B_R(y) ⊆ W`. If, for every `ε > 0`, frequently in `i` some point `z` of
`B_ε(y)` has `‖V_i‖(B_ρ(z)) ≥ e^{-Λρ} ω_k ρᵏ` for all `0 < ρ < R`, then the lower density of `‖V‖`
at `y` is at least `1`. -/
private theorem one_le_lowerDensity_of_frequently_le_weight_ball
    {V : ℕ → Measure (W × grassmannian ℝ E k)} {V₀ : Measure (W × grassmannian ℝ E k)}
    [∀ i, IsFiniteMeasureOnCompacts (V i)] [IsFiniteMeasureOnCompacts V₀]
    (h : VarifoldTendsto V V₀) {Λ : ℝ≥0} {y : E} {R : ℝ} (hR : 0 < R) (hyW : ball y R ⊆ W)
    (hG : ∀ ε > 0, ∃ᶠ i in atTop, ∃ z ∈ ball y ε, ∀ ρ ∈ Ioo 0 R,
      ENNReal.ofReal (exp (-(Λ * ρ))) * (unitBallVolume k * ENNReal.ofReal ρ ^ k) ≤
        weight (V i) (ball z ρ)) :
    1 ≤ (weight V₀).lowerDensity k y := by
  set c : ℝ → ℝ≥0∞ := fun ρ ↦
    ENNReal.ofReal (exp (-(Λ * ρ))) * (unitBallVolume k * ENNReal.ofReal ρ ^ k)
  -- The lower bounds pass to the closed balls of `V₀`: first for radii `ρ < s`, by the upper
  -- semicontinuity of the weights on compact sets, and then for `s` itself, by continuity.
  have hlt (s : ℝ) (hs : s < R) (ρ : ℝ) (hρ : ρ ∈ Ioo 0 s) : c ρ ≤ weight V₀ (closedBall y s) := by
    have hfreq : ∃ᶠ i in atTop, c ρ ≤ weight (V i) (closedBall y s) := by
      refine (hG (s - ρ) (sub_pos.2 hρ.2)).mono fun i ⟨z, hz, hzρ⟩ ↦
        (hzρ ρ ⟨hρ.1, hρ.2.trans hs⟩).trans (measure_mono fun w hw ↦ ?_)
      rw [mem_ball] at hw hz
      rw [mem_closedBall]
      linarith [dist_triangle w z y]
    exact (le_limsup_of_frequently_le hfreq (by isBoundedDefault)).trans
      (limsup_weight_le_of_varifoldTendsto h (isCompact_closedBall y s)
        ((closedBall_subset_ball hs).trans hyW))
  have hle (s : ℝ) (hs : s ∈ Ioo 0 R) : c s ≤ weight V₀ (closedBall y s) :=
    le_of_tendsto (((continuous_ofReal_exp_mul_unitBallVolume_mul Λ k).tendsto s).mono_left
      nhdsWithin_le_nhds) (by filter_upwards [Ioo_mem_nhdsLT hs.1] with ρ hρ using hlt s hs.2 ρ hρ)
  -- Hence the closed-ball density ratios are at least `e^{-Λs}`, which tends to `1`.
  have hexp : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (exp (-(Λ * s)))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun s : ℝ ↦ ENNReal.ofReal (exp (-(Λ * s))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Measure.lowerDensity_eq_liminf_closedEBall, ← hexp.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with s hs
  rw [closedEBall_ofReal hs.1.le, ENNReal.le_div_iff_mul_le
    (Or.inl (unitBallVolume_mul_ofReal_pow_ne_zero k hs.1))
    (Or.inl (unitBallVolume_mul_ofReal_pow_ne_top k s))]
  exact hle s hs

/-- Off the good set, a point of `B_R(x)` either is the centre of a ball `B_t(z)`, `t < R`, with
`Λ ‖V‖(B_t(z)) < ‖δV‖(B_t(z))`, or lies in `B`, or has density below `1` outside `B`. The maximal
inequality bounds the first part. -/
private theorem mul_weight_diff_goodSet_le {V : Measure (W × grassmannian ℝ E k)} {x : E} {R : ℝ}
    {Λ : ℝ≥0} {B : Set E} (h1 : ∀ᵐ y ∂weight V, y ∉ B → 1 ≤ (weight V).upperDensity k y) :
    Λ * weight V (ball x R \ goodSet V Λ R) ≤
      Besicovitch.multiplicity E * firstVariationMass V (ball x (2 * R)) +
        Λ * weight V (B ∩ ball x R) := by
  set bad := {z ∈ ball x R |
    ∃ t ∈ Ioo 0 R, Λ * weight V (ball z t) < firstVariationMass V (ball z t)}
  have hsub : ball x R \ goodSet V Λ R ⊆ bad ∪ (B ∩ ball x R) ∪
      {z | ¬(z ∉ B → 1 ≤ (weight V).upperDensity k z)} := by
    rintro z ⟨hz, hzg⟩
    by_cases hb : ∃ t ∈ Ioo 0 R, Λ * weight V (ball z t) < firstVariationMass V (ball z t)
    · exact Or.inl (Or.inl ⟨hz, hb⟩)
    push Not at hb
    by_cases hzB : z ∈ B
    · exact Or.inl (Or.inr ⟨hzB, hz⟩)
    · exact Or.inr fun h' ↦ hzg ⟨hb, h' hzB⟩
  have hbad : (Λ : ℝ≥0∞) * weight V bad ≤
      Besicovitch.multiplicity E * firstVariationMass V (ball x (2 * R)) := by
    refine mul_weight_le_besicovitchMultiplicity_mul_firstVariationMass fun z ⟨hz, t, ht, hlt⟩ ↦
      ⟨t, ht.1, ball_subset_ball' ?_, hlt.le⟩
    rw [mem_ball] at hz
    linarith [ht.2]
  calc (Λ : ℝ≥0∞) * weight V (ball x R \ goodSet V Λ R)
      ≤ Λ * (weight V bad + weight V (B ∩ ball x R)) := by
        gcongr
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        rw [ae_iff.1 h1, add_zero]
        exact measure_union_le _ _
    _ ≤ _ := by
        rw [mul_add]
        gcongr

/-- If `B_{2R}(x) ⊆ W` and, for every `ε > 0`, frequently in `i` some point of `B_ε(y) ∩ B_R(x)`
is good for `V_i`, then the lower density of `‖V‖` at `y ∈ B_R(x)` is at least `1`. -/
private theorem one_le_lowerDensity_of_frequently_mem_goodSet
    {V : ℕ → Measure (W × grassmannian ℝ E k)} {V₀ : Measure (W × grassmannian ℝ E k)}
    [∀ i, IsFiniteMeasureOnCompacts (V i)] [IsFiniteMeasureOnCompacts V₀]
    (h : VarifoldTendsto V V₀) {x y : E} {R : ℝ} (hR : 0 < R) (hW : ball x (2 * R) ⊆ W)
    {Λ : ℝ≥0} (hy : y ∈ ball x R)
    (hG : ∀ ε > 0, ∃ᶠ i in atTop, ∃ z ∈ ball y ε, z ∈ ball x R ∧ z ∈ goodSet (V i) Λ R) :
    1 ≤ (weight V₀).lowerDensity k y := by
  have hball {z : E} (hz : z ∈ ball x R) : ball z R ⊆ W := by
    refine (ball_subset_ball' ?_).trans hW
    rw [mem_ball] at hz
    linarith
  refine one_le_lowerDensity_of_frequently_le_weight_ball (Λ := Λ) h hR (hball hy) fun ε hε ↦
    (hG ε hε).mono fun i ⟨z, hzy, hzx, hδ, hθ⟩ ↦ ⟨z, hzy, fun ρ hρ ↦ ?_⟩
  simpa using le_weight_ball_of_le_upperDensity (hball hzx) hδ hθ hρ

/-- A point `y` of `B_R(x)` of lower density below `1` has a neighbourhood `B_ε(y)` free of the
good points of `B_R(x)` for all large `i`; so it lies in the interior of one of the sets of points
`y'` whose balls of radius `1 / (m + 1)` miss the good points of `B_R(x)` for `V_i`, `i ≥ m`. -/
private theorem mem_iUnion_interior_of_lowerDensity_lt_one
    {V : ℕ → Measure (W × grassmannian ℝ E k)} {V₀ : Measure (W × grassmannian ℝ E k)}
    [∀ i, IsFiniteMeasureOnCompacts (V i)] [IsFiniteMeasureOnCompacts V₀]
    (h : VarifoldTendsto V V₀) {x y : E} {R : ℝ} (hR : 0 < R) (hW : ball x (2 * R) ⊆ W)
    {Λ : ℝ≥0} (hy : y ∈ ball x R) (hy1 : (weight V₀).lowerDensity k y < 1) :
    ∃ m : ℕ, y ∈ interior {y' | ∀ i ≥ m, ∀ z ∈ ball y' (1 / (m + 1)), z ∈ ball x R →
      z ∉ goodSet (V i) Λ R} := by
  have hG := mt (one_le_lowerDensity_of_frequently_mem_goodSet (Λ := Λ) h hR hW hy) (not_le.2 hy1)
  push Not at hG
  obtain ⟨ε, hε, hεG⟩ := hG
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hεG
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨max m₀ n, mem_interior_iff_mem_nhds.2 ?_⟩
  filter_upwards [ball_mem_nhds y (half_pos hε)] with y' hy' i hi z hz hzx hzg
  have hmn : 1 / ((max m₀ n : ℕ) + 1 : ℝ) ≤ 1 / (n + 1) := by
    gcongr
    exact_mod_cast le_max_right m₀ n
  refine hm₀ i ((le_max_left m₀ n).trans hi) z ?_ hzx hzg
  rw [mem_ball] at hz hy' ⊢
  linarith [dist_triangle z y' y]

/-- Suppose that `‖δV_i‖(B_{2R}(x)) ≤ C` for all `i`. If an open set `O` meets `B_R(x)` only in
points that are not good for `V_i`, `i ≥ m`, then `Λ ‖V‖(O ∩ B_R(x)) ≤ N C`, where `N` is the
Besicovitch constant of `E`. -/
private theorem mul_weight_inter_ball_le_of_forall_ge
    {V : ℕ → Measure (W × grassmannian ℝ E k)} {V₀ : Measure (W × grassmannian ℝ E k)}
    [IsFiniteMeasureOnCompacts V₀] (h : VarifoldTendsto V V₀) {x : E} {R : ℝ} {C : ℝ≥0∞}
    (hδ : ∀ i, firstVariationMass (V i) (ball x (2 * R)) ≤ C)
    {B : ℕ → Set E} (hB : Tendsto (fun i ↦ weight (V i) (B i ∩ closedBall x R)) atTop (𝓝 0))
    (h1 : ∀ i, ∀ᵐ y ∂weight (V i), y ∉ B i → 1 ≤ (weight (V i)).upperDensity k y)
    {Λ : ℝ≥0} {O : Set E} (hO : IsOpen O) {m : ℕ}
    (hOm : ∀ i ≥ m, O ∩ ball x R ⊆ ball x R \ goodSet (V i) Λ R) :
    Λ * weight V₀ (O ∩ ball x R) ≤ Besicovitch.multiplicity E * C := by
  set N : ℝ≥0∞ := (Besicovitch.multiplicity E : ℝ≥0∞)
  have hlim : Tendsto (fun i ↦ N * C + Λ * weight (V i) (B i ∩ closedBall x R)) atTop
      (𝓝 (N * C)) := by
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hB (Or.inr ENNReal.coe_ne_top))
  calc (Λ : ℝ≥0∞) * weight V₀ (O ∩ ball x R)
      ≤ Λ * liminf (fun i ↦ weight (V i) (O ∩ ball x R)) atTop := by
        gcongr
        exact weight_le_liminf_of_varifoldTendsto h (hO.inter isOpen_ball)
    _ = liminf (fun i ↦ Λ * weight (V i) (O ∩ ball x R)) atTop :=
        (ENNReal.liminf_const_mul_of_ne_top ENNReal.coe_ne_top).symm
    _ ≤ liminf (fun i ↦ N * C + Λ * weight (V i) (B i ∩ closedBall x R)) atTop := by
        refine liminf_le_liminf ?_
        filter_upwards [eventually_ge_atTop m] with i hi
        calc (Λ : ℝ≥0∞) * weight (V i) (O ∩ ball x R)
            ≤ Λ * weight (V i) (ball x R \ goodSet (V i) Λ R) := by gcongr; exact hOm i hi
          _ ≤ N * firstVariationMass (V i) (ball x (2 * R)) +
                Λ * weight (V i) (B i ∩ ball x R) := mul_weight_diff_goodSet_le (h1 i)
          _ ≤ N * C + Λ * weight (V i) (B i ∩ closedBall x R) := by
              gcongr
              · exact hδ i
              · exact ball_subset_closedBall
    _ = N * C := hlim.liminf_eq

/-- **The local statement.** Suppose that `‖δV_i‖(B_{2R}(x)) ≤ C < ∞` for all `i`, with
`B_{2R}(x) ⊆ W`. Then the points of `B_R(x)` of lower density below `1` form a `‖V‖`-null set. -/
private theorem weight_inter_ball_eq_zero_of_forall_firstVariationMass_le
    {V : ℕ → Measure (W × grassmannian ℝ E k)} {V₀ : Measure (W × grassmannian ℝ E k)}
    [∀ i, IsFiniteMeasureOnCompacts (V i)] [IsFiniteMeasureOnCompacts V₀]
    (h : VarifoldTendsto V V₀) {x : E} {R : ℝ} (hR : 0 < R) (hW : ball x (2 * R) ⊆ W)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hδ : ∀ i, firstVariationMass (V i) (ball x (2 * R)) ≤ C)
    {B : ℕ → Set E} (hB : Tendsto (fun i ↦ weight (V i) (B i ∩ closedBall x R)) atTop (𝓝 0))
    (h1 : ∀ i, ∀ᵐ y ∂weight (V i), y ∉ B i → 1 ≤ (weight (V i)).upperDensity k y) :
    weight V₀ ({y | (weight V₀).lowerDensity k y < 1} ∩ ball x R) = 0 := by
  set S := {y | (weight V₀).lowerDensity k y < 1} ∩ ball x R
  -- It suffices to bound `Λ ‖V‖(S)` independently of `Λ`.
  suffices hΛ : ∀ Λ : ℝ≥0, Λ * weight V₀ S ≤ Besicovitch.multiplicity E * C by
    by_contra hS
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hS
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC)
    exact (hn.trans_le (by simpa using hΛ n)).false
  intro Λ
  -- `S` is covered by the increasing open sets `O m` of points whose balls of radius
  -- `1 / (m + 1)` contain no good point of `B_R(x)` for `V_i`, `i ≥ m`.
  set O : ℕ → Set E := fun m ↦ interior {y' | ∀ i ≥ m, ∀ z ∈ ball y' (1 / (m + 1)),
    z ∈ ball x R → z ∉ goodSet (V i) Λ R}
  have hO : Monotone fun m ↦ O m ∩ ball x R := by
    refine fun m m' hmm' ↦ inter_subset_inter_left _ (interior_mono fun y' hy' i hi z hz ↦
      hy' i (hmm'.trans hi) z (ball_subset_ball ?_ hz))
    gcongr
  have hOm (m : ℕ) : Λ * weight V₀ (O m ∩ ball x R) ≤ Besicovitch.multiplicity E * C :=
    mul_weight_inter_ball_le_of_forall_ge h hδ hB h1 isOpen_interior fun i hi y hy ↦
      ⟨hy.2, interior_subset hy.1 i hi y (mem_ball_self (by positivity)) hy.2⟩
  calc (Λ : ℝ≥0∞) * weight V₀ S
      ≤ Λ * weight V₀ (⋃ m, O m ∩ ball x R) := by
        gcongr
        intro y hy
        obtain ⟨m, hm⟩ := mem_iUnion_interior_of_lowerDensity_lt_one h hR hW hy.2 hy.1
        exact mem_iUnion.2 ⟨m, hm, hy.2⟩
    _ = ⨆ m, Λ * weight V₀ (O m ∩ ball x R) := by
        rw [hO.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ Besicovitch.multiplicity E * C := iSup_le hOm

/-- **Lower density bounds pass to varifold limits** (Simon, *Lectures on Geometric Measure
Theory*, 40.6). Let `V_i → V` be varifolds on `W`, with `lim inf_i ‖δV_i‖(U) < ∞` for every open
`U` with compact closure in `W`. Suppose that the upper density `Θ^{*k}(‖V_i‖, ·)` is at least `1`
at `‖V_i‖`-almost every point outside a set `B_i`, where `‖V_i‖(B_i ∩ K) → 0` for every compact
`K ⊆ W`. Then the lower density `Θ^k_*(‖V‖, ·)` is at least `1` at `‖V‖`-almost every point.

For integral varifolds the density hypothesis holds with `B_i = ∅`. The limit has locally bounded
first variation by `Euclidean.hasLocallyBoundedFirstVariation_of_varifoldTendsto`. -/
theorem ae_one_le_lowerDensity_of_varifoldTendsto {V : ℕ → Measure (W × grassmannian ℝ E k)}
    {V₀ : Measure (W × grassmannian ℝ E k)} [∀ i, IsFiniteMeasureOnCompacts (V i)]
    [IsFiniteMeasureOnCompacts V₀] (h : VarifoldTendsto V V₀)
    (hδ : ∀ U : Set E, IsOpen U → IsCompact (closure U) → closure U ⊆ W →
      liminf (fun i ↦ firstVariationMass (V i) U) atTop ≠ ∞)
    {B : ℕ → Set E}
    (hB : ∀ K : Set E, IsCompact K → K ⊆ W → Tendsto (fun i ↦ weight (V i) (B i ∩ K)) atTop (𝓝 0))
    (h1 : ∀ i, ∀ᵐ y ∂weight (V i), y ∉ B i → 1 ≤ (weight (V i)).upperDensity k y) :
    ∀ᵐ y ∂weight V₀, 1 ≤ (weight V₀).lowerDensity k y := by
  -- The points of `W` of lower density below `1` form a locally null set.
  have hloc : weight V₀ ({y | (weight V₀).lowerDensity k y < 1} ∩ W) = 0 := by
    refine measure_null_of_locally_null _ fun x hx ↦ ?_
    obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 W.isOpen x hx.2
    have hr : 0 < R / 3 := by positivity
    have h2r : ball x (2 * (R / 3)) ⊆ W := (ball_subset_ball (by linarith)).trans hRW
    have hcl : closure (ball x (2 * (R / 3))) ⊆ closedBall x (2 * (R / 3)) :=
      closure_ball_subset_closedBall
    have hclW : closedBall x (2 * (R / 3)) ⊆ W := (closedBall_subset_ball (by linarith)).trans hRW
    -- Pass to a subsequence along which `‖δV_i‖(B_{2R/3}(x))` is bounded.
    have hL := hδ _ isOpen_ball ((isCompact_closedBall x _).of_isClosed_subset isClosed_closure hcl)
      (hcl.trans hclW)
    obtain ⟨φ, hφ, hφC⟩ := extraction_of_frequently_atTop
      (frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hL one_ne_zero))
    refine ⟨{y | (weight V₀).lowerDensity k y < 1} ∩ W ∩ ball x (R / 3),
      inter_mem_nhdsWithin _ (ball_mem_nhds x hr),
      measure_mono_null (inter_subset_inter_left _ inter_subset_left) ?_⟩
    have : ∀ n, IsFiniteMeasureOnCompacts ((V ∘ φ) n) := fun n ↦
      inferInstanceAs (IsFiniteMeasureOnCompacts (V (φ n)))
    exact weight_inter_ball_eq_zero_of_forall_firstVariationMass_le (h.comp hφ.tendsto_atTop) hr
      h2r (ENNReal.add_ne_top.2 ⟨hL, ENNReal.one_ne_top⟩) (fun n ↦ (hφC n).le)
      ((hB _ (isCompact_closedBall x _) ((closedBall_subset_closedBall (by linarith)).trans
        hclW)).comp hφ.tendsto_atTop) fun n ↦ h1 (φ n)
  rw [ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) (measure_union_null hloc (weight_compl_opens (V := V₀)))
  by_cases hyW : y ∈ W
  · exact Or.inl ⟨not_le.1 hy, hyW⟩
  · exact Or.inr hyW

end Euclidean
