/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.Covering.Vitali
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Decay of level sets by a Vitali covering on a set of positive density

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension `n`.
This file proves the covering lemma of Byun and Wang, the measure-theoretic engine of the
Caffarelli–Peral and Byun–Wang approach to `W^{1,p}` estimates, and the `Lᵖ` bound it yields.

**The covering lemma** (`TauCeti.mul_measure_le_mul_measure_of_forall_ball`). Let `ε < 1`, `R`
and `C, D, S ⊆ E`. Suppose that `C` is small, `μ C < ε μ(B(0, R))`; that `S` has density at
least `c` at the points of `C` below the scale `R`, `c μ(B(x, r)) ≤ μ(B(x, r) ∩ S)`; and that every
ball `B(x, r)`, `x ∈ C`, `r ≤ R`, which `C` fills to a fraction at least `ε` has its part in `S`
inside `D`. Then

`c μ C ≤ 4ⁿ ε μ D`.

No measurability of `C`, `D` or `S` is needed. The point is that `S` need not be open or contain the
balls: on a domain with a rough boundary, such as a Reifenberg-flat domain, `S` is the domain and
the density hypothesis is the measure density of the domain at its boundary.

**The `Lᵖ` bound** (`TauCeti.setLIntegral_rpow_le_of_forall_ball`). Let `N > 1` and `p > 0`, and let
`f, g : E → ℝ≥0∞`. Suppose `S` has density at least `c` below the scale `R` at each of its points,
`μ (S ∩ {N < f}) < ε μ(B(0, R))`, and the level sets of `f` spread at every height `Nᵏ`: a ball
`B(x, r)` about a point of `S ∩ {N^{k+1} < f}`, `r ≤ R`, which `S ∩ {N^{k+1} < f}` fills to a
fraction at least `ε` has its part in `S` inside `{Nᵏ < f} ∪ {Nᵏ < g}`. If `θ = 4ⁿ ε c⁻¹ Nᵖ < 1`,
then

`∫_S fᵖ ≤ μ S + Nᵖ (1 - θ)⁻¹ (μ S + θ (1 - N⁻ᵖ)⁻¹ ∫_S gᵖ)`.

The same bound at a height `t`, `∫_S fᵖ ≤ tᵖ μ S + Nᵖ (1 - θ)⁻¹ (tᵖ μ S + θ (1 - N⁻ᵖ)⁻¹ ∫_S gᵖ)`,
holds when `μ(S ∩ {N t < f}) < ε μ(B(0, R))` and the level sets spread at every height
(`TauCeti.setLIntegral_rpow_le_of_forall_measure_inter_ball_lt`).

In the applications `f` and `g` are the maximal functions of `|∇u|²` and of a multiple of the
square of the datum, and the spreading of the level sets is the comparison of `u` with the solution
of a nearby constant-coefficient problem on each ball. The covering lemma turns the spreading into
the decay `μ(S ∩ {N^{k+1} < f}) ≤ q (μ(S ∩ {Nᵏ < f}) + μ(S ∩ {Nᵏ < g}))` with `q = 4ⁿ ε c⁻¹`, and
summing the level sets against the weights `N^{kp}` gives the bound, because `q Nᵖ < 1`. The two
sums are compared with the integrals by the dyadic layer-cake bounds
`∫_S fᵖ ≤ μ S + Nᵖ ∑ₖ N^{kp} μ(S ∩ {Nᵏ < f})`
(`TauCeti.setLIntegral_rpow_le_add_mul_tsum`) and
`∑ₖ N^{kp} μ(S ∩ {Nᵏ < g}) ≤ (1 - N⁻ᵖ)⁻¹ ∫_S gᵖ`
(`TauCeti.tsum_mul_measure_inter_le_setLIntegral_rpow`), which hold for every measure.

## The argument

At a point `x ∈ C` where `C` has Lebesgue density one, the fraction of `B(x, R 4⁻ᵏ)` filled by `C`
is below `ε` at `k = 0`, by the smallness of `C`, and above `ε` for large `k`. At the first `k`
where it reaches `ε`, the ball `B(x, r)`, `r = R 4⁻ᵏ`, is filled to a fraction at least `ε`, so
`B(x, r) ∩ S ⊆ D`, while the fourfold ball `B(x, 4r)` is filled to a fraction less than `ε`. So

`c μ(C ∩ B(x, 4r)) ≤ c ε 4ⁿ μ(B(x, r)) ≤ 4ⁿ ε μ(B(x, r) ∩ S) ≤ 4ⁿ ε μ(D ∩ B(x, r))`,

and the Vitali covering estimate `TauCeti.mul_measure_le_lintegral_of_forall_exists_ball`, applied
to the measure `μ` restricted to `C`, sums these bounds over a disjoint subfamily of the balls.

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm.
  Pure Appl. Math. **57** (2004), 1283–1310, Lemma 3.4 (the covering lemma) and the proof of
  Theorem 1.5.
* L. A. Caffarelli, I. Peral, *On `W^{1,p}` estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
* L. A. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS Colloquium Publications
  **43**, 1995, Lemma 7.3 (the dyadic layer-cake bounds).
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Topology

/-! ### The covering lemma -/

section Covering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- At a point of density one of `C`, if the fraction of `B(x, R)` filled by `C` is below `ε < 1`,
then among the radii `R 4⁻ᵏ` there is one, `r`, at which `B(x, r)` is filled to a fraction at least
`ε` while `B(x, 4r)` is filled to a fraction less than `ε`. -/
private theorem exists_radius_of_tendsto {C : Set E} {x : E} {R : ℝ} {ε : ℝ≥0∞} (hR : 0 < R)
    (hε : ε < 1)
    (hx : Tendsto (fun r => μ (C ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1))
    (hR' : μ (C ∩ ball x R) < ε * μ (ball x R)) :
    ∃ r ∈ Ioc 0 R, ε * μ (ball x r) ≤ μ (C ∩ ball x r) ∧
      μ (C ∩ ball x (4 * r)) < ε * μ (ball x (4 * r)) := by
  set ρ : ℕ → ℝ := fun k => R / 4 ^ k
  have hρ : ∀ k, 0 < ρ k := fun k => by positivity
  have hρ0 : Tendsto ρ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 4)), Eventually.of_forall hρ⟩
  -- For large `k` the ball `B(x, ρ k)` is filled by `C` to a fraction above `ε`.
  have hex : ∃ k, ε * μ (ball x (ρ k)) ≤ μ (C ∩ ball x (ρ k)) := by
    obtain ⟨k, hk⟩ := ((hx.comp hρ0).eventually (lt_mem_nhds hε)).exists
    refine ⟨k, ?_⟩
    have hpos : μ (closedBall x (ρ k)) ≠ 0 := (measure_closedBall_pos μ x (hρ k)).ne'
    have hlt := (ENNReal.lt_div_iff_mul_lt (Or.inl hpos) (Or.inl measure_closedBall_lt_top.ne)).1
      hk
    calc ε * μ (ball x (ρ k)) ≤ ε * μ (closedBall x (ρ k)) := by
          gcongr
          exact ball_subset_closedBall
      _ ≤ μ (C ∩ closedBall x (ρ k)) := hlt.le
      _ = μ (C ∩ ball x (ρ k)) :=
        μ.addHaar_inter_closedBall_eq_addHaar_inter_ball_of_ne_zero C x (hρ k).ne'
  -- The first such `k` is positive, and `k - 1` is not such an index.
  classical
  have h0 : ¬ε * μ (ball x (ρ 0)) ≤ μ (C ∩ ball x (ρ 0)) := by
    simp only [ρ, pow_zero, div_one]
    exact not_le.2 hR'
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero fun h => h0 (h ▸ Nat.find_spec hex)
  have hspec := Nat.find_spec hex
  rw [hj] at hspec
  refine ⟨ρ (j + 1), ⟨hρ _, div_le_self hR.le (one_le_pow₀ (by norm_num))⟩, hspec, ?_⟩
  have h4 : 4 * ρ (j + 1) = ρ j := by
    simp only [ρ, pow_succ]
    field_simp
  rw [h4]
  exact not_le.1 (Nat.find_min hex (show j < Nat.find hex by omega))

/-- **The covering lemma of Byun and Wang.** Let `μ` be an additive Haar measure on a
finite-dimensional real normed space `E` of dimension `n`, let `0 ≤ ε < 1`, and let
`C, D, S ⊆ E` and `R`. Suppose that

* `C` is small: `μ C < ε μ(B(0, R))`;
* `S` has density at least `c` at the points of `C` below the scale `R`: for `x ∈ C` and
  `0 < r ≤ R`, `c μ(B(x, r)) ≤ μ(B(x, r) ∩ S)`;
* a ball about a point of `C` of radius at most `R` which `C` fills to a fraction at least `ε` has
  its part in `S` inside `D`.

Then `c μ C ≤ 4ⁿ ε μ D`. -/
theorem mul_measure_le_mul_measure_of_forall_ball {C D S : Set E} {R : ℝ} {c ε : ℝ≥0∞}
    (hε : ε < 1) (hC : μ C < ε * μ (ball 0 R))
    (hS : ∀ x ∈ C, ∀ r ∈ Ioc 0 R, c * μ (ball x r) ≤ μ (ball x r ∩ S))
    (hD : ∀ x ∈ C, ∀ r ∈ Ioc 0 R, ε * μ (ball x r) ≤ μ (C ∩ ball x r) → ball x r ∩ S ⊆ D) :
    c * μ C ≤ 4 ^ finrank ℝ E * ε * μ D := by
  have hR : 0 < R := μ.pos_of_lt_mul_measure_ball hC
  -- `C'` is the set of points of `C` where `C` has density one; it carries all of `μ C`.
  set C' := {x | x ∈ C ∧
    Tendsto (fun r => μ (C ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)}
  have hC' : μ C ≤ μ.restrict C C' := by
    rw [← Measure.restrict_apply_self μ C]
    exact measure_mono_ae ((Besicovitch.ae_tendsto_measure_inter_div μ C).mono
      fun x hx hxC => ⟨hxC, hx⟩)
  -- The measure of `D` as an integral.
  set D' := toMeasurable μ D
  set g : E → ℝ≥0∞ := fun y => 4 ^ finrank ℝ E * ε * D'.indicator 1 y
  have hgs : ∀ s, ∫⁻ y in s, g y ∂μ = 4 ^ finrank ℝ E * ε * μ (D' ∩ s) := fun s => by
    rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_toMeasurable μ D)),
      lintegral_indicator_one (measurableSet_toMeasurable μ D),
      Measure.restrict_apply (measurableSet_toMeasurable μ D)]
  have hg : ∫⁻ y, g y ∂μ = 4 ^ finrank ℝ E * ε * μ D := by
    rw [← setLIntegral_univ, hgs, inter_univ, measure_toMeasurable]
  refine ((by gcongr : c * μ C ≤ c * μ.restrict C C')).trans
    (hg ▸ mul_measure_le_lintegral_of_forall_exists_ball (R := R) fun x hx => ?_)
  obtain ⟨hxC, hxd⟩ := hx
  have hxR : μ (C ∩ ball x R) < ε * μ (ball x R) := by
    rw [Measure.addHaar_ball_center μ x]
    exact (measure_mono inter_subset_left).trans_lt hC
  obtain ⟨r, hr, hfill, hsparse⟩ := exists_radius_of_tendsto hR hε hxd hxR
  refine ⟨r, hr, ?_⟩
  have h4 : μ (ball x (4 * r)) = 4 ^ finrank ℝ E * μ (ball x r) := by
    rw [Measure.addHaar_ball_mul_of_pos μ x (by norm_num : (0 : ℝ) < 4),
      Measure.addHaar_ball_center μ x r, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  calc c * μ.restrict C (closedBall x (4 * r))
      ≤ c * (ε * μ (ball x (4 * r))) := by
        rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
        gcongr
        exact (μ.addHaar_inter_closedBall_eq_addHaar_inter_ball_of_ne_zero C x
          (by linarith [hr.1])).le.trans hsparse.le
    _ = 4 ^ finrank ℝ E * ε * (c * μ (ball x r)) := by rw [h4]; ring
    _ ≤ 4 ^ finrank ℝ E * ε * μ (D' ∩ ball x r) := by
        gcongr
        exact (hS x hxC r hr).trans (measure_mono fun y hy =>
          ⟨subset_toMeasurable μ D (hD x hxC r hr hfill hy), hy.1⟩)
    _ = ∫⁻ y in ball x r, g y ∂μ := (hgs _).symm

/-- The covering lemma in the form `μ C ≤ 4ⁿ ε c⁻¹ μ D`, for a finite density constant `c ≠ 0`. -/
private theorem measure_le_div_mul_measure_of_forall_ball {C D S : Set E} {R : ℝ} {c ε : ℝ≥0∞}
    (hc : c ≠ 0) (hct : c ≠ ⊤) (hε : ε < 1) (hC : μ C < ε * μ (ball 0 R))
    (hS : ∀ x ∈ C, ∀ r ∈ Ioc 0 R, c * μ (ball x r) ≤ μ (ball x r ∩ S))
    (hD : ∀ x ∈ C, ∀ r ∈ Ioc 0 R, ε * μ (ball x r) ≤ μ (C ∩ ball x r) → ball x r ∩ S ⊆ D) :
    μ C ≤ 4 ^ finrank ℝ E * ε / c * μ D := by
  calc μ C = c⁻¹ * (c * μ C) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc hct, one_mul]
    _ ≤ c⁻¹ * (4 ^ finrank ℝ E * ε * μ D) := by
        gcongr c⁻¹ * ?_
        exact mul_measure_le_mul_measure_of_forall_ball hε hC hS hD
    _ = 4 ^ finrank ℝ E * ε / c * μ D := by rw [div_eq_mul_inv]; ring

end Covering

/-! ### The `Lᵖ` bound -/

section Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The covering lemma at the height `N^{k+1}`: the decay
`μ(S ∩ {N^{k+1} < f}) ≤ 4ⁿ ε c⁻¹ (μ(S ∩ {Nᵏ < f}) + μ(S ∩ {Nᵏ < g}))`. -/
private theorem measure_inter_setOf_pow_succ_lt_le {S : Set E} {R : ℝ} {c ε N : ℝ≥0∞}
    {f g : E → ℝ≥0∞} (hN : 1 ≤ N) (hc : c ≠ 0) (hct : c ≠ ⊤) (hε : ε < 1)
    (hS : ∀ x ∈ S, ∀ r ∈ Ioc 0 R, c * μ (ball x r) ≤ μ (ball x r ∩ S))
    (hsmall : μ (S ∩ {x | N < f x}) < ε * μ (ball 0 R))
    (hspread : ∀ k : ℕ, ∀ x ∈ S, N ^ (k + 1) < f x → ∀ r ∈ Ioc 0 R,
      ε * μ (ball x r) ≤ μ (S ∩ {y | N ^ (k + 1) < f y} ∩ ball x r) →
        ball x r ∩ S ⊆ {y | N ^ k < f y} ∪ {y | N ^ k < g y}) (k : ℕ) :
    μ (S ∩ {x | N ^ (k + 1) < f x}) ≤
      4 ^ finrank ℝ E * ε / c * (μ (S ∩ {x | N ^ k < f x}) + μ (S ∩ {x | N ^ k < g x})) := by
  refine (measure_le_div_mul_measure_of_forall_ball (D := S ∩ ({x | N ^ k < f x} ∪
    {x | N ^ k < g x})) hc hct hε ((measure_mono (inter_subset_inter_right S fun y hy =>
      (le_self_pow₀ hN k.succ_ne_zero).trans_lt hy)).trans_lt hsmall)
    (fun x hx => hS x hx.1) fun x hx r hr h =>
      subset_inter inter_subset_right (hspread k x hx.1 hx.2 r hr h)).trans ?_
  gcongr
  rw [inter_union_distrib_left]
  exact measure_union_le _ _

/-- **The `Lᵖ` bound from the spreading of level sets.** Let `μ` be an additive Haar measure on a
finite-dimensional real normed space `E` of dimension `n`, let `S ⊆ E`, `N > 1`, `p > 0`, and let
`f, g : E → ℝ≥0∞` be almost everywhere measurable on `S`. Suppose that

* `S` has density at least `c` at its points below the scale `R`: `c μ(B(x, r)) ≤ μ(B(x, r) ∩ S)`
  for `x ∈ S` and `0 < r ≤ R`;
* `f` is large only on a small part of `S`: `μ(S ∩ {N < f}) < ε μ(B(0, R))`;
* the level sets of `f` spread at every height: for each `k`, a ball `B(x, r)` with
  `x ∈ S ∩ {N^{k+1} < f}` and `0 < r ≤ R`, which `S ∩ {N^{k+1} < f}` fills to a fraction at least
  `ε`, has its part in `S` inside `{Nᵏ < f} ∪ {Nᵏ < g}`;
* `θ = 4ⁿ ε c⁻¹ Nᵖ < 1`.

Then `∫_S fᵖ ≤ μ S + Nᵖ (1 - θ)⁻¹ (μ S + θ (1 - N⁻ᵖ)⁻¹ ∫_S gᵖ)`. -/
theorem setLIntegral_rpow_le_of_forall_ball {S : Set E} {R : ℝ} {c ε N : ℝ≥0∞} {p : ℝ}
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict S)) (hg : AEMeasurable g (μ.restrict S))
    (hp : 0 < p) (hN : 1 < N) (hθ : 4 ^ finrank ℝ E * ε / c * N ^ p < 1)
    (hS : ∀ x ∈ S, ∀ r ∈ Ioc 0 R, c * μ (ball x r) ≤ μ (ball x r ∩ S))
    (hsmall : μ (S ∩ {x | N < f x}) < ε * μ (ball 0 R))
    (hspread : ∀ k : ℕ, ∀ x ∈ S, N ^ (k + 1) < f x → ∀ r ∈ Ioc 0 R,
      ε * μ (ball x r) ≤ μ (S ∩ {y | N ^ (k + 1) < f y} ∩ ball x r) →
        ball x r ∩ S ⊆ {y | N ^ k < f y} ∪ {y | N ^ k < g y}) :
    ∫⁻ x in S, f x ^ p ∂μ ≤ μ S + N ^ p * (1 - 4 ^ finrank ℝ E * ε / c * N ^ p)⁻¹ *
      (μ S + 4 ^ finrank ℝ E * ε / c * N ^ p * (1 - (N ^ p)⁻¹)⁻¹ * ∫⁻ x in S, g x ^ p ∂μ) := by
  set q := 4 ^ finrank ℝ E * ε / c
  set M := N ^ p
  have hM1 : 1 ≤ M := ENNReal.one_le_rpow hN.le hp
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  -- The density constant lies in `(0, 1]`, so `ε ≤ θ < 1`.
  have hR : 0 < R := μ.pos_of_lt_mul_measure_ball hsmall
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp at hsmall
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hq : q = ⊤ := ENNReal.div_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hε0)
    rw [hq, ENNReal.top_mul (zero_lt_one.trans_le hM1).ne'] at hθ
    exact not_top_lt hθ
  have hc1 : c ≤ 1 := μ.le_one_of_mul_measure_ball_le hR (hS x₀ hx₀ R ⟨hR, le_rfl⟩)
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  have hε : ε < 1 := by
    refine lt_of_le_of_lt ?_ hθ
    calc ε ≤ ε / c := (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)).2
            (mul_le_of_le_one_right' hc1)
      _ ≤ q := ENNReal.div_le_div_right (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))) _
      _ ≤ q * M := le_mul_of_one_le_right' hM1
  have hsum := ENNReal.tsum_pow_mul_le_of_le_mul_add (a := fun k => μ (S ∩ {x | N ^ k < f x}))
    (b := fun k => μ (S ∩ {x | N ^ k < g x})) hθ
    (measure_inter_setOf_pow_succ_lt_le hN.le hc0 hct hε hS hsmall hspread)
  calc ∫⁻ x in S, f x ^ p ∂μ
      ≤ μ S + M * ∑' k : ℕ, M ^ k * μ (S ∩ {x | N ^ k < f x}) :=
        setLIntegral_rpow_le_add_mul_tsum hf hp hN
    _ ≤ μ S + M * ((1 - q * M)⁻¹ * (μ S + q * M * ((1 - M⁻¹)⁻¹ * ∫⁻ x in S, g x ^ p ∂μ))) := by
        gcongr
        refine hsum.trans ?_
        gcongr
        · exact inter_subset_left
        · exact tsum_mul_measure_inter_le_setLIntegral_rpow hg hp hN
    _ = _ := by ring

/-- **The `Lᵖ` bound at a height `t`, from the spreading of the level sets at every height.** Let
`μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension `n`, let
`S ⊆ E`, `N > 1`, `p > 0`, `0 < t < ∞`, and let `f, g : E → ℝ≥0∞` be almost everywhere measurable on
`S`. Suppose that `S` has density at least `c` at its points below the scale `R`, that
`μ(S ∩ {N t < f}) < ε μ(B(0, R))`, and that the level sets of `f` spread at every height `s`: if a
point `y ∈ B(x, r) ∩ S`, with `x ∈ S` and `0 < r ≤ R`, has `f y ≤ s` and `g y ≤ s`, then
`μ(S ∩ {N s < f} ∩ B(x, r)) < ε μ(B(x, r))`. If `θ = 4ⁿ ε c⁻¹ Nᵖ < 1`, then

`∫_S fᵖ ≤ tᵖ μ S + Nᵖ (1 - θ)⁻¹ (tᵖ μ S + θ (1 - N⁻ᵖ)⁻¹ ∫_S gᵖ)`.

This is `TauCeti.setLIntegral_rpow_le_of_forall_ball` for `f / t` and `g / t`, in the form in which
the spreading of level sets is proved for the maximal functions of solutions of elliptic
equations: at an arbitrary height, with the height `t` of the smallness hypothesis a free
normalization. -/
theorem setLIntegral_rpow_le_of_forall_measure_inter_ball_lt {S : Set E} {R : ℝ}
    {c ε N t : ℝ≥0∞} {p : ℝ} {f g : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict S))
    (hg : AEMeasurable g (μ.restrict S)) (hp : 0 < p) (hN : 1 < N) (ht₀ : t ≠ 0) (ht : t ≠ ∞)
    (hθ : 4 ^ finrank ℝ E * ε / c * N ^ p < 1)
    (hS : ∀ x ∈ S, ∀ r ∈ Ioc 0 R, c * μ (ball x r) ≤ μ (ball x r ∩ S))
    (hsmall : μ (S ∩ {x | N * t < f x}) < ε * μ (ball 0 R))
    (hspread : ∀ s : ℝ≥0∞, ∀ x ∈ S, ∀ r ∈ Ioc 0 R, ∀ y ∈ ball x r ∩ S, f y ≤ s → g y ≤ s →
      μ (S ∩ {z | N * s < f z} ∩ ball x r) < ε * μ (ball x r)) :
    ∫⁻ x in S, f x ^ p ∂μ ≤ t ^ p * μ S + N ^ p * (1 - 4 ^ finrank ℝ E * ε / c * N ^ p)⁻¹ *
      (t ^ p * μ S + 4 ^ finrank ℝ E * ε / c * N ^ p * (1 - (N ^ p)⁻¹)⁻¹ *
        ∫⁻ x in S, g x ^ p ∂μ) := by
  -- Superlevel sets of `h / t` are superlevel sets of `h`.
  have hlevel (a : ℝ≥0∞) (h : E → ℝ≥0∞) : {x | a < h x / t} = {x | a * t < h x} := by
    ext x
    exact ENNReal.lt_div_iff_mul_lt (Or.inl ht₀) (Or.inl ht)
  have key := setLIntegral_rpow_le_of_forall_ball (hf.div_const t) (hg.div_const t) hp hN hθ hS
    (by rwa [hlevel]) fun k x hx _ r hr hfill y ⟨hy, hyS⟩ => by
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon
      have hlt := hspread (N ^ k * t) x hx r hr y ⟨hy, hyS⟩
        ((ENNReal.div_le_iff ht₀ ht).1 hcon.1) ((ENNReal.div_le_iff ht₀ ht).1 hcon.2)
      rw [hlevel, pow_succ, mul_comm (N ^ k) N, mul_assoc] at hfill
      exact (lt_irrefl _) (hfill.trans_lt hlt)
  -- Integrals of `(h / t) ^ p` are integrals of `h ^ p` divided by `t ^ p`.
  have htp₀ : t ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 ht₀) ht).ne'
  have htp : t ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ht
  have hdiv (h : E → ℝ≥0∞) :
      ∫⁻ x in S, (h x / t) ^ p ∂μ = (∫⁻ x in S, h x ^ p ∂μ) / t ^ p := by
    simp_rw [ENNReal.div_rpow_of_nonneg _ _ hp.le, div_eq_mul_inv]
    exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 htp₀)
  rw [hdiv, hdiv] at key
  calc ∫⁻ x in S, f x ^ p ∂μ = t ^ p * ((∫⁻ x in S, f x ^ p ∂μ) / t ^ p) :=
        (ENNReal.mul_div_cancel htp₀ htp).symm
    _ ≤ t ^ p * (μ S + N ^ p * (1 - 4 ^ finrank ℝ E * ε / c * N ^ p)⁻¹ * (μ S +
          4 ^ finrank ℝ E * ε / c * N ^ p * (1 - (N ^ p)⁻¹)⁻¹ *
            ((∫⁻ x in S, g x ^ p ∂μ) / t ^ p))) := by gcongr
    _ = t ^ p * μ S + N ^ p * (1 - 4 ^ finrank ℝ E * ε / c * N ^ p)⁻¹ * (t ^ p * μ S +
          4 ^ finrank ℝ E * ε / c * N ^ p * (1 - (N ^ p)⁻¹)⁻¹ *
            (t ^ p * ((∫⁻ x in S, g x ^ p ∂μ) / t ^ p))) := by ring
    _ = _ := by rw [ENNReal.mul_div_cancel htp₀ htp]

end Decay

end TauCeti
