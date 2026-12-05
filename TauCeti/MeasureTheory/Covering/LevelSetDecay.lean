/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.Covering.Vitali
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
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

When the level sets spread at every height `t`, not only at the powers of `N`, the same bound holds
for `f / t₀` and `g / t₀` at every finite height `t₀ > 0` with `μ (S ∩ {N t₀ < f}) < ε μ(B(0, R))`,
and multiplying out gives the homogeneous form
`∫_S fᵖ ≤ t₀ᵖ (μ S + Nᵖ (1 - θ)⁻¹ μ S) + Nᵖ (1 - θ)⁻¹ θ (1 - N⁻ᵖ)⁻¹ ∫_S gᵖ`
(`TauCeti.setLIntegral_rpow_le_rpow_mul_add_of_forall_ball`).

**The assembly of Byun and Wang**
(`TauCeti.setLIntegral_enorm_rpow_le_mul_eLpNorm_rpow_of_forall_ball`) applies the homogeneous
form to `f = M(‖1_S h‖²)` and `g = M(‖1_S G‖²) / κ`, for `G ∈ Lᵖ(S)` with `2 < p < ∞`, at the
height `t₀ = ‖G‖²_{Lᵖ(S)} / (N η)`. If `∫ ‖1_S h‖² ≤ L ‖G‖²_{Lᵖ(S)}` with
`η 4ⁿ L < ε μ(B(0, R))`, the weak type `(1, 1)` maximal inequality makes `{f > N t₀}` small
enough. With `‖h‖ᵖ ≤ f^{p/2}` almost everywhere on `S` and the strong type `(p/2, p/2)` maximal
inequality for `g`, this gives `∫_S ‖h‖ᵖ ≤ D ‖G‖ᵖ_{Lᵖ(S)}`, with `D` depending only on `μ S`,
`p`, `N`, `θ`, `κ`, `η` and `n`.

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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- Dividing by a constant: `∫_S (h / t)ᵖ = t⁻ᵖ ∫_S hᵖ` for `t ≠ 0` and `p ≥ 0`. -/
private theorem setLIntegral_div_rpow (S : Set E) (h : E → ℝ≥0∞) {t : ℝ≥0∞} (ht : t ≠ 0) {p : ℝ}
    (hp : 0 ≤ p) : ∫⁻ x in S, (h x / t) ^ p ∂μ = (t ^ p)⁻¹ * ∫⁻ x in S, h x ^ p ∂μ := by
  simp_rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.inv_rpow]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by positivity)), mul_comm]

/-- **The `Lᵖ` bound from spreading at every height.** Let `N > 1`, `p > 0` and
`f, g : E → ℝ≥0∞`. Suppose `S` has density at least `c` below the scale `R` at each of its points,
and the level sets of `f` spread at every height `t`: if a ball `B(x, r)`, `x ∈ S`, `0 < r ≤ R`,
contains a point `y ∈ S` with `f y ≤ t` and `g y ≤ t`, then `S ∩ {N t < f}` fills less than a
fraction `ε` of it. If `θ = 4ⁿ ε c⁻¹ Nᵖ < 1`, then for every height `0 < t₀ < ∞` with
`μ (S ∩ {N t₀ < f}) < ε μ(B(0, R))`,

`∫_S fᵖ ≤ t₀ᵖ (μ S + Nᵖ (1 - θ)⁻¹ μ S) + Nᵖ (1 - θ)⁻¹ θ (1 - N⁻ᵖ)⁻¹ ∫_S gᵖ`.

This is `TauCeti.setLIntegral_rpow_le_of_forall_ball` for `f / t₀` and `g / t₀`. The hypothesis
on the heights is invariant under scaling `f` and `g` by a common factor, and the bound is
homogeneous of degree `p` in `(f, g, t₀)`. -/
theorem setLIntegral_rpow_le_rpow_mul_add_of_forall_ball {S : Set E} {R : ℝ} {c ε N t₀ : ℝ≥0∞}
    {p : ℝ} {f g : E → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict S))
    (hg : AEMeasurable g (μ.restrict S)) (hp : 0 < p) (hN : 1 < N)
    (hθ : 4 ^ finrank ℝ E * ε / c * N ^ p < 1)
    (hS : ∀ x ∈ S, ∀ r ∈ Ioc 0 R, c * μ (ball x r) ≤ μ (ball x r ∩ S)) (ht₀ : t₀ ≠ 0)
    (ht₀_top : t₀ ≠ ∞) (hsmall : μ (S ∩ {x | N * t₀ < f x}) < ε * μ (ball 0 R))
    (hspread : ∀ x ∈ S, ∀ r ∈ Ioc 0 R, ∀ y ∈ ball x r ∩ S, ∀ t, f y ≤ t → g y ≤ t →
      μ (S ∩ {z | N * t < f z} ∩ ball x r) < ε * μ (ball x r)) :
    ∫⁻ x in S, f x ^ p ∂μ ≤ t₀ ^ p * (μ S + N ^ p * (1 - 4 ^ finrank ℝ E * ε / c * N ^ p)⁻¹ * μ S) +
      N ^ p * (1 - 4 ^ finrank ℝ E * ε / c * N ^ p)⁻¹ * (4 ^ finrank ℝ E * ε / c * N ^ p) *
        (1 - (N ^ p)⁻¹)⁻¹ * ∫⁻ x in S, g x ^ p ∂μ := by
  have hlt (a : ℝ≥0∞) (x : E) : a < f x / t₀ ↔ a * t₀ < f x :=
    ENNReal.lt_div_iff_mul_lt (Or.inl ht₀) (Or.inl ht₀_top)
  -- The scaled functions `f / t₀` and `g / t₀` satisfy the hypotheses of the `Lᵖ` bound.
  have key := setLIntegral_rpow_le_of_forall_ball (hf.div_const t₀) (hg.div_const t₀) hp hN hθ
    hS (by simpa only [hlt, mul_comm N] using hsmall) fun k x hx _ r hr hfill y hy => by
      by_contra hy'
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt,
        ENNReal.div_le_iff ht₀ ht₀_top] at hy'
      have hlt' := hspread x hx r hr y hy _ hy'.1 hy'.2
      have hpow : N ^ (k + 1) * t₀ = N * (N ^ k * t₀) := by rw [pow_succ']; ring
      simp only [hlt, hpow] at hfill
      exact hfill.not_gt hlt'
  -- Undo the scaling: `∫_S (h / t₀)ᵖ = t₀⁻ᵖ ∫_S hᵖ`.
  have htp : t₀ ^ p * (t₀ ^ p)⁻¹ = 1 := ENNReal.mul_inv_cancel (by positivity) (by finiteness)
  rw [setLIntegral_div_rpow S f ht₀ hp.le, setLIntegral_div_rpow S g ht₀ hp.le] at key
  set θ := 4 ^ finrank ℝ E * ε / c * N ^ p
  calc ∫⁻ x in S, f x ^ p ∂μ = t₀ ^ p * ((t₀ ^ p)⁻¹ * ∫⁻ x in S, f x ^ p ∂μ) := by
        rw [← mul_assoc, htp, one_mul]
    _ ≤ t₀ ^ p * (μ S + N ^ p * (1 - θ)⁻¹ *
          (μ S + θ * (1 - (N ^ p)⁻¹)⁻¹ * ((t₀ ^ p)⁻¹ * ∫⁻ x in S, g x ^ p ∂μ))) := by
        gcongr
    _ = t₀ ^ p * (μ S + N ^ p * (1 - θ)⁻¹ * μ S) + N ^ p * (1 - θ)⁻¹ * θ * (1 - (N ^ p)⁻¹)⁻¹ *
          (t₀ ^ p * (t₀ ^ p)⁻¹) * ∫⁻ x in S, g x ^ p ∂μ := by ring
    _ = _ := by rw [htp, mul_one]

end Decay

/-! ### The assembly of Byun and Wang -/

section MaximalFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F F' : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F] [TopologicalSpace F']
  [ESeminormedAddMonoid F']

/-- **The weak type `(1, 1)` maximal inequality at the normalizing height.** If
`∫ ‖1_S h‖² ≤ L e²` with `0 < e < ∞` and `η 4ⁿ L < T`, then the set where `M(‖1_S h‖²)` exceeds
`e² / η` has measure less than `T`. -/
private theorem measure_setOf_div_lt_maximalFunction_lt {S : Set E} {h : E → F} {e η L T : ℝ≥0∞}
    (he : e ≠ 0) (he_top : e ≠ ∞) (hη : η ≠ 0) (hη_top : η ≠ ∞)
    (hL : ∫⁻ x, ‖S.indicator h x‖ₑ ^ (2 : ℝ) ∂μ ≤ L * e ^ (2 : ℝ))
    (hηL : η * (4 ^ finrank ℝ E * L) < T) :
    μ {x | e ^ (2 : ℝ) / η < maximalFunction μ (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) x} < T := by
  have hw := mul_measure_lt_maximalFunction_le μ
    (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) (e ^ (2 : ℝ) / η)
  simp only [eNorm_eq_self] at hw
  have hne : e ^ (2 : ℝ) / η ≠ 0 := (ENNReal.div_pos (by positivity) hη_top).ne'
  refine lt_of_le_of_lt ((ENNReal.mul_le_mul_iff_right hne
    (ENNReal.div_ne_top (by finiteness) hη)).1 ?_) hηL
  calc e ^ (2 : ℝ) / η * μ {x | e ^ (2 : ℝ) / η <
        maximalFunction μ (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) x}
      ≤ 4 ^ finrank ℝ E * (L * e ^ (2 : ℝ)) := hw.trans (by gcongr)
    _ = e ^ (2 : ℝ) / η * (η * (4 ^ finrank ℝ E * L)) := by
        rw [mul_comm (e ^ (2 : ℝ) / η), mul_comm η, mul_assoc, ENNReal.mul_div_cancel hη hη_top,
          mul_assoc]

/-- **The assembly of Byun and Wang.** Let `h, G` be functions on a measurable set `S`, with
`G ∈ Lᵖ(S)`, `2 < p < ∞`, and write `f = M(‖1_S h‖²)`, `g = M(‖1_S G‖²)`. Suppose that `S` has
density at least `c` at its points below the scale `R`, that the level sets of `f` spread at every
ball centred in `S` of radius at most `R` (a ball containing a point with `f ≤ t` and `g ≤ κ t` is
filled by `{f > N t}` to a fraction less than `ε`), with `θ = 4ⁿ ε c⁻¹ N^{p/2} < 1`, and that
`∫ ‖1_S h‖² ≤ L ‖G‖²_{Lᵖ(S)}` with `η 4ⁿ L < ε μ(B(0, R))`. Then `∫_S ‖h‖ᵖ ≤ D ‖G‖ᵖ_{Lᵖ(S)}`, with
`D` depending only on `μ S`, `p`, `N`, `θ`, `κ`, `η` and the dimension `n`. -/
theorem setLIntegral_enorm_rpow_le_mul_eLpNorm_rpow_of_forall_ball {S : Set E}
    (hS : MeasurableSet S) {h : E → F} {G : E → F'} (hh : AEStronglyMeasurable h (μ.restrict S))
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ∞) (hG : MemLp G p (μ.restrict S)) {R : ℝ}
    {N c ε κ η L : ℝ≥0∞} (hN : 1 < N) (hθ : 4 ^ finrank ℝ E * ε / c * N ^ (p.toReal / 2) < 1)
    (hc : ∀ x ∈ S, ∀ r ∈ Ioc 0 R, c * μ (ball x r) ≤ μ (ball x r ∩ S))
    (hκ : κ ≠ 0) (hκ_top : κ ≠ ∞) (hη : η ≠ 0) (hη_top : η ≠ ∞) (hN_top : N ≠ ∞)
    (hL : ∫⁻ x, ‖S.indicator h x‖ₑ ^ (2 : ℝ) ∂μ ≤ L * eLpNorm G p (μ.restrict S) ^ (2 : ℝ))
    (hηL : η * (4 ^ finrank ℝ E * L) < ε * μ (ball (0 : E) R))
    (hspread : ∀ x ∈ S, ∀ r ∈ Ioc 0 R, ∀ y ∈ ball x r, ∀ t,
      maximalFunction μ (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) y ≤ t →
      maximalFunction μ (fun z => ‖S.indicator G z‖ₑ ^ (2 : ℝ)) y ≤ κ * t →
      μ ({z | N * t < maximalFunction μ (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) z} ∩
        ball x r) < ε * μ (ball x r)) :
    ∫⁻ x in S, ‖h x‖ₑ ^ p.toReal ∂μ ≤
      (((N * η) ^ (p.toReal / 2))⁻¹ * (μ S + N ^ (p.toReal / 2) *
          (1 - 4 ^ finrank ℝ E * ε / c * N ^ (p.toReal / 2))⁻¹ * μ S) +
        N ^ (p.toReal / 2) * (1 - 4 ^ finrank ℝ E * ε / c * N ^ (p.toReal / 2))⁻¹ *
          (4 ^ finrank ℝ E * ε / c * N ^ (p.toReal / 2)) * (1 - (N ^ (p.toReal / 2))⁻¹)⁻¹ *
            ((κ ^ (p.toReal / 2))⁻¹ * maximalFunctionConst (finrank ℝ E) (p.toReal / 2))) *
        eLpNorm G p (μ.restrict S) ^ p.toReal := by
  have h2P : 2 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  set P := p.toReal
  have hP0 : 0 < P := two_pos.trans h2P
  set θ := 4 ^ finrank ℝ E * ε / c * N ^ (P / 2)
  set e := eLpNorm G p (μ.restrict S)
  rcases eq_or_ne e 0 with he | he
  · -- If `G = 0`, then `1_S h = 0` in `L²`, so the maximal function of `‖1_S h‖²` vanishes.
    have hM (x : E) : maximalFunction μ (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) x = 0 := by
      refine le_antisymm (maximalFunction_le fun r _ => ?_) bot_le
      have h0 : ∫⁻ z, ‖‖S.indicator h z‖ₑ ^ (2 : ℝ)‖ₑ ∂μ = 0 := by
        simpa only [eNorm_eq_self] using nonpos_iff_eq_zero.1 (hL.trans_eq (by simp [he]))
      rw [setLAverage_eq]
      exact (ENNReal.div_le_div_right (setLIntegral_le_lintegral _ _) _).trans_eq
        (by rw [h0, ENNReal.zero_div])
    rw [he, ENNReal.zero_rpow_of_pos hP0, mul_zero]
    refine (setLIntegral_enorm_rpow_le_setLIntegral_maximalFunction_rpow hS hh hP0).trans ?_
    simp only [hM, ENNReal.zero_rpow_of_pos (half_pos hP0), lintegral_zero, le_refl]
  -- Otherwise apply the covering lemma at the height `t₀ = ‖G‖²_{Lᵖ} / (N η)`, at which the
  -- superlevel set `{f > N t₀}` is small by the weak type `(1, 1)` maximal inequality.
  set t₀ := e ^ (2 : ℝ) / (N * η)
  have hNt₀ : N * t₀ = e ^ (2 : ℝ) / η := by
    rw [← mul_div_assoc, ENNReal.mul_div_mul_left _ _ (zero_lt_one.trans hN).ne' hN_top]
  have hcov := setLIntegral_rpow_le_rpow_mul_add_of_forall_ball (μ := μ) (t₀ := t₀)
    (g := fun x => maximalFunction μ (fun z => ‖S.indicator G z‖ₑ ^ (2 : ℝ)) x / κ)
    (measurable_maximalFunction _ _).aemeasurable
    ((measurable_maximalFunction _ _).div_const κ).aemeasurable (by positivity) hN hθ hc
    (ENNReal.div_pos (by positivity) (by finiteness)).ne'
    (ENNReal.div_ne_top (by finiteness) (mul_ne_zero (zero_lt_one.trans hN).ne' hη))
    ((measure_mono inter_subset_right).trans_lt (hNt₀ ▸ measure_setOf_div_lt_maximalFunction_lt he
      hG.eLpNorm_ne_top hη hη_top hL hηL))
    fun x hx r hr y hy t hft hgt => (measure_mono (inter_subset_inter_left _
      inter_subset_right)).trans_lt (hspread x hx r hr y hy.1 t hft
        (by rwa [ENNReal.div_le_iff hκ hκ_top, mul_comm] at hgt))
  -- Combine with Lebesgue's differentiation theorem and the strong type maximal inequality.
  have ht₀P : t₀ ^ (P / 2) = e ^ P * ((N * η) ^ (P / 2))⁻¹ := by
    rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_div_cancel₀ P two_ne_zero, div_eq_mul_inv]
  calc ∫⁻ x in S, ‖h x‖ₑ ^ P ∂μ
      ≤ ∫⁻ x in S, maximalFunction μ (fun z => ‖S.indicator h z‖ₑ ^ (2 : ℝ)) x ^ (P / 2) ∂μ :=
        setLIntegral_enorm_rpow_le_setLIntegral_maximalFunction_rpow hS hh hP0
    _ ≤ t₀ ^ (P / 2) * (μ S + N ^ (P / 2) * (1 - θ)⁻¹ * μ S) +
          N ^ (P / 2) * (1 - θ)⁻¹ * θ * (1 - (N ^ (P / 2))⁻¹)⁻¹ * ((κ ^ (P / 2))⁻¹ *
            (maximalFunctionConst (finrank ℝ E) (P / 2) * ∫⁻ x in S, ‖G x‖ₑ ^ P ∂μ)) :=
        hcov.trans (by
          rw [setLIntegral_div_rpow S _ hκ (by positivity)]
          gcongr
          exact setLIntegral_maximalFunction_rpow_le hS hG.aestronglyMeasurable h2P)
    _ = _ := by
        rw [lintegral_rpow_enorm_eq_eLpNorm_rpow (by positivity) hp_top hG.aestronglyMeasurable,
          ht₀P]
        ring

end MaximalFunction

end TauCeti
