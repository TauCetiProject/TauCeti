/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ContinuousRepresentative.StarConvex
public import TauCeti.Analysis.Sobolev.Wkp.PreciseRepresentative
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Point evaluation on `W^{k,p}(Ω)` above the critical exponent

Let `Ω ⊆ ℝⁿ` be open and let `n < k p`, or `p = 1` and `n ≤ k` (`1 ≤ p ≤ ∞`). Every
`u ∈ W^{k,p}(Ω)` then has a canonical continuous representative: its precise representative
`TauCeti.MeasureTheory.preciseRepresentative`, the limit of its averages over shrinking balls, which
agrees with `u` almost everywhere on `Ω` (`TauCeti.Wkp.ae_eq_preciseRepresentative`) and is
continuous on `Ω`. The continuity is local: on a ball inside `Ω`, which is convex, the embedding
`TauCeti.Wkp.exists_continuous_representative` provides a continuous representative of the
restriction of `u`, and the precise representative reproduces it.

Taking values of this representative is linear, and it is bounded at each point of `Ω`, so point
evaluation is a continuous linear functional `TauCeti.Wkp.evalL` on `W^{k,p}(Ω)`. On a bounded
`Ω` star-shaped with respect to every point of a ball of radius `ρ`, with `diam Ω ≤ γ ρ`, the
evaluations are bounded uniformly in the point, by
`C ∑_{j ≤ k} (diam Ω)^{j - n/p} |u|_{j,p}` with `C` depending only on `n, k, p, γ` and the Haar
measure (Brenner–Scott, Lemma 4.3.4). By continuity the same bound holds on the closure of `Ω`
for a representative continuous there.

## Main results

* `TauCeti.Wkp.continuousOn_preciseRepresentative_of_card_lt_mul`: the precise representative of
  `u ∈ W^{k,p}(Ω)` is continuous on `Ω`.
* `TauCeti.Wkp.evalL`: evaluation of the continuous representative at a point of `Ω`, as a
  continuous linear functional on `W^{k,p}(Ω)`.
* `TauCeti.Wkp.evalL_polynomialL`: on a bounded domain, evaluating the Sobolev class of a
  polynomial gives the value of the polynomial.
* `TauCeti.Wkp.exists_abs_preciseRepresentative_le_sum_seminorm`: the uniform pointwise bound by
  diameter-weighted seminorms on domains star-shaped with respect to a ball.
* `TauCeti.Wkp.exists_abs_le_sum_seminorm_of_mem_closure`: the same bound on the closure of `Ω`,
  for a representative continuous on the closure.
* `TauCeti.Wkp.exists_norm_evalL_le`: the resulting bound on the norm of point evaluation,
  uniform in the point.

## References

* S. C. Brenner, L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 4.3.4.
-/

public section

noncomputable section

namespace TauCeti.Wkp

open _root_.MeasureTheory Set Metric TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- On a ball contained in `Ω`, the precise representative of `u ∈ W^{k,p}(Ω)` is continuous and
bounded by a multiple of `‖u‖`, with a factor depending only on the ball. -/
private theorem exists_continuousOn_ball_abs_preciseRepresentative_le
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k))
    {x : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r) (hxr : ball x r ⊆ Ω) :
    ∃ K : ℝ, ∀ u : Wkp μ Ω p k,
      ContinuousOn (preciseRepresentative μ (value k u)) (ball x r) ∧
      ∀ y ∈ ball x r, |preciseRepresentative μ (value k u) y| ≤ K * ‖u‖ := by
  obtain ⟨C, hC⟩ := exists_continuous_representative μ k p 2 hkp
  let V : Opens (EuclideanSpace ℝ ι) := ⟨ball x r, isOpen_ball⟩
  have hV : V ≤ Ω := hxr
  set S : ℝ := ∑ j : Fin (k + 1),
    diam (ball x r) ^ ((j : ℝ) - Fintype.card ι / p.toReal) with hS
  refine ⟨|C| * S, fun u => ?_⟩
  obtain ⟨f, hfc, hfu, hfb⟩ := hC V x r isBounded_ball hr
    (fun y hy => (convex_ball x r).starConvex hy) (diam_ball hr.le) (restrictL hV k u)
  have heq : EqOn (preciseRepresentative μ (value k u)) f (ball x r) :=
    eqOn_preciseRepresentative_of_continuousOn isOpen_ball
      ((Lp.locallyIntegrableOn (value k u) Fact.out).mono_set hxr)
      ((value_restrictL_ae hV k u).symm.trans hfu) hfc
  refine ⟨hfc.congr heq, fun y hy => ?_⟩
  rw [heq hy]
  refine (hfb y hy).trans ?_
  calc C * ∑ j : Fin (k + 1), diam (V : Set (EuclideanSpace ℝ ι)) ^
        ((j : ℝ) - Fintype.card ι / p.toReal) * seminorm k j j.is_le (restrictL hV k u)
      ≤ |C| * ∑ j : Fin (k + 1), diam (ball x r) ^
          ((j : ℝ) - Fintype.card ι / p.toReal) * ‖u‖ := by
        refine mul_le_mul (le_abs_self C) (Finset.sum_le_sum fun j _ => ?_)
          (Finset.sum_nonneg fun j _ => by positivity) (abs_nonneg C)
        exact mul_le_mul_of_nonneg_left ((seminorm_le_norm _ _).trans
          (norm_restrictL_le hV k u)) (by positivity)
    _ = |C| * S * ‖u‖ := by rw [hS, ← Finset.sum_mul, mul_assoc]

/-- **Continuous representatives above the critical exponent.** For an open `Ω ⊆ ℝⁿ` and
`n < k p`, or `p = 1` and `n ≤ k`, the precise representative of every `u ∈ W^{k,p}(Ω)` is
continuous on `Ω`. It agrees with `u` almost everywhere on `Ω`
(`TauCeti.Wkp.ae_eq_preciseRepresentative`). -/
theorem continuousOn_preciseRepresentative_of_card_lt_mul
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k))
    (u : Wkp μ Ω p k) : ContinuousOn (preciseRepresentative μ (value k u)) Ω := by
  intro x hx
  obtain ⟨r, hr, hxr⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  obtain ⟨K, hK⟩ :=
    exists_continuousOn_ball_abs_preciseRepresentative_le (μ := μ) hkp hr hxr
  exact (((hK u).1.continuousAt (ball_mem_nhds x hr))).continuousWithinAt

/-- Above the critical exponent, on `Ω` the precise representative of a sum is the sum of the
precise representatives. -/
theorem preciseRepresentative_value_add
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k))
    (u v : Wkp μ Ω p k) :
    EqOn (preciseRepresentative μ (value k (u + v)))
      (preciseRepresentative μ (value k u) + preciseRepresentative μ (value k v)) Ω := by
  refine eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
    (Lp.locallyIntegrableOn _ Fact.out) ?_
    ((continuousOn_preciseRepresentative_of_card_lt_mul hkp u).add
      (continuousOn_preciseRepresentative_of_card_lt_mul hkp v))
  filter_upwards [(value_add k u v).symm ▸ Lp.coeFn_add (value k u) (value k v),
    ae_eq_preciseRepresentative k u, ae_eq_preciseRepresentative k v] with y hy hu hv
  rw [hy, Pi.add_apply, Pi.add_apply, hu, hv]

/-- Above the critical exponent, on `Ω` the precise representative of a scalar multiple is the
scalar multiple of the precise representative. -/
theorem preciseRepresentative_value_smul
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k))
    (c : ℝ) (u : Wkp μ Ω p k) :
    EqOn (preciseRepresentative μ (value k (c • u)))
      (c • preciseRepresentative μ (value k u)) Ω := by
  refine eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
    (Lp.locallyIntegrableOn _ Fact.out) ?_
    ((continuousOn_preciseRepresentative_of_card_lt_mul hkp u).const_smul c)
  filter_upwards [(value_smul k c u).symm ▸ Lp.coeFn_smul c (value k u),
    ae_eq_preciseRepresentative k u] with y hy hu
  rw [hy, Pi.smul_apply, Pi.smul_apply, hu]

/-- Above the critical exponent, the precise representative at a point of `Ω` is bounded by a
multiple of the Sobolev norm. -/
private theorem exists_abs_preciseRepresentative_le_mul_norm
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k)) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ Ω) :
    ∃ K : ℝ, ∀ u : Wkp μ Ω p k, |preciseRepresentative μ (value k u) x| ≤ K * ‖u‖ := by
  obtain ⟨r, hr, hxr⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  obtain ⟨K, hK⟩ :=
    exists_continuousOn_ball_abs_preciseRepresentative_le (μ := μ) hkp hr hxr
  exact ⟨K, fun u => (hK u).2 x (mem_ball_self hr)⟩

/-- **Point evaluation on `W^{k,p}(Ω)`.** For `n < k p`, or `p = 1` and `n ≤ k`, the value at
`x ∈ Ω` of the continuous representative of `u ∈ W^{k,p}(Ω)`, its precise representative
(`TauCeti.Wkp.evalL_apply`), is a continuous linear functional of `u`. -/
def evalL (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k)) (x : Ω) :
    Wkp μ Ω p k →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u => preciseRepresentative μ (value k u) x
      map_add' := fun u v => preciseRepresentative_value_add hkp u v x.property
      map_smul' := fun c u => preciseRepresentative_value_smul hkp c u x.property }
    (exists_abs_preciseRepresentative_le_mul_norm hkp x.property)

/-- Point evaluation is the value of the precise representative. -/
@[simp]
theorem evalL_apply (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k))
    (x : Ω) (u : Wkp μ Ω p k) :
    evalL hkp x u = preciseRepresentative μ (value k u) x :=
  (rfl)

/-- Point evaluation takes the value of any representative of `u` that is continuous on `Ω`. -/
theorem evalL_eq_of_continuousOn
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k))
    {u : Wkp μ Ω p k} {f : EuclideanSpace ℝ ι → ℝ} (hf : ContinuousOn f Ω)
    (hu : (value k u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] f) (x : Ω) :
    evalL hkp x u = f x :=
  eqOn_preciseRepresentative_of_continuousOn Ω.isOpen (Lp.locallyIntegrableOn _ Fact.out) hu hf
    x.property

/-- On a bounded domain, point evaluation of the Sobolev class of a polynomial is the value of the
polynomial. -/
theorem evalL_polynomialL
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) {m : ℕ}
    (q : polynomialsDegLE ι m) (x : Ω) :
    evalL hkp x (polynomialL (mu := μ) (p := p) hΩ k m q) = (q : EuclideanSpace ℝ ι → ℝ) x :=
  evalL_eq_of_continuousOn hkp
    (contDiff_of_mem_polynomialsDegLE (n := 0) q.property).continuous.continuousOn
    (value_polynomialL_ae hΩ k m q) x

/-- **The pointwise bound for the continuous representative** (Brenner–Scott, Lemma 4.3.4). Let
`μ` be an additive Haar measure on `ℝⁿ`, `1 ≤ p ≤ ∞`, and suppose `n < k p`, or `p = 1` and
`n ≤ k`. There is a constant `C`, depending only on `n, k, p, γ` and `μ`, such that for every
bounded open `Ω` star-shaped with respect to every point of a ball of radius `ρ > 0` with
`diam Ω ≤ γ ρ`, the precise representative of every `u ∈ W^{k,p}(Ω)` satisfies
`|u x| ≤ C ∑_{j ≤ k} (diam Ω)^{j - n/p} |u|_{j,p}` at every `x ∈ Ω`. -/
theorem exists_abs_preciseRepresentative_le_sum_seminorm (μ : Measure (EuclideanSpace ℝ ι))
    [μ.IsAddHaarMeasure] (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : ℝ)
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k)) :
    ∃ C : ℝ, ∀ (Ω : Opens (EuclideanSpace ℝ ι)) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)) → 0 < ρ →
      (∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι))) →
      diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ →
      ∀ u : Wkp μ Ω p k, ∀ x ∈ Ω,
        |preciseRepresentative μ (value k u) x| ≤ C * ∑ j : Fin (k + 1),
          diam (Ω : Set (EuclideanSpace ℝ ι)) ^ ((j : ℝ) - Fintype.card ι / p.toReal) *
            seminorm k j j.is_le u := by
  obtain ⟨C, hC⟩ := exists_continuous_representative μ k p γ hkp
  refine ⟨C, fun Ω x₀ ρ hb hρ hstar hdiam u x hx => ?_⟩
  obtain ⟨f, hfc, hfu, hfb⟩ := hC Ω x₀ ρ hb hρ hstar hdiam u
  rw [eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
    (Lp.locallyIntegrableOn _ Fact.out) hfu hfc hx]
  exact hfb x hx

/-- **The pointwise bound on the closure.** Under the hypotheses of
`TauCeti.Wkp.exists_abs_preciseRepresentative_le_sum_seminorm`, there is a constant `C ≥ 0`,
depending only on `n, k, p, γ` and `μ`, such that every `u ∈ W^{k,p}(Ω)` represented by a function
`g` continuous on the closure of `Ω` satisfies `|g x| ≤ C ∑_{j ≤ k} (diam Ω)^{j - n/p} |u|_{j,p}`
at every `x` in the closure of `Ω`. -/
theorem exists_abs_le_sum_seminorm_of_mem_closure (μ : Measure (EuclideanSpace ℝ ι))
    [μ.IsAddHaarMeasure] (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : ℝ)
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ ι)) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)) → 0 < ρ →
      (∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι))) →
      diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ →
      ∀ (u : Wkp μ Ω p k) {g : EuclideanSpace ℝ ι → ℝ},
        ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ ι))) →
        (value k u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] g →
        ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ ι)), |g x| ≤ C * ∑ j : Fin (k + 1),
          diam (Ω : Set (EuclideanSpace ℝ ι)) ^ ((j : ℝ) - Fintype.card ι / p.toReal) *
            seminorm k j j.is_le u := by
  obtain ⟨C, hC⟩ := exists_abs_preciseRepresentative_le_sum_seminorm μ k p γ hkp
  refine ⟨|C|, abs_nonneg C, fun Ω x₀ ρ hb hρ hstar hdiam u g hg hu x hx ↦ ?_⟩
  set S := ∑ j : Fin (k + 1),
    diam (Ω : Set (EuclideanSpace ℝ ι)) ^ ((j : ℝ) - Fintype.card ι / p.toReal) *
      seminorm k j j.is_le u
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Real.rpow_nonneg diam_nonneg _) (apply_nonneg _ _)
  have hΩ : (Ω : Set (EuclideanSpace ℝ ι)) ⊆ g ⁻¹' {t | |t| ≤ |C| * S} := by
    intro y hy
    have h := hC Ω x₀ ρ hb hρ hstar hdiam u y hy
    rw [eqOn_preciseRepresentative_of_continuousOn Ω.isOpen (Lp.locallyIntegrableOn _ Fact.out) hu
      (hg.mono subset_closure) hy] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hS)
  -- The bound passes from `Ω` to its closure by continuity.
  exact closure_minimal (image_subset_iff.2 hΩ)
    (isClosed_le continuous_abs continuous_const) (hg.image_closure ⟨x, hx, rfl⟩)

/-- **Point evaluation is bounded uniformly in the point.** Under the hypotheses of
`TauCeti.Wkp.exists_abs_preciseRepresentative_le_sum_seminorm`, there is a constant `C`,
depending only on `n, k, p, γ` and `μ`, such that evaluation at every point of `Ω` has norm at
most `C ∑_{j ≤ k} (diam Ω)^{j - n/p}` as a functional on `W^{k,p}(Ω)`. -/
theorem exists_norm_evalL_le (μ : Measure (EuclideanSpace ℝ ι)) [μ.IsAddHaarMeasure] (k : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : ℝ)
    (hkp : (Fintype.card ι : ℝ≥0∞) < k * p ∨ (p = 1 ∧ Fintype.card ι ≤ k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Opens (EuclideanSpace ℝ ι)) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)) → 0 < ρ →
      (∀ y ∈ ball x₀ ρ, StarConvex ℝ y (Ω : Set (EuclideanSpace ℝ ι))) →
      diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ → ∀ x : Ω,
        ‖evalL (μ := μ) hkp x‖ ≤ C * ∑ j : Fin (k + 1),
          diam (Ω : Set (EuclideanSpace ℝ ι)) ^ ((j : ℝ) - Fintype.card ι / p.toReal) := by
  obtain ⟨C, hC⟩ := exists_abs_preciseRepresentative_le_sum_seminorm μ k p γ hkp
  refine ⟨|C|, abs_nonneg C, fun Ω x₀ ρ hb hρ hstar hdiam x => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (abs_nonneg C) (Finset.sum_nonneg fun j _ => by positivity)) fun u => ?_
  rw [evalL_apply, Real.norm_eq_abs]
  refine (hC Ω x₀ ρ hb hρ hstar hdiam u x x.property).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul (le_abs_self C) (Finset.sum_le_sum fun j _ => ?_)
    (Finset.sum_nonneg fun j _ => by positivity) (abs_nonneg C)
  exact mul_le_mul_of_nonneg_left (seminorm_le_norm _ _) (by positivity)

end TauCeti.Wkp
