/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Tuple.Spacing
public import TauCeti.Probability.BrownianMotion.Bridge.Interval
public import TauCeti.Probability.DirectedPolymer.Environment
import TauCeti.MeasureTheory.Constructions.Pi.Append
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.BrownianMotion.Bridge.Markov
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Kernel.Composition.WithDensity
import TauCeti.Probability.Kernel.Randomization
import TauCeti.Topology.UnitInterval.NNReal

/-!
# The finite-dimensional densities of Brownian bridges

Let `X` be a standard Brownian bridge and let `Y = bridgePath a b θ x y X` be the Brownian bridge of
rate `θ > 0` from `(a, x)` to `(b, y)`. Write `p_v(m, ·)` for the density of the Gaussian law
`N(m, v)`. At times `a < τ₁ < ⋯ < τₙ < b` the vector `(Y τ₁, …, Y τₙ)` has the density

`∏_{i ≤ n + 1} p_{θ(τᵢ - τᵢ₋₁)}(uᵢ₋₁, uᵢ) / p_{θ(b - a)}(x, y)`,

where `(τ₀, u₀) = (a, x)` and `(τₙ₊₁, uₙ₊₁) = (b, y)`: the bridge is Brownian motion of rate `θ`
from `(a, x)` conditioned to be at `y` at the time `b`.

This is the point-to-point density `TauCeti.DirectedPolymer.pointToPointDensity` in the environment
of the Gaussian transition densities. The proof is by induction on the number of times. By the
Markov property, given the path up to a time `r < b`, the position at a time `t ∈ (r, b)` has the
density `p_{θ(t - r)}(w, ·) p_{θ(b - t)}(·, y) / p_{θ(b - r)}(w, y)`, where `w` is the position at
the time `r`.

## Main results

* `TauCeti.map_bridgePath_eval_eq_withDensity_pointToPointDensity`: the finite-dimensional densities
  as polymer densities, and `TauCeti.coe_pointToPointDensity_gaussianPDFReal`: these in terms of the
  gaps of the times and of the positions.
* `TauCeti.map_bridgePath_eval_eq_withDensity`,
  `TauCeti.map_eval_intervalBrownianBridgeMeasure_eq_withDensity`: the finite-dimensional
  densities, for the process and for its law on the paths on `[a, b]`.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.6.B.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal

namespace TauCeti

open DirectedPolymer

variable {a b θ x y : ℝ}

/-- The time of `[0, 1]` that corresponds to the time `s` of `[a, b]`. -/
private noncomputable def unitTime (a b s : ℝ) : I :=
  projIcc 0 1 zero_le_one ((s - a) / (b - a))

private theorem monotone_unitTime (hab : a < b) : Monotone (unitTime a b) := fun _ _ h ↦
  monotone_projIcc _ (div_le_div_of_nonneg_right (sub_le_sub_right h a) (sub_pos.2 hab).le)

private theorem one_sub_unitTime (hab : a < b) {s : ℝ} (hs : s ∈ Icc a b) :
    1 - (unitTime a b s : ℝ) = (b - s) / (b - a) := by
  have hba := sub_pos.2 hab
  rw [unitTime, projIcc_of_mem zero_le_one ⟨div_nonneg (sub_nonneg.2 hs.1) hba.le,
    div_le_one_of_le₀ (sub_le_sub_right hs.2 a) hba.le⟩, one_sub_div hba.ne',
    sub_sub_sub_cancel_right]

private theorem one_sub_unitTime_div (hab : a < b) {r t : ℝ} (hr : r ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    (1 - (unitTime a b t : ℝ)) / (1 - unitTime a b r) = (b - t) / (b - r) := by
  rw [one_sub_unitTime hab hr, one_sub_unitTime hab ht,
    div_div_div_cancel_right₀ (sub_pos.2 hab).ne']

/-- The conditional variance of the standard bridge at the time that corresponds to `t`, given the
path up to the time that corresponds to `r`, scaled to the bridge on `[a, b]`. -/
private theorem mul_unitTime_variance (hθ : 0 < θ) {r t : ℝ} (har : a ≤ r) (hrt : r < t)
    (htb : t < b) :
    NNReal.mk (√(θ * (b - a)) ^ 2) (sq_nonneg _) *
        ((toNNReal (unitTime a b t) - toNNReal (unitTime a b r)) *
          toNNReal (σ (unitTime a b t)) / toNNReal (σ (unitTime a b r))) =
      (θ * ((t - r) * (b - t) / (b - r))).toNNReal := by
  have := sub_pos.2 hrt
  have := sub_pos.2 htb
  have h3 := sub_pos.2 (hrt.trans htb)
  have hab : a < b := by linarith
  have := sub_pos.2 hab
  have hr := one_sub_unitTime hab ⟨har, (hrt.trans htb).le⟩
  have ht := one_sub_unitTime hab ⟨har.trans hrt.le, htb.le⟩
  have hd : (unitTime a b t : ℝ) - unitTime a b r = (t - r) / (b - a) := by
    rw [← sub_sub_sub_cancel_left _ _ (1 : ℝ), hr, ht, ← sub_div, sub_sub_sub_cancel_left]
  ext
  rw [Real.coe_toNNReal _ (by positivity)]
  simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, coe_toNNReal, coe_symm_eq,
    NNReal.coe_sub (toNNReal_le_toNNReal.2 (monotone_unitTime hab hrt.le))]
  rw [Real.sq_sqrt (by positivity), hd, hr, ht]
  field_simp

/-- **The transition law of the Brownian bridge.** Let `a ≤ r < t < b`. Let `g` compute the position
at the time `r` of the bridge of rate `θ` from `(a, x)` to `(b, y)` from its positions at finitely
many times `τ` in `[a, r]`. Then the joint law of these positions and of the position at the time
`t` has a Gaussian density with respect to the product of the law of the former and Lebesgue
measure: given the past, the mean is the interpolation at the time `t` between `(r, g)` and
`(b, y)`, and the variance is `θ (t - r) (b - t) / (b - r)`. -/
private theorem map_bridgePath_prodMk (hθ : 0 < θ) {r t : ℝ} (har : a ≤ r) (hrt : r < t)
    (htb : t < b) {n : ℕ} {τ : Fin n → ℝ} (hτ : ∀ i, τ i ∈ Icc a r) {g : (Fin n → ℝ) → ℝ}
    (hg : Measurable g) (hgr : ∀ᵐ X ∂standardBrownianBridgeMeasure,
      g (fun i ↦ bridgePath a b θ x y X (τ i)) = bridgePath a b θ x y X r) :
    standardBrownianBridgeMeasure.map (fun X ↦
        (fun i ↦ bridgePath a b θ x y X (τ i), bridgePath a b θ x y X t)) =
      ((standardBrownianBridgeMeasure.map fun X i ↦ bridgePath a b θ x y X (τ i)).prod
        volume).withDensity fun z ↦ ENNReal.ofReal
          (gaussianPDFReal (y + (b - t) / (b - r) * (g z.1 - y))
            (θ * ((t - r) * (b - t) / (b - r))).toNNReal z.2) := by
  have := sub_pos.2 hrt
  have := sub_pos.2 htb
  have h3 := sub_pos.2 (hrt.trans htb)
  have hab : a < b := by linarith
  have := sub_pos.2 hab
  have hmono := monotone_unitTime hab
  have hval (X : C(I, ℝ)) (s : ℝ) : bridgePath a b θ x y X s =
      x + (s - a) / (b - a) * (y - x) + √(θ * (b - a)) * X (unitTime a b s) := bridgePath_apply ..
  have hX : IsBrownianBridge (fun X : C(I, ℝ) ↦ X) standardBrownianBridgeMeasure :=
    isBrownianBridge_iff_hasLaw.2 .id
  -- The residual at the time `t` is independent of the past, and so of the values at the times `τ`.
  have hpast : Measurable fun (p : Iic (unitTime a b r) → ℝ) (i : Fin n) ↦
      x + (τ i - a) / (b - a) * (y - x) +
        √(θ * (b - a)) * p ⟨unitTime a b (τ i), hmono (hτ i).2⟩ := by
    fun_prop
  have hindep := ((hX.indepFun_sub_mul_past (hmono hrt.le)).comp measurable_id hpast).symm
  simp only [Function.comp_def, id_eq, ← hval] at hindep
  -- So the conditional law of the position at the time `t` is the Gaussian law `N(m, V)`.
  set V : ℝ≥0 := (θ * ((t - r) * (b - t) / (b - r))).toNNReal
  have hV : V ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  let m (w : Fin n → ℝ) : ℝ := y + (b - t) / (b - r) * (g w - y)
  have hm : Measurable m := by fun_prop
  let κ : Kernel (Fin n → ℝ) ℝ :=
    ⟨fun w ↦ gaussianReal (m w) V, measurable_gaussianReal.comp (hm.prodMk measurable_const)⟩
  have hκ (w : Fin n → ℝ) : κ w = gaussianReal (m w) V := congrFun (Kernel.coe_mk _ _) w
  have : IsMarkovKernel κ := ⟨fun w ↦ hκ w ▸ inferInstance⟩
  have hkey := hindep.map_prodMk_eq_compProd_of_map (by fun_prop) (hX.hasLaw_sub_mul (hmono hrt.le))
    κ (fun w z ↦ m w + √(θ * (b - a)) * z) (by unfold Function.uncurry; fun_prop) fun w ↦ by
      rw [Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero,
        mul_unitTime_variance hθ har hrt htb, hκ]
  rw [Measure.compProd_eq_withDensity_prod (ν := volume)
    (f := fun w z ↦ ENNReal.ofReal (gaussianPDFReal (m w) V z)) (by fun_prop)
    (.of_forall fun w ↦ (hκ w).trans (gaussianReal_of_var_ne_zero _ hV))] at hkey
  refine (Measure.map_congr ?_).trans hkey
  filter_upwards [hgr] with X hX
  refine Prod.ext rfl ?_
  simp only [m, hX, hval X r, hval X t, one_sub_unitTime_div hab ⟨har, (hrt.trans htb).le⟩
    ⟨har.trans hrt.le, htb.le⟩]
  field_simp
  ring

/-! ### The densities as polymer densities -/

/-- For `0 ≤ θ` the weight of the Gaussian transition density is its value for all pairs of points:
if the time does not increase, the variance is `0`, and so is the density. -/
private theorem forwardWeight_gaussianPDFReal (hθ : 0 ≤ θ) (p q : ℝ × ℝ) :
    forwardWeight (fun q : ForwardPair ℝ ↦ gaussianPDFReal 0
        (θ * (q.val.2.2 - q.val.1.2)).toNNReal (q.val.2.1 - q.val.1.1)) p q =
      (gaussianPDFReal 0 (θ * (q.2 - p.2)).toNNReal (q.1 - p.1)).toNNReal := by
  by_cases h : p.2 < q.2
  · exact forwardWeight_of_lt _ h
  · simp [h, Real.toNNReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hθ (sub_nonpos.2 (not_lt.1 h)))]

/-- **The polymer density in the environment of the Gaussian transition densities**, in terms of the
gaps of the times and of the positions. If the times do not increase, both sides are `0`. -/
theorem coe_pointToPointDensity_gaussianPDFReal (hθ : 0 ≤ θ) (p q : ℝ × ℝ) {n : ℕ}
    (τ u : Fin n → ℝ) :
    (pointToPointDensity (fun q : ForwardPair ℝ ↦ gaussianPDFReal 0
        (θ * (q.val.2.2 - q.val.1.2)).toNNReal (q.val.2.1 - q.val.1.1)) p q τ u : ℝ) =
      (∏ j, gaussianPDFReal 0 (θ * tupleSpacings p.2 q.2 τ j).toNNReal
        (tupleSpacings p.1 q.1 u j)) /
          gaussianPDFReal 0 (θ * (q.2 - p.2)).toNNReal (q.1 - p.1) := by
  rw [pointToPointDensity_def, density_def, vertices_zero, vertices_last]
  simp only [forwardWeight_gaussianPDFReal hθ, NNReal.coe_div, NNReal.coe_prod,
    Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _), snd_vertices, fst_vertices,
    tupleSpacings_apply]

/-- The last vertex before `q` of a path from `(x, a)` with increasing times below `t`, all after
`a`: its time `r` satisfies `a ≤ r < t` and is at least all times of the path, and its position is a
measurable function of the positions of the path which computes the position of the bridge at the
time `r`. -/
private theorem exists_vertices_last_castSucc (θ x y : ℝ) (q : ℝ × ℝ) {n : ℕ} {τ : Fin n → ℝ}
    {t : ℝ} (hat : a < t) (hτ : Monotone τ) (hmem : ∀ i, τ i ∈ Ioo a t) :
    ∃ (r : ℝ) (g : (Fin n → ℝ) → ℝ), a ≤ r ∧ r < t ∧ (∀ i, τ i ∈ Icc a r) ∧ Measurable g ∧
      (∀ u, vertices (x, a) q τ u (Fin.last n).castSucc = (g u, r)) ∧
      ∀ᵐ X ∂standardBrownianBridgeMeasure,
        g (fun i ↦ bridgePath a b θ x y X (τ i)) = bridgePath a b θ x y X r := by
  cases n with
  | zero =>
    refine ⟨a, fun _ ↦ x, le_rfl, hat, fun i ↦ i.elim0, measurable_const,
      fun u ↦ vertices_zero, ?_⟩
    filter_upwards [ae_eval_zero_standardBrownianBridgeMeasure] with X hX
    exact (bridgePath_left a b θ x y hX).symm
  | succ n =>
    exact ⟨τ (Fin.last n), fun u ↦ u (Fin.last n), (hmem _).1.le, (hmem _).2,
      fun i ↦ ⟨(hmem i).1.le, hτ (Fin.le_last i)⟩, measurable_pi_apply _, fun u ↦ by
        rw [← Fin.succ_last, Fin.castSucc_succ, vertices_castSucc_succ], .of_forall fun _ ↦ rfl⟩

/-- **The transition of the polymer density.** Appending the time `t` and the position `v` to a path
whose last vertex before `(y, b)` is `(w, r)` multiplies the density in the environment of the
Gaussian transition densities by a Gaussian density at `v`. For `0 < θ` and `r < t < b` this is the
density of the position at the time `t` of the bridge from `(w, r)` to `(y, b)`. -/
private theorem pointToPointDensity_gaussianPDFReal_snoc (θ : ℝ) {p : ℝ × ℝ} {r w : ℝ} {n : ℕ}
    {τ u : Fin n → ℝ} (hlast : vertices p (y, b) τ u (Fin.last n).castSucc = (w, r)) (t v : ℝ) :
    pointToPointDensity (fun q : ForwardPair ℝ ↦ gaussianPDFReal 0
        (θ * (q.val.2.2 - q.val.1.2)).toNNReal (q.val.2.1 - q.val.1.1)) p (y, b)
          (Fin.snoc τ t : Fin (n + 1) → ℝ) (Fin.snoc u v : Fin (n + 1) → ℝ) =
      pointToPointDensity (fun q : ForwardPair ℝ ↦ gaussianPDFReal 0
        (θ * (q.val.2.2 - q.val.1.2)).toNNReal (q.val.2.1 - q.val.1.1)) p (y, b) τ u *
          (gaussianPDFReal (y + (b - t) / (b - r) * (w - y))
            (θ * ((t - r) * (b - t) / (b - r))).toNNReal v).toNNReal := by
  refine pointToPointDensity_snoc ?_
  rw [hlast]
  rcases lt_or_ge θ 0 with hθ | hθ
  · -- For `θ < 0` all weights are `0`.
    have h0 (p q : ℝ × ℝ) : forwardWeight (fun q : ForwardPair ℝ ↦ gaussianPDFReal 0
        (θ * (q.val.2.2 - q.val.1.2)).toNNReal (q.val.2.1 - q.val.1.1)) p q = 0 := by
      by_cases h : p.2 < q.2
      · simp [h, Real.toNNReal_of_nonpos (mul_neg_of_neg_of_pos hθ (sub_pos.2 h)).le]
      · exact forwardWeight_of_not_lt _ h
    simp only [h0, zero_mul]
  · simp only [forwardWeight_gaussianPDFReal hθ, ← Real.toNNReal_mul (gaussianPDFReal_nonneg _ _ _),
      Probability.gaussianPDFReal_toNNReal_mul_gaussianPDFReal_toNNReal]

/-- **The finite-dimensional densities of the Brownian bridge are polymer densities.** Let `θ > 0`.
At the times `a < τ₁ < ⋯ < τₙ < b` the Brownian bridge of rate `θ` from `(a, x)` to `(b, y)` has the
point-to-point density in the environment of the Gaussian transition densities. -/
theorem map_bridgePath_eval_eq_withDensity_pointToPointDensity (hθ : 0 < θ) (hab : a < b) (x y : ℝ)
    {n : ℕ} {τ : Fin n → ℝ} (hτ : StrictMono τ) (hmem : ∀ i, τ i ∈ Ioo a b) :
    standardBrownianBridgeMeasure.map (fun X i ↦ bridgePath a b θ x y X (τ i)) =
      volume.withDensity fun u ↦ (pointToPointDensity (fun q : ForwardPair ℝ ↦ gaussianPDFReal 0
        (θ * (q.val.2.2 - q.val.1.2)).toNNReal (q.val.2.1 - q.val.1.1))
          (x, a) (y, b) τ u : ℝ≥0∞) := by
  induction n with
  | zero =>
    have hc : (fun (X : C(I, ℝ)) i ↦ bridgePath a b θ x y X (τ i)) = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    have hpos : 0 < gaussianPDFReal 0 (θ * (b - a)).toNNReal (y - x) :=
      gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.2 (mul_pos hθ (sub_pos.2 hab))).ne'
    simp only [pointToPointDensity_fin_zero (p := (x, a)) (q := (y, b)) hab, hpos,
      ENNReal.coe_one]
    rw [hc, Measure.map_const, measure_univ, withDensity_const, volume_pi, Measure.pi_of_empty _ 0]
  | succ n ih =>
    cases τ using Fin.snocCases with | snoc τ t => ?_
    have ht : t ∈ Ioo a b := by simpa using hmem (Fin.last n)
    have hlt (i) : τ i < t := by simpa using hτ (Fin.castSucc_lt_last i)
    have hmem' (i) : τ i ∈ Ioo a b := by simpa using hmem i.castSucc
    have hτ' : StrictMono τ := fun i j hij ↦ by
      simpa using hτ (Fin.castSucc_lt_castSucc_iff.2 hij)
    obtain ⟨r, g, har, hrt, hτr, hg, hlast, hgr⟩ := exists_vertices_last_castSucc (b := b) θ x y
      (y, b) ht.1 hτ'.monotone fun i ↦ ⟨(hmem' i).1, hlt i⟩
    have hS := measurePreserving_finSnoc fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)
    let D (u : Fin (n + 1) → ℝ) : ℝ≥0∞ := pointToPointDensity (fun q : ForwardPair ℝ ↦
      gaussianPDFReal 0 (θ * (q.val.2.2 - q.val.1.2)).toNNReal (q.val.2.1 - q.val.1.1))
        (x, a) (y, b) (Fin.snoc τ t : Fin (n + 1) → ℝ) u
    have hD : Measurable D := by fun_prop
    let S (z : (Fin n → ℝ) × ℝ) : Fin (n + 1) → ℝ := Fin.snoc z.1 z.2
    -- The joint law of the earlier positions and the last one: the induction hypothesis gives the
    -- density of the former, and the transition law multiplies it by a Gaussian density.
    have hjoint : standardBrownianBridgeMeasure.map (fun X ↦
        (fun i ↦ bridgePath a b θ x y X (τ i), bridgePath a b θ x y X t)) =
          ((Measure.pi fun _ : Fin n ↦ volume).prod volume).withDensity (D ∘ S) := by
      rw [map_bridgePath_prodMk hθ har hrt ht.2 hτr hg hgr, ih hτ' hmem',
        prod_withDensity_left (ν := volume) (by fun_prop),
        ← withDensity_mul _ (by fun_prop) (by fun_prop), volume_pi]
      refine congrArg _ (funext fun z ↦ ?_)
      simp only [Pi.mul_apply, Function.comp_apply, D, S,
        pointToPointDensity_gaussianPDFReal_snoc θ (hlast z.1), ENNReal.coe_mul,
        ENNReal.ofNNReal_toNNReal]
    calc standardBrownianBridgeMeasure.map (fun X i ↦
          bridgePath a b θ x y X ((Fin.snoc τ t : Fin (n + 1) → ℝ) i))
        = (standardBrownianBridgeMeasure.map fun X ↦
            (fun i ↦ bridgePath a b θ x y X (τ i), bridgePath a b θ x y X t)).map S := by
          rw [Measure.map_map hS.measurable (by fun_prop)]
          exact congrArg (Measure.map · _)
            (funext fun X ↦ Fin.comp_snoc (bridgePath a b θ x y X) τ t)
      _ = (((Measure.pi fun _ : Fin n ↦ volume).prod volume).withDensity (D ∘ S)).map S := by
          rw [hjoint]
      _ = volume.withDensity D := (hS.withDensity_comp hD.aemeasurable).map_eq

/-- **The finite-dimensional densities of the Brownian bridge.** Let `θ > 0`. At the times
`a < τ₁ < ⋯ < τₙ < b` the Brownian bridge of rate `θ` from `(a, x)` to `(b, y)` has the density
`∏_{i ≤ n + 1} p_{θ(τᵢ - τᵢ₋₁)}(uᵢ - uᵢ₋₁) / p_{θ(b - a)}(y - x)`, where `(τ₀, u₀) = (a, x)`,
`(τₙ₊₁, uₙ₊₁) = (b, y)`, and `p_v` is the density of `N(0, v)`. -/
theorem map_bridgePath_eval_eq_withDensity (hθ : 0 < θ) (hab : a < b) (x y : ℝ) {n : ℕ}
    {τ : Fin n → ℝ} (hτ : StrictMono τ) (hmem : ∀ i, τ i ∈ Ioo a b) :
    standardBrownianBridgeMeasure.map (fun X i ↦ bridgePath a b θ x y X (τ i)) =
      volume.withDensity fun u ↦ ENNReal.ofReal
        ((∏ j, gaussianPDFReal 0 (θ * tupleSpacings a b τ j).toNNReal (tupleSpacings x y u j)) /
          gaussianPDFReal 0 (θ * (b - a)).toNNReal (y - x)) := by
  rw [map_bridgePath_eval_eq_withDensity_pointToPointDensity hθ hab x y hτ hmem]
  simp only [← coe_pointToPointDensity_gaussianPDFReal hθ.le (x, a) (y, b),
    ENNReal.ofReal_coe_nnreal]

/-- The finite-dimensional densities of the law of the Brownian bridge on the paths on `[a, b]`, see
`TauCeti.map_bridgePath_eval_eq_withDensity`. -/
theorem map_eval_intervalBrownianBridgeMeasure_eq_withDensity (hθ : 0 < θ) (hab : a < b) (x y : ℝ)
    {n : ℕ} {τ : Fin n → Icc a b} (hτ : StrictMono τ) (hmem : ∀ i, (τ i : ℝ) ∈ Ioo a b) :
    (intervalBrownianBridgeMeasure a b θ x y).map (fun π i ↦ π (τ i)) =
      volume.withDensity fun u ↦ ENNReal.ofReal
        ((∏ j, gaussianPDFReal 0 (θ * tupleSpacings a b (fun i ↦ (τ i : ℝ)) j).toNNReal
          (tupleSpacings x y u j)) / gaussianPDFReal 0 (θ * (b - a)).toNNReal (y - x)) := by
  rw [intervalBrownianBridgeMeasure_def, Measure.map_map
    (.of_eval fun i ↦ ContinuousMap.measurable_eval _) (measurable_restrict_bridgePath ..)]
  exact map_bridgePath_eval_eq_withDensity hθ hab x y (fun _ _ h ↦ hτ h) hmem

end TauCeti
