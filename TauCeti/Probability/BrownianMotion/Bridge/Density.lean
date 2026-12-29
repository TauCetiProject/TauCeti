/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Tuple.Spacing
public import TauCeti.Probability.BrownianMotion.Bridge.Interval
import TauCeti.LinearAlgebra.Matrix.PathWeight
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

The proof is by induction on the number of times. By the Markov property, given the path up to a
time `r < b`, the position at a time `t ∈ (r, b)` has the density
`p_{θ(t - r)}(w, ·) p_{θ(b - t)}(·, y) / p_{θ(b - r)}(w, y)`, where `w` is the position at the time
`r`.

## Main results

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

variable {a b θ x y : ℝ}

/-- For `r < t < b`, the density at `v` of a bridge of rate `θ` at the time `t`, given its position
`w` at the time `r` and its position `y` at the time `b`, is a Gaussian density. -/
private theorem gaussianPDFReal_mul_gaussianPDFReal_eq_bridge (hθ : 0 < θ) {r t : ℝ} (hrt : r < t)
    (htb : t < b) (w v : ℝ) :
    gaussianPDFReal 0 (θ * (t - r)).toNNReal (v - w) *
        gaussianPDFReal 0 (θ * (b - t)).toNNReal (y - v) =
      gaussianPDFReal 0 (θ * (b - r)).toNNReal (y - w) *
        gaussianPDFReal (y + (b - t) / (b - r) * (w - y))
          (θ * ((t - r) * (b - t) / (b - r))).toNNReal v := by
  have := sub_pos.2 hrt
  have := sub_pos.2 htb
  have h3 := sub_pos.2 (hrt.trans htb)
  simp only [gaussianPDFReal_sub, zero_add]
  rw [Probability.gaussianPDFReal_mul_gaussianPDFReal,
    ← Real.toNNReal_add (by positivity) (by positivity)]
  congr 2
  · ring_nf
  · rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    field_simp
    ring
  · rw [← Real.toNNReal_mul (by positivity), ← Real.toNNReal_div (by positivity)]
    congr 1
    field_simp
    ring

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
  have : IsMarkovKernel κ := ⟨fun w ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))⟩
  have hkey := hindep.map_prodMk_eq_compProd_of_map (by fun_prop) (hX.hasLaw_sub_mul (hmono hrt.le))
    κ (fun w z ↦ m w + √(θ * (b - a)) * z) (by unfold Function.uncurry; fun_prop) fun w ↦ by
      rw [Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero,
        mul_unitTime_variance hθ har hrt htb]
      rfl
  rw [Measure.compProd_eq_withDensity_prod (ν := volume)
    (f := fun w z ↦ ENNReal.ofReal (gaussianPDFReal (m w) V z)) (by fun_prop)
    (.of_forall fun w ↦ gaussianReal_of_var_ne_zero _ hV)] at hkey
  refine (Measure.map_congr ?_).trans hkey
  filter_upwards [hgr] with X hX
  refine Prod.ext rfl ?_
  simp only [m, hX, hval X r, hval X t, one_sub_unitTime_div hab ⟨har, (hrt.trans htb).le⟩
    ⟨har.trans hrt.le, htb.le⟩]
  field_simp
  ring

/-- The Gaussian transition density of variance `θ (t - s)` from `(u, s)` to `(v, t)`. -/
private noncomputable def bridgeStep (θ : ℝ) : Matrix (ℝ × ℝ) (ℝ × ℝ) ℝ :=
  .of fun p q ↦ gaussianPDFReal 0 (θ * (q.2 - p.2)).toNNReal (q.1 - p.1)

private theorem bridgeStep_apply (θ : ℝ) (p q : ℝ × ℝ) :
    bridgeStep θ p q = gaussianPDFReal 0 (θ * (q.2 - p.2)).toNNReal (q.1 - p.1) := (rfl)

private theorem bridgeStep_pos (hθ : 0 < θ) {p q : ℝ × ℝ} (h : p.2 < q.2) :
    0 < bridgeStep θ p q :=
  gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.2 (mul_pos hθ (sub_pos.2 h))).ne'

private theorem bridgeStep_nonneg (θ : ℝ) (p q : ℝ × ℝ) : 0 ≤ bridgeStep θ p q :=
  gaussianPDFReal_nonneg _ _ _

/-- The points `(x, a), (u₁, τ₁), …, (uₙ, τₙ)` visited by a path from `(x, a)`. -/
private def pathFrom (p : ℝ × ℝ) {n : ℕ} (τ u : Fin n → ℝ) : Fin (n + 1) → ℝ × ℝ :=
  Fin.cons p fun i ↦ (u i, τ i)

/-- Appending a time and a position appends a point. -/
private theorem pathFrom_snoc (p : ℝ × ℝ) {n : ℕ} (τ u : Fin n → ℝ) (t v : ℝ) :
    pathFrom p (Fin.snoc τ t : Fin (n + 1) → ℝ) (Fin.snoc u v : Fin (n + 1) → ℝ) =
      Fin.snoc (pathFrom p τ u) (v, t) := by
  rw [pathFrom, pathFrom, ← Fin.cons_snoc_eq_snoc_cons]
  congr 1
  ext i <;> cases i using Fin.lastCases <;> simp

/-- The product of the transition densities along a path from `(x, a)` to `(y, b)`, in terms of the
gaps of the times and of the positions. -/
private theorem prod_gaussianPDFReal_tupleSpacings (a b θ x y : ℝ) {n : ℕ} (τ u : Fin n → ℝ) :
    ∏ j, gaussianPDFReal 0 (θ * tupleSpacings a b τ j).toNNReal (tupleSpacings x y u j) =
      (bridgeStep θ).pathWeight (pathFrom (x, a) τ u) *
        bridgeStep θ (pathFrom (x, a) τ u (Fin.last n)) (y, b) := by
  have hsnoc (j : Fin (n + 2)) :
      (Fin.snoc (pathFrom (x, a) τ u) (y, b) : Fin (n + 2) → ℝ × ℝ) j =
        ((Fin.cons x (Fin.snoc u y) : Fin (n + 2) → ℝ) j,
          (Fin.cons a (Fin.snoc τ b) : Fin (n + 2) → ℝ) j) := by
    rw [pathFrom, ← Fin.cons_snoc_eq_snoc_cons]
    cases j using Fin.cases with
    | zero => simp
    | succ j => cases j using Fin.lastCases <;> simp
  rw [← Matrix.pathWeight_snoc, Matrix.pathWeight_def]
  simp only [hsnoc, bridgeStep_apply, tupleSpacings_apply]

/-- The density of the bridge is measurable in the positions. -/
@[fun_prop]
private theorem measurable_pathWeight_pathFrom (θ : ℝ) (p q : ℝ × ℝ) {n : ℕ} (τ : Fin n → ℝ) :
    Measurable fun u ↦ ENNReal.ofReal ((bridgeStep θ).pathWeight (pathFrom p τ u) *
      bridgeStep θ (pathFrom p τ u (Fin.last n)) q / bridgeStep θ p q) := by
  have hstep : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ bridgeStep θ p.1 p.2 := by
    simp only [bridgeStep_apply]
    fun_prop
  have hpath (j : Fin (n + 1)) : Measurable fun u ↦ pathFrom p τ u j := by
    cases j using Fin.cases <;> simp only [pathFrom, Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  simp only [Matrix.pathWeight_def]
  exact (((Finset.measurable_prod _ fun j _ ↦ hstep.comp ((hpath _).prodMk (hpath _))).mul
    (hstep.comp ((hpath _).prodMk measurable_const))).div_const _).ennreal_ofReal

/-- The last point of a path from `(x, a)` with increasing times below `t`, all after `a`: its time
`r` satisfies `a ≤ r < t` and is at least all times of the path, and its position is a measurable
function of the positions of the path which computes the position of the bridge at the time `r`. -/
private theorem exists_pathFrom_last (θ x y : ℝ) {n : ℕ} {τ : Fin n → ℝ} {t : ℝ} (hat : a < t)
    (hτ : Monotone τ) (hmem : ∀ i, τ i ∈ Ioo a t) :
    ∃ (r : ℝ) (g : (Fin n → ℝ) → ℝ), a ≤ r ∧ r < t ∧ (∀ i, τ i ∈ Icc a r) ∧ Measurable g ∧
      (∀ u, pathFrom (x, a) τ u (Fin.last n) = (g u, r)) ∧
      ∀ᵐ X ∂standardBrownianBridgeMeasure,
        g (fun i ↦ bridgePath a b θ x y X (τ i)) = bridgePath a b θ x y X r := by
  cases n with
  | zero =>
    refine ⟨a, fun _ ↦ x, le_rfl, hat, fun i ↦ i.elim0, measurable_const, fun u ↦ rfl, ?_⟩
    filter_upwards [ae_eval_zero_standardBrownianBridgeMeasure] with X hX
    exact (bridgePath_left a b θ x y hX).symm
  | succ n =>
    exact ⟨τ (Fin.last n), fun u ↦ u (Fin.last n), (hmem _).1.le, (hmem _).2,
      fun i ↦ ⟨(hmem i).1.le, hτ (Fin.le_last i)⟩, measurable_pi_apply _, fun u ↦ by
        rw [pathFrom, ← Fin.succ_last, Fin.cons_succ], .of_forall fun _ ↦ rfl⟩

/-- The finite-dimensional densities of the bridge, by induction on the number of times. -/
private theorem map_bridgePath_eval_eq_withDensity_pathWeight (hθ : 0 < θ) (hab : a < b) (x y : ℝ)
    {n : ℕ} {τ : Fin n → ℝ} (hτ : StrictMono τ) (hmem : ∀ i, τ i ∈ Ioo a b) :
    standardBrownianBridgeMeasure.map (fun X i ↦ bridgePath a b θ x y X (τ i)) =
      volume.withDensity fun u ↦ ENNReal.ofReal ((bridgeStep θ).pathWeight (pathFrom (x, a) τ u) *
        bridgeStep θ (pathFrom (x, a) τ u (Fin.last n)) (y, b) /
          bridgeStep θ (x, a) (y, b)) := by
  induction n with
  | zero =>
    have h (u : Fin 0 → ℝ) : pathFrom (x, a) τ u (Fin.last 0) = (x, a) := rfl
    have hc : (fun (X : C(I, ℝ)) i ↦ bridgePath a b θ x y X (τ i)) = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    have hpos := bridgeStep_pos (p := (x, a)) (q := (y, b)) hθ hab
    simp only [h, Matrix.pathWeight_fin_one, one_mul, div_self hpos.ne', ENNReal.ofReal_one]
    rw [hc, Measure.map_const, measure_univ, withDensity_const, volume_pi, Measure.pi_of_empty _ 0]
  | succ n ih =>
    cases τ using Fin.snocCases with | snoc τ t => ?_
    have ht : t ∈ Ioo a b := by simpa using hmem (Fin.last n)
    have hlt (i) : τ i < t := by simpa using hτ (Fin.castSucc_lt_last i)
    have hmem' (i) : τ i ∈ Ioo a b := by simpa using hmem i.castSucc
    have hτ' : StrictMono τ := fun i j hij ↦ by
      simpa using hτ (Fin.castSucc_lt_castSucc_iff.2 hij)
    obtain ⟨r, g, har, hrt, hτr, hg, hlast, hgr⟩ := exists_pathFrom_last (b := b) θ x y ht.1
      hτ'.monotone fun i ↦ ⟨(hmem' i).1, hlt i⟩
    have hS := measurePreserving_finSnoc fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)
    have hsplit : (fun (X : C(I, ℝ)) i ↦
        bridgePath a b θ x y X ((Fin.snoc τ t : Fin (n + 1) → ℝ) i)) =
          (fun z : (Fin n → ℝ) × ℝ ↦ (Fin.snoc z.1 z.2 : Fin (n + 1) → ℝ)) ∘
            fun X ↦ (fun i ↦ bridgePath a b θ x y X (τ i), bridgePath a b θ x y X t) := by
      ext X i
      cases i using Fin.lastCases <;> simp
    have hf : Measurable fun z : (Fin n → ℝ) × ℝ ↦ ENNReal.ofReal
        ((bridgeStep θ).pathWeight (pathFrom (x, a) τ z.1) *
          bridgeStep θ (pathFrom (x, a) τ z.1 (Fin.last n)) (y, b) / bridgeStep θ (x, a) (y, b)) :=
      (measurable_pathWeight_pathFrom θ _ _ τ).comp measurable_fst
    rw [hsplit, ← Measure.map_map hS.measurable (by fun_prop),
      map_bridgePath_prodMk hθ har hrt ht.2 hτr hg hgr, ih hτ' hmem',
      prod_withDensity_left (ν := volume) (by fun_prop),
      ← withDensity_mul _ hf (by fun_prop), volume_pi, volume_pi,
      ← (hS.withDensity_comp (measurable_pathWeight_pathFrom θ _ _ _).aemeasurable).map_eq]
    refine congrArg (Measure.map _) (congrArg _ (funext fun z ↦ ?_))
    have hz := gaussianPDFReal_mul_gaussianPDFReal_eq_bridge (y := y) hθ hrt ht.2 (g z.1) z.2
    have hr := bridgeStep_pos (p := (g z.1, r)) (q := (y, b)) hθ (hrt.trans ht.2)
    simp only [Pi.mul_apply, Function.comp_apply, pathFrom_snoc, Matrix.pathWeight_snoc,
      Fin.snoc_last, hlast]
    have hw : 0 ≤ (bridgeStep θ).pathWeight (pathFrom (x, a) τ z.1) := by
      rw [Matrix.pathWeight_def]
      exact Finset.prod_nonneg fun _ _ ↦ bridgeStep_nonneg _ _ _
    rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hw (bridgeStep_nonneg _ _ _))
      (bridgeStep_nonneg _ _ _))]
    congr 1
    simp only [bridgeStep_apply] at hr ⊢
    rw [mul_assoc _ _ (gaussianPDFReal 0 (θ * (b - t)).toNNReal (y - z.2)), hz]
    ring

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
  simp only [prod_gaussianPDFReal_tupleSpacings]
  exact map_bridgePath_eval_eq_withDensity_pathWeight hθ hab x y hτ hmem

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
