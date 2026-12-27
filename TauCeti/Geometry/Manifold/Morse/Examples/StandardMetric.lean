/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.NormalizedMetric
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.Morse.Bott.Chart.StableSubspace

/-!
# Standard metrics at the saddle of the plane

Near a critical point, the metrics used to glue Morse trajectories are the Euclidean metrics of
normalized Morse coordinates `f = f(p) - |v⁻|² + |v⁺|²`
(`TauCeti.MorseChart.IsNormalizedEuclidean`), whose negative gradient flow is
`(v⁻, v⁺) ↦ (e^{2t} v⁻, e^{-2t} v⁺)`, with rates `±2`. Wehrheim's half-quadratic convention
`f = f(p) + (1/2) Σᵢ wᵢ zᵢ²` instead has the linear flow `z ↦ (e^{-wᵢ T} zᵢ)ᵢ` of the Morse chart,
with rates `±1`, and the two are related by `T = 2t`. This file checks these conventions on the
saddle `f (x, y) = -x² + y²` of the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.

* **The standard metric is normalized.** In the Morse chart `z = √2 v`
  (`TauCeti.MorseChart.euclideanSaddle`) the saddle is `(1/2) (-z₀² + z₁²)`, its normalized
  coordinates are `v` itself, and the standard metric of the plane is Euclidean in them
  (`TauCeti.MorseChart.isNormalizedEuclidean_euclideanSaddle`). Its negative gradient is
  `(2x, -2y)` (`TauCeti.gradient_neg_sq_add_sq`), and its flow is the normalized linear flow
  (`TauCeti.maximalIntegralCurve_neg_mgradient_neg_sq_add_sq`), which at time `log 2 / 2` sends
  `(x, y)` to `(2x, y/2)` (`TauCeti.normalizedLinearFlow_one_log_two_div_two`).
* **The half-quadratic time.** The linear flow of the Morse chart reaches the same point
  `(2x, y/2)` at time `T = log 2` (`TauCeti.MorseChart.linearFlow_log_two_euclideanSaddle`), as
  `e^{-T} = 1/2 = e^{-2t}`.
* **The metric `2 (dx² + dy²)` is not normalized.** For the metric `2 (dx² + dy²)`
  (`TauCeti.twiceStandardMetric`), the half-quadratic metric of the chart `z = √2 v`, the
  negative gradient of the saddle is `(x, -y)`, with rates `±1`
  (`TauCeti.mgradient_neg_sq_add_sq_twiceStandardMetric`). So along the `y`-axis
  `‖grad f‖² = 2 y² < 4 |f|`, whereas every metric that is Euclidean in normalized coordinates
  satisfies `4 |f - f(p)| ≤ ‖grad f‖²`
  (`TauCeti.MorseChart.IsNormalizedEuclidean.four_mul_abs_sub_le_norm_mgradient_sq`). Hence no
  Morse chart at the origin makes this metric normalized Euclidean
  (`TauCeti.not_exists_isNormalizedEuclidean_neg_sq_add_sq_twiceStandardMetric`), although the
  critical point and its index are the same.

## References

* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and associative
  gluing*, Geom. Topol. Monogr. **18** (2012), [arXiv:1205.0713](https://arxiv.org/abs/1205.0713),
  Definition 1.1 and Theorem 2.6(iv) (the half-quadratic convention).
-/

public section

open Bundle Filter Set Topology TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti

/-! ### The standard metric -/

section Standard

/-- The saddle `-x² + y²` of the Euclidean plane has gradient `(-2x, 2y)` at `(x, y)`. -/
theorem hasGradientAt_neg_sq_add_sq (v : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ -v 0 ^ 2 + v 1 ^ 2)
      !₂[-(2 * v 0), 2 * v 1] v := by
  refine hasGradientAt_iff_hasFDerivAt.2 ?_
  have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := v)).pow 2
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := v)).pow 2
  refine (h0.neg.add h1).congr_fderiv ?_
  ext u
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- **The gradient of the saddle** `-x² + y²` of the Euclidean plane is `(-2x, 2y)`, so its
negative gradient is `(2x, -2y)`. -/
theorem gradient_neg_sq_add_sq (v : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun v : EuclideanSpace ℝ (Fin 2) ↦ -v 0 ^ 2 + v 1 ^ 2) v =
      !₂[-(2 * v 0), 2 * v 1] :=
  (hasGradientAt_neg_sq_add_sq v).gradient

/-- **The flow of the standard metric at the saddle is the normalized linear flow**: the
trajectory of `-grad (-x² + y²)` through `v` is `t ↦ (e^{2t} x, e^{-2t} y)`, with rates `±2`,
defined for all time. -/
theorem maximalIntegralCurve_neg_mgradient_neg_sq_add_sq (v : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) :
    maximalIntegralCurve
        (-mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (fun v : EuclideanSpace ℝ (Fin 2) ↦ -v 0 ^ 2 + v 1 ^ 2)) v t =
      normalizedLinearFlow 1 t v := by
  have hb : 0 < |t| + 1 := by positivity
  have hf : ContDiff ℝ 2 (fun v : EuclideanSpace ℝ (Fin 2) ↦ -v 0 ^ 2 + v 1 ^ 2) :=
    ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := 0)).pow 2).neg.add
      ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := 1)).pow 2)
  simpa using Manifold.eqOn_maximalIntegralCurve_neg_mgradient_of_hasDerivAt
    (fun _ _ ↦ hf.contDiffAt)
    (γ := fun t ↦ normalizedLinearFlow 1 t v) (a := -(|t| + 1)) (b := |t| + 1)
    ⟨neg_lt_zero.2 hb, hb⟩
    (fun s _ ↦ (hasDerivAt_normalizedLinearFlow 1 v s).congr_deriv (by
      rw [gradient_neg_sq_add_sq]
      ext i
      fin_cases i <;> simp))
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- At time `log 2 / 2` the normalized linear flow of index `1` sends `(x, y)` to `(2x, y/2)`. -/
theorem normalizedLinearFlow_one_log_two_div_two (v : EuclideanSpace ℝ (Fin 2)) :
    normalizedLinearFlow 1 (Real.log 2 / 2) v = !₂[2 * v 0, v 1 / 2] := by
  ext i
  fin_cases i <;> simp [Real.exp_neg, Real.exp_log two_pos, div_eq_inv_mul]

end Standard

/-! ### The Morse chart `z = √2 v` -/

namespace MorseChart

/-- The coordinates `z = √2 v` of the plane, indexed by `Fin (finrank ℝ E)`. -/
private noncomputable def euclideanSaddleCoord :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr finrank_euclideanSpace_fin))).trans
    (LinearEquiv.smulOfNeZero ℝ _ √2 (by positivity))

private theorem euclideanSaddleCoord_apply (v : EuclideanSpace ℝ (Fin 2))
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
    euclideanSaddleCoord v i = √2 * v (finCongr finrank_euclideanSpace_fin i) := by
  simp [euclideanSaddleCoord, LinearEquiv.funCongrLeft_apply]

/-- The weights `(-1, 1)` of the saddle. -/
private noncomputable def euclideanSaddleWeight
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) : ℝ :=
  if i.val = 0 then -1 else 1

/-- The Morse–Bott chart `z = √2 v` of the saddle. -/
private noncomputable def euclideanSaddleBott :
    MorseBottChart (EuclideanSpace ℝ (Fin 2))
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ -v 0 ^ 2 + v 1 ^ 2) 0 where
  toChart := OpenPartialHomeomorph.refl _
  mem_maximalAtlas := by
    simpa using IsManifold.chart_mem_maximalAtlas
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞) (0 : EuclideanSpace ℝ (Fin 2))
  mem_source := mem_univ _
  apply_self := rfl
  coord := euclideanSaddleCoord
  weight := euclideanSaddleWeight
  weight_eq_neg_one_or_eq_zero_or_eq_one i := by
    unfold euclideanSaddleWeight
    split_ifs <;> simp
  eq_quadratic y _ := by
    simp only [OpenPartialHomeomorph.refl_apply, id_eq, euclideanSaddleCoord_apply,
      euclideanSaddleWeight, PiLp.zero_apply]
    rw [← (finCongr finrank_euclideanSpace_fin).symm.sum_comp, Fin.sum_univ_two]
    simp [mul_pow, Real.sq_sqrt]
    ring

/-- **The Morse chart `z = √2 v` of the saddle** `-x² + y²` of the Euclidean plane at the origin:
its chart is the identity, its weights are `(-1, 1)` and its coordinates are `√2` times those of the
plane, so that `-x² + y² = (1/2) (-z₀² + z₁²)`. -/
noncomputable def euclideanSaddle :
    MorseChart (EuclideanSpace ℝ (Fin 2))
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ -v 0 ^ 2 + v 1 ^ 2) 0 where
  toMorseBottChart := euclideanSaddleBott
  weight_eq_neg_one_or_eq_one i := by
    unfold euclideanSaddleBott euclideanSaddleWeight
    dsimp only
    split_ifs <;> simp
  ncard_weight_neg := euclideanSaddleBott.manifoldMorseIndex_eq_ncard_weight_neg.symm

/-- The chart of `MorseChart.euclideanSaddle` is the identity of the plane. -/
@[simp]
theorem euclideanSaddle_toChart : euclideanSaddle.toChart = OpenPartialHomeomorph.refl _ :=
  (rfl)

/-- The coordinates of `MorseChart.euclideanSaddle` are `z = √2 v`. -/
@[simp]
theorem euclideanSaddle_coord_apply (v : EuclideanSpace ℝ (Fin 2))
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
    euclideanSaddle.coord v i = √2 * v (finCongr finrank_euclideanSpace_fin i) :=
  euclideanSaddleCoord_apply v i

/-- The weights of `MorseChart.euclideanSaddle` are `(-1, 1)`. -/
@[simp]
theorem euclideanSaddle_weight (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
    euclideanSaddle.weight i = if i.val = 0 then -1 else 1 :=
  (rfl)

/-- **The standard metric of the plane is Euclidean in the normalized coordinates** of the Morse
chart `z = √2 v` of the saddle, which are the coordinates `v` of the plane. -/
theorem isNormalizedEuclidean_euclideanSaddle : euclideanSaddle.IsNormalizedEuclidean := by
  -- The computation in the plane: `⟪a, b⟫ = (1/2) (√2 a ⬝ √2 b)`.
  have key (a b : EuclideanSpace ℝ (Fin 2)) : inner ℝ a b =
      inner ℝ (euclideanSaddle.normalizedCoord a) (euclideanSaddle.normalizedCoord b) := by
    rw [inner_normalizedCoord, dotProduct]
    simp only [euclideanSaddle_coord_apply]
    rw [← (finCongr finrank_euclideanSpace_fin).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination (-2⁻¹ * (a i * b i)) * Real.mul_self_sqrt zero_le_two
  rw [isNormalizedEuclidean_iff]
  intro y _ v w
  rw [euclideanSaddle_toChart, OpenPartialHomeomorph.refl_apply, mfderiv_id,
    Manifold.inner_tangentSpace_vectorSpace]
  -- The tangent vectors of the plane are its vectors, and its chart differential is the identity.
  exact key _ _

/-- **The half-quadratic time is `T = log 2`**: the linear flow `z ↦ (e^T z₀, e^{-T} z₁)` of the
Morse chart `z = √2 v` reaches at time `log 2` the point `(2x, y/2)`, which the normalized linear
flow reaches at time `log 2 / 2`. -/
theorem linearFlow_log_two_euclideanSaddle (v : EuclideanSpace ℝ (Fin 2)) :
    euclideanSaddle.coord.symm
        (euclideanSaddle.linearFlow (Real.log 2) (euclideanSaddle.coord v)) =
      !₂[2 * v 0, v 1 / 2] := by
  rw [LinearEquiv.symm_apply_eq]
  funext i
  rw [MorseBottChart.linearFlow_apply, euclideanSaddle_coord_apply, euclideanSaddle_coord_apply]
  rw [euclideanSaddle_weight]
  generalize hj : finCongr finrank_euclideanSpace_fin i = j
  have hi : i.val = j.val := by rw [← hj, finCongr_apply, Fin.val_cast]
  rw [hi]
  fin_cases j <;> simp [Real.exp_neg, Real.exp_log two_pos] <;> ring

end MorseChart

/-! ### The metric `2 (dx² + dy²)` -/

section Twice

open WithMetric

/-- The metric `2 (dx² + dy²)` on the Euclidean plane: the standard metric rescaled by the
constant `2`. It is the Euclidean metric of the coordinates `z = √2 v` of the Morse chart
`TauCeti.MorseChart.euclideanSaddle`, the metric of the half-quadratic convention. -/
noncomputable def twiceStandardMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ω (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  (riemannianMetricVectorSpace _).rescale (fun _ ↦ 2) contMDiff_const fun _ ↦ two_pos

/-- The inner products of `twiceStandardMetric` are twice the standard ones. -/
@[simp]
theorem twiceStandardMetric_inner (x : EuclideanSpace ℝ (Fin 2))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    twiceStandardMetric.inner x v w = 2 * inner ℝ v w := by
  rw [twiceStandardMetric, ContMDiffRiemannianMetric.rescale_inner,
    riemannianMetricVectorSpace_inner, Manifold.inner_tangentSpace_vectorSpace]

/-- The inner product of two tangent vectors of the plane carrying `2 (dx² + dy²)` is twice their
Euclidean inner product. -/
theorem inner_withMetric_twiceStandardMetric (y : WithMetric twiceStandardMetric)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) :
    inner ℝ v w = 2 * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ v w := by
  rw [inner_def, mfderiv_ofWithMetric_apply, mfderiv_ofWithMetric_apply]
  -- `v` and `w` are tangent vectors at `y`, while `twiceStandardMetric_inner` takes tangent
  -- vectors at `y.ofWithMetric`; both tangent spaces are the plane by definition, so `exact`
  -- accepts the lemma where `rw` cannot match it.
  exact twiceStandardMetric_inner y.ofWithMetric v w

/-- **For the metric `2 (dx² + dy²)` the saddle has rates `±1`**: the gradient of `-x² + y²` at
`(x, y)` is `(-x, y)`, half its Euclidean gradient, so its negative gradient is `(x, -y)`. -/
theorem mgradient_neg_sq_add_sq_twiceStandardMetric (y : WithMetric twiceStandardMetric) :
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun y : WithMetric twiceStandardMetric ↦ -y.ofWithMetric 0 ^ 2 + y.ofWithMetric 1 ^ 2)
        y =
      (!₂[-y.ofWithMetric 0, y.ofWithMetric 1] : EuclideanSpace ℝ (Fin 2)) := by
  have hf : (fun y : WithMetric twiceStandardMetric ↦ -y.ofWithMetric 0 ^ 2 + y.ofWithMetric 1 ^ 2)
      = (fun v : EuclideanSpace ℝ (Fin 2) ↦ -v 0 ^ 2 + v 1 ^ 2) ∘ ofWithMetric := rfl
  -- Taking the test vector `u` in the plane, and passing it explicitly to the lemmas about
  -- tangent vectors, lets plain `rw` use both the Euclidean and the tangent-space lemmas.
  refine (eq_mgradient_iff.2 fun (u : EuclideanSpace ℝ (Fin 2)) ↦ ?_).symm
  refine (inner_withMetric_twiceStandardMetric y _ u).trans ?_
  rw [hf, mvfderiv_comp_ofWithMetric_apply _ _ u, mfderiv_ofWithMetric_apply _ u,
    mvfderiv_eq_fderiv_apply _ _ u,
    (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_neg_sq_add_sq _)).fderiv,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_two]
  ring

/-- For the metric `2 (dx² + dy²)`, the gradient of `-x² + y²` at `(x, y)` has squared length
`2 (x² + y²)`. -/
theorem norm_mgradient_neg_sq_add_sq_twiceStandardMetric_sq (y : WithMetric twiceStandardMetric) :
    ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (fun y : WithMetric twiceStandardMetric ↦ -y.ofWithMetric 0 ^ 2 + y.ofWithMetric 1 ^ 2)
        y‖ ^ 2 =
      2 * (y.ofWithMetric 0 ^ 2 + y.ofWithMetric 1 ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_withMetric_twiceStandardMetric,
    mgradient_neg_sq_add_sq_twiceStandardMetric, PiLp.inner_apply]
  simp [Fin.sum_univ_two]

/-- **The metric `2 (dx² + dy²)` is not normalized at the saddle.** No Morse chart of `-x² + y²` at
the origin makes the metric `2 (dx² + dy²)` Euclidean in its normalized coordinates: along the
`y`-axis the gradient is too short, `‖grad f‖² = 2 y² < 4 |f|`, violating
`TauCeti.MorseChart.IsNormalizedEuclidean.four_mul_abs_sub_le_norm_mgradient_sq`. -/
theorem not_exists_isNormalizedEuclidean_neg_sq_add_sq_twiceStandardMetric :
    ¬∃ φ : MorseChart (EuclideanSpace ℝ (Fin 2))
        (fun y : WithMetric twiceStandardMetric ↦ -y.ofWithMetric 0 ^ 2 + y.ofWithMetric 1 ^ 2)
        (toWithMetric _ 0), φ.IsNormalizedEuclidean := by
  rintro ⟨φ, hφ⟩
  -- Points `(0, t)` of the `y`-axis with `t ≠ 0` lie in the source of the chart.
  have hp : Continuous fun t : ℝ ↦
      toWithMetric twiceStandardMetric (t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
    continuous_toWithMetric.comp (continuous_id.smul continuous_const)
  have hsrc : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      toWithMetric twiceStandardMetric (t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈
        φ.toChart.source := by
    refine nhdsWithin_le_nhds (hp.continuousAt.preimage_mem_nhds ?_)
    rw [zero_smul]
    exact φ.toChart.open_source.mem_nhds φ.mem_source
  obtain ⟨t, hts, ht⟩ := (hsrc.and self_mem_nhdsWithin).exists
  have h := hφ.four_mul_abs_sub_le_norm_mgradient_sq hts
  -- There `f = t²` while `‖grad f‖² = 2 t²`.
  rw [norm_mgradient_neg_sq_add_sq_twiceStandardMetric_sq] at h
  simp at h
  exact ht (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg t]))

end Twice

end TauCeti
