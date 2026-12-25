/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Seminorm.WeightedSup
public import TauCeti.Probability.StochasticApproximation.Noise

/-!
# Asynchronous stochastic approximation

Let `ι` be a finite set of coordinates and `F : (ι → ℝ) → (ι → ℝ)` a map. An **asynchronous
stochastic approximation** iteration moves each coordinate `i` of a random vector `x t` by its own
step `α t i` towards the `i`-th coordinate of `F`, evaluated at a vector of possibly outdated
coordinates, plus a noise `w t i`:

`x (t + 1) i = x t i + α t i * (F (fun j ↦ x (τ t i j) j) i - x t i + w t i)`,

where the delayed time `τ t i j ≤ t` is the time at which the coordinate `j` seen by the
coordinate `i` was computed. The predicate `TauCeti.IsAsyncSA` collects the standing hypotheses
of Tsitsiklis: adapted steps in `[0, 1]` whose sums diverge and whose squares are summable almost
surely, delays tending to infinity almost surely, and a martingale-difference noise whose
conditional variance grows at most quadratically with the past iterates.

The contraction hypothesis on `F` is stated in the **weighted max norm**
`TauCeti.weightedMaxNorm ξ x = max_i |x i| / |ξ i|`, the sup norm of `x / ξ`, for weights `ξ`
with no zero entry. For `ξ = 1` it is the sup norm, in which the Bellman operators of discounted
problems contract.

The main result, `TauCeti.ae_tendsto_asyncSA_of_ae_bddAbove`, says that if `F` contracts towards
a point `xstar` with a factor `β < 1` in a weighted max norm and the iterates are almost surely
bounded, then `x t → xstar` almost surely. Along almost every path, the noise series
`∑ α t i * w t i` converge by `TauCeti.exists_ae_tendsto_sum_range_mul`. A deterministic argument
with nested boxes then finishes: once `x t` lies in the box of weighted radius `D` around
`xstar` from some time on, the delayed vectors eventually lie in it too, every input
`F (fun j ↦ x (τ t i j) j) i` is eventually within `|ξ i| * β * D` of `xstar i`, and the averaging
of these inputs with the summable noise puts `x t` eventually in the box of radius `β * D + ε`.

## Main definitions

* `TauCeti.weightedMaxNorm`: the weighted max norm `max_i |x i| / |ξ i|`.
* `TauCeti.IsAsyncSA`: the hypotheses of asynchronous stochastic approximation.

## Main results

* `TauCeti.weightedMaxNorm_add_le`, `TauCeti.weightedMaxNorm_smul_right`: the weighted max norm
  is a seminorm.
* `TauCeti.weightedMaxNorm_le_iff`, `TauCeti.abs_apply_le_mul_weightedMaxNorm`: the weighted max
  norm bounds the coordinates.
* `TauCeti.weightedMaxNorm_le_mul_norm`, `TauCeti.norm_le_weightedMaxNorm_mul`: comparison with
  the sup norm.
* `TauCeti.weightedMaxNorm_eq_weightedSup`: for positive weights, the weighted max norm is the
  seminorm `Seminorm.weightedSup` of the coordinate projections.
* `TauCeti.ae_tendsto_asyncSA_of_ae_bddAbove`: almost-sure convergence of almost surely bounded
  asynchronous stochastic approximation under a weighted max norm contraction.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Mach. Learn. **16**
  (1994), 185–202, Theorem 3, where `∑ (α t i) ^ 2` is bounded by a constant.
* D. P. Bertsekas and J. N. Tsitsiklis, *Neuro-dynamic programming*, Athena Scientific, 1996,
  Proposition 4.4.
-/

public section

open Filter Finset Topology MeasureTheory

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### The weighted max norm -/

/-- The **weighted max norm** `max_i |x i| / |ξ i|` of `x : ι → ℝ` for the weights `ξ`: the sup
norm of the vector `x / ξ`. It is a norm when no weight is `0`; for `ξ = 1` it is the sup
norm. -/
noncomputable def weightedMaxNorm (ξ x : ι → ℝ) : ℝ :=
  ‖x / ξ‖

/-- The weighted max norm is the sup norm of `x / ξ`. -/
theorem weightedMaxNorm_def (ξ x : ι → ℝ) : weightedMaxNorm ξ x = ‖x / ξ‖ :=
  (rfl)

/-- The weighted max norm is nonnegative. -/
@[simp]
theorem weightedMaxNorm_nonneg (ξ x : ι → ℝ) : 0 ≤ weightedMaxNorm ξ x :=
  norm_nonneg _

/-- For `ξ = 1` the weighted max norm is the sup norm. -/
@[simp]
theorem weightedMaxNorm_one (x : ι → ℝ) : weightedMaxNorm 1 x = ‖x‖ := by
  rw [weightedMaxNorm_def, div_one]

/-- Scaling the weights by `c` divides the weighted max norm by `|c|`. -/
theorem weightedMaxNorm_smul_left (c : ℝ) (ξ x : ι → ℝ) :
    weightedMaxNorm (c • ξ) x = weightedMaxNorm ξ x / |c| := by
  have h : x / c • ξ = c⁻¹ • (x / ξ) := funext fun i ↦ by
    simp only [Pi.div_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [weightedMaxNorm_def, weightedMaxNorm_def, h, norm_smul, Real.norm_eq_abs, abs_inv,
    inv_mul_eq_div]

/-- The weighted max norm is homogeneous. -/
theorem weightedMaxNorm_smul_right (ξ : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    weightedMaxNorm ξ (c • x) = |c| * weightedMaxNorm ξ x := by
  rw [weightedMaxNorm_def, weightedMaxNorm_def, smul_div_assoc, norm_smul, Real.norm_eq_abs]

/-- The triangle inequality for the weighted max norm. -/
theorem weightedMaxNorm_add_le (ξ x y : ι → ℝ) :
    weightedMaxNorm ξ (x + y) ≤ weightedMaxNorm ξ x + weightedMaxNorm ξ y := by
  have h : (x + y) / ξ = x / ξ + y / ξ := funext fun i ↦ add_div (x i) (y i) (ξ i)
  rw [weightedMaxNorm_def, weightedMaxNorm_def, weightedMaxNorm_def, h]
  exact norm_add_le _ _

/-- For weights with no zero entry, `weightedMaxNorm ξ x ≤ D` with `0 ≤ D` exactly when
`|x i| ≤ |ξ i| * D` for every coordinate `i`. -/
theorem weightedMaxNorm_le_iff {ξ : ι → ℝ} (hξ : ∀ i, ξ i ≠ 0) {x : ι → ℝ} {D : ℝ}
    (hD : 0 ≤ D) : weightedMaxNorm ξ x ≤ D ↔ ∀ i, |x i| ≤ |ξ i| * D := by
  rw [weightedMaxNorm_def, pi_norm_le_iff_of_nonneg hD]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.div_apply, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 (hξ i)), mul_comm]

/-- A coordinate is bounded by its weight times the weighted max norm. -/
theorem abs_apply_le_mul_weightedMaxNorm {ξ : ι → ℝ} {i : ι} (hξ : ξ i ≠ 0) (x : ι → ℝ) :
    |x i| ≤ |ξ i| * weightedMaxNorm ξ x := by
  have h := norm_le_pi_norm (x / ξ) i
  rw [Pi.div_apply, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 hξ)] at h
  rw [weightedMaxNorm_def, mul_comm]
  exact h

/-- The weighted max norm of the weights themselves is `1`. -/
theorem weightedMaxNorm_self [Nonempty ι] {ξ : ι → ℝ} (hξ : ∀ i, ξ i ≠ 0) :
    weightedMaxNorm ξ ξ = 1 := by
  have h : ξ / ξ = 1 := funext fun i ↦ div_self (hξ i)
  rw [weightedMaxNorm_def, h, norm_one]

/-- The weighted max norm is at most the sup norm times the sup norm of the inverse weights. -/
theorem weightedMaxNorm_le_mul_norm (ξ x : ι → ℝ) : weightedMaxNorm ξ x ≤ ‖x‖ * ‖ξ⁻¹‖ := by
  rw [weightedMaxNorm_def, div_eq_mul_inv]
  exact norm_mul_le _ _

/-- For weights with no zero entry, the sup norm is at most the weighted max norm times the sup
norm of the weights. -/
theorem norm_le_weightedMaxNorm_mul {ξ : ι → ℝ} (hξ : ∀ i, ξ i ≠ 0) (x : ι → ℝ) :
    ‖x‖ ≤ weightedMaxNorm ξ x * ‖ξ‖ := by
  have h : x = x / ξ * ξ := funext fun i ↦ (div_mul_cancel₀ (x i) (hξ i)).symm
  conv_lhs => rw [h]
  exact norm_mul_le _ _

/-- For positive weights, the weighted max norm is the seminorm `Seminorm.weightedSup` of the
coordinate projections: the best constant `C ≥ 0` in the estimates `|x i| ≤ C * ξ i`. -/
theorem weightedMaxNorm_eq_weightedSup {ξ : ι → ℝ} (hξ : ∀ i, 0 < ξ i) (x : ι → ℝ) :
    weightedMaxNorm ξ x = Seminorm.weightedSup (fun i ↦ LinearMap.proj (R := ℝ) i) ξ hξ x := by
  have hle (y : ι → ℝ) (i : ι) : ‖LinearMap.proj (R := ℝ) i y‖ ≤ weightedMaxNorm ξ y * ξ i := by
    rw [LinearMap.proj_apply, Real.norm_eq_abs, mul_comm, ← abs_of_pos (hξ i)]
    exact abs_apply_le_mul_weightedMaxNorm (hξ i).ne' y
  refine le_antisymm ((weightedMaxNorm_le_iff (fun i ↦ (hξ i).ne') (apply_nonneg _ _)).2
    fun i ↦ ?_) (Seminorm.weightedSup_le _ _ _ (weightedMaxNorm_nonneg _ _) (hle x))
  have h := Seminorm.norm_le_weightedSup _ ξ hξ (fun y ↦ ⟨_, hle y⟩) x i
  rwa [LinearMap.proj_apply, Real.norm_eq_abs, mul_comm, ← abs_of_pos (hξ i)] at h

/-! ### The hypotheses of asynchronous stochastic approximation -/

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- The hypotheses of an **asynchronous stochastic approximation** iteration of the map `F` on a
filtered measure space, for the iterates `x`, the steps `α`, the noise `w`, the delays `τ`
and the constants `A`, `B` of the variance bound: the iterates and the steps are adapted, the
steps lie in `[0, 1]` and almost surely have divergent sums and summable squares in every
coordinate, the delays `τ t i j ≤ t` tend to infinity almost surely, the noise `w t` is an
`ℱ (t + 1)`-measurable square-integrable martingale difference whose conditional second moments
are at most `A + B * max_{s ≤ t} ‖x s‖ ^ 2`, and the iterates follow the update
`x (t + 1) i = x t i + α t i * (F (fun j ↦ x (τ t i j) j) i - x t i + w t i)`. -/
structure IsAsyncSA (P : Measure Ω) (ℱ : Filtration ℕ m₀) (F : (ι → ℝ) → ι → ℝ)
    (x α w : ℕ → Ω → ι → ℝ) (τ : ℕ → Ω → ι → ι → ℕ) (A B : ℝ) : Prop where
  /-- The iterates are adapted. -/
  adapted_x : Adapted ℱ x
  /-- The steps are adapted. -/
  adapted_step : Adapted ℱ α
  /-- The steps lie in `[0, 1]`. -/
  step_mem : ∀ t ω i, α t ω i ∈ Set.Icc (0 : ℝ) 1
  /-- The steps of every coordinate almost surely have a divergent sum. -/
  step_not_summable : ∀ i, ∀ᵐ ω ∂P, ¬Summable fun t ↦ α t ω i
  /-- The squared steps of every coordinate are almost surely summable. -/
  step_sq_summable : ∀ i, ∀ᵐ ω ∂P, Summable fun t ↦ α t ω i ^ 2
  /-- The delayed times are at most the current time. -/
  delay_le : ∀ t ω i j, τ t ω i j ≤ t
  /-- The delayed times almost surely tend to infinity. -/
  delay_tendsto : ∀ i j, ∀ᵐ ω ∂P, Tendsto (fun t ↦ τ t ω i j) atTop atTop
  /-- The noise at time `t` is `ℱ (t + 1)`-measurable. -/
  measurable_noise : ∀ t, Measurable[ℱ (t + 1)] (w t)
  /-- Every coordinate of the noise is square-integrable. -/
  memLp_noise : ∀ t i, MemLp (fun ω ↦ w t ω i) 2 P
  /-- The noise has conditional mean `0`. -/
  condExp_noise : ∀ t i, P[fun ω ↦ w t ω i | ℱ t] =ᵐ[P] 0
  /-- The conditional second moment of the noise grows at most quadratically with the past
  iterates. -/
  condExp_noise_sq : ∀ t i, P[fun ω ↦ w t ω i ^ 2 | ℱ t] ≤ᵐ[P]
    fun ω ↦ A + B * (range (t + 1)).sup' nonempty_range_add_one (fun s ↦ ‖x s ω‖) ^ 2
  /-- The update of every coordinate from the delayed coordinates. -/
  update : ∀ t ω i,
    x (t + 1) ω i = x t ω i + α t ω i * (F (fun j ↦ x (τ t ω i j) ω j) i - x t ω i + w t ω i)

/-! ### Convergence along a path -/

section Path

variable {ξ : ι → ℝ} {F : (ι → ℝ) → ι → ℝ} {β : ℝ} {xstar : ι → ℝ}
  {x α w : ℕ → ι → ℝ} {τ : ℕ → ι → ι → ℕ}

/-- **The box step.** Along a path of the asynchronous iteration of a map contracting towards
`xstar`, with convergent noise series and delays tending to infinity: if eventually
`weightedMaxNorm ξ (x t - xstar) ≤ D`, then for every `ε > 0` eventually
`weightedMaxNorm ξ (x t - xstar) ≤ β * D + ε`. -/
private lemma eventually_weightedMaxNorm_sub_le (hξ : ∀ i, ξ i ≠ 0) (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm ξ (F y - xstar) ≤ β * weightedMaxNorm ξ (y - xstar))
    (hα0 : ∀ t i, 0 ≤ α t i) (hα1 : ∀ t i, α t i ≤ 1) (hα : ∀ i, ¬Summable fun t ↦ α t i)
    (hτ : ∀ i j, Tendsto (fun t ↦ τ t i j) atTop atTop)
    (hw : ∀ i, ∃ L, Tendsto (fun t ↦ ∑ s ∈ range t, α s i * w s i) atTop (𝓝 L))
    (hx : ∀ t i, x (t + 1) i = x t i + α t i * (F (fun j ↦ x (τ t i j) j) i - x t i + w t i))
    {D : ℝ} (hD : ∀ᶠ t in atTop, weightedMaxNorm ξ (x t - xstar) ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, weightedMaxNorm ξ (x t - xstar) ≤ β * D + ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hD
  have hD0 : 0 ≤ D := (weightedMaxNorm_nonneg _ _).trans (hT T le_rfl)
  -- Once all delayed times are at least `T`, every input of the update is within
  -- `|ξ i| * (β * D)` of `xstar i`.
  have hdelay : ∀ᶠ t in atTop, ∀ i j, T ≤ τ t i j :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hτ i j).eventually_ge_atTop T
  have hg (i : ι) : ∀ᶠ t in atTop,
      |F (fun j ↦ x (τ t i j) j) i - xstar i| ≤ |ξ i| * (β * D) := by
    filter_upwards [hdelay] with t ht
    have hy : weightedMaxNorm ξ ((fun j ↦ x (τ t i j) j) - xstar) ≤ D :=
      (weightedMaxNorm_le_iff hξ hD0).2 fun j ↦
        (abs_apply_le_mul_weightedMaxNorm (hξ j) (x (τ t i j) - xstar)).trans
          (mul_le_mul_of_nonneg_left (hT _ (ht i j)) (abs_nonneg _))
    exact (abs_apply_le_mul_weightedMaxNorm (hξ i) (F _ - xstar)).trans
      (mul_le_mul_of_nonneg_left ((hF _).trans (mul_le_mul_of_nonneg_left hy hβ))
        (abs_nonneg _))
  -- Each coordinate averages these inputs with a summable noise.
  have hcoord (i : ι) : ∀ᶠ t in atTop, |x t i - xstar i| ≤ |ξ i| * (β * D + ε) := by
    obtain ⟨L, hL⟩ := hw i
    rw [mul_add]
    simpa only [Real.norm_eq_abs] using eventually_norm_le_add_of_tendsto_sum_range_smul
      (z := fun t ↦ x t i - xstar i) (g := fun t ↦ F (fun j ↦ x (τ t i j) j) i - xstar i)
      (mul_pos (abs_pos.2 (hξ i)) hε) (.of_forall fun t ↦ hα0 t i) (.of_forall fun t ↦ hα1 t i)
      (hα i) (by simpa only [Real.norm_eq_abs] using hg i) (by simpa only [smul_eq_mul] using hL)
      fun t ↦ by simp only [smul_eq_mul]; rw [hx]; ring
  filter_upwards [eventually_all.2 hcoord] with t ht
  exact (weightedMaxNorm_le_iff hξ (by positivity)).2 ht

/-- Along a bounded path of the asynchronous iteration of a map contracting towards `xstar`
with a factor `0 ≤ β < 1`, with convergent noise series and delays tending to infinity, the
iterates converge to `xstar`. -/
private lemma tendsto_of_update (hξ : ∀ i, ξ i ≠ 0) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm ξ (F y - xstar) ≤ β * weightedMaxNorm ξ (y - xstar))
    (hα0 : ∀ t i, 0 ≤ α t i) (hα1 : ∀ t i, α t i ≤ 1) (hα : ∀ i, ¬Summable fun t ↦ α t i)
    (hτ : ∀ i j, Tendsto (fun t ↦ τ t i j) atTop atTop)
    (hw : ∀ i, ∃ L, Tendsto (fun t ↦ ∑ s ∈ range t, α s i * w s i) atTop (𝓝 L))
    (hx : ∀ t i, x (t + 1) i = x t i + α t i * (F (fun j ↦ x (τ t i j) j) i - x t i + w t i))
    (hbdd : BddAbove (Set.range fun t ↦ ‖x t‖)) :
    Tendsto x atTop (𝓝 xstar) := by
  obtain ⟨K, hK⟩ := hbdd
  set D₀ := (K + ‖xstar‖) * ‖ξ⁻¹‖
  have hD₀ (t : ℕ) : weightedMaxNorm ξ (x t - xstar) ≤ D₀ :=
    (weightedMaxNorm_le_mul_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add_left (hK ⟨t, rfl⟩) _)) (norm_nonneg _))
  have hβ' : 0 < 1 - β := sub_pos.2 hβ1
  -- Iterating the box step `k` times shrinks the radius to `β ^ k * D₀ + ε / (1 - β)`.
  have hiter (ε : ℝ) (hε : 0 < ε) (k : ℕ) : ∀ᶠ t in atTop,
      weightedMaxNorm ξ (x t - xstar) ≤ β ^ k * D₀ + ε / (1 - β) := by
    induction k with
    | zero =>
      exact .of_forall fun t ↦ by
        rw [pow_zero, one_mul]
        exact (hD₀ t).trans (le_add_of_nonneg_right (div_nonneg hε.le hβ'.le))
    | succ k ih =>
      refine (eventually_weightedMaxNorm_sub_le hξ hβ0 hF hα0 hα1 hα hτ hw hx ih hε).mono
        fun t ht ↦ ht.trans_eq ?_
      field_simp
      ring
  have hlim : Tendsto (fun t ↦ weightedMaxNorm ξ (x t - xstar)) atTop (𝓝 0) := by
    refine tendsto_order.2
      ⟨fun a ha ↦ .of_forall fun t ↦ ha.trans_le (weightedMaxNorm_nonneg _ _), fun η hη ↦ ?_⟩
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const D₀
    rw [zero_mul] at hpow
    obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds (half_pos hη))).exists
    filter_upwards [hiter (η * (1 - β) / 2) (by positivity) k] with t ht
    have hdiv : η * (1 - β) / 2 / (1 - β) = η / 2 := by field_simp
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ norm_le_weightedMaxNorm_mul hξ _) ?_
  simpa using hlim.mul_const ‖ξ‖

end Path

/-! ### Almost-sure convergence -/

variable {P : Measure Ω} {ℱ : Filtration ℕ m₀}

/-- **Convergence of bounded asynchronous stochastic approximation.** Let `F` contract towards
`xstar` with a factor `β < 1` in the weighted max norm of weights `ξ` with no zero entry:
`weightedMaxNorm ξ (F y - xstar) ≤ β * weightedMaxNorm ξ (y - xstar)` for every `y`. If the
iterates of an asynchronous stochastic approximation of `F` are almost surely bounded, then they
converge to `xstar` almost surely. -/
theorem ae_tendsto_asyncSA_of_ae_bddAbove [IsFiniteMeasure P] {ξ : ι → ℝ} (hξ : ∀ i, ξ i ≠ 0)
    {F : (ι → ℝ) → ι → ℝ} {β : ℝ} (hβ : β < 1) {xstar : ι → ℝ}
    (hF : ∀ y, weightedMaxNorm ξ (F y - xstar) ≤ β * weightedMaxNorm ξ (y - xstar))
    {x α w : ℕ → Ω → ι → ℝ} {τ : ℕ → Ω → ι → ι → ℕ} {A B : ℝ}
    (h : IsAsyncSA P ℱ F x α w τ A B)
    (hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ ‖x t ω‖)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ x t ω) atTop (𝓝 xstar) := by
  -- On bounded paths the variance bounds are bounded in time, so the noise series of every
  -- coordinate converges almost surely.
  have hnoise (i : ι) : ∀ᵐ ω ∂P,
      ∃ L, Tendsto (fun t ↦ ∑ s ∈ range t, α s ω i * w s ω i) atTop (𝓝 L) := by
    refine exists_ae_tendsto_sum_range_mul (ℱ := ℱ)
      (B := fun t ω ↦ A + B * (range (t + 1)).sup' nonempty_range_add_one (fun s ↦ ‖x s ω‖) ^ 2)
      (fun t ↦ (measurable_pi_apply i).comp (h.adapted_step t))
      (fun t ↦ (measurable_pi_apply i).comp (h.measurable_noise t))
      (fun t ↦ h.memLp_noise t i) (fun t ↦ h.condExp_noise t i) (fun t ↦ h.condExp_noise_sq t i)
      ?_ (h.step_sq_summable i)
    filter_upwards [hbdd] with ω ⟨K, hK⟩
    refine ⟨A + |B| * K ^ 2, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hs0 : 0 ≤ (range (t + 1)).sup' nonempty_range_add_one (fun s ↦ ‖x s ω‖) :=
      (norm_nonneg _).trans (le_sup' (fun s ↦ ‖x s ω‖) (self_mem_range_succ t))
    have hsK : (range (t + 1)).sup' nonempty_range_add_one (fun s ↦ ‖x s ω‖) ≤ K :=
      sup'_le _ _ fun s _ ↦ hK ⟨s, rfl⟩
    have hB : B * (range (t + 1)).sup' nonempty_range_add_one (fun s ↦ ‖x s ω‖) ^ 2 ≤
        |B| * K ^ 2 := (mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hsK 2) (abs_nonneg B))
    dsimp only
    linarith
  -- A contraction factor `β < 0` can be replaced by `0`.
  have hF' (y : ι → ℝ) :
      weightedMaxNorm ξ (F y - xstar) ≤ max β 0 * weightedMaxNorm ξ (y - xstar) :=
    (hF y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (weightedMaxNorm_nonneg _ _))
  filter_upwards [hbdd, ae_all_iff.2 hnoise, ae_all_iff.2 h.step_not_summable,
    ae_all_iff.2 fun i ↦ ae_all_iff.2 (h.delay_tendsto i)] with ω hω hωw hωα hωτ
  exact tendsto_of_update hξ (le_max_right _ _) (max_lt hβ zero_lt_one) hF'
    (fun t i ↦ (h.step_mem t ω i).1) (fun t i ↦ (h.step_mem t ω i).2) hωα hωτ hωw
    (fun t i ↦ h.update t ω i) hω

end TauCeti
