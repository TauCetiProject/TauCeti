/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Comparison
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.MeasureTheory.Integral.MaximalFunction.Localization
import TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Spreading of the level sets of the gradient's maximal function in the interior

Let `u ∈ H¹(Ω)` be a weak solution of the divergence-form equation

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in an open set `Ω ⊆ ℝ^{n+1}`,

with measurable coefficients `a`, uniformly elliptic with constants `0 < λ ≤ Λ ≤ K λ`, and let

`f = M(‖1_Ω ∇u‖²)`, `g = M(‖1_Ω G‖²)`

be the centred maximal functions (`TauCeti.maximalFunction`) of the squared gradient and datum,
extended by zero outside `Ω`, and write `d = n + 1` for the dimension. This file proves that the
level sets of `f` spread at every interior ball where `a` has small mean oscillation
(`TauCeti.PDE.exists_forall_volume_lt_maximalFunction_inter_ball_lt`): there is `N > 1`, depending
only on `n` and `K`, such that for every `ε > 0` some `δ > 0`, depending only on `n`, `K` and `ε`,
has the following property. If `B(x, 4r) ⊆ Ω`, if some constant elliptic matrix `A` has mean
deviation `⨍_{B(x, 2r)} ‖a - A‖ ≤ δ λ` from `a`, and if some `y ∈ B(x, r)` has `f(y) ≤ t` and
`g(y) ≤ δ λ² t`, then

`|{f > N t} ∩ B(x, r)| < ε |B(x, r)|`.

Read contrapositively at the heights `t = Nᵏ`, this is the spreading hypothesis of the `Lᵖ` bound
`TauCeti.setLIntegral_rpow_le_of_forall_ball` at the balls whose fourfold enlargement lies in `Ω`:
a ball that `{f > N^{k+1}}` fills to a fraction at least `ε` lies inside
`{f > Nᵏ} ∪ {g > δ λ² Nᵏ}`. Together with its counterpart at the balls near the boundary, it turns
the covering lemma into `Lᵖ` bounds for `∇u`, `p > 2`, as in Caffarelli and Peral and in Byun and
Wang.

## The argument

* **Comparison.** On `B(x, 4r)` the solution is compared with a solution `w` of the frozen problem
  `-div(A ∇w) = 0` on `B(x, 2r)`
  (`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_setAverage_norm_gradient_sub_sq_le`). The bounds
  `f(y) ≤ t` and `g(y) ≤ δ λ² t` at the point `y` control the averages of `‖∇u‖²` and `‖G‖²` over
  `B(x, 4r)` by `2ᵈ t` and `2ᵈ δ λ² t`, so `⨍_{B(x, 2r)} ‖∇u - ∇w‖² ≤ η t` with `η → 0` as `δ → 0`,
  and `⨍_{B(x, 2r)} ‖∇w‖² ≤ (2 · 2ᵈ + 2) t`.
* **The frozen solution.** On the balls `B(z, ρ)`, `z ∈ B(x, r)`, `ρ < r`, the averages of `‖∇w‖²`
  are at most a constant, depending only on `n` and `K`, times its average over `B(x, 2r)`, by the
  decay estimate for constant coefficients
  (`TauCeti.PDE.setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero`). Splitting
  `∇u` into `∇u - ∇w` and `∇w` there, and using `f(y) ≤ t` for the balls of radius at least `r`
  (`TauCeti.maximalFunction_le_of_forall_setLIntegral_ball_le`), gives
  `f(z) ≤ 2 h(z) + (N - 2) t`, where `h` is the maximal function of `‖∇u - ∇w‖²` on `B(x, 2r)`.
* **The maximal inequality.** So `{f > N t} ∩ B(x, r) ⊆ {h > t}`, and the weak type `(1, 1)`
  inequality (`TauCeti.measure_lt_maximalFunction_indicator_ball_le`) bounds its measure by
  `4ᵈ η t |B(x, 2r)| / t = 8ᵈ η |B(x, r)|`, which is below `ε |B(x, r)|` for small `δ`.

## References

* L. A. Caffarelli, I. Peral, *On W^{1,p} estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, the proof of Theorem 1.5.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- For `γ > 0` the quantity `η = c (δ ^ γ + δ)` is at most `1` and `8ᵈ η` is below any given
`ε > 0` for some `δ > 0`, since `η → 0` as `δ → 0`. -/
private theorem exists_pos_mul_rpow_add_le_one_and_lt {γ c ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ c * (δ ^ γ + δ) ≤ 1 ∧ 8 ^ (n + 1) * (c * (δ ^ γ + δ)) < ε := by
  have h8 : (0 : ℝ) < 8 ^ (n + 1) := by positivity
  have h0 : Tendsto (fun δ : ℝ => c * (δ ^ γ + δ)) (𝓝 0) (𝓝 (c * ((0 : ℝ) ^ γ + 0))) :=
    (continuousAt_const.mul
      ((Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).add continuousAt_id)).tendsto
  rw [Real.zero_rpow hγ.ne', add_zero, mul_zero] at h0
  obtain ⟨δ, hδε, hδ⟩ := (((h0.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (lt_min one_pos (div_pos hε h8)))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨δ, hδ, hδε.le.trans (min_le_left _ _), ?_⟩
  have := hδε.trans_le (min_le_right _ _)
  rwa [lt_div_iff₀ h8, mul_comm] at this

/-- `‖∇u - ∇w‖²` is integrable on `B(x, 2r)` when `B(x, 2r) ⊆ Ω`, for `u ∈ H¹(Ω)` and
`w ∈ H¹(B(x, 2r))`. -/
private theorem integrableOn_norm_gradient_sub_sq {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : W1p volume Omega 2} {x : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    {w : W1p volume (⟨ball x (2 * r), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hball : ball x (2 * r) ⊆ Omega) :
    IntegrableOn (fun z => ‖W1p.gradient u z - W1p.gradient w z‖ ^ 2) (ball x (2 * r)) :=
  (((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball le_rfl)).sub
    (Lp.memLp (W1p.gradient w))).integrable_norm_pow two_ne_zero

/-- **The frozen solution on small balls.** Let `w ∈ H¹(B(x, 2r))` solve `-div(A ∇w) = 0` weakly
for a constant matrix `A` with `λ ‖ξ‖² ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²` and `Λ ≤ K λ`, and let
`⨍_{B(x, 2r)} ‖∇w‖² ≤ W t`. For `z ∈ B(x, r)` and `0 < ρ ≤ r`, the integral of `‖∇w‖²` over
`B(z, ρ)` is at most `4ᵈ K^(d/2) W t |B(z, ρ)|`. -/
private theorem setLIntegral_ball_enorm_gradient_sq_le {K lam Lam W : ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {x z : EuclideanSpace ℝ (Fin (n + 1))} {r ρ : ℝ}
    {t : ℝ≥0∞} (hlam : 0 < lam) (hK : Lam ≤ K * lam)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    {w : W1p volume (⟨ball x (2 * r), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hw : ∀ v : W1p0 volume
        (⟨ball x (2 * r), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0)
    (ht : t ≠ ∞) (hW : ⨍ y in ball x (2 * r), ‖W1p.gradient w y‖ ^ 2 ≤ W * t.toReal)
    (hz : z ∈ ball x r) (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∫⁻ y in ball z ρ, ‖W1p.gradient w y‖ₑ ^ (2 : ℝ) ≤ volume (ball z ρ) *
      ENNReal.ofReal (2 ^ (n + 1) * √K ^ (n + 1) * 2 ^ (n + 1) * W) * t := by
  have hr : 0 < r := hρ.trans_le hρr
  have hzr : ball z r ⊆ ball x (2 * r) := ball_subset_ball' (by linarith [mem_ball.1 hz])
  have hsub : ball z ρ ⊆ ball x (2 * r) := (ball_subset_ball hρr).trans hzr
  -- The averages of `‖∇w‖²` over `B(z, ρ)` are controlled by the decay estimate.
  have hwint : IntegrableOn (fun y => ‖W1p.gradient w y‖ ^ 2) (ball x (2 * r)) :=
    (Lp.memLp (W1p.gradient w)).integrable_norm_pow two_ne_zero
  have hdecay : ⨍ y in ball z ρ, ‖W1p.gradient w y‖ ^ 2 ≤
      2 ^ (n + 1) * √K ^ (n + 1) * 2 ^ (n + 1) * (W * t.toReal) := by
    have h1 := setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero hlam hA hA' hw
      (Omega := ⟨ball x (2 * r), isOpen_ball⟩) hzr hρ hρr
    have h2 := volume.setAverage_ball_le_div_pow_mul_setAverage_ball
      (.of_forall fun y => by positivity) hr.le hzr hwint
    rw [Fintype.card_fin] at h1
    rw [finrank_euclideanSpace_fin, show 2 * r / r = 2 by field_simp] at h2
    have hK' : √(Lam / lam) ≤ √K := Real.sqrt_le_sqrt ((div_le_iff₀ hlam).2 hK)
    calc _ ≤ 2 ^ (n + 1) * √(Lam / lam) ^ (n + 1) * ⨍ y in ball z r, ‖W1p.gradient w y‖ ^ 2 := h1
      _ ≤ 2 ^ (n + 1) * √K ^ (n + 1) * (2 ^ (n + 1) * (W * t.toReal)) := by
          gcongr
          · exact average_nonneg fun y => by positivity
          · exact h2.trans (by gcongr)
      _ = _ := by ring
  -- The integral is the measure of the ball times the average.
  rw [← measure_mul_setLAverage _ measure_ball_lt_top.ne,
    ← TauCeti.ofReal_setAverage_norm_rpow zero_le_two
      (by simpa only [Real.rpow_two] using hwint.mono_set hsub), mul_assoc]
  gcongr
  simp only [Real.rpow_two]
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (hdecay.trans_eq (by ring))

/-- **Small balls.** Let `u ∈ H¹(Ω)`, let `B(x, 2r) ⊆ Ω`, and let `w ∈ H¹(B(x, 2r))` solve
`-div(A ∇w) = 0` weakly for a constant matrix `A` with `λ ‖ξ‖² ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²`, `Λ ≤ K λ`, with
`⨍_{B(x, 2r)} ‖∇w‖² ≤ W t`. For `z ∈ B(x, r)` and `ρ < r`, the integral of `‖1_Ω ∇u‖²` over
`B(z, ρ)` is at most `|B(z, ρ)|` times `2 M h (z) + 2 · 4ᵈ K^(d/2) W t`, where `h` is
`‖∇u - ∇w‖²` on `B(x, 2r)` and `0` outside. -/
private theorem setLIntegral_ball_le_of_forall_energyFormH1_eq_zero {K lam Lam W : ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : W1p volume Omega 2} {x z : EuclideanSpace ℝ (Fin (n + 1))} {r ρ : ℝ} {t : ℝ≥0∞}
    (hlam : 0 < lam) (hK : Lam ≤ K * lam)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hball : ball x (2 * r) ⊆ Omega)
    {w : W1p volume (⟨ball x (2 * r), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hw : ∀ v : W1p0 volume
        (⟨ball x (2 * r), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0)
    (ht : t ≠ ∞) (hW : ⨍ y in ball x (2 * r), ‖W1p.gradient w y‖ ^ 2 ≤ W * t.toReal)
    (hz : z ∈ ball x r) (hρ : 0 < ρ) (hρr : ρ < r) :
    ∫⁻ y in ball z ρ, ‖(Omega : Set _).indicator
        (fun y => W1p.gradient u y) y‖ₑ ^ (2 : ℝ) ≤
      volume (ball z ρ) * (2 * maximalFunction volume ((ball x (2 * r)).indicator
          fun y => ‖W1p.gradient u y - W1p.gradient w y‖ₑ ^ (2 : ℝ)) z +
        ENNReal.ofReal (2 * (2 ^ (n + 1) * √K ^ (n + 1) * 2 ^ (n + 1) * W)) * t) := by
  have hsub : ball z ρ ⊆ ball x (2 * r) := ball_subset_ball' (by linarith [mem_ball.1 hz])
  set h := (ball x (2 * r)).indicator
    fun y => ‖W1p.gradient u y - W1p.gradient w y‖ₑ ^ (2 : ℝ) with hh
  have hmeas : Measurable h := (((Lp.stronglyMeasurable _).sub
    (Lp.stronglyMeasurable _)).eNorm.pow_const _).indicator measurableSet_ball
  -- Pointwise, `‖∇u‖² ≤ 2 ‖∇u - ∇w‖² + 2 ‖∇w‖²` on `B(z, ρ)`.
  have hpt : ∀ y ∈ ball z ρ, ‖(Omega : Set _).indicator
      (fun y => W1p.gradient u y) y‖ₑ ^ (2 : ℝ) ≤ 2 * h y + 2 * ‖W1p.gradient w y‖ₑ ^ (2 : ℝ) := by
    intro y hy
    rw [indicator_of_mem (hball (hsub hy)), hh, indicator_of_mem (hsub hy), ← mul_add]
    have htri : ‖W1p.gradient u y‖ₑ ≤
        ‖W1p.gradient u y - W1p.gradient w y‖ₑ + ‖W1p.gradient w y‖ₑ := by
      simpa using eNorm_add_le (W1p.gradient u y - W1p.gradient w y) (W1p.gradient w y)
    calc ‖W1p.gradient u y‖ₑ ^ (2 : ℝ)
        ≤ (‖W1p.gradient u y - W1p.gradient w y‖ₑ + ‖W1p.gradient w y‖ₑ) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow htri zero_le_two
      _ ≤ 2 ^ ((2 : ℝ) - 1) * (‖W1p.gradient u y - W1p.gradient w y‖ₑ ^ (2 : ℝ) +
          ‖W1p.gradient w y‖ₑ ^ (2 : ℝ)) := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ one_le_two
      _ = _ := by norm_num
  have hlw := setLIntegral_ball_enorm_gradient_sq_le hlam hK hA hA' hw ht hW hz hρ hρr.le
  calc ∫⁻ y in ball z ρ, ‖(Omega : Set _).indicator
        (fun y => W1p.gradient u y) y‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ y in ball z ρ, (2 * h y + 2 * ‖W1p.gradient w y‖ₑ ^ (2 : ℝ)) :=
        setLIntegral_mono' measurableSet_ball hpt
    _ = 2 * (∫⁻ y in ball z ρ, h y) + 2 * ∫⁻ y in ball z ρ, ‖W1p.gradient w y‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_add_left (hmeas.const_mul 2), lintegral_const_mul _ hmeas,
          lintegral_const_mul _ ((Lp.stronglyMeasurable _).eNorm.pow_const _)]
    _ ≤ 2 * (volume (ball z ρ) * maximalFunction volume h z) + 2 * (volume (ball z ρ) *
        ENNReal.ofReal (2 ^ (n + 1) * √K ^ (n + 1) * 2 ^ (n + 1) * W) * t) := by
        gcongr
        simpa only [eNorm_eq_self] using
          setLIntegral_ball_le_measure_mul_maximalFunction (f := h) measure_ball_lt_top.ne
    _ = _ := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

/-- The arithmetic of the comparison step: with `T ≤ δ`, `U ≤ 2ᵈ τ` and `G ≤ 2ᵈ δ λ² τ`, the
right side `C (T^γ U + G / λ²)` of the comparison estimate is at most `C⁺ 2ᵈ (δ^γ + δ) τ`. -/
private theorem mul_rpow_mul_add_div_sq_le {C T U Gv δ γ τ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hT0 : 0 ≤ T) (hT : T ≤ δ) (hU0 : 0 ≤ U) (hU : U ≤ 2 ^ (n + 1) * τ) (hGv0 : 0 ≤ Gv)
    (hGv : Gv ≤ 2 ^ (n + 1) * (δ * lam ^ 2 * τ)) :
    C * (T ^ γ * U + Gv / lam ^ 2) ≤ max C 0 * 2 ^ (n + 1) * (δ ^ γ + δ) * τ := by
  have hX : 0 ≤ T ^ γ * U + Gv / lam ^ 2 := by positivity
  have hTγ : T ^ γ ≤ δ ^ γ := Real.rpow_le_rpow hT0 hT hγ.le
  have hGl : Gv / lam ^ 2 ≤ 2 ^ (n + 1) * δ * τ :=
    (div_le_iff₀ (by positivity)).2 (hGv.trans_eq (by ring))
  calc C * (T ^ γ * U + Gv / lam ^ 2) ≤ max C 0 * (T ^ γ * U + Gv / lam ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hX
    _ ≤ max C 0 * (δ ^ γ * (2 ^ (n + 1) * τ) + 2 ^ (n + 1) * δ * τ) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul hTγ hU hU0 ((Real.rpow_nonneg hT0 γ).trans hTγ)) hGl) (le_max_right _ _)
    _ = max C 0 * 2 ^ (n + 1) * (δ ^ γ + δ) * τ := by ring

/-- **The comparison step.** Let `M(‖1_Ω ∇u‖²) ≤ t` and `M(‖1_Ω G‖²) ≤ δ λ² t` at a point
`y ∈ B(x, r)`, with `t` finite and `B(x, 4r) ⊆ Ω`, let the mean deviation of `a` from `A` on
`B(x, 2r)` be at most `δ λ`, and let `w` satisfy the comparison estimate with constants `γ`, `C`.
Then `⨍_{B(x, 2r)} ‖∇u - ∇w‖² ≤ η t` with `η = C⁺ 2ᵈ (δ^γ + δ)`, and if `η ≤ 1` then
`⨍_{B(x, 2r)} ‖∇w‖² ≤ (2 · 2ᵈ + 2) t`. -/
private theorem setAverage_norm_gradient_sub_sq_le_and_setAverage_norm_gradient_sq_le
    {C γ δ lam : ℝ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {u : W1p volume Omega 2} {x y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} {t : ℝ≥0∞}
    {w : W1p volume (⟨ball x (2 * r), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hγ : 0 < γ) (hlam : 0 < lam) (hη1 : max C 0 * 2 ^ (n + 1) * (δ ^ γ + δ) ≤ 1)
    (ht : t ≠ ∞) (hball : ball x (4 * r) ⊆ Omega) (hy : y ∈ ball x r)
    (hosc : ⨍ z in ball x (2 * r), ‖matrixBilinearForm (a z) - matrixBilinearForm A‖ ≤ δ * lam)
    (hMu : maximalFunction volume (fun z => ‖(Omega : Set _).indicator
      (fun z => W1p.gradient u z) z‖ₑ ^ (2 : ℝ)) y ≤ t)
    (hMG : maximalFunction volume (fun z => ‖(Omega : Set _).indicator
      G z‖ₑ ^ (2 : ℝ)) y ≤ ENNReal.ofReal (δ * lam ^ 2) * t)
    (hwu : ⨍ z in ball x (2 * r), ‖W1p.gradient u z - W1p.gradient w z‖ ^ 2 ≤
      C * (((⨍ z in ball x (2 * r), ‖matrixBilinearForm (a z) - matrixBilinearForm A‖) / lam) ^ γ *
        (⨍ z in ball x (4 * r), ‖W1p.gradient u z‖ ^ 2) +
          (⨍ z in ball x (4 * r), ‖G z‖ ^ 2) / lam ^ 2)) :
    ⨍ z in ball x (2 * r), ‖W1p.gradient u z - W1p.gradient w z‖ ^ 2 ≤
        max C 0 * 2 ^ (n + 1) * (δ ^ γ + δ) * t.toReal ∧
      ⨍ z in ball x (2 * r), ‖W1p.gradient w z‖ ^ 2 ≤ (2 * 2 ^ (n + 1) + 2) * t.toReal := by
  have hr : 0 < r := pos_of_mem_ball hy
  have hy4 : y ∈ ball x (4 * r) := ball_subset_ball (by linarith) hy
  have hball2 : ball x (2 * r) ⊆ Omega := (ball_subset_ball (by linarith)).trans hball
  have hδ : 0 ≤ δ :=
    (mul_nonneg_iff_of_pos_right hlam).1 ((average_nonneg fun z => by positivity).trans hosc)
  have hU4 := setAverage_norm_rpow_le_of_maximalFunction_le volume zero_le_two hball hy4 ht hMu
  have hG4 := setAverage_norm_rpow_le_of_maximalFunction_le volume zero_le_two hball hy4
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hMG
  have hU2 := setAverage_norm_rpow_le_of_maximalFunction_le volume zero_le_two hball2
    (ball_subset_ball (by linarith) hy) ht hMu
  simp only [Real.rpow_two, finrank_euclideanSpace_fin] at hU4 hG4 hU2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hG4
  have hdiff := hwu.trans (mul_rpow_mul_add_div_sq_le hγ hlam
    (div_nonneg (average_nonneg fun z => by positivity) hlam.le) ((div_le_iff₀ hlam).2 hosc)
    (average_nonneg fun z => by positivity) hU4 (average_nonneg fun z => by positivity) hG4)
  refine ⟨hdiff, ?_⟩
  -- `‖∇w‖² ≤ 2 (‖∇u‖² + ‖∇u - ∇w‖²)` pointwise.
  have hu2 := (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hball2 le_rfl)
  have h := setAverage_le_mul_add_of_ae_le (hu2.integrable_norm_pow two_ne_zero)
    (integrableOn_norm_gradient_sub_sq (w := w) hball2)
    (ae_of_all _ fun z => by positivity)
    (ae_of_all _ fun z => (pow_le_pow_left₀ (norm_nonneg _)
      (sub_sub_cancel (W1p.gradient u z) (W1p.gradient w z) ▸
        norm_sub_le (W1p.gradient u z) (W1p.gradient u z - W1p.gradient w z)) 2).trans
      add_sq_le) (k := 2)
  have hητ := mul_le_mul_of_nonneg_right hη1 (ENNReal.toReal_nonneg (a := t))
  linarith

/-- **Off the level set of the comparison error.** Let `y, z ∈ B(x, r)` with
`M(‖1_Ω ∇u‖²)(y) ≤ t`, `t` finite, let `B(x, 2r) ⊆ Ω`, and let `w ∈ H¹(B(x, 2r))` solve
`-div(A ∇w) = 0` weakly for a constant matrix `A`, uniformly elliptic on `B(x, 4r)` with constants
`0 < λ ≤ Λ ≤ K λ`, with `⨍_{B(x, 2r)} ‖∇w‖² ≤ W t`. If the maximal function of `‖∇u - ∇w‖²`
on `B(x, 2r)` is at most `t` at `z`, then `M(‖1_Ω ∇u‖²)(z) ≤ N t` for
`N = 2 + 4ᵈ + 2 · 4ᵈ K^(d/2) W`. -/
private theorem setOf_lt_maximalFunction_inter_ball_subset {K lam Lam W : ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : W1p volume Omega 2} {x y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} {t : ℝ≥0∞}
    {w : W1p volume (⟨ball x (2 * r), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hK : Lam ≤ K * lam) (hA : UniformlyEllipticOn (ball x (4 * r)) (fun _ => A) lam Lam)
    (hball : ball x (2 * r) ⊆ Omega)
    (hw : ∀ v : W1p0 volume
        (⟨ball x (2 * r), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => A) 0 0 w (v : W1p volume _ 2) = 0)
    (ht : t ≠ ∞) (hW0 : 0 ≤ W) (hW : ⨍ z in ball x (2 * r), ‖W1p.gradient w z‖ ^ 2 ≤ W * t.toReal)
    (hy : y ∈ ball x r)
    (hMu : maximalFunction volume (fun z => ‖(Omega : Set _).indicator
      (fun z => W1p.gradient u z) z‖ₑ ^ (2 : ℝ)) y ≤ t) :
    {z | ENNReal.ofReal (2 + 4 ^ (n + 1) + 2 * (2 ^ (n + 1) * √K ^ (n + 1) * 2 ^ (n + 1) * W)) * t <
        maximalFunction volume (fun z => ‖(Omega : Set _).indicator
          (fun z => W1p.gradient u z) z‖ₑ ^ (2 : ℝ)) z} ∩ ball x r ⊆
      {z | t < maximalFunction volume ((ball x (2 * r)).indicator
        fun z => ‖W1p.gradient u z - W1p.gradient w z‖ₑ ^ (2 : ℝ)) z} := by
  have hx4 : x ∈ ball x (4 * r) := mem_ball_self (by linarith [pos_of_mem_ball hy])
  have hAq' : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 :=
    fun ξ => (le_abs_self _).trans
      (abs_toQuadraticForm'_le_of_abs_dotProduct_mulVec_le (hA.upper_bound hx4) ξ)
  rintro z ⟨hzN, hz⟩
  by_contra hle
  simp only [mem_ofPred_eq, not_lt] at hle hzN
  have hMF := maximalFunction_le_of_forall_setLIntegral_ball_le volume hy hz hMu
    fun ρ hρ hρr => by
      simpa only [eNorm_eq_self] using setLIntegral_ball_le_of_forall_energyFormH1_eq_zero hA.pos
        hK (hA.lower_bound hx4) hAq' hball hw ht hW hz hρ hρr
  rw [finrank_euclideanSpace_fin] at hMF
  refine hzN.not_ge (hMF.trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add zero_le_two (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  calc _ ≤ 4 ^ (n + 1) * t +
        (2 * t + ENNReal.ofReal (2 * (2 ^ (n + 1) * √K ^ (n + 1) * 2 ^ (n + 1) * W)) * t) := by
        gcongr
    _ = _ := by ring

/-- **Spreading of the level sets of the gradient's maximal function, in the interior.** For a
bound `K` on the ellipticity ratio there is `N > 1`, depending only on `n` and `K`, such that for
every `ε > 0` some `δ > 0`, depending only on `n`, `K` and `ε`, has the following property. Let
`u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly on an open set `Ω ⊆ ℝ^{n+1}`, let
`B(x, 4r) ⊆ Ω`, let `a` be measurable and uniformly elliptic on `B(x, 4r)` with constants
`0 < λ ≤ Λ ≤ K λ`, and let a constant matrix `A`, uniformly elliptic there with the same constants,
have mean deviation `⨍_{B(x, 2r)} ‖a - A‖ ≤ δ λ` from `a`. Let `f = M(‖1_Ω ∇u‖²)` and
`g = M(‖1_Ω G‖²)` be the maximal functions. If some `y ∈ B(x, r)` has `f(y) ≤ t` and
`g(y) ≤ δ λ² t`, then

`|{f > N t} ∩ B(x, r)| < ε |B(x, r)|`.

Contrapositively, a ball `B(x, r)` that `{f > N t}` fills to a fraction at least `ε` lies inside
`{f > t} ∪ {g > δ λ² t}`. This is the spreading of the level sets of `f` that the covering lemma
`TauCeti.setLIntegral_rpow_le_of_forall_ball` turns into an `Lᵖ` bound for `f`, at the balls
whose fourfold enlargement lies in `Ω`. -/
theorem exists_forall_volume_lt_maximalFunction_inter_ball_lt (K : ℝ) :
    ∃ N : ℝ≥0∞, 1 < N ∧ N ≠ ∞ ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p volume Omega 2} {x y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} {t : ℝ≥0∞},
      UniformlyEllipticOn (ball x (4 * r)) a lam Lam → Lam ≤ K * lam →
      AEStronglyMeasurable a (volume.restrict (ball x (4 * r))) →
      UniformlyEllipticOn (ball x (4 * r)) (fun _ => A) lam Lam →
      ⨍ z in ball x (2 * r), ‖matrixBilinearForm (a z) - matrixBilinearForm A‖ ≤ δ * lam →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ z in Omega, ⟪G z, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z⟫_ℝ) →
      ball x (4 * r) ⊆ Omega → MemLp G 2 (volume.restrict (ball x (4 * r))) → y ∈ ball x r →
      maximalFunction volume (fun z => ‖(Omega : Set _).indicator
        (fun z => W1p.gradient u z) z‖ₑ ^ (2 : ℝ)) y ≤ t →
      maximalFunction volume (fun z => ‖(Omega : Set _).indicator
        G z‖ₑ ^ (2 : ℝ)) y ≤ ENNReal.ofReal (δ * lam ^ 2) * t →
      volume ({z | N * t < maximalFunction volume
          (fun z => ‖(Omega : Set _).indicator
            (fun z => W1p.gradient u z) z‖ₑ ^ (2 : ℝ)) z} ∩ ball x r) <
        ENNReal.ofReal ε * volume (ball x r) := by
  obtain ⟨γ, hγ, C, hcomp⟩ :=
    exists_forall_energyFormH1_eq_zero_setAverage_norm_gradient_sub_sq_le (n := n) K
  refine ⟨ENNReal.ofReal (2 + 4 ^ (n + 1) +
    2 * (2 ^ (n + 1) * √K ^ (n + 1) * 2 ^ (n + 1) * (2 * 2 ^ (n + 1) + 2))), ?_,
    ENNReal.ofReal_ne_top, fun ε hε => ?_⟩
  · rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have : (0 : ℝ) ≤ 2 * (2 ^ (n + 1) * √K ^ (n + 1) * 2 ^ (n + 1) * (2 * 2 ^ (n + 1) + 2)) := by
      positivity
    linarith [(by positivity : (0 : ℝ) < 4 ^ (n + 1))]
  -- The threshold `δ` makes `η = C⁺ 2ᵈ (δ^γ + δ)` at most `1` and `8ᵈ η` below `ε`.
  obtain ⟨δ, hδ, hη1, hηε⟩ :=
    exists_pos_mul_rpow_add_le_one_and_lt (n := n) (c := max C 0 * 2 ^ (n + 1)) hγ hε
  refine ⟨δ, hδ, ?_⟩
  intro Omega a A lam Lam G u x y r t ha hK ham hA hosc hu hball hG hy hMu hMG
  have hr : 0 < r := pos_of_mem_ball hy
  have hV0 : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr).ne'
  rcases eq_or_ne t ∞ with rfl | ht
  · -- At `t = ∞` the superlevel set is empty.
    rw [ENNReal.mul_top (by positivity)]
    simp only [not_top_lt, ofPred_false, empty_inter, measure_empty]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hε).ne' hV0
  have hball2 : ball x (2 * r) ⊆ Omega := (ball_subset_ball (by linarith)).trans hball
  -- The comparison with a solution `w` of the frozen problem on `B(x, 2r)`.
  have hcomp' := hcomp ha hK ham hA hu hball (c := 0) (by simpa using hG)
  rw [show 4 * r / 2 = 2 * r by ring] at hcomp'
  obtain ⟨w, hw0, hwu⟩ := hcomp'
  simp only [sub_zero] at hwu
  obtain ⟨hdiff, hW2⟩ := setAverage_norm_gradient_sub_sq_le_and_setAverage_norm_gradient_sq_le
    hγ ha.pos hη1 ht hball hy hosc hMu hMG hwu
  -- Where `M(‖1_Ω ∇u‖²) > N t`, the maximal function of the comparison error exceeds `t`, and
  -- the maximal inequality bounds the measure of that set.
  have hlev := measure_lt_maximalFunction_indicator_ball_le volume
    (g := fun z => W1p.gradient u z - W1p.gradient w z) zero_le_two ht
    (by simpa only [Real.rpow_two] using integrableOn_norm_gradient_sub_sq (u := u) (w := w) hball2)
    (by simpa only [Real.rpow_two] using hdiff)
  rw [finrank_euclideanSpace_fin] at hlev
  calc _ ≤ _ := measure_mono (setOf_lt_maximalFunction_inter_ball_subset hK hA hball2 hw0 ht
        (by positivity) hW2 hy hMu)
    _ ≤ ENNReal.ofReal (8 ^ (n + 1) * (max C 0 * 2 ^ (n + 1) * (δ ^ γ + δ))) *
          volume (ball x r) :=
        hlev
    _ < ENNReal.ofReal ε * volume (ball x r) :=
        ENNReal.mul_lt_mul_left hV0 measure_ball_lt_top.ne
          ((ENNReal.ofReal_lt_ofReal_iff hε).2 hηε)

end PDE

end TauCeti
