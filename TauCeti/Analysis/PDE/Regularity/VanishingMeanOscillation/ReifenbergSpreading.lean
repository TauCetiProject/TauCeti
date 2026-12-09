/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ReifenbergFlat
public import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Comparison
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.FlatComparison
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.FlatSpreading
import TauCeti.Analysis.PDE.Regularity.VanishingMeanOscillation.Spreading
import TauCeti.MeasureTheory.Integral.MaximalFunction.Localization

/-!
# Spreading of the level sets of the gradient's maximal function on a Reifenberg-flat domain

Let `u ∈ H¹₀(Ω)` be a weak solution of the divergence-form Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `Ω ⊆ ℝ^{n+1}`, `u = 0` on `∂Ω`,

with measurable coefficients `a`, uniformly elliptic on `Ω` with constants `0 < λ ≤ Λ`, and let

`f = M(‖1_Ω ∇u‖²)`, `g = M(‖1_Ω G‖²)`

be the centred maximal functions (`TauCeti.maximalFunction`) of the squared gradient and datum,
extended by zero outside `Ω`. In dimension `d = n + 1`, this file proves that the level sets of `f`
spread at every ball of a Reifenberg-flat domain on which `a` has small mean oscillation.

* **Near a flat piece of the boundary**
  (`TauCeti.PDE.exists_volume_lt_maximalFunction_inter_ball_lt_of_ball_inter_subset`). Suppose
  that inside `B(x₀, R)` the set `Ω` is trapped between the hyperplanes at distance `δ R` from
  `x₀`, that `⨍_{B(x₀, R/2)} 1_Ω ‖a - A‖ ≤ δ λ` for a constant elliptic matrix `A`, and that `Ω`
  has exterior measure density `κ > 0` up to the scale `R`. If `dist x x₀ + r ≤ R / 16` and some
  `y ∈ B(x, r)` has `f(y) ≤ t` and `g(y) ≤ δ λ² t`, then `|{f > N t} ∩ B(x, r)| < ε |B(x₀, R)|`.
  Here `N > 1` depends only on `n`, `λ`, `Λ` and `κ`, and `δ > 0` only on these and `ε`.
* **At every ball of a Reifenberg-flat domain**
  (`TauCeti.PDE.exists_volume_lt_maximalFunction_inter_ball_lt_of_isReifenbergFlat`). Let `Ω` be
  `(δ, R₀)`-Reifenberg flat (`Set.IsReifenbergFlat`) and let `a` have mean oscillation at most `δ λ`
  relative to `Ω` on every ball of radius at most `R₀`: `⨍_{B} 1_Ω ‖a - A_B‖ ≤ δ λ` for a constant
  elliptic matrix `A_B`. If `x ∈ Ω`, `80 r ≤ R₀`, and some `y ∈ B(x, r)` has `f(y) ≤ t` and
  `g(y) ≤ δ λ² t`, then `|{f > N t} ∩ B(x, r)| < ε |B(x, r)|`.

Read contrapositively at the heights `t = Nᵏ`, the second statement gives the spreading hypothesis
of the `Lᵖ` bound `TauCeti.setLIntegral_rpow_le_of_forall_ball`, with `S = Ω`, `g / (δ λ²)` in place
of `g`, and every scale up to `R₀ / 80`: a ball centred in `Ω` that `{f > N^{k+1}}` fills to a
fraction at least `ε` lies inside `{f > Nᵏ} ∪ {g > δ λ² Nᵏ}`. In the method of Byun and Wang this
spreading, together with the measure density of `Ω` at its points, is what the covering lemma turns
into the global `Lᵖ` bound for `∇u`, `p > 2`, on Reifenberg-flat domains.

## The argument

* **Near the boundary.** The comparison with a flat problem (in the `TauCeti.PDE` namespace,
  `exists_ae_eq_zero_forall_energyFormH1_eq_zero_setAverage_norm_indicator_gradient_sub_sq_le`)
  gives `v`, vanishing below a hyperplane and solving `-div(A ∇v) = 0` above it in `B(x₀, R/4)`,
  with `⨍_{B(x₀, R/4)} ‖1_Ω ∇u - ∇v‖²` bounded by `C (2 δ^γ + δ) 2ᵈ t`: the bounds `f(y) ≤ t` and
  `g(y) ≤ δ λ² t` control the averages of `‖1_Ω ∇u‖²` and `‖1_Ω G‖²` over `B(x₀, R)`
  (`TauCeti.setAverage_norm_rpow_le_of_maximalFunction_le`). For small `δ` the spreading near a
  flat-boundary solution
  (`TauCeti.PDE.exists_volume_lt_maximalFunction_inter_ball_le_of_forall_energyFormH1_inf_eq_zero`)
  then bounds `|{f > N t} ∩ B(x, r)|` by `8ᵈ η |B(x₀, R/8)| = η |B(x₀, R)|` with `η < ε`.
* **The dichotomy.** If `B(x, 4r) ⊆ Ω`, the interior spreading
  (`TauCeti.PDE.exists_forall_volume_lt_maximalFunction_inter_ball_lt`) applies. Otherwise the
  nearest frontier point `x₀` of `Ω` (`exists_mem_frontier_infDist_compl_eq_dist`) has
  `dist x x₀ < 4 r`, and Reifenberg flatness at `x₀` and the scale `R = 80 r` traps `Ω` between two
  hyperplanes. For `δ ≤ 1/2` a Reifenberg-flat domain has exterior density at least `8⁻ᵈ`
  (`Set.IsReifenbergFlat.mul_measureReal_ball_le_measureReal_ball_diff_of_notMem`), so the boundary
  case applies with `ε 80⁻ᵈ` in place of `ε`, and `|B(x₀, 80 r)| = 80ᵈ |B(x, r)|`.

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, the proof of Theorem 1.5.
* L. A. Caffarelli, I. Peral, *On W^{1,p} estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- For `γ > 0`, the quantity `c (2 δ^γ + δ)` is at most `1` and below any given `ε > 0` for some
`0 < δ ≤ 1/2`, since it tends to `0` with `δ`. -/
private theorem exists_pos_le_half_mul_two_mul_rpow_add_lt {γ c ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ c * (2 * δ ^ γ + δ) ≤ 1 ∧ c * (2 * δ ^ γ + δ) < ε := by
  have h0 : Tendsto (fun δ : ℝ => c * (2 * δ ^ γ + δ)) (𝓝 0)
      (𝓝 (c * (2 * (0 : ℝ) ^ γ + 0))) :=
    (continuousAt_const.mul (continuousAt_const.mul
      (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)) |>.add continuousAt_id)).tendsto
  rw [Real.zero_rpow hγ.ne', mul_zero, add_zero, mul_zero] at h0
  obtain ⟨δ, hδε, hδ⟩ := (((h0.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (lt_min one_pos hε))).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact ⟨δ, hδ.1, hδ.2.le, hδε.le.trans (min_le_left _ _), hδε.trans_le (min_le_right _ _)⟩

/-- **The comparison error near the boundary.** Let `y ∈ B(x₀, R)` with `M(‖1_Ω ∇u‖²)(y) ≤ t` and
`M(‖1_Ω G‖²)(y) ≤ δ λ² t`, `t` finite, let `⨍_{B(x₀, R/2)} 1_Ω ‖a - A‖ ≤ δ λ`, and let `v` satisfy
the estimate of the comparison with a flat problem with constants `γ > 0` and `C`. Then
`⨍_{B(x₀, R/4)} ‖1_Ω ∇u - ∇v‖² ≤ C⁺ 2ᵈ (2 δ^γ + δ) t` in dimension `d = n + 1`. -/
private theorem setAverage_norm_indicator_gradient_sub_sq_le_of_maximalFunction_le
    {C γ δ lam R : ℝ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {u : W1p volume Omega 2} {x₀ y : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ≥0∞}
    {v : W1p volume (⟨ball x₀ (R / 4), isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hγ : 0 < γ) (hlam : 0 < lam) (ht : t ≠ ∞) (hyR : y ∈ ball x₀ R)
    (hosc : ⨍ z in ball x₀ (R / 2), (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) z ≤ δ * lam)
    (hMu : maximalFunction volume (fun z =>
      ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (W1p.gradient u) z‖ₑ ^ (2 : ℝ)) y ≤
        t)
    (hMG : maximalFunction volume (fun z =>
      ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G z‖ₑ ^ (2 : ℝ)) y ≤
        ENNReal.ofReal (δ * lam ^ 2) * t)
    (hvu : ⨍ z in ball x₀ (R / 4), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient u) z - W1p.gradient v z‖ ^ 2 ≤
      C * ((((⨍ z in ball x₀ (R / 2), (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) z) / lam) ^ γ +
          δ ^ γ) *
          (⨍ z in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient u) z‖ ^ 2) +
        (⨍ z in ball x₀ R, ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G z‖ ^ 2) /
          lam ^ 2)) :
    ⨍ z in ball x₀ (R / 4), ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient u) z - W1p.gradient v z‖ ^ 2 ≤
      max C 0 * 2 ^ (n + 1) * (2 * δ ^ γ + δ) * t.toReal := by
  -- The averages of `‖1_Ω ∇u‖²` and `‖1_Ω G‖²` over `B(x₀, R)`, from the bounds at `y`.
  have hU := setAverage_norm_rpow_le_of_maximalFunction_le volume (s := univ)
    (f := (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (W1p.gradient u)) zero_le_two
    (subset_univ _) hyR ht (by simpa only [indicator_univ] using hMu)
  have hGv := setAverage_norm_rpow_le_of_maximalFunction_le volume (s := univ)
    (f := (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G) zero_le_two (subset_univ _)
    hyR (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) (by simpa only [indicator_univ] using hMG)
  -- The mean deviation enters through `(T / λ)^γ ≤ δ^γ`.
  set T := ⨍ z in ball x₀ (R / 2), (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
    (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) z
  have hT0 : 0 ≤ T / lam := by
    refine div_nonneg (average_nonneg fun z => ?_) hlam.le
    exact indicator_nonneg (fun _ _ => by positivity) z
  have hTδ : T / lam ≤ δ := (div_le_iff₀ hlam).2 hosc
  have hTγ : (T / lam) ^ γ ≤ δ ^ γ := Real.rpow_le_rpow hT0 hTδ hγ.le
  simp only [Real.rpow_two, finrank_euclideanSpace_fin] at hU hGv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (hT0.trans hTδ) (sq_nonneg _))] at hGv
  have hδγ : 0 ≤ δ ^ γ := (Real.rpow_nonneg hT0 γ).trans hTγ
  have hGl : (⨍ z in ball x₀ R,
      ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator G z‖ ^ 2) / lam ^ 2 ≤
        2 ^ (n + 1) * δ * t.toReal :=
    (div_le_iff₀ (by positivity)).2 (hGv.trans_eq (by ring))
  refine hvu.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) ?_).trans ?_)
  · exact add_nonneg (mul_nonneg (add_nonneg (Real.rpow_nonneg hT0 γ) hδγ)
      (average_nonneg fun z => by positivity))
      (div_nonneg (average_nonneg fun z => by positivity) (by positivity))
  calc _ ≤ max C 0 * ((δ ^ γ + δ ^ γ) * (2 ^ (n + 1) * t.toReal) + 2 ^ (n + 1) * δ * t.toReal) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul (by linarith) hU
          (average_nonneg fun z => by positivity) (add_nonneg hδγ hδγ)) hGl) (le_max_right _ _)
    _ = max C 0 * 2 ^ (n + 1) * (2 * δ ^ γ + δ) * t.toReal := by ring

/-- `cᵈ η |B(x, ρ)| = η |B(x', c ρ)|` for `c > 0` in dimension `d = n + 1`: dilating a ball by `c`
multiplies its measure by `cᵈ`, wherever it is centred. -/
private theorem ofReal_pow_mul_mul_volume_ball {x x' : EuclideanSpace ℝ (Fin (n + 1))} {c ρ η : ℝ}
    (hc : 0 < c) :
    ENNReal.ofReal (c ^ (n + 1) * η) * volume (ball x ρ) =
      ENNReal.ofReal η * volume (ball x' (c * ρ)) := by
  rw [Measure.addHaar_ball_mul_of_pos _ _ hc, Measure.addHaar_ball_center _ x,
    finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity)]
  ring

/-- For `0 ≤ δ ≤ 1/2`, a `(δ, R)`-Reifenberg-flat subset of `ℝ^{n+1}` has exterior density at least
`8^{-(n+1)}` at every point outside it and every scale up to `2 R`. -/
private theorem one_div_eight_pow_mul_measureReal_ball_le_of_isReifenbergFlat
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} {δ R : ℝ} (h : Ω.IsReifenbergFlat δ R) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∉ Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ ≤ 2 * R) :
    (1 / 8) ^ (n + 1) * volume.real (ball z ρ) ≤ volume.real (ball z ρ \ Ω) := by
  have h' := h.mul_measureReal_ball_le_measureReal_ball_diff_of_notMem volume hδ0 (by linarith) hz
    hρ hρR
  rw [finrank_euclideanSpace_fin] at h'
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    measureReal_nonneg) h'

/-- **Spreading of the level sets of the gradient's maximal function near a flat boundary piece.**
For `0 < λ`, `Λ` and an exterior density `κ > 0` there is `N > 1`, depending only on `n`, `λ`, `Λ`
and `κ`, such that for every `ε > 0` some `δ > 0` has the following property. Let `Ω ⊆ ℝ^{n+1}` be
open, of finite measure, with `κ |B(z, ρ)| ≤ |B(z, ρ) \ Ω|` for `z ∉ Ω` and `0 < ρ ≤ r₀`. Let `a` be
measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, let `G ∈ L²(Ω)`, and let
`u ∈ H¹₀(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`. Let `R ≤ r₀`, let `ν` be a unit vector,
and suppose that inside `B(x₀, R)` the set `Ω` is trapped between the hyperplanes
`⟪z - x₀, ν⟫ = ±δ R`, and that a constant matrix `A`, uniformly elliptic on `Ω` with the same
constants, has `⨍_{B(x₀, R/2)} 1_Ω ‖a - A‖ ≤ δ λ`. Let `f = M(‖1_Ω ∇u‖²)` and `g = M(‖1_Ω G‖²)`. If
`dist x x₀ + r ≤ R / 16` and some `y ∈ B(x, r)` has `f(y) ≤ t` and `g(y) ≤ δ λ² t`, then

`|{f > N t} ∩ B(x, r)| < ε |B(x₀, R)|`. -/
theorem exists_volume_lt_maximalFunction_inter_ball_lt_of_ball_inter_subset {lam Lam κ : ℝ}
    (hlam : 0 < lam) (hκ : 0 < κ) :
    ∃ N : ℝ≥0∞, 1 < N ∧ N ≠ ∞ ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {r₀ : ℝ} {x₀ ν x y : EuclideanSpace ℝ (Fin (n + 1))} {R r : ℝ}
        {t : ℝ≥0∞},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam →
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∀ ρ, 0 < ρ → ρ ≤ r₀ →
        κ * volume.real (ball z ρ) ≤
          volume.real (ball z ρ \ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      R ≤ r₀ → ‖ν‖ = 1 →
      ball x₀ R ∩ {z | δ * R < ⟪z - x₀, ν⟫_ℝ} ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      ball x₀ R ∩ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
        {z | -(δ * R) < ⟪z - x₀, ν⟫_ℝ} →
      ⨍ z in ball x₀ (R / 2), (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) z ≤ δ * lam →
      dist x x₀ + r ≤ R / 16 → y ∈ ball x r →
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) y ≤ t →
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        G z‖ₑ ^ (2 : ℝ)) y ≤ ENNReal.ofReal (δ * lam ^ 2) * t →
      volume ({z | N * t < maximalFunction volume
          (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) z} ∩ ball x r) <
        ENNReal.ofReal ε * volume (ball x₀ R) := by
  obtain ⟨N, hN, hNtop, hspread⟩ :=
    exists_volume_lt_maximalFunction_inter_ball_le_of_forall_energyFormH1_inf_eq_zero
      (ι := Fin (n + 1)) (Lam := Lam) hlam
  obtain ⟨γ, hγ, C, hcomp⟩ :=
    exists_ae_eq_zero_forall_energyFormH1_eq_zero_setAverage_norm_indicator_gradient_sub_sq_le
      (n := n) (Lam / lam) hκ
  refine ⟨N, hN, hNtop, fun ε hε => ?_⟩
  -- The threshold `δ` makes `η = C⁺ 2ᵈ (2 δ^γ + δ)` at most `1` and below `ε`.
  obtain ⟨δ, hδ, hδ2, hη1, hηε⟩ :=
    exists_pos_le_half_mul_two_mul_rpow_add_lt (c := max C 0 * 2 ^ (n + 1)) hγ hε
  refine ⟨δ, hδ, ?_⟩
  intro Omega a A G u r₀ x₀ ν x y R r t ha ham hA hfin hG hu hdens hR hν hin hout hosc hxr hy hMu
    hMG
  have hR0 : 0 < R := by linarith [dist_nonneg (x := x) (y := x₀), pos_of_mem_ball hy]
  have hV0 : volume (ball x₀ R) ≠ 0 := (measure_ball_pos volume x₀ hR0).ne'
  rcases eq_or_ne t ∞ with rfl | ht
  · -- At `t = ∞` the superlevel set is empty.
    rw [ENNReal.mul_top (by positivity)]
    simp only [not_top_lt, ofPred_false, empty_inter, measure_empty]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hε).ne' hV0
  -- The constant matrix `A` is elliptic at the point `x₀ + (3R/4) ν`, which lies in `Ω`.
  have hz : x₀ + (3 * R / 4) • ν ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    refine hin ⟨mem_ball.2 ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hν, Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [mem_ofPred_eq, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
      nlinarith [hδ2]
  -- The comparison with a flat problem on `B(x₀, R/4)` above `H = {δ R < ⟪z - x₀, ν⟫}`.
  set H : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨{z | δ * R < ⟪z - x₀, ν⟫_ℝ}, isOpen_lt continuous_const (by fun_prop)⟩
  have hH : ∀ z, z ∈ H ↔ δ * R < ⟪z - x₀, ν⟫_ℝ := fun z => by
    simp only [H, Opens.mem_mk, mem_ofPred_eq]
  obtain ⟨v, hv0, hvA, hvu⟩ := hcomp (H := H) ha (div_mul_cancel₀ Lam hlam.ne').ge ham hA hfin hG
    hu hdens hR hν hH hin hout
  have hηt := setAverage_norm_indicator_gradient_sub_sq_le_of_maximalFunction_le hγ hlam ht
    (mem_ball.2 (by linarith [dist_triangle y x x₀, mem_ball.1 hy])) hosc hMu hMG hvu
  -- The spreading near the flat-boundary solution `v`, with `|B(x₀, R/8)| = 8⁻ᵈ |B(x₀, R)|`.
  have hle := hspread (H := H) (A := A) (ν := ν) (x₀ := x₀) (x := x) (y := y) (R := R / 4)
    (c₀ := δ * R + ⟪x₀, ν⟫_ℝ) (η := max C 0 * 2 ^ (n + 1) * (2 * δ ^ γ + δ)) (v := v) (t := t)
    (hA.lower_bound hz) (hA.upper_bound hz) (fun h => by simp [h] at hν)
    (fun z => by
      rw [hH, inner_sub_left]
      constructor <;> intro h <;> linarith)
    hv0 hvA (((memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
      (Lp.memLp _)).restrict _) (by linarith) hy hMu hη1 (hηt.trans_eq (by ring))
  rw [Fintype.card_fin, ofReal_pow_mul_mul_volume_ball (x' := x₀) (by norm_num : (0 : ℝ) < 8),
    show 8 * (R / 4 / 2) = R by ring] at hle
  exact hle.trans_lt (ENNReal.mul_lt_mul_left hV0 measure_ball_lt_top.ne
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)))

/-- **Spreading of the level sets of the gradient's maximal function on a Reifenberg-flat
domain.** For `0 < λ` and `Λ` there is `N > 1`, depending only on `n`, `λ` and `Λ`, such that for
every `ε > 0` some `δ > 0` has the following property. Let `Ω ⊆ ℝ^{n+1}` be open, of finite measure
and `(δ, R₀)`-Reifenberg flat. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ, Λ`, with mean oscillation at most `δ λ` relative to `Ω` on every ball `B` of radius at most
`R₀`: some constant matrix `A_B`, uniformly elliptic on `Ω` with the same constants, has
`⨍_B 1_Ω ‖a - A_B‖ ≤ δ λ`. Let `G ∈ L²(Ω)`, let `u ∈ H¹₀(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly
in `Ω`, and let `f = M(‖1_Ω ∇u‖²)` and `g = M(‖1_Ω G‖²)`. If `x ∈ Ω`, `80 r ≤ R₀` and some
`y ∈ B(x, r)` has `f(y) ≤ t` and `g(y) ≤ δ λ² t`, then

`|{f > N t} ∩ B(x, r)| < ε |B(x, r)|`.

Contrapositively, a ball `B(x, r)` centred in `Ω` that `{f > N t}` fills to a fraction at least `ε`
lies inside `{f > t} ∪ {g > δ λ² t}`. At the heights `t = Nᵏ` this is the spreading hypothesis of
the covering lemma `TauCeti.setLIntegral_rpow_le_of_forall_ball`, with `S = Ω`, `g / (δ λ²)` in
place of `g`, and every scale up to `R₀ / 80`. -/
theorem exists_volume_lt_maximalFunction_inter_ball_lt_of_isReifenbergFlat {lam Lam : ℝ}
    (hlam : 0 < lam) :
    ∃ N : ℝ≥0∞, 1 < N ∧ N ≠ ∞ ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u : W1p0 volume Omega 2} {R₀ : ℝ} {x y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
        {t : ℝ≥0∞},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≠ ⊤ →
      MemLp G 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      (∀ v : W1p0 volume Omega 2,
        energyFormH1 a 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
          ∫ x in Omega, ⟪G x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsReifenbergFlat δ R₀ →
      (∀ z ρ, 0 < ρ → ρ ≤ R₀ → ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun _ => A) lam Lam ∧
          ⨍ w in ball z ρ, (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (fun w => ‖matrixBilinearForm (a w) - matrixBilinearForm A‖) w ≤ δ * lam) →
      x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) → 80 * r ≤ R₀ → y ∈ ball x r →
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) y ≤ t →
      maximalFunction volume (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        G z‖ₑ ^ (2 : ℝ)) y ≤ ENNReal.ofReal (δ * lam ^ 2) * t →
      volume ({z | N * t < maximalFunction volume
          (fun z => ‖(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
            (W1p.gradient (u : W1p volume Omega 2)) z‖ₑ ^ (2 : ℝ)) z} ∩ ball x r) <
        ENNReal.ofReal ε * volume (ball x r) := by
  obtain ⟨N₁, hN₁, hN₁top, hint⟩ :=
    exists_forall_volume_lt_maximalFunction_inter_ball_lt (n := n) (Lam / lam)
  obtain ⟨N₂, -, hN₂top, hbd⟩ := exists_volume_lt_maximalFunction_inter_ball_lt_of_ball_inter_subset
    (n := n) (Lam := Lam) (κ := (1 / 8) ^ (n + 1)) hlam (by positivity)
  refine ⟨max N₁ N₂, hN₁.trans_le (le_max_left _ _), max_ne_top hN₁top hN₂top, fun ε hε => ?_⟩
  have h80 : (0 : ℝ) < 80 ^ (n + 1) := by positivity
  obtain ⟨δ₁, hδ₁, hint⟩ := hint ε hε
  obtain ⟨δ₂, hδ₂, hbd⟩ := hbd (ε / 80 ^ (n + 1)) (div_pos hε h80)
  refine ⟨min (min δ₁ δ₂) (1 / 2), lt_min (lt_min hδ₁ hδ₂) (by norm_num), ?_⟩
  intro Omega a G u R₀ x y r t ha ham hfin hG hu hflat hosc hx hr80 hy hMu hMG
  have hδ₁' : min (min δ₁ δ₂) (1 / 2) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂' : min (min δ₁ δ₂) (1 / 2) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr : 0 < r := pos_of_mem_ball hy
  -- Raising `N` only shrinks the superlevel set.
  have hmono : ∀ N' ≤ max N₁ N₂, ∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞,
      {z | max N₁ N₂ * t < f z} ∩ ball x r ⊆ {z | N' * t < f z} ∩ ball x r := fun N' hN' f =>
    inter_subset_inter_left _ fun z hz => (mul_le_mul_of_nonneg_right hN' zero_le).trans_lt hz
  by_cases hball : ball x (4 * r) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  · -- An interior ball: the interior spreading applies.
    obtain ⟨A, hA, hoscA⟩ := hosc x (2 * r) (by positivity) (by linarith)
    refine (measure_mono (hmono N₁ (le_max_left _ _) _)).trans_lt <| hint (ha.mono_set hball)
      (div_mul_cancel₀ Lam hlam.ne').ge
      (ham.mono_measure (Measure.restrict_mono hball le_rfl)) (hA.mono_set hball) ?_
      (energyFormH1_ofTestFunctionₗ_eq_setIntegral_inner_of_forall_w1p0 hu) hball
      (hG.mono_measure (Measure.restrict_mono hball le_rfl)) hy hMu (hMG.trans (by gcongr))
    -- On `B(x, 2r) ⊆ Ω` the mean deviation relative to `Ω` is the mean deviation.
    refine le_trans (le_of_eq ?_) (hoscA.trans (by gcongr))
    refine setAverage_congr_fun measurableSet_ball (ae_of_all _ fun w hw => ?_)
    rw [indicator_of_mem (hball (ball_subset_ball (by linarith) hw))]
  · -- A ball near the frontier: compare with a flat problem at the nearest frontier point `x₀`,
    -- at the scale `80 r`, where `|B(x₀, 80 r)| = 80ᵈ |B(x, r)|`.
    obtain ⟨z, hz4, hzΩ⟩ := not_subset.1 hball
    obtain ⟨x₀, hx₀, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hx
      (ne_univ_iff_exists_notMem _ |>.2 ⟨z, hzΩ⟩)
    have hxx₀ : dist x x₀ < 4 * r :=
      hdist ▸ (infDist_le_dist_of_mem (mem_compl hzΩ)).trans_lt (mem_ball'.1 hz4)
    obtain ⟨ν, hν, hin, hout⟩ :=
      isReifenbergFlat_iff.1 (hflat.mono hδ₂' le_rfl) x₀ hx₀ (80 * r) (by positivity) hr80
    obtain ⟨A, hA, hoscA⟩ := hosc x₀ (80 * r / 2) (by positivity) (by linarith)
    have hlt := hbd ha ham hA hfin hG hu
      (fun w hw ρ hρ hρR => one_div_eight_pow_mul_measureReal_ball_le_of_isReifenbergFlat hflat
        (lt_min (lt_min hδ₁ hδ₂) (by norm_num)).le (min_le_right _ _) hw hρ hρR)
      (by linarith) hν hin hout (hoscA.trans (by gcongr)) (by linarith) hy hMu
      (hMG.trans (by gcongr))
    rw [← ofReal_pow_mul_mul_volume_ball (by norm_num : (0 : ℝ) < 80), mul_div_cancel₀ _ h80.ne']
      at hlt
    exact (measure_mono (hmono N₂ (le_max_right _ _) _)).trans_lt hlt

end PDE

end TauCeti
