/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.ConstantCoefficientDecay
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Integral.MaximalFunction.Localization

/-!
# Spreading of the level sets of a maximal function near a flat-boundary solution

Let `H = {z | c₀ < ⟪z, ν⟫}` be a half-space, let `A` be a constant matrix with
`λ ‖ξ‖² ≤ ξᵀ A ξ` and `|ζᵀ A ξ| ≤ Λ ‖ζ‖ ‖ξ‖`, `λ > 0`, and let `v ∈ H¹(B(x₀, R))` vanish outside
`H` and solve `-div(A ∇v) = 0` weakly on `B(x₀, R) ∩ H`. Let `F ∈ L²(B(x₀, R))` be a vector field
close to `∇v`: `⨍_{B(x₀, R)} ‖F - ∇v‖² ≤ η t` with `η ≤ 1`, and let `f = M(‖F‖²)` be the centred
maximal function (`TauCeti.maximalFunction`). This file proves that the level sets of `f` spread
at every ball `B(x, r)` with `dist x x₀ + r ≤ R / 4`
(`TauCeti.PDE.exists_volume_lt_maximalFunction_inter_ball_le_of_forall_energyFormH1_inf_eq_zero`):
there is `N > 1`, depending only on the dimension, `λ` and `Λ`, such that if `f(y) ≤ t` at some
`y ∈ B(x, r)`, then

`|{f > N t} ∩ B(x, r)| ≤ 8ᵈ η |B(x₀, R / 2)|`,

where `d` is the dimension. The position of the hyperplane relative to `B(x, r)` is arbitrary: the
ball may meet it, lie above it, or lie below it.

This is the step at the balls near the boundary in the Byun–Wang proof of the global `W^{1,p}`
estimate on Reifenberg-flat domains, for `F = 1_Ω ∇u` with `u` a solution on the domain `Ω`. Near a
frontier point the domain is trapped between two hyperplanes, and `1_Ω ∇u` is close in `L²` to the
gradient of such a `v`, the solution of a frozen problem on a flat half-ball. With this closeness as
input, the present statement is the boundary counterpart of the interior spreading
`TauCeti.PDE.exists_forall_volume_lt_maximalFunction_inter_ball_lt`, and both feed the covering
argument `TauCeti.setLIntegral_rpow_le_of_forall_ball`.

## The argument

* **The frozen solution.** For `z ∈ B(x, r)` and `ρ < r`, the ball `B(z, ρ)` has its centre in
  `B(x₀, R / 4)` and radius at most `R / 4`, so the decay estimate at a flat boundary
  (`TauCeti.PDE.exists_setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_inf_eq_zero`)
  bounds `⨍_{B(z, ρ)} ‖∇v‖²` by a constant times `⨍_{B(x₀, R)} ‖∇v‖²`. Since `y ∈ B(x₀, R)`, the
  average of `‖F‖²` over `B(x₀, R)` is at most `2ᵈ t`, and so that of `‖∇v‖²` is at most
  `2 (2ᵈ + η) t ≤ 2 (2ᵈ + 1) t`.
* **Small and large balls.** Splitting `F = (F - ∇v) + ∇v` on the small balls and using `f(y) ≤ t`
  on the large ones (`TauCeti.setOf_lt_maximalFunction_inter_ball_subset`), every point of
  `{f > N t} ∩ B(x, r)` has `M(1_{B(x₀, R)} ‖F - ∇v‖²) > t`.
* **The maximal inequality.** The weak type `(1, 1)` inequality
  (`TauCeti.measure_lt_maximalFunction_indicator_ball_le`) bounds the measure of that set by
  `8ᵈ η |B(x₀, R / 2)|`.

## References

* L. A. Caffarelli, I. Peral, *On W^{1,p} estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, the proof of Theorem 1.5.
-/

public section

open InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι]

/-- If `M(‖F‖²)(y) ≤ t` at a point `y ∈ B(x₀, R)` and `⨍_{B(x₀, R)} ‖F - g‖² ≤ η t` with
`η ≤ 1`, then `⨍_{B(x₀, R)} ‖g‖² ≤ 2 (2ᵈ + 1) t` in dimension `d`. -/
private theorem setAverage_norm_sq_le_of_maximalFunction_le
    {F g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ y : EuclideanSpace ℝ ι} {R η : ℝ}
    {t : ℝ≥0∞} (hF : MemLp F 2 (volume.restrict (ball x₀ R)))
    (hg : MemLp g 2 (volume.restrict (ball x₀ R))) (hy : y ∈ ball x₀ R) (ht : t ≠ ∞)
    (hFy : maximalFunction volume (fun z => ‖F z‖ₑ ^ (2 : ℝ)) y ≤ t) (hη1 : η ≤ 1)
    (hcomp : ⨍ z in ball x₀ R, ‖F z - g z‖ ^ 2 ≤ η * t.toReal) :
    ⨍ z in ball x₀ R, ‖g z‖ ^ 2 ≤ 2 * (2 ^ Fintype.card ι + 1) * t.toReal := by
  have hFavg : ⨍ z in ball x₀ R, ‖F z‖ ^ 2 ≤ 2 ^ Fintype.card ι * t.toReal := by
    simpa only [Real.rpow_two, finrank_euclideanSpace] using
      setAverage_norm_rpow_le_of_maximalFunction_le volume (s := univ) (f := F) zero_le_two
        (subset_univ _) hy ht (by simpa only [indicator_univ] using hFy)
  -- `‖g‖² ≤ 2 (‖F‖² + ‖F - g‖²)` pointwise.
  have h := setAverage_le_mul_add_of_ae_le (hF.integrable_norm_pow two_ne_zero)
    ((hF.sub hg).integrable_norm_pow two_ne_zero) (ae_of_all _ fun z => by positivity)
    (ae_of_all _ fun z => (pow_le_pow_left₀ (norm_nonneg _)
      (sub_sub_cancel (F z) (g z) ▸ norm_sub_le (F z) (F z - g z)) 2).trans add_sq_le) (k := 2)
  have hηt := mul_le_mul_of_nonneg_right hη1 (ENNReal.toReal_nonneg (a := t))
  simp only [Pi.sub_apply] at h
  linarith

/-- If `⨍_{B(z, ρ)} ‖g‖² ≤ C ⨍_{B(x₀, R)} ‖g‖²` with `C ≥ 0`, `B(z, ρ) ⊆ B(x₀, R)`, and
`⨍_{B(x₀, R)} ‖g‖² ≤ X t` for a finite `t`, then `∫_{B(z, ρ)} ‖g‖² ≤ C X t |B(z, ρ)|`. -/
private theorem setLIntegral_ball_enorm_sq_le_of_setAverage_le
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x₀ z : EuclideanSpace ℝ ι} {R ρ C X : ℝ}
    {t : ℝ≥0∞} (hC : 0 ≤ C) (hg : MemLp g 2 (volume.restrict (ball x₀ R)))
    (hsub : ball z ρ ⊆ ball x₀ R) (ht : t ≠ ∞)
    (hdec : ⨍ w in ball z ρ, ‖g w‖ ^ 2 ≤ C * ⨍ w in ball x₀ R, ‖g w‖ ^ 2)
    (hX : ⨍ w in ball x₀ R, ‖g w‖ ^ 2 ≤ X * t.toReal) :
    ∫⁻ w in ball z ρ, ‖g w‖ₑ ^ (2 : ℝ) ≤ volume (ball z ρ) * (ENNReal.ofReal (C * X) * t) := by
  have hint : IntegrableOn (fun w => ‖g w‖ ^ (2 : ℝ)) (ball z ρ) := by
    simpa only [Real.rpow_two] using IntegrableOn.mono_set (hg.integrable_norm_pow two_ne_zero) hsub
  rw [← measure_mul_setLAverage _ measure_ball_lt_top.ne,
    ← ofReal_setAverage_norm_rpow zero_le_two hint, ← ENNReal.ofReal_toReal ht,
    ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
  gcongr
  simp only [Real.rpow_two]
  calc _ ≤ C * ⨍ w in ball x₀ R, ‖g w‖ ^ 2 := hdec
    _ ≤ C * (X * t.toReal) := by gcongr
    _ = _ := by ring

/-- **Spreading of the level sets of a maximal function near a flat-boundary solution.** For
`λ > 0` and `Λ` there is `N > 1` with the following property. Let `H = {z | c₀ < ⟪z, ν⟫}`, `ν ≠ 0`,
let `A` be a constant matrix with `λ ‖ξ‖² ≤ ξᵀ A ξ` and `|ζᵀ A ξ| ≤ Λ ‖ζ‖ ‖ξ‖`, and let
`v ∈ H¹(B(x₀, R))` vanish outside `H` and solve `-div(A ∇v) = 0` weakly on `B(x₀, R) ∩ H`. Let
`F ∈ L²(B(x₀, R))` satisfy `⨍_{B(x₀, R)} ‖F - ∇v‖² ≤ η t` with `η ≤ 1`, let `f = M(‖F‖²)`, and let
`dist x x₀ + r ≤ R / 4`. If some `y ∈ B(x, r)` has `f(y) ≤ t`, then

`|{f > N t} ∩ B(x, r)| ≤ 8ᵈ η |B(x₀, R / 2)|`

in dimension `d`. -/
theorem exists_volume_lt_maximalFunction_inter_ball_le_of_forall_energyFormH1_inf_eq_zero
    [DecidableEq ι] {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ N : ℝ≥0∞, 1 < N ∧ N ≠ ∞ ∧ ∀ {H : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
      {ν x₀ x y : EuclideanSpace ℝ ι} {c₀ R r η : ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {v : W1p volume (⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2} {t : ℝ≥0∞},
      (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      (∀ ζ ξ : EuclideanSpace ℝ ι, |ζ ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖ζ‖ * ‖ξ‖) → ν ≠ 0 →
      (∀ z, z ∈ H ↔ c₀ < ⟪z, ν⟫_ℝ) →
      (∀ᵐ z ∂volume.restrict (ball x₀ R), z ∉ H → W1p.value v z = 0) →
      (∀ w : W1p0 volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ⊓ H) 2,
        energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left v)
          (w : W1p volume ((⟨ball x₀ R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ⊓ H) 2) = 0) →
      MemLp F 2 (volume.restrict (ball x₀ R)) → dist x x₀ + r ≤ R / 4 → y ∈ ball x r →
      maximalFunction volume (fun z => ‖F z‖ₑ ^ (2 : ℝ)) y ≤ t → η ≤ 1 →
      ⨍ z in ball x₀ R, ‖F z - W1p.gradient v z‖ ^ 2 ≤ η * t.toReal →
      volume ({z | N * t < maximalFunction volume (fun z => ‖F z‖ₑ ^ (2 : ℝ)) z} ∩ ball x r) ≤
        ENNReal.ofReal (8 ^ Fintype.card ι * η) * volume (ball x₀ (R / 2)) := by
  obtain ⟨C, hC, hdec⟩ :=
    exists_setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_inf_eq_zero (ι := ι)
      (Lam := Lam) hlam
  set D := ENNReal.ofReal (C * (2 * (2 ^ Fintype.card ι + 1)))
  refine ⟨4 ^ Fintype.card ι + 2 * (1 + D), ?_, by finiteness, ?_⟩
  · calc (1 : ℝ≥0∞) < 2 := by norm_num
      _ ≤ 2 * (1 + D) := le_mul_of_one_le_right' le_self_add
      _ ≤ _ := le_add_self
  intro H A ν x₀ x y c₀ R r η F v t hA hA' hν hH hv0 hv hF hxr hy hFy hη1 hcomp
  rcases eq_or_ne t ∞ with rfl | ht
  · -- At `t = ∞` the superlevel set is empty.
    rw [ENNReal.mul_top (by positivity)]
    simp
  have hr : 0 < r := pos_of_mem_ball hy
  have hrR : r ≤ R / 4 := by linarith [dist_nonneg (x := x) (y := x₀)]
  have hball2 : ball x (2 * r) ⊆ ball x₀ R := ball_subset_ball' (by linarith)
  have hyR : y ∈ ball x₀ R := hball2 (ball_subset_ball (by linarith) hy)
  have hgv : MemLp (fun z => W1p.gradient v z) 2 (volume.restrict (ball x₀ R)) := Lp.memLp _
  have hvavg := setAverage_norm_sq_le_of_maximalFunction_le hF hgv hyR ht hFy hη1 hcomp
  -- On the balls `B(z, ρ)`, `z ∈ B(x, r)`, `ρ < r`, the decay estimate controls `‖∇v‖²`.
  have hsmall : ∀ z ∈ ball x r, ∀ ρ, 0 < ρ → ρ < r →
      ∫⁻ w in ball z ρ, ‖W1p.gradient v w‖ₑ ^ (2 : ℝ) ≤ volume (ball z ρ) * (D * t) := by
    intro z hz ρ hρ hρr
    have hz4 : z ∈ ball x₀ (R / 4) :=
      mem_ball.2 (by linarith [dist_triangle z x x₀, mem_ball.1 hz])
    exact setLIntegral_ball_enorm_sq_le_of_setAverage_le hC.le hgv
      (ball_subset_ball' (by linarith [mem_ball.1 hz4])) ht
      (hdec (U := ⟨ball x₀ R, isOpen_ball⟩) hA hA' hν hH subset_rfl hv0 hv hz4 hρ
        (hρr.le.trans hrR)) hvavg
  -- Where `f > N t`, the maximal function of the comparison error exceeds `t`.
  have hS := setOf_lt_maximalFunction_inter_ball_subset volume
    (g := fun z => W1p.gradient v z) one_le_two hball2 (Lp.aestronglyMeasurable _) hy hFy hsmall
  rw [finrank_euclideanSpace, show (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) = 2 by norm_num,
    show 4 ^ Fintype.card ι * t + 2 * (t + D * t) = (4 ^ Fintype.card ι + 2 * (1 + D)) * t by
      ring] at hS
  -- The maximal inequality bounds the measure of that set.
  have hdiff : IntegrableOn (fun z => ‖F z - W1p.gradient v z‖ ^ 2) (ball x₀ R) :=
    (hF.sub hgv).integrable_norm_pow two_ne_zero
  have hlev := measure_lt_maximalFunction_indicator_ball_le volume (x := x₀) (r := R / 2)
    (g := fun z => F z - W1p.gradient v z) zero_le_two ht
    (by simpa only [show 2 * (R / 2) = R by ring, Real.rpow_two] using hdiff)
    (by simpa only [show 2 * (R / 2) = R by ring, Real.rpow_two] using hcomp)
  rw [show 2 * (R / 2) = R by ring, finrank_euclideanSpace] at hlev
  exact (measure_mono hS).trans hlev

end PDE

end TauCeti
