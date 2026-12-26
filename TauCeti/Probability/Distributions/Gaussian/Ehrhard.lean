/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv

/-!
# Ehrhard's concavity lemma for Gaussian intervals

Write `φ = gaussianPDFReal 0 1` for the standard Gaussian density, `Φ = cdf (gaussianReal 0 1)`
for its distribution function and `Φ⁻¹ = (gaussianReal 0 1).quantile` for its quantile. For
`a < b` the interval `[a, b]` has standard Gaussian mass `Φ(b) - Φ(a)`, and

`g(a, b) = Φ⁻¹(Φ(b) - Φ(a))`

is the threshold of the half-line `(-∞, g(a, b)]` of the same mass. This file proves Ehrhard's
lemma that `g` is concave on the half-plane `{a < b}`
(`TauCeti.Probability.concaveOn_quantile_cdf_sub_cdf_gaussianReal`): the quantile of the Gaussian
mass of an interval is a concave function of its two endpoints. It also computes the limits
`g(a, b) → b` as `a → -∞` and `g(a, b) → -a` as `b → ∞`, which cover the half-lines among the
sections of a convex set.

This is the analytic input of Ehrhard's symmetrization: replacing each section `[a, b]` of a
closed convex set along a line by the half-line `(-∞, g(a, b)]` of the same Gaussian mass keeps the
set convex, because the endpoints of the sections depend concavely and convexly on the base point
and `g` is increasing in `b`, decreasing in `a` and concave. Iterated, this gives Ehrhard's
inequality `Φ⁻¹(γ(θA + (1 - θ)B)) ≥ θ Φ⁻¹(γ(A)) + (1 - θ) Φ⁻¹(γ(B))` for convex sets.

## Implementation notes

Along a segment, `G = g(a, b)` satisfies `Φ(a) + Φ(G) = Φ(b)`, and the second derivative of `G`
is a quadratic form in the direction. Its diagonal coefficients are nonpositive because
`t ↦ t / φ(t)` is increasing. Its determinant is nonnegative by the inequality

`z (x φ(y) + y φ(x)) ≤ x y φ(z)` whenever `Φ(x) + Φ(y) = Φ(z)`

(`TauCeti.Probability.mul_add_mul_le_mul_mul_gaussianPDFReal`). For `z < 0` this says that
`P(s) = φ(Φ⁻¹(s)) / (-Φ⁻¹(s))` is superadditive on `(0, 1/2)`, which holds because `P` is convex
there, with `P' = 1 + 1 / Φ⁻¹(s) ^ 2`, and `P(0+) = 0`. The case `z ≥ 0` reduces to this one, or
to a sign argument, through the symmetry `(x, y, z) ↦ (-z, y, -x)` of the relation.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. **53** (1983), 281–301,
  Lemme 3.3 and Théorème 3.1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace TauCeti.Probability

/-! ### Elementary facts about the standard Gaussian density -/

/-- `t ↦ t / φ(t)` is monotone, in the form `x φ(y) ≤ y φ(x)` for `x ≤ y`. -/
private theorem mul_gaussianPDFReal_le_mul_gaussianPDFReal {x y : ℝ} (h : x ≤ y) :
    x * gaussianPDFReal 0 1 y ≤ y * gaussianPDFReal 0 1 x := by
  have hx0 := gaussianPDFReal_nonneg 0 1 x
  have hy0 := gaussianPDFReal_nonneg 0 1 y
  rcases le_total 0 x with hx | hx
  · have h1 : gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 x :=
      gaussianPDFReal_le_of_sq_le (by nlinarith)
    nlinarith
  · rcases le_total 0 y with hy | hy
    · nlinarith
    · have h1 : gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 y :=
        gaussianPDFReal_le_of_sq_le (by nlinarith)
      nlinarith

/-- The standard Gaussian density at `t` has derivative `-t φ(t)`. -/
private theorem hasDerivAt_gaussianPDFReal_zero_one (t : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
  simpa using hasDerivAt_gaussianPDFReal 0 1 t

/-- The standard Gaussian quantile is negative below the level `1 / 2`. -/
private theorem quantile_gaussianReal_neg {s : ℝ} (hs : s ∈ Ioo 0 (1 / 2)) :
    (gaussianReal 0 1).quantile s < 0 := by
  have h : cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile s) <
      cdf (gaussianReal 0 1) 0 := by
    rw [cdf_quantile_gaussianReal 0 one_ne_zero ⟨hs.1, by linarith [hs.2]⟩,
      cdf_gaussianReal_self 0 one_ne_zero]
    exact hs.2
  exact (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.1 h

/-- An interval `[x, y]` with `x < y` has standard Gaussian mass strictly between `0` and `1`. -/
private theorem cdf_sub_cdf_mem_Ioo {x y : ℝ} (h : x < y) :
    cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x ∈ Ioo 0 1 :=
  ⟨sub_pos.2 (strictMono_cdf_gaussianReal 0 one_ne_zero h), by
    linarith [cdf_gaussianReal_lt_one 0 one_ne_zero y, cdf_gaussianReal_pos 0 one_ne_zero x]⟩

/-- The standard Gaussian quantile is strictly increasing on `(0, 1)`. -/
private theorem strictMonoOn_quantile_gaussianReal :
    StrictMonoOn (gaussianReal 0 1).quantile (Ioo 0 1) :=
  (gaussianReal 0 1).strictMonoOn_quantile <| continuous_iff_continuousAt.2 fun x ↦
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

/-- A point of the segment between two points of the half-plane `{a < b}` lies in it. -/
private theorem add_mul_lt_add_mul {a b α β τ : ℝ} (h₀ : a < b) (h₁ : a + α < b + β)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : a + τ * α < b + τ * β := by
  rcases hτ.2.lt_or_eq with h | rfl
  · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h₀), mul_nonneg hτ.1 (sub_pos.2 h₁).le]
  · simpa using h₁

/-! ### Superadditivity of `φ ∘ Φ⁻¹ / (-Φ⁻¹)` below the median -/

/-- The function `P(s) = φ(Φ⁻¹(s)) / (-Φ⁻¹(s))`, whose superadditivity on `(0, 1 / 2)` is the
determinant condition in Ehrhard's lemma. -/
private noncomputable def millsLevel (s : ℝ) : ℝ :=
  gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile s) / -(gaussianReal 0 1).quantile s

/-- On `(0, 1 / 2)` the derivative of `P` is `1 + 1 / Φ⁻¹(s) ^ 2`. -/
private theorem hasDerivAt_millsLevel {s : ℝ} (hs : s ∈ Ioo 0 (1 / 2)) :
    HasDerivAt millsLevel (1 + 1 / (gaussianReal 0 1).quantile s ^ 2) s := by
  have hq : (gaussianReal 0 1).quantile s < 0 := quantile_gaussianReal_neg hs
  have hφ := gaussianPDFReal_pos 0 1 ((gaussianReal 0 1).quantile s) one_ne_zero
  have hQ := hasDerivAt_quantile_gaussianReal 0 1 ⟨hs.1, by linarith [hs.2]⟩
  have hN := (hasDerivAt_gaussianPDFReal_zero_one _).comp s hQ
  have hq0 := hq.ne
  refine (hN.div hQ.neg (neg_ne_zero.2 hq0)).congr_deriv ?_
  simp only [Pi.neg_apply, Function.comp_apply]
  field_simp
  ring

/-- `P` is convex on `[0, 1 / 2)`, with the value `0` at `0`. -/
private theorem convexOn_millsLevel : ConvexOn ℝ (Ico 0 (1 / 2)) millsLevel := by
  have hint : interior (Ico (0 : ℝ) (1 / 2)) = Ioo 0 (1 / 2) := interior_Ico
  refine MonotoneOn.convexOn_of_deriv (convex_Ico 0 (1 / 2)) ?_ ?_ ?_
  · intro s hs
    rcases hs.1.eq_or_lt with rfl | hs0
    · -- At `0` the quantile tends to `-∞`, so `φ(q) / (-q) → 0 = P(0)`.
      have hq : Tendsto (gaussianReal 0 1).quantile (𝓝[>] 0) atBot := by
        have h := tendsto_quantile_gaussianReal_nhdsGT_zero 0 1
        simp only [one_ne_zero, ↓reduceIte] at h
        exact EReal.tendsto_coe_nhds_bot_iff.1 h
      have h0 : millsLevel 0 = 0 := by
        rw [millsLevel, Measure.quantile_of_nonpos _ le_rfl, neg_zero, div_zero]
      have hlim : Tendsto (fun t : ℝ ↦ gaussianPDFReal 0 1 t / -t) atBot (𝓝 0) := by
        have h1 := (tendsto_gaussianPDFReal_cocompact 0 1).mono_left
          (atBot_le_cocompact (α := ℝ))
        have h2 : Tendsto (fun t : ℝ ↦ (-t)⁻¹) atBot (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop
        simpa [div_eq_mul_inv] using h1.mul h2
      have hP : Tendsto millsLevel (𝓝[>] 0) (𝓝 (millsLevel 0)) := by
        rw [h0]
        exact hlim.comp hq
      refine (continuousWithinAt_Ioi_iff_Ici.1 hP).mono ?_
      exact fun t ht ↦ ht.1
    · exact (hasDerivAt_millsLevel ⟨hs0, hs.2⟩).continuousAt.continuousWithinAt
  · rw [hint]
    exact fun s hs ↦ (hasDerivAt_millsLevel hs).differentiableAt.differentiableWithinAt
  · rw [hint]
    intro s hs t ht hst
    rw [(hasDerivAt_millsLevel hs).deriv, (hasDerivAt_millsLevel ht).deriv]
    have hqs := quantile_gaussianReal_neg hs
    have hqt := quantile_gaussianReal_neg ht
    have hle : (gaussianReal 0 1).quantile s ≤ (gaussianReal 0 1).quantile t :=
      (gaussianReal 0 1).monotoneOn_quantile ⟨hs.1, by linarith [hs.2]⟩
        ⟨ht.1, by linarith [ht.2]⟩ hst
    have hpos : 0 < (gaussianReal 0 1).quantile t ^ 2 := by nlinarith
    exact add_le_add_right (one_div_le_one_div_of_le hpos (by nlinarith)) 1

/-- `P` is superadditive on `(0, 1 / 2)`: a convex function vanishing at `0`. -/
private theorem millsLevel_add_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1 / 2) :
    millsLevel s + millsLevel t ≤ millsLevel (s + t) := by
  have h0 : millsLevel 0 = 0 := by
    rw [millsLevel, Measure.quantile_of_nonpos _ le_rfl, neg_zero, div_zero]
  have hmem0 : (0 : ℝ) ∈ Ico 0 (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hmem : s + t ∈ Ico (0 : ℝ) (1 / 2) := ⟨by linarith, hst⟩
  have key (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (huv : u + v = s + t) :
      millsLevel u ≤ u / (s + t) * millsLevel (s + t) := by
    have h := convexOn_millsLevel.2 hmem0 hmem (show 0 ≤ v / (s + t) by positivity)
      (show 0 ≤ u / (s + t) by positivity) (by field_simp; linarith)
    simp only [smul_eq_mul, mul_zero, zero_add, h0] at h
    rwa [div_mul_cancel₀ u (by positivity)] at h
  have h1 := key s t hs ht rfl
  have h2 := key t s ht hs (add_comm t s)
  have hsum : s / (s + t) * millsLevel (s + t) + t / (s + t) * millsLevel (s + t) =
      millsLevel (s + t) := by
    rw [← add_mul, ← add_div, div_self (by positivity), one_mul]
  linarith

/-! ### The determinant inequality -/

/-- The determinant inequality of Ehrhard's lemma when `z ≤ 0`. -/
private theorem mul_add_mul_le_of_nonpos {x y z : ℝ}
    (h : cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y = cdf (gaussianReal 0 1) z)
    (hz : z ≤ 0) :
    z * (x * gaussianPDFReal 0 1 y + y * gaussianPDFReal 0 1 x) ≤
      x * y * gaussianPDFReal 0 1 z := by
  have hΦ := strictMono_cdf_gaussianReal 0 one_ne_zero
  have hxz : x < z := hΦ.lt_iff_lt.1 (by linarith [cdf_gaussianReal_pos 0 one_ne_zero y])
  have hyz : y < z := hΦ.lt_iff_lt.1 (by linarith [cdf_gaussianReal_pos 0 one_ne_zero x])
  have hφz := gaussianPDFReal_pos 0 1 z one_ne_zero
  rcases hz.lt_or_eq with hz | rfl
  · -- Superadditivity of `P` at the levels `Φ(x)` and `Φ(y)`.
    have hlev : cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y < 1 / 2 := by
      rw [h, ← cdf_gaussianReal_self 0 one_ne_zero]
      exact hΦ hz
    have hP := millsLevel_add_le (cdf_gaussianReal_pos 0 one_ne_zero x)
      (cdf_gaussianReal_pos 0 one_ne_zero y) hlev
    simp only [millsLevel, h, quantile_cdf_gaussianReal 0 one_ne_zero] at hP
    rw [div_add_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith)
      (by linarith)] at hP
    nlinarith
  · simp only [zero_mul]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hxz.le hyz.le) hφz.le

/-- **The determinant inequality of Ehrhard's lemma.** If `Φ(x) + Φ(y) = Φ(z)`, then
`z (x φ(y) + y φ(x)) ≤ x y φ(z)`. -/
theorem mul_add_mul_le_mul_mul_gaussianPDFReal {x y z : ℝ}
    (h : cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y = cdf (gaussianReal 0 1) z) :
    z * (x * gaussianPDFReal 0 1 y + y * gaussianPDFReal 0 1 x) ≤
      x * y * gaussianPDFReal 0 1 z := by
  rcases le_or_gt z 0 with hz | hz
  · exact mul_add_mul_le_of_nonpos h hz
  have hφx := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hφy := gaussianPDFReal_pos 0 1 y one_ne_zero
  have hφz := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hneg (t : ℝ) := cdf_gaussianReal_zero_one_neg t
  have hsym (t : ℝ) := gaussianPDFReal_zero_neg 1 t
  rcases lt_or_ge x 0 with hx | hx
  · rcases lt_or_ge y 0 with hy | hy
    · -- Both `x` and `y` are negative: the left side is negative, the right side positive.
      have h1 : 0 < x * y * gaussianPDFReal 0 1 z := mul_pos (mul_pos_of_neg_of_neg hx hy) hφz
      have h2 : x * gaussianPDFReal 0 1 y + y * gaussianPDFReal 0 1 x < 0 := by nlinarith
      linarith [mul_neg_of_pos_of_neg hz h2]
    · -- Apply the case `z ≤ 0` to `(-z, x, -y)`, which satisfies the same relation.
      have h' := mul_add_mul_le_of_nonpos (x := -z) (y := x) (z := -y)
        (by rw [hneg, hneg]; linarith) (by linarith)
      rw [hsym, hsym] at h'
      nlinarith
  · -- Apply the case `z ≤ 0` to `(-z, y, -x)`, which satisfies the same relation.
    have h' := mul_add_mul_le_of_nonpos (x := -z) (y := y) (z := -x)
      (by rw [hneg, hneg]; linarith) (by linarith)
    rw [hsym, hsym] at h'
    nlinarith

/-! ### Concavity along segments -/

/-- A binary quadratic form with nonpositive diagonal coefficients `A u` and `B v` and
nonnegative determinant is nonpositive; here it is written as `C² g''` in the notation of
`secondDeriv_nonpos`, with `u = a C + G A` and `v = G B - b C`. -/
private theorem quadraticForm_nonpos {A B C a b G α β : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hu : a * C + G * A ≤ 0) (hv : G * B - b * C ≤ 0)
    (huv : 0 ≤ (a * C + G * A) * (G * B - b * C) - G ^ 2 * A * B) :
    C * (α ^ 2 * a * A - β ^ 2 * b * B) + G * (β * B - α * A) ^ 2 ≤ 0 := by
  set Q := C * (α ^ 2 * a * A - β ^ 2 * b * B) + G * (β * B - α * A) ^ 2 with hQ
  have hid : (B * (a * C + G * A)) * (A * B * Q) =
      (B * (a * C + G * A) * (α * A) - A * B * G * (β * B)) ^ 2 +
        A * B * ((a * C + G * A) * (G * B - b * C) - G ^ 2 * A * B) * (β * B) ^ 2 := by
    rw [hQ]
    ring
  have hnn : 0 ≤ (B * (a * C + G * A)) * (A * B * Q) := by
    rw [hid]
    positivity
  rcases hu.lt_or_eq with hu' | hu'
  · have hBu : B * (a * C + G * A) < 0 := mul_neg_of_pos_of_neg hB hu'
    have hABQ : A * B * Q ≤ 0 := by nlinarith
    nlinarith [mul_pos hA hB]
  · -- A vanishing diagonal coefficient forces `G = 0`, and `Q` is a sum of nonpositive terms.
    have hG : G = 0 := by
      rw [hu', zero_mul, zero_sub] at huv
      have h2 : G ^ 2 ≤ 0 := by
        by_contra hc
        nlinarith [mul_pos (lt_of_not_ge hc) (mul_pos hA hB)]
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg G))
    rw [hQ, hG]
    have : a * C ≤ 0 := by rw [hG] at hu; linarith
    have hb : 0 ≤ b * C := by rw [hG] at hv; linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg α) hA.le) this,
      mul_nonneg (mul_nonneg (sq_nonneg β) hB.le) hb]

/-- **The second derivative of `g` along a direction `(α, β)` is nonpositive.** At a point
`(a, b)` with `G = g(a, b)`, so that `Φ(a) + Φ(G) = Φ(b)`, the derivative of `g` in the direction
`(α, β)` is `G' = (β φ(b) - α φ(a)) / φ(G)`, and differentiating once more (with `φ' = -t φ`)
gives the expression below, which equals `(α² a φ(a) - β² b φ(b)) / φ(G) + G G' ²`. -/
private theorem secondDeriv_nonpos {a b G α β : ℝ}
    (h : cdf (gaussianReal 0 1) a + cdf (gaussianReal 0 1) G = cdf (gaussianReal 0 1) b) :
    -(-G * gaussianPDFReal 0 1 G * ((gaussianPDFReal 0 1 G)⁻¹ *
        (β * gaussianPDFReal 0 1 b - α * gaussianPDFReal 0 1 a))) / gaussianPDFReal 0 1 G ^ 2 *
        (β * gaussianPDFReal 0 1 b - α * gaussianPDFReal 0 1 a) +
      (gaussianPDFReal 0 1 G)⁻¹ * (β * (-b * gaussianPDFReal 0 1 b * β) -
        α * (-a * gaussianPDFReal 0 1 a * α)) ≤ 0 := by
  have hA := gaussianPDFReal_pos 0 1 a one_ne_zero
  have hB := gaussianPDFReal_pos 0 1 b one_ne_zero
  have hC := gaussianPDFReal_pos 0 1 G one_ne_zero
  have hΦ := strictMono_cdf_gaussianReal 0 one_ne_zero
  -- The diagonal coefficients are nonpositive since `a < -G` and `G < b`.
  have hGb : G < b := hΦ.lt_iff_lt.1 (by linarith [cdf_gaussianReal_pos 0 one_ne_zero a])
  have haG : a < -G := by
    refine hΦ.lt_iff_lt.1 ?_
    rw [cdf_gaussianReal_zero_one_neg]
    linarith [cdf_gaussianReal_lt_one 0 one_ne_zero b]
  have hu := mul_gaussianPDFReal_le_mul_gaussianPDFReal haG.le
  rw [gaussianPDFReal_zero_neg] at hu
  have hv := mul_gaussianPDFReal_le_mul_gaussianPDFReal hGb.le
  -- The determinant is nonnegative by the determinant inequality.
  have hk := mul_add_mul_le_mul_mul_gaussianPDFReal h
  have hQ := quadraticForm_nonpos (α := α) (β := β) hA hB (by linarith) (by linarith)
    (show 0 ≤ (a * gaussianPDFReal 0 1 G + G * gaussianPDFReal 0 1 a) *
        (G * gaussianPDFReal 0 1 b - b * gaussianPDFReal 0 1 G) -
        G ^ 2 * gaussianPDFReal 0 1 a * gaussianPDFReal 0 1 b by nlinarith)
  calc _ = (gaussianPDFReal 0 1 G * (α ^ 2 * a * gaussianPDFReal 0 1 a -
          β ^ 2 * b * gaussianPDFReal 0 1 b) +
        G * (β * gaussianPDFReal 0 1 b - α * gaussianPDFReal 0 1 a) ^ 2) /
          gaussianPDFReal 0 1 G ^ 2 := by
        field_simp
        ring
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hQ (sq_nonneg _)

/-- Along every segment `τ ↦ (a + τ α, b + τ β)`, `0 ≤ τ ≤ 1`, between two points of the
half-plane `{a < b}`, the function `g` is concave. -/
private theorem concaveOn_Icc_quantile_cdf_sub_cdf {a b α β : ℝ} (h₀ : a < b)
    (h₁ : a + α < b + β) :
    ConcaveOn ℝ (Icc 0 1) fun τ ↦ (gaussianReal 0 1).quantile
      (cdf (gaussianReal 0 1) (b + τ * β) - cdf (gaussianReal 0 1) (a + τ * α)) := by
  -- Along the segment write `x, y` for the endpoints, `m` for the Gaussian mass of `[x, y]`,
  -- `G = Φ⁻¹(m)`, and `m'`, `G'`, `G''` for the derivatives.
  let x : ℝ → ℝ := fun τ ↦ a + τ * α
  let y : ℝ → ℝ := fun τ ↦ b + τ * β
  let m : ℝ → ℝ := fun τ ↦ cdf (gaussianReal 0 1) (y τ) - cdf (gaussianReal 0 1) (x τ)
  let G : ℝ → ℝ := fun τ ↦ (gaussianReal 0 1).quantile (m τ)
  let m' : ℝ → ℝ := fun τ ↦ β * gaussianPDFReal 0 1 (y τ) - α * gaussianPDFReal 0 1 (x τ)
  let G' : ℝ → ℝ := fun τ ↦ (gaussianPDFReal 0 1 (G τ))⁻¹ * m' τ
  let G'' : ℝ → ℝ := fun τ ↦
    -(-G τ * gaussianPDFReal 0 1 (G τ) * G' τ) / gaussianPDFReal 0 1 (G τ) ^ 2 * m' τ +
      (gaussianPDFReal 0 1 (G τ))⁻¹ * (β * (-y τ * gaussianPDFReal 0 1 (y τ) * β) -
        α * (-x τ * gaussianPDFReal 0 1 (x τ) * α))
  -- On the segment the interval has Gaussian mass strictly between `0` and `1`.
  have hmem (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : m τ ∈ Ioo 0 1 :=
    cdf_sub_cdf_mem_Ioo (add_mul_lt_add_mul h₀ h₁ hτ)
  have haff (c d τ : ℝ) : HasDerivAt (fun τ ↦ c + τ * d) d τ :=
    (((hasDerivAt_id' τ).mul_const d).const_add c).congr_deriv (one_mul d)
  have hx (τ : ℝ) : HasDerivAt x α τ := haff a α τ
  have hy (τ : ℝ) : HasDerivAt y β τ := haff b β τ
  have hm (τ : ℝ) : HasDerivAt m (m' τ) τ :=
    (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (y τ)).comp τ (hy τ)).sub
      ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (x τ)).comp τ (hx τ))).congr_deriv
      (by simp only [m']; ring)
  have hG (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : HasDerivAt G (G' τ) τ :=
    (hasDerivAt_quantile_gaussianReal 0 1 (hmem τ hτ)).comp τ (hm τ)
  have hm' (τ : ℝ) : HasDerivAt m'
      (β * (-y τ * gaussianPDFReal 0 1 (y τ) * β) -
        α * (-x τ * gaussianPDFReal 0 1 (x τ) * α)) τ :=
    (((hasDerivAt_gaussianPDFReal_zero_one _).comp τ (hy τ)).const_mul β).sub
      (((hasDerivAt_gaussianPDFReal_zero_one _).comp τ (hx τ)).const_mul α)
  have hG' (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : HasDerivAt G' (G'' τ) τ :=
    (((hasDerivAt_gaussianPDFReal_zero_one _).comp τ (hG τ hτ)).inv
      (gaussianPDFReal_pos 0 1 (G τ) one_ne_zero).ne').mul (hm' τ)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f := G) (convex_Icc 0 1)
    (fun τ hτ ↦ (hG τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hG τ (interior_subset hτ)).hasDerivWithinAt)
    (fun τ hτ ↦ (hG' τ (interior_subset hτ)).hasDerivWithinAt) fun τ hτ ↦ ?_
  -- At `τ` the point `(x τ, y τ)` and `G τ` satisfy `Φ(x τ) + Φ(G τ) = Φ(y τ)`.
  have hrel := cdf_quantile_gaussianReal 0 one_ne_zero (hmem τ (interior_subset hτ))
  exact secondDeriv_nonpos (a := x τ) (b := y τ) (by simp only [G, m] at hrel ⊢; linarith)

/-- **Ehrhard's concavity lemma.** The standard Gaussian quantile of the Gaussian mass of an
interval, `g(a, b) = Φ⁻¹(Φ(b) - Φ(a))`, is a concave function of the endpoints on the half-plane
`{a < b}`. -/
theorem concaveOn_quantile_cdf_sub_cdf_gaussianReal :
    ConcaveOn ℝ {p : ℝ × ℝ | p.1 < p.2} fun p ↦ (gaussianReal 0 1).quantile
      (cdf (gaussianReal 0 1) p.2 - cdf (gaussianReal 0 1) p.1) := by
  refine ⟨?_, fun p hp r hr s t hs ht hst ↦ ?_⟩
  · simpa [sub_neg] using convex_halfSpace_lt
      (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear (0 : ℝ)
  · simp only [mem_ofPred_eq] at hp hr
    have h := (concaveOn_Icc_quantile_cdf_sub_cdf hp (α := r.1 - p.1) (β := r.2 - p.2)
      (by linarith)).2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hs ht hst
    have hs1 : s = 1 - t := by linarith
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_mul, add_zero, one_mul,
      add_sub_cancel] at h
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    convert h using 4 <;> rw [hs1] <;> ring

/-- For a fixed left endpoint `a`, `b ↦ Φ⁻¹(Φ(b) - Φ(a))` is strictly increasing on `(a, ∞)`. -/
theorem strictMonoOn_quantile_cdf_sub_cdf_gaussianReal (a : ℝ) :
    StrictMonoOn (fun b ↦ (gaussianReal 0 1).quantile
      (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)) (Ioi a) := fun _ hb _ hb' hbb' ↦
  strictMonoOn_quantile_gaussianReal (cdf_sub_cdf_mem_Ioo hb) (cdf_sub_cdf_mem_Ioo hb')
    (sub_lt_sub_right (strictMono_cdf_gaussianReal 0 one_ne_zero hbb') _)

/-- For a fixed right endpoint `b`, `a ↦ Φ⁻¹(Φ(b) - Φ(a))` is strictly decreasing on `(-∞, b)`. -/
theorem strictAntiOn_quantile_cdf_sub_cdf_gaussianReal (b : ℝ) :
    StrictAntiOn (fun a ↦ (gaussianReal 0 1).quantile
      (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)) (Iio b) := fun _ ha _ ha' haa' ↦
  strictMonoOn_quantile_gaussianReal (cdf_sub_cdf_mem_Ioo ha') (cdf_sub_cdf_mem_Ioo ha)
    (sub_lt_sub_left (strictMono_cdf_gaussianReal 0 one_ne_zero haa') _)

/-- As the left endpoint tends to `-∞`, `Φ⁻¹(Φ(b) - Φ(a))` tends to `b`. -/
theorem tendsto_quantile_cdf_sub_cdf_gaussianReal_atBot (b : ℝ) :
    Tendsto (fun a ↦ (gaussianReal 0 1).quantile
      (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)) atBot (𝓝 b) := by
  have hc := (hasDerivAt_quantile_gaussianReal 0 1 ⟨cdf_gaussianReal_pos 0 one_ne_zero b,
    cdf_gaussianReal_lt_one 0 one_ne_zero b⟩).continuousAt
  have hm : Tendsto (fun a ↦ cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) atBot
      (𝓝 (cdf (gaussianReal 0 1) b)) := by
    simpa using tendsto_const_nhds.sub (tendsto_cdf_atBot (gaussianReal 0 1))
  have h := hc.tendsto.comp hm
  rw [quantile_cdf_gaussianReal 0 one_ne_zero] at h
  exact h

/-- As the right endpoint tends to `∞`, `Φ⁻¹(Φ(b) - Φ(a))` tends to `-a`. -/
theorem tendsto_quantile_cdf_sub_cdf_gaussianReal_atTop (a : ℝ) :
    Tendsto (fun b ↦ (gaussianReal 0 1).quantile
      (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)) atTop (𝓝 (-a)) := by
  have hc := (hasDerivAt_quantile_gaussianReal 0 1 ⟨cdf_gaussianReal_pos 0 one_ne_zero (-a),
    cdf_gaussianReal_lt_one 0 one_ne_zero (-a)⟩).continuousAt
  have hm : Tendsto (fun b ↦ cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) atTop
      (𝓝 (cdf (gaussianReal 0 1) (-a))) := by
    rw [cdf_gaussianReal_zero_one_neg]
    exact (tendsto_cdf_atTop (gaussianReal 0 1)).sub tendsto_const_nhds
  have h := hc.tendsto.comp hm
  rw [quantile_cdf_gaussianReal 0 one_ne_zero] at h
  exact h

end TauCeti.Probability
