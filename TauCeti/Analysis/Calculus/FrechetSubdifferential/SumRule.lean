/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FrechetSubdifferential.Limiting
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Topology.Semicontinuity.ERealAdd

/-!
# Sum rules for regular, limiting and horizon subdifferentials

Let `f₁, f₂ : E → [-∞, ∞]`. Regular subgradients of `f₁` and `f₂` at the same point always add up to
a regular subgradient of `f₁ + f₂`. In the other direction, a regular subgradient of `f₁ + f₂` at
`x` is in general only approximately a sum, of regular subgradients at two points near `x`, and
passing to the limit needs a qualification condition: no nonzero `v` satisfies both `v ∈ ∂^∞f₁(x)`
and `-v ∈ ∂^∞f₂(x)`. Without it the inclusion fails: for `f₁ t = -√t` on `[0, ∞)` and
`f₂ t = -√(-t)` on `(-∞, 0]`, both `⊤` elsewhere, the sum is the indicator function of `{0}`, whose
limiting subdifferential at `0` is the whole line, while those of `f₁` and `f₂` are empty.

## Main results

* `TauCeti.add_mem_regularSubdiff`: `∂̂f₁(x) + ∂̂f₂(x) ⊆ ∂̂(f₁ + f₂)(x)`.
* `TauCeti.exists_mem_regularSubdiff_norm_add_sub_le`: the approximate sum rule.
* `TauCeti.limitingSubdiff_add_subset`: the sum rule for limiting and horizon subdifferentials.

## Proof

For the approximate rule the variables are decoupled: `f₁ y₁ + f₂ y₂ - v (y₁ - u)`, with a quadratic
term that localizes `y₁` at `u` and a large multiple of `‖y₁ - y₂‖²` in a Euclidean norm, has a
minimizer near `(u, u)`, and Fermat's rule in each variable gives the two subgradients. In the limit
their scaled sums converge; if they were unbounded themselves, then their directions would converge
to a pair `v`, `-v` that the qualification condition excludes.

## References

* R. T. Rockafellar, R. J.-B. Wets, *Variational Analysis*, Springer, 1998: Corollary 10.9.
-/

public section

open Bornology Filter Metric Set Topology

open scoped Pointwise

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f f₁ f₂ : E → EReal} {x : E}
  {v v₁ v₂ : StrongDual ℝ E}

/-- The sum of a regular subgradient of `f₁` and a regular subgradient of `f₂` at `x` is a regular
subgradient of `f₁ + f₂` at `x`. -/
theorem add_mem_regularSubdiff (h₁ : v₁ ∈ regularSubdiff f₁ x) (h₂ : v₂ ∈ regularSubdiff f₂ x) :
    v₁ + v₂ ∈ regularSubdiff (f₁ + f₂) x := by
  obtain ⟨hb₁, ht₁, h₁⟩ := mem_regularSubdiff_iff.1 h₁
  obtain ⟨hb₂, ht₂, h₂⟩ := mem_regularSubdiff_iff.1 h₂
  refine mem_regularSubdiff_iff.2 ⟨by simp [EReal.add_eq_bot_iff, hb₁, hb₂],
    EReal.add_ne_top ht₁ ht₂, fun ε hε ↦ ?_⟩
  filter_upwards [h₁ _ (half_pos hε), h₂ _ (half_pos hε)] with y hy₁ hy₂
  refine le_trans (le_of_eq ?_) (add_le_add hy₁ hy₂)
  rw [add_add_add_comm, ← EReal.coe_add, Pi.add_apply]
  congr 2
  rw [add_apply]
  ring

/-- Fermat's rule with a differentiable summand. -/
private theorem neg_mem_regularSubdiff_of_isLocalMin_add {g : E → ℝ} {g' : StrongDual ℝ E}
    (h : IsLocalMin (fun y ↦ f y + (g y : EReal)) x) (hg : HasFDerivAt g g' x) (hb : f x ≠ ⊥)
    (ht : f x ≠ ⊤) : -g' ∈ regularSubdiff f x := by
  refine mem_regularSubdiff_iff.2 ⟨hb, ht, fun ε hε ↦ ?_⟩
  filter_upwards [h, hg.isLittleO.bound hε] with y hy hyε
  rw [Real.norm_eq_abs, abs_le] at hyε
  lift f x to ℝ using ⟨ht, hb⟩ with α hα
  induction hfy : f y with
  | bot => simp [hfy, ← EReal.coe_add] at hy
  | top => exact le_top
  | coe r =>
    rw [hfy] at hy
    norm_cast at hy ⊢
    rw [neg_apply]
    linarith [hyε.2]

end Seminormed

/-- Closed balls of a finite-dimensional seminormed space are compact. -/
private theorem isCompact_closedBall_of_finiteDimensional {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x : E) (r : ℝ) : IsCompact (closedBall x r) := by
  have h : SeparationQuotient.mk ⁻¹' closedBall (SeparationQuotient.mk x) r = closedBall x r := by
    ext y
    simp [mem_closedBall, SeparationQuotient.dist_mk]
  rw [← h]
  exact SeparationQuotient.isInducing_mk.isCompact_preimage' (isCompact_closedBall _ _)
    (by simp [SeparationQuotient.surjective_mk.range_eq])

/-- The choice of the radius. -/
private theorem exists_radius {E : Type*} [SeminormedAddCommGroup E] {u : E} {P : E → Prop}
    (hP : ∀ᶠ y in 𝓝 u, P y) {N η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ρ ≤ η ∧ N * ρ ≤ η ∧ ∀ y ∈ closedBall u ρ, P y := by
  obtain ⟨ρ₀, hρ₀, hball⟩ := nhds_basis_closedBall.eventually_iff.1 hP
  have h1 : ∀ᶠ ρ : ℝ in 𝓝 0, N * ρ < η :=
    ((by fun_prop : Continuous fun ρ : ℝ ↦ N * ρ).tendsto' 0 0 (by simp)).eventually_lt_const hη
  obtain ⟨ρ, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((h1.and (eventually_lt_nhds hη)).and
    (eventually_lt_nhds hρ₀)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
      |>.and eventually_mem_nhdsWithin).exists
  exact ⟨ρ, mem_Ioi.1 h4, h2.le, h1.le, fun y hy ↦ hball (closedBall_subset_closedBall h3.le hy)⟩

section Fuzzy

variable {E H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {f₁ f₂ : E → EReal} {u : E} {v : StrongDual ℝ E}

private theorem hasFDerivAt_mul_norm_map_sub_sq (T : E →L[ℝ] H) (r : ℝ) (c y : E) :
    HasFDerivAt (fun y ↦ r * ‖T (y - c)‖ ^ 2)
      ((2 * r) • (innerSL ℝ (T (y - c))).comp T) y := by
  have h : HasFDerivAt (fun y ↦ T (y - c)) T y :=
    T.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const c)
  have h' := ((hasStrictFDerivAt_norm_sq (T (y - c))).hasFDerivAt.comp y h).fun_const_smul r
  simp only [Function.comp_apply, smul_eq_mul] at h'
  refine h'.congr_fderiv ?_
  ext z
  simp
  ring

/-- A linear map to a Euclidean space whose norm is equivalent to that of `E`, with one constant for
both bounds. -/
private theorem exists_euclidean_norm_le (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ (n : ℕ) (T : E →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ∃ M > 0, (∀ z, ‖z‖ ≤ M * ‖T z‖) ∧ ‖T‖ ≤ M := by
  let e := toEuclidean (E := SeparationQuotient E)
  let T := e.toContinuousLinearMap ∘L SeparationQuotient.mkCLM ℝ E
  have h1 := norm_nonneg e.symm.toContinuousLinearMap
  have h2 := norm_nonneg T
  refine ⟨_, T, 1 + ‖e.symm.toContinuousLinearMap‖ + ‖T‖, by positivity, fun z ↦ ?_, by linarith⟩
  simpa [T] using e.symm.toContinuousLinearMap.le_of_opNorm_le (by linarith) (T z)

/-- Cancellation of a finite summand. -/
private theorem coe_add_coe_le_of_add_le {α β t t' g g' : ℝ} {z : EReal}
    (h : (α : EReal) + β + t ≤ z + β + t') (hg : t + g' = t' + g) : (α : EReal) + g ≤ z + g' := by
  induction z with
  | bot => simp [← EReal.coe_add] at h
  | top => simp
  | coe z =>
    norm_cast at h ⊢
    linarith

private theorem ne_bot_and_ne_top_of_add {a b : EReal} (hb : a + b ≠ ⊥) (ht : a + b ≠ ⊤) :
    (a ≠ ⊥ ∧ a ≠ ⊤) ∧ b ≠ ⊥ ∧ b ≠ ⊤ := by
  induction a <;> induction b <;> simp_all

/-- If `a` and `b` are not much below `α` and `β` and `a + b` is not much above `α + β`, then `a`
and `b` are finite and not much above `α` and `β`. -/
private theorem finite_and_le_of_add_le {a b : EReal} {α β t δ : ℝ}
    (ha : ((α - δ : ℝ) : EReal) < a) (hb : ((β - δ : ℝ) : EReal) < b)
    (h : a + b + t ≤ (α : EReal) + β) (ht : -δ ≤ t) :
    ((a ≠ ⊥ ∧ a ≠ ⊤) ∧ b ≠ ⊥ ∧ b ≠ ⊤) ∧ a ≤ (α : EReal) + ((2 * δ : ℝ) : EReal) ∧
      b ≤ (β : EReal) + ((2 * δ : ℝ) : EReal) := by
  induction a with
  | bot => simp at ha
  | top => induction b <;> simp_all [← EReal.coe_add]
  | coe a =>
    induction b with
    | bot => simp at hb
    | top => simp [← EReal.coe_add] at h
    | coe b =>
      refine ⟨by simp, ?_⟩
      norm_cast at ha hb h ⊢
      constructor <;> linarith

/-- On the diagonal the localizing term dominates `ε * ‖y - u‖` off the open ball. -/
private theorem mem_ball_of_map_sub_eq_zero (T : E →L[ℝ] H) {M ε ρ : ℝ}
    (hT : ∀ z, ‖z‖ ≤ M * ‖T z‖) (hε : 0 < ε) (hρ : 0 < ρ)
    (h₂ : LowerSemicontinuousOn f₂ (closedBall u ρ)) {c : ℝ}
    (hv : ∀ y ∈ closedBall u ρ, ((c + (v (y - u) - ε * ‖y - u‖) : ℝ) : EReal) ≤ f₁ y + f₂ y)
    {y y' : E} (hy : y ∈ closedBall u ρ) (h0 : T (y - y') = 0)
    (hle : f₁ y + f₂ y' +
      ((2 * ε * M ^ 2 / ρ * ‖T (y - u)‖ ^ 2 - v (y - u) : ℝ) : EReal) ≤ c) :
    y ∈ ball u ρ ∧ y' ∈ ball u ρ := by
  have h1 := hT (y - y')
  rw [h0, norm_zero, mul_zero, ← dist_eq_norm] at h1
  have hins : Inseparable y y' := Metric.inseparable_iff.2 (h1.antisymm dist_nonneg)
  have hy'u : dist y' u = dist y u := ((hins.symm.prod (.refl u)).map continuous_dist).eq
  -- a lower semicontinuous function has the same value at inseparable points
  have hf : f₂ y ≤ f₂ y' := le_of_forall_lt fun b hb ↦
    by
    have h := h₂ y hy b hb
    rw [nhdsWithin, hins.nhds_eq] at h
    exact h.self_of_nhdsWithin (hy'u.trans_le hy)
  have h2 := (add_le_add_left ((hv y hy).trans (add_le_add_right hf _)) _).trans hle
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  have h3 : 2 * ε * M ^ 2 / ρ * ‖T (y - u)‖ ^ 2 ≤ ε * ‖y - u‖ := by linarith
  have h4 : ‖y - u‖ ^ 2 ≤ M ^ 2 * ‖T (y - u)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hT _) 2
  have h5 : ‖y - u‖ < ρ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ] at h3
    by_contra! hge
    nlinarith [mul_le_mul_of_nonneg_left h4 hε.le, mul_pos hε (hρ.trans_le hge),
      mul_le_mul_of_nonneg_left hge (mul_pos hε (hρ.trans_le hge)).le]
  have h6 := mem_ball_iff_norm.2 h5
  exact ⟨h6, mem_ball.2 (hy'u.trans_lt (mem_ball.1 h6))⟩

/-- The decoupled minimization. The function `f₁ y₁ + f₂ y₂ - v (y₁ - u)` with a quadratic term
that localizes at `u` and a penalty for `y₁ ≠ y₂` has a minimum over `B × B`, `B` the closed ball of
radius `ρ` about `u`, at a point of the open balls. -/
private theorem exists_isMinOn_decoupled [FiniteDimensional ℝ E] (T : E →L[ℝ] H) {M ε ρ : ℝ}
    (hT : ∀ z, ‖z‖ ≤ M * ‖T z‖) (hε : 0 < ε) (hρ : 0 < ρ)
    (h₁ : LowerSemicontinuousOn f₁ (closedBall u ρ))
    (h₂ : LowerSemicontinuousOn f₂ (closedBall u ρ)) {c : ℝ} (hc : f₁ u + f₂ u = c)
    (hv : ∀ y ∈ closedBall u ρ, ((c + (v (y - u) - ε * ‖y - u‖) : ℝ) : EReal) ≤ f₁ y + f₂ y) :
    ∃ r > 0, ∃ a ∈ ball u ρ, ∃ b ∈ ball u ρ, ∀ y₁ ∈ closedBall u ρ, ∀ y₂ ∈ closedBall u ρ,
      f₁ a + f₂ b + ((2 * ε * M ^ 2 / ρ * ‖T (a - u)‖ ^ 2 - v (a - u) + r * ‖T (a - b)‖ ^ 2 : ℝ) :
        EReal) ≤ f₁ y₁ + f₂ y₂ +
          ((2 * ε * M ^ 2 / ρ * ‖T (y₁ - u)‖ ^ 2 - v (y₁ - u) + r * ‖T (y₁ - y₂)‖ ^ 2 : ℝ) :
            EReal) := by
  set B := closedBall u ρ
  set s := 2 * ε * M ^ 2 / ρ
  have hu : u ∈ B := mem_closedBall_self hρ.le
  have hb₁ (y : E) (hy : y ∈ B) : f₁ y ≠ ⊥ := fun h ↦
    EReal.coe_ne_bot _ (le_bot_iff.1 (by simpa only [h, EReal.bot_add] using hv y hy))
  have hb₂ (y : E) (hy : y ∈ B) : f₂ y ≠ ⊥ := fun h ↦
    EReal.coe_ne_bot _ (le_bot_iff.1 (by simpa only [h, EReal.add_bot] using hv y hy))
  have hK : IsCompact (B ×ˢ B) := (isCompact_closedBall_of_finiteDimensional u ρ).prod
    (isCompact_closedBall_of_finiteDimensional u ρ)
  have hsum : LowerSemicontinuousOn (fun p : E × E ↦ f₁ p.1 + f₂ p.2) (B ×ˢ B) :=
    LowerSemicontinuousOn.add' (h₁.comp continuousOn_fst mapsTo_fst_prod)
      (h₂.comp continuousOn_snd mapsTo_snd_prod) fun p hp ↦
        EReal.continuousAt_add (.inr (hb₂ _ hp.2)) (.inl (hb₁ _ hp.1))
  have hadd {F : E × E → EReal} (hF : LowerSemicontinuousOn F (B ×ˢ B)) {g : E × E → ℝ}
      (hg : Continuous g) : LowerSemicontinuousOn (fun p ↦ F p + (g p : EReal)) (B ×ˢ B) :=
    hF.add' ((continuous_coe_real_ereal.comp hg).lowerSemicontinuous.lowerSemicontinuousOn _)
      fun _ _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hbot (p : E × E) (hp : p ∈ B ×ˢ B) (t : ℝ) : f₁ p.1 + f₂ p.2 + (t : EReal) ≠ ⊥ := by
    simp [EReal.add_eq_bot_iff, hb₁ _ hp.1, hb₂ _ hp.2]
  have hΨ := hadd hsum (g := fun p ↦ s * ‖T (p.1 - u)‖ ^ 2 - v (p.1 - u)) (by fun_prop)
  have hdiag : ∀ p ∈ B ×ˢ B, ‖T (p.1 - p.2)‖ ^ 2 = 0 →
      f₁ p.1 + f₂ p.2 + ((s * ‖T (p.1 - u)‖ ^ 2 - v (p.1 - u) : ℝ) : EReal) ≤ c →
        p ∈ ball u ρ ×ˢ ball u ρ := by
    rintro ⟨y, y'⟩ ⟨hy, -⟩ h0 hle
    exact mem_ball_of_map_sub_eq_zero T hT hε hρ h₂ hv hy (by simpa using h0) hle
  obtain ⟨r, hr, hU⟩ := hΨ.exists_forall_mem_of_add_coe_mul_le (c := c)
    (d := fun p ↦ ‖T (p.1 - p.2)‖ ^ 2) hK (fun p hp ↦ hbot p hp _) (by fun_prop)
    (fun _ _ ↦ sq_nonneg _) (isOpen_ball.prod isOpen_ball : IsOpen (ball u ρ ×ˢ ball u ρ)) hdiag
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := (hadd hΨ (g := fun p ↦ r * ‖T (p.1 - p.2)‖ ^ 2)
    (by fun_prop)).exists_isMinOn ⟨(u, u), mk_mem_prod hu hu⟩ hK
  have hab' := hU (a, b) hab ((isMinOn_iff.1 hmin (u, u) (mk_mem_prod hu hu)).trans_eq
    (by simp [hc]))
  refine ⟨r, hr, a, hab'.1, b, hab'.2, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  simpa only [add_assoc, ← EReal.coe_add] using isMinOn_iff.1 hmin (y₁, y₂) ⟨hy₁, hy₂⟩

/-- Fermat's rule in each variable at a minimizer of the decoupled function. -/
private theorem mem_regularSubdiff_of_isMinOn_decoupled (T : E →L[ℝ] H) {s r ρ : ℝ} {a b : E}
    (ha : a ∈ ball u ρ) (hb : b ∈ ball u ρ) (ha' : f₁ a ≠ ⊥ ∧ f₁ a ≠ ⊤) (hb' : f₂ b ≠ ⊥ ∧ f₂ b ≠ ⊤)
    (hmin : ∀ y₁ ∈ closedBall u ρ, ∀ y₂ ∈ closedBall u ρ,
      f₁ a + f₂ b + ((s * ‖T (a - u)‖ ^ 2 - v (a - u) + r * ‖T (a - b)‖ ^ 2 : ℝ) : EReal) ≤
        f₁ y₁ + f₂ y₂ + ((s * ‖T (y₁ - u)‖ ^ 2 - v (y₁ - u) + r * ‖T (y₁ - y₂)‖ ^ 2 : ℝ) :
          EReal)) :
    v - (2 * s) • (innerSL ℝ (T (a - u))).comp T - (2 * r) • (innerSL ℝ (T (a - b))).comp T ∈
        regularSubdiff f₁ a ∧
      (2 * r) • (innerSL ℝ (T (a - b))).comp T ∈ regularSubdiff f₂ b := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, (α : EReal) = f₁ a := ⟨_, EReal.coe_toReal ha'.2 ha'.1⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, (β : EReal) = f₂ b := ⟨_, EReal.coe_toReal hb'.2 hb'.1⟩
  have hnear {z : E} (hz : z ∈ ball u ρ) : ∀ᶠ y in 𝓝 z, y ∈ closedBall u ρ :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  constructor
  · have hg := ((hasFDerivAt_mul_norm_map_sub_sq T s u a).sub
      (v.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const u))).add
        (hasFDerivAt_mul_norm_map_sub_sq T r b a)
    have h := neg_mem_regularSubdiff_of_isLocalMin_add (f := f₁) ?_ hg ha'.1 ha'.2
    · convert h using 1
      ext z
      simp
      ring
    · filter_upwards [hnear ha] with y hy
      have := hmin y hy b (ball_subset_closedBall hb)
      rw [← hα, ← hβ] at this
      rw [← hα]
      exact coe_add_coe_le_of_add_le this (add_comm _ _)
  · have h := neg_mem_regularSubdiff_of_isLocalMin_add (f := f₂) ?_
      (hasFDerivAt_mul_norm_map_sub_sq T r a b) hb'.1 hb'.2
    · convert h using 1
      ext z
      simp
      ring
    · filter_upwards [hnear hb] with y hy
      have := hmin a (ball_subset_closedBall ha) y hy
      rw [← hα, ← hβ, add_comm (α : EReal), add_comm (α : EReal)] at this
      rw [← hβ]
      refine coe_add_coe_le_of_add_le this ?_
      have hflip (z : E) : ‖T (a - z)‖ = ‖T (z - a)‖ := by rw [← neg_sub, map_neg, norm_neg]
      rw [hflip b, hflip y]
      ring

/-- The derivative of the localizing term is small. -/
private theorem norm_smul_innerSL_comp_le (T : E →L[ℝ] H) {M ρ η : ℝ} (hMT : ‖T‖ ≤ M) (hη : 0 ≤ η)
    {z : E} (hz : ‖z‖ ≤ ρ) :
    ‖(2 * (2 * (η / (4 * M ^ 4)) * M ^ 2 / ρ)) • (innerSL ℝ (T z)).comp T‖ ≤ η := by
  rcases ((norm_nonneg _).trans hMT).eq_or_lt with rfl | hM
  · simpa
  rcases ((norm_nonneg _).trans hz).eq_or_lt with rfl | hρ
  · simpa
  have hTz : ‖T z‖ ≤ M * ρ := T.le_of_opNorm_le_of_le hMT hz
  have h1 : ‖(innerSL ℝ (T z)).comp T‖ ≤ M * ρ * M := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_mul hTz hMT (norm_nonneg _) (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp
  ring

/-- **The approximate sum rule.** Let `v` be a regular subgradient of `f₁ + f₂` at `u`, a point of a
finite-dimensional space, with `f₁` and `f₂` lower semicontinuous near `u`. For every `η > 0` there
are regular subgradients `w₁` of `f₁` at `u₁` and `w₂` of `f₂` at `u₂` with `‖w₁ + w₂ - v‖ ≤ η`, at
points `uᵢ` within `η` of `u` whose values satisfy `fᵢ uᵢ ≤ fᵢ u + η`. -/
theorem exists_mem_regularSubdiff_norm_add_sub_le [FiniteDimensional ℝ E]
    (h₁ : ∀ᶠ y in 𝓝 u, LowerSemicontinuousAt f₁ y) (h₂ : ∀ᶠ y in 𝓝 u, LowerSemicontinuousAt f₂ y)
    (hv : v ∈ regularSubdiff (f₁ + f₂) u) {η : ℝ} (hη : 0 < η) :
    ∃ u₁ u₂ : E, ∃ w₁ ∈ regularSubdiff f₁ u₁, ∃ w₂ ∈ regularSubdiff f₂ u₂,
      dist u₁ u ≤ η ∧ dist u₂ u ≤ η ∧ f₁ u₁ ≤ f₁ u + (η : EReal) ∧ f₂ u₂ ≤ f₂ u + (η : EReal) ∧
        ‖w₁ + w₂ - v‖ ≤ η := by
  obtain ⟨hb, ht, hv⟩ := mem_regularSubdiff_iff.1 hv
  simp only [Pi.add_apply] at hb ht hv
  obtain ⟨⟨hb₁, ht₁⟩, hb₂, ht₂⟩ := ne_bot_and_ne_top_of_add hb ht
  obtain ⟨α, hα⟩ : ∃ α : ℝ, (α : EReal) = f₁ u := ⟨_, EReal.coe_toReal ht₁ hb₁⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, (β : EReal) = f₂ u := ⟨_, EReal.coe_toReal ht₂ hb₂⟩
  obtain ⟨_, T, M, hM, hTM, hMT⟩ := exists_euclidean_norm_le E
  have hε : 0 < η / (4 * M ^ 4) := by positivity
  have hlow {f : E → EReal} {γ : ℝ} (hγ : (γ : EReal) = f u)
      (h : ∀ᶠ y in 𝓝 u, LowerSemicontinuousAt f y) :
      ∀ᶠ y in 𝓝 u, ((γ - η / 2 : ℝ) : EReal) < f y :=
    h.self_of_nhds _ ((EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq hγ)
  obtain ⟨ρ, hρ, hρη, hρv, hball⟩ := exists_radius (N := ‖v‖)
    ((h₁.and h₂).and ((hv _ hε).and ((hlow hα h₁).and (hlow hβ h₂)))) (half_pos hη)
  obtain ⟨r, hr, a, ha, b, hb, hmin⟩ := exists_isMinOn_decoupled (v := v) (c := α + β)
    T hTM hε hρ
    (fun y hy ↦ (hball y hy).1.1.lowerSemicontinuousWithinAt _)
    (fun y hy ↦ (hball y hy).1.2.lowerSemicontinuousWithinAt _)
    (by rw [EReal.coe_add, hα, hβ]) fun y hy ↦ by
      have := (hball y hy).2.1
      rwa [← hα, ← hβ, ← EReal.coe_add, ← EReal.coe_add] at this
  set t := 2 * (η / (4 * M ^ 4)) * M ^ 2 / ρ
  have hau : ‖a - u‖ < ρ := mem_ball_iff_norm.1 ha
  have hmin' := hmin u (mem_closedBall_self hρ.le) u (mem_closedBall_self hρ.le)
  rw [← hα, ← hβ] at hmin'
  simp only [sub_self, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, EReal.coe_zero] at hmin'
  have hfa := (hball a (ball_subset_closedBall ha)).2.2.1
  have hfb := (hball b (ball_subset_closedBall hb)).2.2.2
  have hva : -(η / 2) ≤ t * ‖T (a - u)‖ ^ 2 - v (a - u) + r * ‖T (a - b)‖ ^ 2 := by
    have h1 : v (a - u) ≤ η / 2 := (le_abs_self _).trans ((v.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hau.le (norm_nonneg v)).trans hρv))
    have h2 : 0 ≤ t * ‖T (a - u)‖ ^ 2 := by positivity
    have h3 : 0 ≤ r * ‖T (a - b)‖ ^ 2 := by positivity
    linarith
  obtain ⟨hfin, hvals⟩ := finite_and_le_of_add_le hfa hfb hmin' hva
  rw [hα, hβ, mul_div_cancel₀ η two_ne_zero] at hvals
  obtain ⟨hw₁, hw₂⟩ :=
    mem_regularSubdiff_of_isMinOn_decoupled T ha hb hfin.1 hfin.2 hmin
  refine ⟨a, b, _, hw₁, _, hw₂, (mem_ball.1 ha).le.trans (hρη.trans (half_le_self hη.le)),
    (mem_ball.1 hb).le.trans (hρη.trans (half_le_self hη.le)), hvals.1, hvals.2, ?_⟩
  rw [sub_add_cancel, sub_sub_cancel_left, norm_neg]
  exact norm_smul_innerSL_comp_le _ hMT hη.le hau.le

end Fuzzy

/-! ### The sum rule -/

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f f₁ f₂ : E → EReal} {x : E}
  {v : StrongDual ℝ E}

/-- Membership in the horizon subdifferential from sequences whose scalars are positive only from
some index on. -/
private theorem mem_horizonSubdiff_of_tendsto {a : ℕ → E} {p : ℕ → StrongDual ℝ E} {c : ℕ → ℝ}
    (hfin : f x ≠ ⊥ ∧ f x ≠ ⊤) (hp : ∀ n, p n ∈ regularSubdiff f (a n))
    (ha : Tendsto a atTop (𝓝 x)) (hfa : Tendsto (fun n ↦ f (a n)) atTop (𝓝 (f x)))
    (hc : ∀ᶠ n in atTop, 0 < c n) (hc0 : Tendsto c atTop (𝓝 0))
    (hv : Tendsto (fun n ↦ c n • p n) atTop (𝓝 v)) : v ∈ horizonSubdiff f x :=
  mem_horizonSubdiff_iff_mem_closure.2 ⟨hfin.1, hfin.2, mem_closure_of_tendsto
    (ha.prodMk_nhds (hfa.prodMk_nhds (hc0.prodMk_nhds hv)))
    (hc.mono fun n hn ↦ ⟨rfl, hn, p n, hp n, rfl⟩)⟩

variable [FiniteDimensional ℝ E]

/-- Under the qualification condition, scaled regular subgradients of `f₁` and `f₂` with convergent
sums have a convergent subsequence: otherwise their directions would converge to an opposite pair of
horizon subgradients of norm `1`. -/
private theorem exists_subseq_tendsto_smul
    (hq : ∀ v ∈ horizonSubdiff f₁ x, -v ∈ horizonSubdiff f₂ x → v = 0)
    (hfin₁ : f₁ x ≠ ⊥ ∧ f₁ x ≠ ⊤) (hfin₂ : f₂ x ≠ ⊥ ∧ f₂ x ≠ ⊤) {a b : ℕ → E}
    {p q : ℕ → StrongDual ℝ E} {c : ℕ → ℝ} {c₀ : ℝ} (hp : ∀ n, p n ∈ regularSubdiff f₁ (a n))
    (hq' : ∀ n, q n ∈ regularSubdiff f₂ (b n)) (ha : Tendsto a atTop (𝓝 x))
    (hb : Tendsto b atTop (𝓝 x)) (hfa : Tendsto (fun n ↦ f₁ (a n)) atTop (𝓝 (f₁ x)))
    (hfb : Tendsto (fun n ↦ f₂ (b n)) atTop (𝓝 (f₂ x)))
    (hc₀ : Tendsto c atTop (𝓝 c₀)) (hv : Tendsto (fun n ↦ c n • (p n + q n)) atTop (𝓝 v)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w, Tendsto (fun n ↦ c (φ n) • p (φ n)) atTop (𝓝 w) := by
  have : ProperSpace (StrongDual ℝ E) := ⟨isCompact_closedBall_of_finiteDimensional⟩
  by_cases hR : ∃ R, ∃ᶠ n in atTop, c n • p n ∈ closedBall (0 : StrongDual ℝ E) R
  · obtain ⟨R, hR⟩ := hR
    obtain ⟨w, -, φ, hφ, hw⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall hR
    exact ⟨φ, hφ, w, hw⟩
  exfalso
  push Not at hR
  set N : ℕ → ℝ := fun n ↦ ‖c n • p n‖ with hN
  have hNtop : Tendsto N atTop atTop := tendsto_atTop.2 fun R ↦ (hR R).mono fun n hn ↦ by
    simpa [hN] using (not_le.1 (mt mem_closedBall_zero_iff.2 hn)).le
  have hN0 := hNtop.eventually_gt_atTop 0
  have hinv : Tendsto (fun n ↦ (N n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNtop
  have hcN : Tendsto (fun n ↦ (N n)⁻¹ * |c n|) atTop (𝓝 0) := by simpa using hinv.mul hc₀.abs
  have hcN0 : ∀ᶠ n in atTop, 0 < (N n)⁻¹ * |c n| := hN0.mono fun n hn ↦
    mul_pos (inv_pos.2 hn) (abs_pos.2 fun h ↦ hn.ne' (by simp [hN, h]))
  obtain ⟨e, he, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded
    (s := sphere (0 : StrongDual ℝ E) 1) (x := fun n ↦ ((N n)⁻¹ * |c n|) • p n) isBounded_sphere
    (hN0.mono fun n hn ↦ by
      rw [mem_sphere_zero_iff_norm, mul_smul, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
        norm_smul, norm_abs_eq_norm, ← norm_smul]
      exact inv_mul_cancel₀ hn.ne').frequently
  rw [isClosed_sphere.closure_eq, mem_sphere_zero_iff_norm] at he
  have hφ' := hφ.tendsto_atTop
  have hsum : Tendsto (fun n ↦ ((N n)⁻¹ * |c n|) • (p n + q n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa only [mul_smul, norm_smul, norm_abs_eq_norm, zero_smul, norm_zero] using
      (hinv.smul hv).norm
  have hq0 : Tendsto (fun n ↦ ((N (φ n))⁻¹ * |c (φ n)|) • q (φ n)) atTop (𝓝 (-e)) := by
    have h := (hsum.comp hφ').sub hlim
    rw [zero_sub] at h
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, smul_add, add_sub_cancel_left]
  have h0 := hq e
    (mem_horizonSubdiff_of_tendsto hfin₁ (fun n ↦ hp (φ n)) (ha.comp hφ') (hfa.comp hφ')
      (hφ'.eventually hcN0) (hcN.comp hφ') hlim)
    (mem_horizonSubdiff_of_tendsto hfin₂ (fun n ↦ hq' (φ n)) (hb.comp hφ') (hfb.comp hφ')
      (hφ'.eventually hcN0) (hcN.comp hφ') hq0)
  simp [h0] at he

/-- The common part of the two sum rules. -/
private theorem exists_seq_of_tendsto_smul (h₁ : ∀ᶠ y in 𝓝 x, LowerSemicontinuousAt f₁ y)
    (h₂ : ∀ᶠ y in 𝓝 x, LowerSemicontinuousAt f₂ y)
    (hq : ∀ v ∈ horizonSubdiff f₁ x, -v ∈ horizonSubdiff f₂ x → v = 0)
    (hfin₁ : f₁ x ≠ ⊥ ∧ f₁ x ≠ ⊤) (hfin₂ : f₂ x ≠ ⊥ ∧ f₂ x ≠ ⊤) {u : ℕ → E}
    {w : ℕ → StrongDual ℝ E} {c : ℕ → ℝ} {c₀ : ℝ} (hw : ∀ n, w n ∈ regularSubdiff (f₁ + f₂) (u n))
    (hu : Tendsto u atTop (𝓝 x)) (hfu : Tendsto (fun n ↦ (f₁ + f₂) (u n)) atTop (𝓝 ((f₁ + f₂) x)))
    (hc₀ : Tendsto c atTop (𝓝 c₀)) (hv : Tendsto (fun n ↦ c n • w n) atTop (𝓝 v)) :
    ∃ v₁ v₂ : StrongDual ℝ E, v₁ + v₂ = v ∧ ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧
      (∃ a : ℕ → E, ∃ p : ℕ → StrongDual ℝ E, (∀ n, p n ∈ regularSubdiff f₁ (a n)) ∧
        Tendsto a atTop (𝓝 x) ∧ Tendsto (fun n ↦ f₁ (a n)) atTop (𝓝 (f₁ x)) ∧
          Tendsto (fun n ↦ c (ψ n) • p n) atTop (𝓝 v₁)) ∧
      ∃ b : ℕ → E, ∃ q : ℕ → StrongDual ℝ E, (∀ n, q n ∈ regularSubdiff f₂ (b n)) ∧
        Tendsto b atTop (𝓝 x) ∧ Tendsto (fun n ↦ f₂ (b n)) atTop (𝓝 (f₂ x)) ∧
          Tendsto (fun n ↦ c (ψ n) • q n) atTop (𝓝 v₂) := by
  set η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hη (n : ℕ) : 0 < η n := by positivity
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- drop the finitely many `n` for which `u n` is not close to `x`
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (hu.eventually (h₁.eventually_nhds.and h₂.eventually_nhds))
  have hm' (n : ℕ) := hm (n + m) (Nat.le_add_left m n)
  have hshift := tendsto_add_atTop_nat m
  choose a b p hp q hq' hau hbu hfa hfb hpq using fun n ↦
    exists_mem_regularSubdiff_norm_add_sub_le (hm' n).1 (hm' n).2 (hw (n + m)) (hη n)
  have hux := hu.comp hshift
  have hclose {a : ℕ → E} (h : ∀ n, dist (a n) (u (n + m)) ≤ η n) : Tendsto a atTop (𝓝 x) :=
    (tendsto_iff_of_dist (squeeze_zero (fun _ ↦ dist_nonneg) h hη0)).2 hux
  -- the values
  have hfu' : Tendsto (fun n ↦ f₁ (u (n + m)) + f₂ (u (n + m))) atTop (𝓝 (f₁ x + f₂ x)) :=
    hfu.comp hshift
  have hfu₁ := h₁.self_of_nhds.tendsto_of_tendsto_add h₂.self_of_nhds hfin₂.1 hfin₂.2 hux hfu'
  have hfu₂ := h₂.self_of_nhds.tendsto_of_tendsto_add h₁.self_of_nhds hfin₁.1 hfin₁.2 hux
    (by simpa only [Function.comp_apply, add_comm] using hfu')
  have ha := hclose hau
  have hb := hclose hbu
  have hfa' := h₁.self_of_nhds.tendsto_of_eventually_le_add ha hfu₁ hη0 (.of_forall hfa)
  have hfb' := h₂.self_of_nhds.tendsto_of_eventually_le_add hb hfu₂ hη0 (.of_forall hfb)
  -- the subgradients
  have hc' := hc₀.comp hshift
  have hpq' : Tendsto (fun n ↦ c (n + m) • (p n + q n)) atTop (𝓝 v) := by
    have h0 : Tendsto (fun n ↦ p n + q n - w (n + m)) atTop (𝓝 0) :=
      squeeze_zero_norm hpq hη0
    have h := (hc'.smul h0).add (hv.comp hshift)
    rw [smul_zero, zero_add] at h
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, ← smul_add, sub_add_cancel]
  obtain ⟨φ, hφ, v₁, hv₁⟩ := exists_subseq_tendsto_smul hq hfin₁ hfin₂ hp hq' ha hb hfa' hfb'
    hc' hpq'
  have hφ' := hφ.tendsto_atTop
  refine ⟨v₁, v - v₁, add_sub_cancel _ _, fun n ↦ φ n + m, hshift.comp hφ',
    ⟨a ∘ φ, p ∘ φ, fun n ↦ hp _, ha.comp hφ', hfa'.comp hφ', hv₁⟩,
    b ∘ φ, q ∘ φ, fun n ↦ hq' _, hb.comp hφ', hfb'.comp hφ', ?_⟩
  refine ((hpq'.comp hφ').sub hv₁).congr fun n ↦ ?_
  simp only [Function.comp_apply, smul_add, add_sub_cancel_left]

/-- **The sum rule.** Let `f₁` and `f₂` be lower semicontinuous near `x`, a point of a
finite-dimensional space, and let no nonzero `v` satisfy both `v ∈ ∂^∞f₁(x)` and `-v ∈ ∂^∞f₂(x)`.
Then every limiting subgradient of `f₁ + f₂` at `x` is the sum of a limiting subgradient of `f₁` and
one of `f₂`, and every horizon subgradient of `f₁ + f₂` at `x` is the sum of a horizon subgradient
of `f₁` and one of `f₂`. -/
theorem limitingSubdiff_add_subset (h₁ : ∀ᶠ y in 𝓝 x, LowerSemicontinuousAt f₁ y)
    (h₂ : ∀ᶠ y in 𝓝 x, LowerSemicontinuousAt f₂ y)
    (hq : ∀ v ∈ horizonSubdiff f₁ x, -v ∈ horizonSubdiff f₂ x → v = 0) :
    limitingSubdiff (f₁ + f₂) x ⊆ limitingSubdiff f₁ x + limitingSubdiff f₂ x ∧
      horizonSubdiff (f₁ + f₂) x ⊆ horizonSubdiff f₁ x + horizonSubdiff f₂ x := by
  constructor <;> intro v hv
  · obtain ⟨hb, ht, u, w, hw, hu, hfu, hlim⟩ := mem_limitingSubdiff_iff.1 hv
    obtain ⟨hfin₁, hfin₂⟩ := ne_bot_and_ne_top_of_add hb ht
    obtain ⟨v₁, v₂, rfl, ψ, -, ⟨a, p, hp, ha, hfa, hv₁⟩, b, q, hq', hb, hfb, hv₂⟩ :=
      exists_seq_of_tendsto_smul (c := fun _ ↦ 1) h₁ h₂ hq hfin₁ hfin₂ hw hu hfu
        tendsto_const_nhds (by simpa using hlim)
    simp only [one_smul] at hv₁ hv₂
    exact add_mem_add (mem_limitingSubdiff_iff.2 ⟨hfin₁.1, hfin₁.2, a, p, hp, ha, hfa, hv₁⟩)
      (mem_limitingSubdiff_iff.2 ⟨hfin₂.1, hfin₂.2, b, q, hq', hb, hfb, hv₂⟩)
  · obtain ⟨hb, ht, u, w, c, hcw, hc, hu, hfu, hlim⟩ := mem_horizonSubdiff_iff.1 hv
    obtain ⟨hfin₁, hfin₂⟩ := ne_bot_and_ne_top_of_add hb ht
    obtain ⟨v₁, v₂, rfl, ψ, hψ, ⟨a, p, hp, ha, hfa, hv₁⟩, b, q, hq', hb, hfb, hv₂⟩ :=
      exists_seq_of_tendsto_smul h₁ h₂ hq hfin₁ hfin₂ (fun n ↦ (hcw n).2) hu hfu
        hc hlim
    have hpos : ∀ᶠ n in atTop, 0 < c (ψ n) := .of_forall fun n ↦ (hcw _).1
    exact add_mem_add
      (mem_horizonSubdiff_of_tendsto hfin₁ hp ha hfa hpos (hc.comp hψ) hv₁)
      (mem_horizonSubdiff_of_tendsto hfin₂ hq' hb hfb hpos (hc.comp hψ) hv₂)

end TauCeti
