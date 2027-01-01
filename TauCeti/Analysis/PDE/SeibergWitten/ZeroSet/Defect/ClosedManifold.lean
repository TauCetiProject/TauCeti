/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.ClosedManifold
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.Energy
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Hermitian
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Norm
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmallBalls

/-!
# Density of the defect energy on a closed symplectic four-manifold

Let `M` be a closed four-manifold with a symplectic form `ω`, a compatible almost complex structure
`J` and the metric they define. A solution of the Seiberg–Witten equations perturbed by `r ω` has a
normalized spinor `χ = α + β`, with `α` on the canonical line, and a real curvature form `F`, and
its defect energy is `E_r(B) = (r / 4) ∫_B |1 - |α|² - |β|²|`
(`TauCeti.SeibergWitten.defectMeasure`). Taubes's coarse estimates say that, with
`w₊ = max (1 - |α|²) 0` and a constant `K` independent of `r` and of the solution,

* `⟨ω, F⟩ / 2 = (r / 8) (1 - |α|² + |β|²) + O(1)`,
* `|α|² + |β|² ≤ 1 + K / r` and `r |β|² ≤ K`,
* `|F⁺| ≤ (r / (4 √2)) w₊ + K` and `|F⁻| ≤ (r / (4 √2)) (1 + K / √r) w₊ + K`

(`TauCeti.SeibergWitten.IsCoarselyBounded`). This file deduces that the defect energy is
two-dimensional at the scales above `r^(-1/2)`, with constants independent of `r` and of the
solution:

* `E_r(B_σ(z)) ≤ b σ²` for `σ ≥ c₀ / √r` at every point `z`, if the total defect energy is bounded;
* `E_r(B_σ(z)) ≥ a σ²` for `c₀ / √r ≤ σ ≤ σ₀` at every point `z` with `|α(z)|² ≤ s₀ < 1`, such as a
  zero of `α`, if `|α|` grows at most at the rate `K √r` away from `z`;
* the set `{|α|² ≤ s₀}` is covered by at most `N / σ²` balls of radius `σ`, for
  `2 c₀ / √r ≤ σ ≤ σ₀`, if the total defect energy is bounded and `|α|` grows at most at the rate
  `K √r` away from every point.

The last two hold for `r ≥ r₀`, and the first for `r ≥ 1`.

The balls are those of the Riemannian distance of `M`.

By the coarse estimates the defect density is a curvature density of `F` in the sense of
`TauCeti.SeibergWitten.IsCurvatureDensity`, with `κ = K / √r`, and the bounds are those of
`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.ClosedManifold`. The lower bound starts at the scale
`c₀ / √r`: there `|α|` stays away from `1`, so the density is at least a multiple of `r` on a ball
of volume at least a multiple of `r⁻²`. The rate of growth of `|α|` is the integrated form of
Taubes's gradient bound `|∇α| ≤ K √r`.

Only the norms of `α` and `β` enter, so for sections of a bundle one takes the real functions
`|α|` and `|β|`.

## Main definitions

* `TauCeti.SeibergWitten.IsCoarselyBounded`: Taubes's coarse estimates.

## Main results

* `TauCeti.SeibergWitten.IsCoarselyBounded.mono`: the constant can be enlarged.
* `TauCeti.SeibergWitten.exists_forall_isCoarselyBounded_add`: a fixed closed form can be added to
  the curvature.
* `TauCeti.SeibergWitten.IsCoarselyBounded.add`: the coarse estimates are stable under a bounded
  change of the curvature form.
* `TauCeti.SeibergWitten.IsCoarselyBounded.norm_le`: the curvature is bounded by the vacuum defect.
* `TauCeti.SeibergWitten.IsCoarselyBounded.isCurvatureDensity`: the defect density is a curvature
  density.
* `TauCeti.SeibergWitten.IsCoarselyBounded.abs_apply_le_mul`: the curvature is `O(r)`.
* `TauCeti.SeibergWitten.exists_forall_ofReal_mul_le_defectMeasure_closedBall`: the lower bound
  `E_r(B_σ(z)) ≥ κ r c σ⁴` where `|1 - |α|² - |β|²| ≥ c`.
* `TauCeti.SeibergWitten.exists_forall_ofReal_div_le_defectMeasure_closedBall`: the lower bound
  `E_r(B_{c₀ / √r}(z)) ≥ c₁ / r` where `α` is small.
* `TauCeti.SeibergWitten.exists_forall_defectMeasure_closedBall_le`: the quadratic upper bound.
* `TauCeti.SeibergWitten.exists_forall_ofReal_mul_sq_le_defectMeasure_closedBall`: the quadratic
  lower bound.
* `TauCeti.SeibergWitten.exists_forall_coveringNumber_le_of_isCoarselyBounded`: the packing bound.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Propositions 3.1 and 3.2, Lemma 3.6).
-/

public section

noncomputable section

open Bundle MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace

namespace TauCeti.SeibergWitten

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {J : SmoothAlmostComplexStructure I M} {o : Manifold.Orientation I M (Fin (2 + 2))}
  {G G' : Type*} [NormedAddCommGroup G] [NormedAddCommGroup G']

/-- **Taubes's coarse estimates.** On an oriented almost Hermitian four-manifold with Kähler form
`ω`, the closed two-form `F` and the fields `α`, `β` satisfy at parameter `r`, with constant `K`,
the estimates of a solution of the Seiberg–Witten equations perturbed by `r ω`, where `F` is its
real curvature form and `χ = α + β` its normalized spinor, with `α` on the canonical line. -/
structure IsCoarselyBounded (hJo : J.IsCompatibleOrientation o) (F : SmoothForm I M ℝ 2)
    (α : M → G) (β : M → G') (r K : ℝ) : Prop where
  /-- The two-form is closed. -/
  isClosed : F.IsClosed
  /-- The component `α` is continuous. -/
  continuous_left : Continuous α
  /-- The component `β` is continuous. -/
  continuous_right : Continuous β
  /-- The projection of the curvature equation to the Kähler form. -/
  abs_inner_div_two_sub_le : ∀ y, |alternatingFormInner (TangentSpace I y) 2
    ((J.kahlerTwoForm hJo.inner_apply_apply).val y) (F.val y) / 2 -
      r / 8 * (1 - ‖α y‖ ^ 2 + ‖β y‖ ^ 2)| ≤ K
  /-- The normalized spinor has `|χ|² ≤ 1 + O(1 / r)`. -/
  norm_sq_add_norm_sq_le : ∀ y, ‖α y‖ ^ 2 + ‖β y‖ ^ 2 ≤ 1 + K / r
  /-- The component off the canonical line has `|β|² = O(1 / r)`. -/
  mul_norm_sq_le : ∀ y, r * ‖β y‖ ^ 2 ≤ K
  /-- The bound on the self-dual part of the curvature. -/
  sqrt_alternatingFormInner_selfDualPart_le : ∀ y, √(alternatingFormInner (TangentSpace I y) 2
    ((SmoothForm.selfDualPart o F).val y) ((SmoothForm.selfDualPart o F).val y)) ≤
      r / (4 * √2) * max (1 - ‖α y‖ ^ 2) 0 + K
  /-- The coarse bound on the anti-self-dual part of the curvature. -/
  sqrt_alternatingFormInner_antiSelfDualPart_le : ∀ y, √(alternatingFormInner (TangentSpace I y) 2
    ((SmoothForm.antiSelfDualPart o F).val y) ((SmoothForm.antiSelfDualPart o F).val y)) ≤
      r / (4 * √2) * (1 + K / √r) * max (1 - ‖α y‖ ^ 2) 0 + K

variable {hJo : J.IsCompatibleOrientation o} {F : SmoothForm I M ℝ 2} {α : M → G} {β : M → G'}
  {r K : ℝ}

/-- The constant of Taubes's coarse estimates can be enlarged. -/
theorem IsCoarselyBounded.mono {K' : ℝ} (h : IsCoarselyBounded hJo F α β r K) (hr : 0 ≤ r)
    (hKK' : K ≤ K') : IsCoarselyBounded hJo F α β r K' where
  isClosed := h.isClosed
  continuous_left := h.continuous_left
  continuous_right := h.continuous_right
  abs_inner_div_two_sub_le y := (h.abs_inner_div_two_sub_le y).trans hKK'
  norm_sq_add_norm_sq_le y := (h.norm_sq_add_norm_sq_le y).trans (by gcongr)
  mul_norm_sq_le y := (h.mul_norm_sq_le y).trans hKK'
  sqrt_alternatingFormInner_selfDualPart_le y :=
    (h.sqrt_alternatingFormInner_selfDualPart_le y).trans (by gcongr)
  sqrt_alternatingFormInner_antiSelfDualPart_le y :=
    (h.sqrt_alternatingFormInner_antiSelfDualPart_le y).trans (by gcongr)

/-- **Taubes's coarse estimates do not see a fixed closed form.** On a compact manifold, adding a
closed two-form `Φ` to `F` keeps Taubes's coarse estimates, with a constant that is larger by an
amount which depends only on `Φ`. -/
theorem exists_forall_isCoarselyBounded_add [CompactSpace M] (hJo : J.IsCompatibleOrientation o)
    {Φ : SmoothForm I M ℝ 2} (hΦ : Φ.IsClosed) :
    ∃ B ≥ 0, ∀ {F : SmoothForm I M ℝ 2} {α : M → G} {β : M → G'} {r K : ℝ}, 0 ≤ r →
      IsCoarselyBounded hJo F α β r K → IsCoarselyBounded hJo (F + Φ) α β r (K + B) := by
  have hbdd (Φ₁ Φ₂ : SmoothForm I M ℝ 2) : ∃ B, ∀ y,
      |alternatingFormInner (TangentSpace I y) 2 (Φ₁.val y) (Φ₂.val y)| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (Φ₁.isSmoothForm.contMDiff_alternatingFormInner Φ₂.isSmoothForm).continuous.continuousOn
    exact ⟨B, fun y ↦ hB y (Set.mem_univ y)⟩
  obtain ⟨B₀, h₀⟩ := hbdd (J.kahlerTwoForm hJo.inner_apply_apply) Φ
  obtain ⟨B₁, h₁⟩ := hbdd (SmoothForm.selfDualPart o Φ) (SmoothForm.selfDualPart o Φ)
  obtain ⟨B₂, h₂⟩ := hbdd (SmoothForm.antiSelfDualPart o Φ) (SmoothForm.antiSelfDualPart o Φ)
  refine ⟨|B₀| + √B₁ + √B₂, by positivity, fun {F α β r K} hr h ↦ ?_⟩
  have hs₁ := Real.sqrt_nonneg B₁
  have hs₂ := Real.sqrt_nonneg B₂
  have hK : K ≤ K + (|B₀| + √B₁ + √B₂) := le_add_of_nonneg_right (by positivity)
  have hm := h.mono hr hK
  refine ⟨h.isClosed.add hΦ, h.continuous_left, h.continuous_right, fun y ↦ ?_,
    hm.norm_sq_add_norm_sq_le, hm.mul_norm_sq_le, fun y ↦ ?_, fun y ↦ ?_⟩
  · have h₃ := abs_le.1 (h.abs_inner_div_two_sub_le y)
    have h₄ := abs_le.1 ((h₀ y).trans (le_abs_self B₀))
    rw [Submodule.coe_add, Pi.add_apply, map_add, abs_le]
    constructor <;> linarith [abs_nonneg B₀]
  · rw [map_add, Submodule.coe_add, Pi.add_apply]
    refine (ContinuousAlternatingMap.sqrt_alternatingFormInner_add_self_le _ _).trans ?_
    linarith [h.sqrt_alternatingFormInner_selfDualPart_le y, abs_nonneg B₀,
      Real.sqrt_le_sqrt ((le_abs_self _).trans (h₁ y))]
  · rw [map_add, Submodule.coe_add, Pi.add_apply]
    refine (ContinuousAlternatingMap.sqrt_alternatingFormInner_add_self_le _ _).trans
      ((add_le_add (h.sqrt_alternatingFormInner_antiSelfDualPart_le y)
        (Real.sqrt_le_sqrt ((le_abs_self _).trans (h₂ y)))).trans ?_)
    have : r / (4 * √2) * (1 + K / √r) * max (1 - ‖α y‖ ^ 2) 0 ≤
        r / (4 * √2) * (1 + (K + (|B₀| + √B₁ + √B₂)) / √r) * max (1 - ‖α y‖ ^ 2) 0 := by gcongr
    linarith [abs_nonneg B₀]

/-- **Taubes's coarse estimates are stable under a bounded change of the curvature form.** If `F`
satisfies them with constant `K` and `F'` is a closed two-form with `|F'| ≤ B`, then `F + F'`
satisfies them with constant `K + B`. -/
theorem IsCoarselyBounded.add {F' : SmoothForm I M ℝ 2} {B : ℝ}
    (h : IsCoarselyBounded hJo F α β r K) (hr : 0 ≤ r) (hF' : F'.IsClosed)
    (hB : ∀ y, √(alternatingFormInner (TangentSpace I y) 2 (F'.val y) (F'.val y)) ≤ B) :
    IsCoarselyBounded hJo (F + F') α β r (K + B) := by
  have hB₀ (y : M) : K ≤ K + B := le_add_of_nonneg_right ((Real.sqrt_nonneg _).trans (hB y))
  refine ⟨h.isClosed.add hF', h.continuous_left, h.continuous_right, fun y ↦ ?_,
    fun y ↦ (h.norm_sq_add_norm_sq_le y).trans (by gcongr; exact hB₀ y),
    fun y ↦ (h.mul_norm_sq_le y).trans (hB₀ y),
    fun y ↦ (SmoothForm.sqrt_alternatingFormInner_selfDualPart_add_le o F F' y).trans ?_,
    fun y ↦ (SmoothForm.sqrt_alternatingFormInner_antiSelfDualPart_add_le o F F' y).trans ?_⟩
  · -- `|⟨ω, F'⟩| ≤ √2 |F'| ≤ 2 B`.
    have hω : √(alternatingFormInner (TangentSpace I y) 2
        ((J.kahlerTwoForm hJo.inner_apply_apply).val y)
        ((J.kahlerTwoForm hJo.inner_apply_apply).val y)) ≤ 2 := by
      have : Fact (finrank ℝ (TangentSpace I y) = 4) := o.fact_finrank_tangentSpace y
      rw [J.alternatingFormInner_kahlerTwoForm_self_eq_two]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hωF' := (ContinuousAlternatingMap.abs_alternatingFormInner_le_sqrt_mul_sqrt
      ((J.kahlerTwoForm hJo.inner_apply_apply).val y) (F'.val y)).trans
        (mul_le_mul hω (hB y) (Real.sqrt_nonneg _) zero_le_two)
    have hF := h.abs_inner_div_two_sub_le y
    rw [SmoothForm.add_toRoughForm, Pi.add_apply, map_add]
    rw [abs_le] at hωF' hF ⊢
    constructor <;> linarith
  · linarith [h.sqrt_alternatingFormInner_selfDualPart_le y, hB y]
  · have h₁ : r / (4 * √2) * (1 + K / √r) * max (1 - ‖α y‖ ^ 2) 0 ≤
        r / (4 * √2) * (1 + (K + B) / √r) * max (1 - ‖α y‖ ^ 2) 0 := by
      gcongr
      exact hB₀ y
    linarith [h.sqrt_alternatingFormInner_antiSelfDualPart_le y, hB y]

/-- **The norm of the curvature is bounded by the vacuum defect**: under Taubes's coarse estimates
with constant `K` at parameter `r ≥ 1`, `|F| ≤ |F⁺| + |F⁻| ≤ (2 + K) (r / 4) w₊ + 2 K` for
`w₊ = max (1 - |α|²) 0`, where `|F|` is the comass. -/
theorem IsCoarselyBounded.norm_le (h : IsCoarselyBounded hJo F α β r K) (hr : 1 ≤ r)
    (hK : 0 ≤ K) (y : M) :
    ‖F.val y‖ ≤ (2 + K) * (r / 4 * max (1 - ‖α y‖ ^ 2) 0) + 2 * K := by
  set w := max (1 - ‖α y‖ ^ 2) 0
  have : 0 ≤ w := le_max_right _ _
  have hn : ‖F.val y‖ ≤ ‖(SmoothForm.selfDualPart o F).val y‖ +
      ‖(SmoothForm.antiSelfDualPart o F).val y‖ := by
    conv_lhs => rw [← SmoothForm.selfDualPart_add_antiSelfDualPart o F, SmoothForm.add_toRoughForm,
      Pi.add_apply]
    exact norm_add_le ((SmoothForm.selfDualPart o F).val y)
      ((SmoothForm.antiSelfDualPart o F).val y)
  have hp := (ContinuousAlternatingMap.norm_le_sqrt_alternatingFormInner_self _).trans
    (h.sqrt_alternatingFormInner_selfDualPart_le y)
  have hm := (ContinuousAlternatingMap.norm_le_sqrt_alternatingFormInner_self _).trans
    (h.sqrt_alternatingFormInner_antiSelfDualPart_le y)
  have hK₁ : K / √r ≤ K := div_le_self hK (Real.one_le_sqrt.2 hr)
  have hcoef : r / (4 * √2) * w ≤ r / 4 * w := by
    gcongr
    linarith [Real.one_lt_sqrt_two]
  calc ‖F.val y‖ ≤ (2 + K / √r) * (r / (4 * √2) * w) + 2 * K := by linarith
    _ ≤ (2 + K) * (r / 4 * w) + 2 * K := by gcongr

/-- **The norm of the curvature is bounded by the defect density**: `|F| ≤ |F⁺| + |F⁻|`, and
`r w₊ / 4 ≤ δ + K / 4`. -/
private theorem IsCoarselyBounded.abs_apply_le (h : IsCoarselyBounded hJo F α β r K) (hr : 1 ≤ r)
    (hK : 0 ≤ K) (y : M) (u v : TangentSpace I y) :
    |F.val y ![u, v]| ≤ ((2 + K) * (r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|) + K * (K + 4)) *
      ‖u‖ * ‖v‖ := by
  have hr0 : 0 < r := by linarith
  have hdefect := div_mul_max_le_div_mul_abs_add (s := ‖α y‖ ^ 2) hr0.le (sq_nonneg ‖β y‖)
  set δ := r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|
  have : 0 ≤ δ := by positivity
  have hrw : r / 4 * max (1 - ‖α y‖ ^ 2) 0 ≤ δ + K / 4 := by linarith [h.mul_norm_sq_le y]
  have hsum : ‖F.val y‖ ≤ (2 + K) * δ + K * (K + 4) := by
    calc ‖F.val y‖ ≤ (2 + K) * (r / 4 * max (1 - ‖α y‖ ^ 2) 0) + 2 * K := h.norm_le hr hK y
      _ ≤ (2 + K) * (δ + K / 4) + 2 * K := by gcongr
      _ ≤ _ := by nlinarith
  have hle := (F.val y).le_opNorm ![u, v]
  rw [Fin.prod_univ_two, Real.norm_eq_abs, ← mul_assoc] at hle
  exact hle.trans (by gcongr <;> simp)

/-- **The defect density is a curvature density.** Under Taubes's coarse estimates with constant
`K` at parameter `r ≥ 1`, the function `δ = (r / 4) |1 - |α|² - |β|²|` is a curvature density of `F`
with constants `κ = K / √r`, `A = 2 + K` and `K (K + 4)`. -/
theorem IsCoarselyBounded.isCurvatureDensity (h : IsCoarselyBounded hJo F α β r K) (hr : 1 ≤ r)
    (hK : 0 ≤ K) :
    IsCurvatureDensity hJo.inner_apply_apply F (fun y ↦ r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|)
      (K / √r) (2 + K) (K * (K + 4)) where
  isClosed := h.isClosed
  continuous := continuous_const.mul ((continuous_const.sub (h.continuous_left.norm.pow 2)).sub
    (h.continuous_right.norm.pow 2)).abs
  nonneg y := by positivity
  le_inner_add y := by
    have := div_mul_abs_one_sub_sub_le_add_of_abs_sub_le (by linarith) hK (sq_nonneg _)
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.norm_sq_add_norm_sq_le y))
      (h.abs_inner_div_two_sub_le y)
    nlinarith
  hermitianForm_apply_self_le y v := by
    have hdim := (o.fact_finrank_tangentSpace y).out
    have : Fact (finrank ℝ (TangentSpace I y) = 4) := ⟨hdim⟩
    obtain ⟨e, he, h₀, h₂⟩ := hJo.exists_frame y
    have hm := h.sqrt_alternatingFormInner_antiSelfDualPart_le y
    rw [ContinuousAlternatingMap.sqrt_alternatingFormInner_self] at hm
    simp only [SmoothForm.coe_antiSelfDualPart, RoughForm.antiSelfDualPart_apply, Pi.smul_apply,
      Pi.sub_apply, RoughForm.hodgeStar_apply, map_smul, map_sub,
      Orientation.alternatingFormEquiv_symm_formHodgeStar] at hm
    have hω := h.abs_inner_div_two_sub_le y
    rw [alternatingFormInner_apply, J.alternatingFormEquiv_symm_kahlerTwoForm] at hω
    have key := hermitianForm_apply_self_le_of_abs_inner_div_two_sub_le h₀ h₂ hdim.symm he hr
      (sq_nonneg ‖β y‖) hK hω (h.mul_norm_sq_le y) hm v
    rw [AlmostComplexStructure.hermitianForm_apply_self, inner_alternatingFormEquiv_symm_ιMulti,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at key
    refine key.trans ?_
    gcongr
    have : K / √2 ≤ K := div_le_self hK Real.one_lt_sqrt_two.le
    nlinarith
  abs_apply_le := h.abs_apply_le hr hK

/-- Under Taubes's coarse estimates with constant `K` at parameter `r ≥ 1`, the curvature is `O(r)`:
`|F(u, v)| ≤ ((2 + K) (1 + K) + K (K + 4)) r |u| |v|`. -/
theorem IsCoarselyBounded.abs_apply_le_mul (h : IsCoarselyBounded hJo F α β r K) (hr : 1 ≤ r)
    (hK : 0 ≤ K) (y : M) (u v : TangentSpace I y) :
    |F.val y ![u, v]| ≤ ((2 + K) * (1 + K) + K * (K + 4)) * r * ‖u‖ * ‖v‖ := by
  refine (h.abs_apply_le hr hK y u v).trans ?_
  have h₁ : |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2| ≤ 1 + K := by
    have h₂ := h.norm_sq_add_norm_sq_le y
    have h₃ : K / r ≤ K := div_le_self hK hr
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖α y‖, sq_nonneg ‖β y‖]
  have h₄ : (2 + K) * (r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|) + K * (K + 4) ≤
      ((2 + K) * (1 + K) + K * (K + 4)) * r := by
    have h₅ : K * (K + 4) ≤ K * (K + 4) * r := le_mul_of_one_le_right (by positivity) hr
    calc _ ≤ (2 + K) * (r * (1 + K)) + K * (K + 4) * r :=
          add_le_add (by gcongr; linarith) h₅
      _ = _ := by ring
  gcongr

end Pointwise

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]
  {G G' : Type*} [NormedAddCommGroup G] [NormedAddCommGroup G']

/-- The spinor is small near a point where `α` is small: if `a₀² ≤ s₀ < 1`, `a ≤ a₀ + K t` with `t`
small and `r b² ≤ K` with `r` large, then `|1 - a² - b²| ≥ (1 - s₀) / 2`. -/
private theorem one_sub_div_two_le_abs_one_sub_sub {K s₀ r a a₀ b t : ℝ} (hK : 0 ≤ K)
    (hs₁ : s₀ < 1) (hr : 0 < r) (hrK : 4 * K ≤ (1 - s₀) * r) (ha : 0 ≤ a)
    (ha₀ : a₀ ^ 2 ≤ s₀) (hat : a ≤ a₀ + K * t) (ht : 0 ≤ t)
    (htK : t * (16 * (K + 1)) ≤ 1 - s₀) (hb : r * b ^ 2 ≤ K) :
    (1 - s₀) / 2 ≤ |1 - a ^ 2 - b ^ 2| := by
  have hs₀ : 0 ≤ s₀ := (sq_nonneg a₀).trans ha₀
  have hb' : b ^ 2 ≤ (1 - s₀) / 4 := by
    refine le_of_mul_le_mul_left (hb.trans ?_) hr
    linarith
  have : K * t ≤ (1 - s₀) / 16 := by nlinarith
  have hKt₀ : 0 ≤ K * t := mul_nonneg hK ht
  have ha₁ : a₀ ≤ 1 := by nlinarith
  have ha' : a ^ 2 ≤ s₀ + (1 - s₀) / 4 := by
    calc a ^ 2 ≤ (a₀ + K * t) ^ 2 := by gcongr
      _ = a₀ ^ 2 + 2 * a₀ * (K * t) + (K * t) * (K * t) := by ring
      _ ≤ s₀ + 2 * 1 * (K * t) + 1 * (K * t) := by
          gcongr
          linarith
      _ ≤ _ := by linarith
  exact le_trans (by linarith) (le_abs_self _)

variable (I M) in
/-- **The defect energy of a ball on which `|χ|²` stays away from `1`.** On a closed Riemannian
four-manifold there are constants `κ, R > 0` such that `E_r(closedBall z σ) ≥ κ r c σ⁴` for every
radius `0 < σ ≤ R`, whenever `|1 - |α|² - |β|²| ≥ c` on the ball. -/
theorem exists_forall_ofReal_mul_le_defectMeasure_closedBall (hE : finrank ℝ E = 4) :
    ∃ κ > 0, ∃ R > 0, ∀ (r c : ℝ), 0 ≤ r → 0 ≤ c → ∀ (α : M → G) (β : M → G') (z : M) (σ : ℝ),
      0 < σ → σ ≤ R → (∀ y ∈ closedBall z σ, c ≤ |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|) →
      ENNReal.ofReal (κ * r * c * σ ^ 4) ≤
        defectMeasure (riemannianVolume I M) r α β (closedBall z σ) := by
  obtain ⟨κ, hκ, R, hR, hvol⟩ :=
    Manifold.exists_pos_mul_rpow_le_riemannianVolume_real_closedBall (I := I) (M := M)
  refine ⟨κ / 4, by positivity, R, hR, fun r c hr hc α β z σ hσ hσR h ↦ ?_⟩
  have hv := hvol z σ hσ hσR
  rw [hE, Real.rpow_natCast] at hv
  rw [defectMeasure_apply]
  refine le_trans ?_ (setLIntegral_mono' measurableSet_closedBall fun y hy ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h y hy) (by positivity : 0 ≤ r / 4)))
  rw [setLIntegral_const, ← ofReal_measureReal (measure_ne_top _ _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hv (by positivity)))

variable (I M) in
/-- **The defect energy at the smallest scale.** Let `M` be a closed Riemannian four-manifold, and
fix `K ≥ 0` and `s₀ < 1`. There are constants `c₀, c₁ > 0` and `r₀ ≥ 1` such that for `r ≥ r₀`
the defect energy of the ball of radius `c₀ / √r` about `z` is at least `c₁ / r`, whenever
`|α(z)|² ≤ s₀`, `|α(y)| ≤ |α(z)| + K √r dist(y, z)` and `r |β|² ≤ K`. -/
theorem exists_forall_ofReal_div_le_defectMeasure_closedBall (hE : finrank ℝ E = 4) {K s₀ : ℝ}
    (hK : 0 ≤ K) (hs₁ : s₀ < 1) :
    ∃ c₀ > 0, ∃ c₁ > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ (α : M → G) (β : M → G') (z : M),
      ‖α z‖ ^ 2 ≤ s₀ → (∀ y, ‖α y‖ ≤ ‖α z‖ + K * √r * dist y z) → (∀ y, r * ‖β y‖ ^ 2 ≤ K) →
      ENNReal.ofReal (c₁ / r) ≤
        defectMeasure (riemannianVolume I M) r α β (closedBall z (c₀ / √r)) := by
  obtain ⟨κ, hκ, R, hR, hball⟩ :=
    exists_forall_ofReal_mul_le_defectMeasure_closedBall I M (G := G) (G' := G') hE
  have hs : 0 < 1 - s₀ := by linarith
  set c₀ := min R ((1 - s₀) / (16 * (K + 1)))
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀, κ * ((1 - s₀) / 2) * c₀ ^ 4, by positivity, max 1 (4 * K / (1 - s₀)),
    le_max_left _ _, fun r hr α β z hz hα hβ ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hrK : 4 * K ≤ (1 - s₀) * r := (div_le_iff₀' hs).1 ((le_max_right _ _).trans hr)
  have hsr : 0 < √r := Real.sqrt_pos.2 hr0
  have hδ (y : M) (hy : y ∈ closedBall z (c₀ / √r)) :
      (1 - s₀) / 2 ≤ |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2| := by
    have hd : √r * dist y z ≤ c₀ := (le_div_iff₀' hsr).1 hy
    refine one_sub_div_two_le_abs_one_sub_sub hK hs₁ hr0 hrK (norm_nonneg _) hz
      ((hα y).trans_eq (by rw [mul_assoc])) (by positivity) ?_ (hβ y)
    exact (le_div_iff₀ (by positivity)).1 (hd.trans (min_le_right _ _))
  refine le_trans (le_of_eq (congrArg _ ?_)) (hball r _ hr0.le (by positivity) α β z (c₀ / √r)
    (by positivity) ((div_le_self hc₀.le (Real.one_le_sqrt.2 hr1)).trans (min_le_left _ _)) hδ)
  have h4 : √r ^ 4 = r ^ 2 := by rw [show √r ^ 4 = (√r ^ 2) ^ 2 by ring, Real.sq_sqrt hr0.le]
  rw [div_pow, h4]
  field_simp

variable {J : SmoothAlmostComplexStructure I M} {o : Manifold.Orientation I M (Fin (2 + 2))}
  (hJo : J.IsCompatibleOrientation o) (hω : (J.kahlerTwoForm hJo.inner_apply_apply).IsClosed)

include hω

/-- **Quadratic upper bound for the defect energy on a closed symplectic four-manifold.** Fix
`K, m ≥ 0` and `c₀ > 0`. There is a constant `b > 0` such that for all `r ≥ 1` and all `F`, `α`, `β`
which satisfy Taubes's coarse estimates with constant `K` and have total defect energy at most `m`,
`E_r(closedBall z σ) ≤ b σ²` for every point `z` and every radius `σ ≥ c₀ / √r`. -/
theorem exists_forall_defectMeasure_closedBall_le {K m c₀ : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hc₀ : 0 < c₀) :
    ∃ b > 0, ∀ r, 1 ≤ r → ∀ (F : SmoothForm I M ℝ 2) (α : M → G) (β : M → G'),
      IsCoarselyBounded hJo F α β r K →
      defectMeasure (riemannianVolume I M) r α β univ ≤ ENNReal.ofReal m →
      ∀ (z : M) (σ : ℝ), c₀ / √r ≤ σ →
        defectMeasure (riemannianVolume I M) r α β (closedBall z σ) ≤
          ENNReal.ofReal (b * σ ^ 2) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ z ↦ isEmptyElim z⟩
  obtain ⟨b, hb, h⟩ := exists_forall_withDensity_closedBall_le hJo.inner_apply_apply hω
    (o.fact_finrank_tangentSpace x₀).out (by positivity : 0 ≤ 2 + K)
    (by positivity : 0 ≤ K * (K + 4)) hK hm hc₀
  refine ⟨b, hb, fun r hr F α β hF ↦ ?_⟩
  simpa only [defectMeasure_def] using h r hr F _ (hF.isCurvatureDensity hr hK)

/-- **Quadratic lower bound for the defect energy on a closed symplectic four-manifold.** Fix
`K ≥ 0` and `s₀ < 1`. There are constants `c₀, a, σ₀ > 0` and `r₀ ≥ 1` such that for all
`r ≥ r₀` and all `F`, `α`, `β` which satisfy Taubes's coarse estimates with constant `K`,
`E_r(closedBall z σ) ≥ a σ²` for `c₀ / √r ≤ σ ≤ σ₀`, at every point `z` with `|α(z)|² ≤ s₀` and
`|α(y)| ≤ |α(z)| + K √r dist(y, z)` for all `y`. -/
theorem exists_forall_ofReal_mul_sq_le_defectMeasure_closedBall {K s₀ : ℝ} (hK : 0 ≤ K)
    (hs₁ : s₀ < 1) :
    ∃ c₀ > 0, ∃ a > 0, ∃ σ₀ > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ (F : SmoothForm I M ℝ 2) (α : M → G) (β : M → G'), IsCoarselyBounded hJo F α β r K →
      ∀ z, ‖α z‖ ^ 2 ≤ s₀ → (∀ y, ‖α y‖ ≤ ‖α z‖ + K * √r * dist y z) →
      ∀ σ, c₀ / √r ≤ σ → σ ≤ σ₀ → ENNReal.ofReal (a * σ ^ 2) ≤
        defectMeasure (riemannianVolume I M) r α β (closedBall z σ) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, 1, one_pos, 1, one_pos, 1, le_rfl, fun _ _ _ _ _ _ z ↦ isEmptyElim z⟩
  have hE : finrank ℝ E = 4 := (o.fact_finrank_tangentSpace x₀).out
  obtain ⟨c₀, hc₀, c₁, hc₁, r₀, hr₀, hbase⟩ :=
    exists_forall_ofReal_div_le_defectMeasure_closedBall I M (G := G) (G' := G') hE hK hs₁
  obtain ⟨a, ha, σ₀, hσ₀, h⟩ := exists_forall_ofReal_mul_sq_le_withDensity_closedBall
    hJo.inner_apply_apply hω hE (by positivity : 0 ≤ 2 + K) (by positivity : 0 ≤ K * (K + 4)) hK
    hc₀ hc₁
  refine ⟨c₀, hc₀, a, ha, σ₀, hσ₀, r₀, hr₀, fun r hr F α β hF z hz hα ↦ ?_⟩
  have hb := hbase r hr α β z hz hα hF.mul_norm_sq_le
  rw [defectMeasure_def] at hb ⊢
  exact h r (hr₀.trans hr) F _ (hF.isCurvatureDensity (hr₀.trans hr) hK) z hb

/-- **Taubes's packing bound for the set where `α` is small.** Fix `K, m ≥ 0` and `s₀ < 1`.
There are constants `c₀, σ₀ > 0`, `N ≥ 0` and `r₀ ≥ 1` such that for all `r ≥ r₀` and all `F`, `α`,
`β` which satisfy Taubes's coarse estimates with constant `K`, the growth bound
`|α(y)| ≤ |α(z)| + K √r dist(y, z)` and have total defect energy at most `m`, the set
`{|α|² ≤ s₀}`, which contains the zeros of `α`, is covered by at most `N / σ²` closed balls of
radius `σ` centred in it, for every `0 < σ ≤ σ₀` with `r ≥ (2 c₀ / σ)²`. -/
theorem exists_forall_coveringNumber_le_of_isCoarselyBounded {K m s₀ : ℝ} (hK : 0 ≤ K)
    (hm : 0 ≤ m) (hs₁ : s₀ < 1) :
    ∃ c₀ > 0, ∃ N ≥ 0, ∃ σ₀ > (0 : ℝ), ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r →
      ∀ (F : SmoothForm I M ℝ 2) (α : M → G) (β : M → G'), IsCoarselyBounded hJo F α β r K →
      (∀ y z, ‖α y‖ ≤ ‖α z‖ + K * √r * dist y z) →
      defectMeasure (riemannianVolume I M) r α β univ ≤ ENNReal.ofReal m →
      ∀ σ : ℝ≥0, σ ≠ 0 → (σ : ℝ) ≤ σ₀ → (2 * c₀ / σ) ^ 2 ≤ r →
        (coveringNumber σ {z | ‖α z‖ ^ 2 ≤ s₀} : ℝ≥0∞) ≤ ENNReal.ofReal (N / σ ^ 2) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, 0, le_rfl, 1, one_pos, 1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
      simp [Set.eq_empty_of_isEmpty]⟩
  have hE : finrank ℝ E = 4 := (o.fact_finrank_tangentSpace x₀).out
  obtain ⟨c₀, hc₀, c₁, hc₁, r₀, hr₀, hbase⟩ :=
    exists_forall_ofReal_div_le_defectMeasure_closedBall I M (G := G) (G' := G') hE hK hs₁
  obtain ⟨N, hN, σ₀, hσ₀, h⟩ := exists_forall_coveringNumber_le_of_isCurvatureDensity
    hJo.inner_apply_apply hω hE (by positivity : 0 ≤ 2 + K) (by positivity : 0 ≤ K * (K + 4)) hK
    hm hc₀ hc₁
  refine ⟨c₀, hc₀, N, hN, σ₀, hσ₀, r₀, hr₀, fun r hr F α β hF hα hmass ↦ ?_⟩
  have hb z (hz : z ∈ {z | ‖α z‖ ^ 2 ≤ s₀}) :=
    hbase r hr α β z hz (fun y ↦ hα y z) hF.mul_norm_sq_le
  rw [defectMeasure_def] at hmass
  simp only [defectMeasure_def] at hb
  exact h r (hr₀.trans hr) F _ (hF.isCurvatureDensity (hr₀.trans hr) hK) hmass _ hb

end Global

end TauCeti.SeibergWitten
