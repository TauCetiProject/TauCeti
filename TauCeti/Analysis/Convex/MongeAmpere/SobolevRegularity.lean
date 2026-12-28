/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.Convex.Section.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Convex.MongeAmpere.GradientHolder
import TauCeti.Analysis.Convex.MongeAmpere.Hessian.Integrability
import TauCeti.Analysis.Convex.MongeAmpere.Hessian.WeakDeriv
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.Convex.MongeAmpere.StrictConvexity
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Interior `W^{2,1+ε}` regularity for the Monge–Ampère equation

Let `u` be a convex function with `λ μ ≤ MA_u ≤ Λ μ` for its Aleksandrov Monge–Ampère measure. This
file states the interior Sobolev regularity of De Philippis, Figalli and Savin: where `u` is
strictly convex, its gradient is weakly differentiable, the weak derivative is the pointwise Hessian
`D(∇ u)`, and `D(∇ u)` is integrable to a power `1 + ε` on every compact subset. The exponent
depends only on the space `E`, on the Haar measure `μ` and on an upper bound `κ` for the ratio
`Λ / λ`. If `dim E ≥ 2`, then by Wang's examples `ε` has to tend to `0` as `κ → ∞`, so the
dependence on `κ` cannot be avoided.

The quantitative statement is the estimate on sections,
`Measure.exists_forall_hasWeakFDerivOn_and_setLIntegral_enorm_fderiv_gradient_rpow_le`;
here it is applied near each point to a small section. Strict convexity gives contained sections
(`MeasureTheory.Measure.exists_ball_forall_isBounded_convexSection_of_strictConvexOn`), and it holds
for global solutions, by Caffarelli's theorem.

## Main statements

* `Measure.exists_hasWeakFDerivOn_and_memLpLoc_of_mongeAmpereMeasure_bounds`: interior `W^{2,1+ε}`
  regularity on a set of centres of compactly contained sections;
* `Measure.exists_hasWeakFDerivOn_and_memLpLoc_of_strictConvexOn`: the same for locally strictly
  convex solutions;
* `Measure.exists_hasWeakFDerivOn_and_memLpLoc_of_smul_restrict_le_mongeAmpereMeasure`: the same for
  global solutions.

## References

* G. De Philippis, A. Figalli and O. Savin, *A note on interior `W^{2,1+ε}` estimates for the
  Monge–Ampère equation*, Math. Ann. 357 (2013), 11–22.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580 (arXiv:1310.6167v1), Theorem 2.21
  (arXiv p. 19).
* X.-J. Wang, *Some counterexamples to the regularity of Monge–Ampère equations*, Proc. Amer. Math.
  Soc. 123 (1995), 841–845.
-/

public section

open TauCeti MeasureTheory Measure Set Metric TopologicalSpace
open scoped Gradient NNReal ENNReal RealInnerProductSpace Topology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Interior `W^{2,1+ε}` regularity from contained sections** (De Philippis–Figalli–Savin). For an
additive Haar measure `μ` and a bound `κ` there is `ε > 0`, depending only on `E`, `μ` and `κ`, with
the following property. Let `0 < λ` and `Λ ≤ κ λ`, let `u` be convex on an open set `Ω`, with
`λ μ ≤ MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère measure of `u` extended by `⊤` off `Ω`, and let
`V ⊆ Ω` be open. Suppose that for some height `H > 0` every section of height `H` centred at a point
of `V`, with any supporting slope, is bounded with closure inside `Ω`. Then the pointwise derivative
`D(∇ u)` of the gradient is its weak derivative on `V`, and it belongs to `L^{1+ε}(K)` for every
compact `K ⊆ V`. -/
theorem exists_hasWeakFDerivOn_and_memLpLoc_of_mongeAmpereMeasure_bounds
    (μ : Measure E) [μ.IsAddHaarMeasure] (κ : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (lam Lam : ℝ≥0), 0 < lam → Lam ≤ κ * lam →
      ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (V : Opens E) (u : E → ℝ) (H : ℝ), IsOpen Ω →
      ConvexOn ℝ Ω u → (V : Set E) ⊆ Ω → 0 < H →
      (∀ z ∈ V, ∀ n : E →ₗ[ℝ] ℝ, (∀ w ∈ Ω, u z + (n w - n z) ≤ u w) →
        Bornology.IsBounded (convexSection Ω u z n H) ∧ closure (convexSection Ω u z n H) ⊆ Ω) →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      HasWeakFDerivOn μ V (∇ u) (fderiv ℝ (∇ u)) ∧
        MemLpLoc (ENNReal.ofReal (1 + ε)) V (fderiv ℝ (∇ u)) μ := by
  obtain ⟨Θ, ε, K, hΘ, hε, hK⟩ :=
    μ.exists_forall_hasWeakFDerivOn_and_setLIntegral_enorm_fderiv_gradient_rpow_le κ
  refine ⟨ε, hε, fun lam Lam hlam hκ Ω _ V u H hΩ hu hVΩ hH hV hlo hhi =>
    ⟨hasWeakFDerivOn_gradient_of_mongeAmpereMeasure_bounds hΩ hu hVΩ hH hV hlam hlo hhi,
      memLpLoc_iff_locally.2 fun x hx => ?_⟩⟩
  -- A supporting slope at `x` and a section with this slope that is small enough.
  obtain ⟨hm, k, hk0, hkH, hkV⟩ :=
    exists_pos_convexSection_fderiv_subset hΩ hu V.isOpen hVΩ hH hV hlam hlo hhi hx
  set m := (fderiv ℝ u x).toLinearMap
  have hΘ0 : 0 < Θ := by linarith
  set h := 2 * k / Θ
  have hh : 0 < h := by positivity
  have hΘh : Θ * h = 2 * k := mul_div_cancel₀ _ hΘ0.ne'
  have h4 : convexSection Ω u x m (4 * h) ⊆ V :=
    (convexSection_mono_height (by rw [← hΘh]; gcongr)).trans hkV
  have hSm : convexSection Ω u x m h ∈ 𝓝 x := (hu.isOpen_convexSection hΩ).mem_nhds
    (mem_convexSection_iff.2 ⟨hVΩ hx, by simpa using hh⟩)
  obtain ⟨T, hT⟩ := exists_affineEquiv_ball_subset_image_of_mem_nhds hSm
  have hest := (hK Ω u x m h lam Lam T hh hΩ hu (hVΩ hx) hm (fun z hz n hn =>
    isBounded_convexSection_and_closure_subset_of_le (hΘh.trans_le hkH) (hV z (h4 hz) n hn))
    hlam hκ hlo hhi hT).2
  refine ⟨_, nhdsWithin_le_nhds hSm, MemLp.memLpLoc ?_⟩
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by positivity) ENNReal.ofReal_ne_top
    (measurable_fderiv ℝ (∇ u)).aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity)]
  refine hest.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)) ?_)
  exact ((hV x hx m hm).1.subset (convexSection_mono_height (by nlinarith))).measure_lt_top

/-- **Interior `W^{2,1+ε}` regularity for strictly convex solutions** (De Philippis–Figalli–Savin;
De Philippis–Figalli, Theorem 2.21). For an additive Haar measure `μ` and a bound `κ` there is
`ε > 0`, depending only on `E`, `μ` and `κ`, with the following property. Let `0 < λ` and `Λ ≤ κ λ`,
let `X` be open, and let `u : E → ℝ` satisfy `λ μ ≤ MA_u ≤ Λ μ` on `X` for the Monge–Ampère measure
of `u` extended by `⊤` off some set `Ω` (which forces `X ⊆ Ω`, and `Ω` to be convex and `u` to be
convex on it if `X` is nonempty). If `u` is strictly convex near every point of `X`, then the
pointwise derivative `D(∇ u)` of the gradient is its weak derivative on `X`, and it belongs to
`L^{1+ε}(K)` for every compact `K ⊆ X`. -/
theorem exists_hasWeakFDerivOn_and_memLpLoc_of_strictConvexOn
    (μ : Measure E) [μ.IsAddHaarMeasure] (κ : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (lam Lam : ℝ≥0), 0 < lam → Lam ≤ κ * lam →
      ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (X : Opens E) (u : E → ℝ),
      (∀ x ∈ X, ∃ U ∈ 𝓝 x, StrictConvexOn ℝ U u) →
      (lam : ℝ≥0∞) • μ.restrict X ≤
        mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) →
      (mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤)).restrict X ≤
        (Lam : ℝ≥0∞) • μ →
      HasWeakFDerivOn μ X (∇ u) (fderiv ℝ (∇ u)) ∧
        MemLpLoc (ENNReal.ofReal (1 + ε)) X (fderiv ℝ (∇ u)) μ := by
  classical
  obtain ⟨ε, hε, hloc⟩ := μ.exists_hasWeakFDerivOn_and_memLpLoc_of_mongeAmpereMeasure_bounds κ
  refine ⟨ε, hε, fun lam Lam hlam hκ Ω _ X u hsc hlo hhi => ?_⟩
  have key (x : E) (hx : x ∈ X) : ∃ V : Opens E, x ∈ V ∧
      HasWeakFDerivOn μ V (∇ u) (fderiv ℝ (∇ u)) ∧
      MemLpLoc (ENNReal.ofReal (1 + ε)) V (fderiv ℝ (∇ u)) μ := by
    obtain ⟨U, hU, hUsc⟩ := hsc x hx
    obtain ⟨δ, r, H, hr, hrδ, hH, -, hB, hsec, hMA⟩ :=
      μ.exists_ball_forall_isBounded_convexSection_of_strictConvexOn hlam X.isOpen hx hU hUsc hlo
        hhi
    exact ⟨⟨ball x r, isOpen_ball⟩, mem_ball_self hr, hloc lam Lam hlam hκ (ball x δ) _ u H
      isOpen_ball hB (ball_subset_ball hrδ) hH hsec hMA.1 hMA.2⟩
  choose! V hxV hw hL using key
  exact ⟨hasWeakFDerivOn_iff_locally.2 fun x hx => ⟨V x, hxV x hx, hw x hx⟩, memLpLoc_iff_locally.2
    fun x hx => ⟨V x, nhdsWithin_le_nhds ((V x).isOpen.mem_nhds (hxV x hx)), hL x hx⟩⟩

/-- **Interior `W^{2,1+ε}` regularity for global solutions** (De Philippis–Figalli–Savin). For an
additive Haar measure `μ` and a bound `κ` there is `ε > 0`, depending only on `E`, `μ` and `κ`, with
the following property. Let `0 < λ` and `Λ ≤ κ λ`, let `X` be open, and let `u : E → ℝ` satisfy
`MA_u ≤ Λ μ` on `E` and `λ μ ≤ MA_u` on `X`. Then the pointwise derivative `D(∇ u)` of the gradient
is its weak derivative on `X`, and it belongs to `L^{1+ε}(K)` for every compact `K ⊆ X`. -/
theorem exists_hasWeakFDerivOn_and_memLpLoc_of_smul_restrict_le_mongeAmpereMeasure
    (μ : Measure E) [μ.IsAddHaarMeasure] (κ : ℝ≥0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (lam Lam : ℝ≥0), 0 < lam → Lam ≤ κ * lam → ∀ (X : Opens E) (u : E → ℝ),
      (lam : ℝ≥0∞) • μ.restrict X ≤ mongeAmpereMeasure μ (fun y ↦ (u y : EReal)) →
      mongeAmpereMeasure μ (fun y ↦ (u y : EReal)) ≤ (Lam : ℝ≥0∞) • μ →
      HasWeakFDerivOn μ X (∇ u) (fderiv ℝ (∇ u)) ∧
        MemLpLoc (ENNReal.ofReal (1 + ε)) X (fderiv ℝ (∇ u)) μ := by
  classical
  obtain ⟨ε, hε, hC⟩ := μ.exists_hasWeakFDerivOn_and_memLpLoc_of_strictConvexOn κ
  refine ⟨ε, hε, fun lam Lam hlam hκ X u hlo hhi => ?_⟩
  have hfu : (fun y => if y ∈ (univ : Set E) then (u y : EReal) else ⊤) =
      fun y => (u y : EReal) := funext fun y => ite_eq_left (mem_univ y)
  exact hC lam Lam hlam hκ univ X u (fun x hx =>
    μ.exists_mem_nhds_strictConvexOn_of_smul_restrict_le_mongeAmpereMeasure hlam X.isOpen hlo hhi
      hx) (hfu ▸ hlo) (Measure.restrict_le_self.trans (hfu ▸ hhi))

end MeasureTheory.Measure
