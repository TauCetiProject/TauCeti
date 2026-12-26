/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.ClosedConvexHull
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Radial
import TauCeti.MeasureTheory.Integral.Bochner.Support

/-!
# The convex hull property of stationary varifolds

Let `E` be a finite-dimensional real inner product space, `W ⊆ E` open and `V` a `k`-varifold on
`W` with `k ≥ 1`, finite on compact sets. Suppose that the support of the weight `‖V‖` is compact
and that `V` is stationary off a set `K`: `‖δV‖(E ∖ K) = 0`, that is, `δV(X) = 0` for every `C¹`
vector field `X` with compact support in `W ∖ K`. Suppose also that `spt ‖V‖ ⊆ W ∪ K`, so that the
part of the support away from `K` lies in `W`; this holds when `W = E`, and when `W = E ∖ K`. Then

* `spt ‖V‖` lies in every closed ball that contains `K`
  (`Euclidean.support_weight_subset_closedBall`);
* `spt ‖V‖` lies in the closed convex hull of `K` when `K` is bounded
  (`Euclidean.support_weight_subset_closedConvexHull`), and in its convex hull when `K` is compact
  (`Euclidean.support_weight_subset_convexHull`);
* a stationary varifold whose weight has compact support in `W` is zero
  (`Euclidean.IsStationary.eq_zero_of_isCompact_support_weight`).

No rectifiability is assumed. The proof tests `δV` with the field `X(y) = φ(y) (y - ξ)`, where
`φ = χ e(|y - ξ|² - a)` for a cut-off `χ` equal to `1` near the part of `spt ‖V‖` outside the open
ball `{|y - ξ|² < a}` containing `K`, and `e` is the smooth nondecreasing function `expNegInvGlue`,
zero exactly on `(-∞, 0]`. Near that part of the support the tangential divergence of `X` along a
`k`-plane `S` is `k e + 2 e' |P_S (y - ξ)|² ≥ k φ`, and inside the ball `X` vanishes, so
`0 = δV(X) ≥ k ∫ φ d‖V‖ ≥ 0`. As `φ > 0` on the part of the support outside the closed ball, that
part is empty. Closed convex hulls of bounded sets are intersections of closed balls
(`Bornology.IsBounded.closedConvexHull_eq_iInter_closedBall`).

The hypothesis `k ≥ 1` cannot be dropped: every `0`-varifold, a point mass for instance, is
stationary (`Euclidean.isStationary_zero_dim`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §19, for rectifiable varifolds with
  generalized mean curvature; the test field there gives the general case.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Distributions Topology

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {W : Opens E}

/-- Near a point `x` where a scalar function `φ` agrees with a profile `c` of the squared distance
to `ξ`, with `c' ≥ 0` at `|x - ξ|²`, the tangential divergence at `x` of the field `φ(y) (y - ξ)`
along a `k`-plane is at least `k φ(x)`. -/
private theorem mul_le_tangentialDivergence_smul_sub {φ : E → ℝ} {c : ℝ → ℝ} {ξ x : E}
    (hφ : φ =ᶠ[𝓝 x] fun y ↦ c (‖y - ξ‖ ^ 2)) (hc : DifferentiableAt ℝ c (‖x - ξ‖ ^ 2))
    (hc' : 0 ≤ deriv c (‖x - ξ‖ ^ 2)) (P : grassmannian ℝ E k) :
    (k : ℝ) * φ x ≤ tangentialDivergence (fun y ↦ φ y • (y - ξ)) x P := by
  have hX : (fun y ↦ φ y • (y - ξ)) =ᶠ[𝓝 x] fun y ↦ c (‖y - ξ‖ ^ 2) • (y - ξ) :=
    hφ.mono fun y (hy : φ y = c (‖y - ξ‖ ^ 2)) ↦ by simp only [hy]
  rw [tangentialDivergence_def, hX.fderiv_eq, ← tangentialDivergence_def,
    tangentialDivergence_comp_norm_sub_sq_smul_sub ξ x P hc, hφ.self_of_nhds]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two hc') (sq_nonneg _))

/-- For a compact `S ⊆ W`, a nonnegative `C¹` test function on `W`, supported in
`{a ≤ |y - ξ|²}`, that agrees near each point of `S` with `y ↦ e(|y - ξ|² - a)`, where `e` is
`expNegInvGlue`. -/
private theorem exists_testFunction_eventuallyEq_expNegInvGlue {S : Set E} (hS : IsCompact S)
    (hSW : S ⊆ W) (ξ : E) (a : ℝ) :
    ∃ φ : 𝓓^{1}(W, ℝ), (∀ x, 0 ≤ φ x) ∧ tsupport φ ⊆ {x | a ≤ ‖x - ξ‖ ^ 2} ∧
      ∀ x ∈ S, (φ : E → ℝ) =ᶠ[𝓝 x] fun y ↦ expNegInvGlue (‖y - ξ‖ ^ 2 - a) := by
  obtain ⟨χ, hχ1, hχ01⟩ := TestFunction.exists_eventually_eq_one (n := 1) hS hSW
  set g : E → ℝ := fun x ↦ expNegInvGlue (‖x - ξ‖ ^ 2 - a)
  have hg : ContDiff ℝ 1 g := expNegInvGlue.contDiff.comp
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const)
  have hφ (x : E) : TestFunction.smulLeftCLM W ℝ 1 g χ x = g x * χ x := by
    simp [TestFunction.smulLeftCLM_apply_apply hg]
  refine ⟨TestFunction.smulLeftCLM W ℝ 1 g χ, fun x ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rw [hφ]
    exact mul_nonneg (expNegInvGlue.nonneg _) (hχ01 x).1
  · refine (TestFunction.tsupport_smulLeftCLM_subset_left g χ).trans <|
      closure_minimal (fun x hx ↦ ?_) (isClosed_le continuous_const (by fun_prop))
    by_contra h
    have h' : ‖x - ξ‖ ^ 2 < a := not_le.1 h
    exact hx (expNegInvGlue.zero_of_nonpos (by linarith))
  · exact (hχ1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy ↦ by rw [hφ, hy, mul_one]

variable [MeasurableSpace E] [BorelSpace E] {V : Measure (W × grassmannian ℝ E k)}
  [IsFiniteMeasureOnCompacts V] {K : Set E}

/-- The convex hull property in squared-radius form: if `K` lies in the open set
`{|y - ξ|² < a}`, then `spt ‖V‖` lies in `{|y - ξ|² ≤ a}`. -/
private theorem norm_sub_sq_le_of_mem_support_weight (hk : k ≠ 0) {ξ : E} {a : ℝ}
    (hKa : ∀ y ∈ K, ‖y - ξ‖ ^ 2 < a) (hV : firstVariationMass V Kᶜ = 0)
    (hc : IsCompact (weight V).support) (hW : (weight V).support ⊆ W ∪ K) {y : E}
    (hy : y ∈ (weight V).support) : ‖y - ξ‖ ^ 2 ≤ a := by
  -- The part `S` of the support where `a ≤ |y - ξ|²` is a compact subset of `W`.
  set S := (weight V).support ∩ {x | a ≤ ‖x - ξ‖ ^ 2}
  have hS : IsCompact S := hc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hSW : S ⊆ W := fun x hx ↦ (hW hx.1).resolve_right fun hxK ↦ (hKa x hxK).not_ge hx.2
  obtain ⟨φ, hφ0, hφa, hφS⟩ := exists_testFunction_eventuallyEq_expNegInvGlue hS hSW ξ a
  have hcd : ContDiff ℝ 1 fun s : ℝ ↦ expNegInvGlue (s - a) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  -- The test field `X(x) = φ(x) (x - ξ)` is supported where `a ≤ |x - ξ|²`, hence off `K`.
  set X := TauCeti.smulTestField (b := fun x : E ↦ x - ξ)
    (contDiff_id.sub contDiff_const).contDiffOn φ with hX_def
  have hXK : tsupport X ⊆ Kᶜ := by
    rw [hX_def, TauCeti.coe_smulTestField]
    exact ((tsupport_smul_subset_left _ _).trans hφa).trans
      fun x hx ↦ show x ∈ Kᶜ from fun hxK ↦ (hKa x hxK).not_ge hx
  -- Along `V`, the tangential divergence of `X` is at least `k φ`.
  have hdiv : ∀ᵐ p ∂V, (k : ℝ) * φ p.1 ≤ tangentialDivergence X p.1 p.2 := by
    filter_upwards [ae_mem_support_weight] with p hp
    rw [hX_def, TauCeti.coe_smulTestField]
    rcases lt_or_ge (‖(p.1 : E) - ξ‖ ^ 2) a with h | h
    · -- Off `{a ≤ |x - ξ|²}` both sides vanish.
      have hp0 : (p.1 : E) ∉ tsupport φ := fun hφp ↦ (hφa hφp).not_gt h
      rw [image_eq_zero_of_notMem_tsupport hp0, mul_zero,
        tangentialDivergence_eq_zero_of_notMem_tsupport
          fun h' ↦ hp0 (tsupport_smul_subset_left _ _ h')]
    · exact mul_le_tangentialDivergence_smul_sub (c := fun s ↦ expNegInvGlue (s - a))
        (hφS _ ⟨hp, h⟩) (hcd.differentiable one_ne_zero _)
        (expNegInvGlue.monotone.comp fun _ _ h ↦ sub_le_sub_right h a).deriv_nonneg p.2
  -- Hence `0 = δV(X) ≥ k ∫ φ d‖V‖`.
  have hφi : Integrable φ (weight V) :=
    integrable_weight_of_hasCompactSupport φ.continuous φ.hasCompactSupport φ.tsupport_subset
  have hint : (k : ℝ) * ∫ x, φ x ∂weight V ≤ 0 := by
    rw [← firstVariation_eq_zero_of_firstVariationMass_eq_zero hV hXK, firstVariation_apply,
      ← integral_const_mul,
      integral_weight (by fun_prop : Continuous fun x ↦ (k : ℝ) * φ x).aestronglyMeasurable]
    exact integral_mono_ae ((integrable_comp_coe_fst_of_hasCompactSupport φ.continuous
      φ.hasCompactSupport φ.tsupport_subset).const_mul _) (integrable_tangentialDivergence X) hdiv
  -- If `y` were outside the closed ball, then `φ(y) > 0` would give `∫ φ d‖V‖ > 0`.
  by_contra! hya
  have hpos : 0 < ∫ x, φ x ∂weight V :=
    TauCeti.integral_pos_of_mem_support_map measurable_id IsClosedMap.id φ.continuous hφi
      (ae_of_all _ hφ0) (by rwa [Measure.map_id]) fun x (hx : x = y) ↦ by
        rw [hx, (hφS y ⟨hy, hya.le⟩).self_of_nhds]
        exact expNegInvGlue.pos_of_pos (sub_pos.2 hya)
  exact (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)) hpos).not_ge hint

/-- **The convex hull property, ball form.** Let `V` be a varifold of dimension `k ≥ 1` on `W`,
with `spt ‖V‖` compact and contained in `W ∪ K`, and stationary off `K` (`‖δV‖(E ∖ K) = 0`). If
`K` lies in a closed ball, so does `spt ‖V‖`. -/
theorem support_weight_subset_closedBall (hk : k ≠ 0) {ξ : E} {R : ℝ} (hKR : K ⊆ closedBall ξ R)
    (hV : firstVariationMass V Kᶜ = 0) (hc : IsCompact (weight V).support)
    (hW : (weight V).support ⊆ W ∪ K) : (weight V).support ⊆ closedBall ξ R := by
  intro y hy
  rcases lt_or_ge R 0 with hR | hR
  · -- Then `K` is empty, and the squared-radius form with `a = -1` excludes every point.
    have hK : K = ∅ := subset_empty_iff.1 (hKR.trans (closedBall_eq_empty.2 hR).subset)
    have := norm_sub_sq_le_of_mem_support_weight hk (ξ := ξ) (a := -1) (by simp [hK]) hV hc hW hy
    linarith [sq_nonneg ‖y - ξ‖]
  rw [mem_closedBall_iff_norm]
  refine le_of_forall_gt_imp_ge_of_dense fun R' hR' ↦ ?_
  have := norm_sub_sq_le_of_mem_support_weight hk (ξ := ξ) (a := R' ^ 2)
    (fun x hx ↦ pow_lt_pow_left₀ ((mem_closedBall_iff_norm.1 (hKR hx)).trans_lt hR')
      (norm_nonneg _) two_ne_zero) hV hc hW hy
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (hR.trans hR'.le) two_ne_zero).1 this

/-- **The convex hull property for a bounded set.** Let `V` be a varifold of dimension `k ≥ 1`
on `W`, with `spt ‖V‖` compact and contained in `W ∪ K`, and stationary off a bounded set `K`
(`‖δV‖(E ∖ K) = 0`). Then `spt ‖V‖` lies in the closed convex hull of `K`. -/
theorem support_weight_subset_closedConvexHull (hk : k ≠ 0) (hK : Bornology.IsBounded K)
    (hV : firstVariationMass V Kᶜ = 0) (hc : IsCompact (weight V).support)
    (hW : (weight V).support ⊆ W ∪ K) : (weight V).support ⊆ closedConvexHull ℝ K := by
  rw [hK.closedConvexHull_eq_iInter_closedBall]
  exact subset_iInter₂ fun ξ R ↦ subset_iInter fun hKR ↦
    support_weight_subset_closedBall hk hKR hV hc hW

/-- **The convex hull property** (Simon, §19). Let `V` be a varifold of dimension `k ≥ 1` on `W`,
with `spt ‖V‖` compact and contained in `W ∪ K`, and stationary off a compact set `K`
(`‖δV‖(E ∖ K) = 0`). Then `spt ‖V‖` lies in the convex hull of `K`. -/
theorem support_weight_subset_convexHull (hk : k ≠ 0) (hK : IsCompact K)
    (hV : firstVariationMass V Kᶜ = 0) (hc : IsCompact (weight V).support)
    (hW : (weight V).support ⊆ W ∪ K) : (weight V).support ⊆ convexHull ℝ K := by
  have h := support_weight_subset_closedConvexHull hk hK.isBounded hV hc hW
  rwa [closedConvexHull_eq_closure_convexHull, (hK.convexHull (𝕜 := ℝ)).isClosed.closure_eq] at h

/-- A stationary varifold of dimension `k ≥ 1` whose weight has compact support in `W` is zero
(Simon, §19). -/
theorem IsStationary.eq_zero_of_isCompact_support_weight (hV : IsStationary V) (hk : k ≠ 0)
    (hc : IsCompact (weight V).support) (hW : (weight V).support ⊆ W) : V = 0 := by
  have h := support_weight_subset_convexHull (K := ∅) hk isCompact_empty
    (by simpa using hV.firstVariationMass_eq_zero univ) hc (by simpa using hW)
  rw [convexHull_empty, subset_empty_iff, Measure.support_eq_empty_iff] at h
  exact Measure.measure_univ_eq_zero.1 (by rw [← weight_univ, h]; simp)

end Euclidean
