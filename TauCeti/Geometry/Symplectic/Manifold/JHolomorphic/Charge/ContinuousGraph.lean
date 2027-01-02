/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.Multiplicity
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Foliation
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.LipschitzGraph
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.TwoPoints
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.Finite
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.LipschitzGraph
import TauCeti.Topology.MetricSpace.Lipschitz.NotLipschitz
import TauCeti.Topology.OpenPartialHomeomorph.Graph

/-!
# Continuous sheets of the support of a positive cohomology assignment are regular

Let `A` be a positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) to a closed set
`Z` of locally finite two-dimensional Hausdorff measure in an almost complex four-manifold `(Y, J)`.
In Taubes's reconstruction of a pseudoholomorphic curve from the large-parameter limits of
Seiberg–Witten solutions, `Z` is the support of the limiting curve, and in a foliation
`e : ℂ × 𝔻 → Y` by `J`-holomorphic discs it is described by its points `z` on each leaf `{w} × 𝔻`.
This file shows that where `Z` is near a point `y` the graph `{z = F w}` of a function `F` that is
merely continuous at one point, it is a smooth embedded `J`-holomorphic disc:
`TauCeti.PositiveCohomologyAssignment.exists_isEmbedding_isPseudoholomorphicOn_of_continuousAt`.

**The argument.** As `Z` is closed, `F` is continuous near `w₀`
(`OpenPartialHomeomorph.eventually_continuousAt_of_eventually_mem_iff`), and
`(w, z) ↦ e (w, F w + z)` is a sheet chart of `Z`
(`TauCeti.exists_isSheetChart_of_eventually_mem_iff`). So the charge of every disc in its target is
a multiple of the charge `m` of a normal disc, here a small disc in the leaf through `y`. If a
`J`-holomorphic disc meets `Z` there in `k` points, each of them contributes a positive multiple of
`m`, so its charge is at least `k m` (`TauCeti.IsSheetChart.card_mul_charge_normalDisc_le_charge`).

Suppose that `F` is not Lipschitz near `w₀`. Then there are `wₙ, wₙ' → w₀` with
`n |wₙ - wₙ'| < |F wₙ - F wₙ'|`. The points `e (wₙ, F wₙ)` and `e (wₙ', F wₙ')` of `Z` are joined by
`J`-holomorphic discs `uₙ` that converge in `C¹` to the disc in the leaf through `y`
(`ContDiffAt.exists_pos_forall_exists_tendstoUniformlyOn_apply_eq`). For large `n` the disc `uₙ` has
the charge `m` of its limit
(`TauCeti.PositiveCohomologyAssignment.exists_pos_forall_eventually_finite_preimage_and_charge_eq`),
but meets `Z` twice, so `2 m ≤ m`. This contradicts the positivity of the charge of `uₙ`. So `F` is
Lipschitz, and in dimension four
`TauCeti.PositiveCohomologyAssignment.exists_isEmbedding_isPseudoholomorphicOn_of_lipschitzOnWith`
applies, in coordinates of the chart at `y` which are complex for `J` at `y`.

## Main results

* `TauCeti.PositiveCohomologyAssignment.exists_lipschitzOnWith_of_continuousAt`: a continuous sheet
  of `Z`, over the leaf space of a foliation by `J`-holomorphic discs, is Lipschitz.
* `TauCeti.PositiveCohomologyAssignment.exists_isEmbedding_isPseudoholomorphicOn_of_continuousAt`:
  in dimension four, a continuous sheet of `Z` is a smooth embedded `J`-holomorphic disc.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

noncomputable section

open Complex.UnitDisc
open Asymptotics Complex Filter Function Metric Set MeasureTheory Module Topology
open scoped Complex.UnitDisc ContDiff Manifold NNReal

namespace TauCeti

/-! ### Leaves of a foliation near a point, read in a chart -/

section Leaves

variable {N E H Y : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y}
  {e : OpenPartialHomeomorph (N × ℂ) Y}

/-- The leaf over `w`, near the parameter `c`, rescaled by `R` and read in the chart at `y`. -/
private def leafDisc (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph (N × ℂ) Y) (y : Y)
    (c : ℂ) (R : ℝ) (w : N) (z : ℂ) : E :=
  extChartAt I y (e (w, c + R * z))

omit [NormedSpace ℝ N] [IsManifold I ∞ Y] in
private theorem leafDisc_apply (y : Y) (c : ℂ) (R : ℝ) (w : N) (z : ℂ) :
    leafDisc I e y c R w z = extChartAt I y (e (w, c + R * z)) := rfl

/-- The rescaled leaves are `C¹` discs satisfying the Cauchy–Riemann equation, with derivative
`R • leafDeriv`. -/
private theorem IsDiscFoliation.leafDisc_spec (h : IsDiscFoliation J e) {y : Y} {c : ℂ} {R : ℝ}
    {w : N} (hw : ∀ z ∈ ball (0 : ℂ) 1, (w, c + R * z) ∈ IsDiscFoliation.chartSource I e y) :
    ContDiffOn ℝ 1 (leafDisc I e y c R w) (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1,
      fderiv ℝ (leafDisc I e y c R w) z = R • IsDiscFoliation.leafDeriv I e y (w, c + R * z) ∧
      fderiv ℝ (leafDisc I e y c R w) z 1 + J.inChart y (leafDisc I e y c R w z)
        (fderiv ℝ (leafDisc I e y c R w) z Complex.I) = 0 := by
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      fderiv ℝ (leafDisc I e y c R w) z = R • IsDiscFoliation.leafDeriv I e y (w, c + R * z) := by
    have h1 : leafDisc I e y c R w = fun z ↦ extChartAt I y (e (w, c + R • z)) :=
      funext fun z ↦ by rw [leafDisc_apply, Complex.real_smul]
    rw [h1, fderiv_comp_add_smul (𝕜 := ℝ) (fun z ↦ extChartAt I y (e (w, z))), Complex.real_smul,
      (h.hasFDerivAt_leaf (hw z hz)).fderiv]
  refine ⟨h.contDiffOn_chart.comp (f := fun z : ℂ ↦ (w, c + R * z)) (by fun_prop) hw,
    fun z hz ↦ ⟨hd z hz, ?_⟩⟩
  rw [hd z hz]
  simp only [smul_apply, map_smul, ← smul_add]
  rw [leafDisc_apply, h.leafDeriv_cauchyRiemann (hw z hz), smul_zero]

/-- A family of pseudoholomorphic discs `V w` in the chart at `y`, for `w` in the ball about `w₀` of
radius `ρ`, close to the image of `y` with derivative close to a linear map `L`, and Lipschitz
in `w`. -/
private structure IsSmallDiscFamily (J : SmoothAlmostComplexStructure I Y) (y : Y) (V : N → ℂ → E)
    (L : ℂ →L[ℝ] E) (w₀ : N) (ρ r κ : ℝ) (K : ℝ≥0) : Prop where
  contDiffOn : ∀ w ∈ ball w₀ ρ, ContDiffOn ℝ 1 (V w) (ball 0 1)
  norm_sub_lt : ∀ w ∈ ball w₀ ρ, ∀ z ∈ ball (0 : ℂ) 1, ‖V w z - extChartAt I y y‖ < r
  norm_fderiv_le : ∀ w ∈ ball w₀ ρ, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (V w) z‖ ≤ r
  norm_fderiv_sub_le : ∀ w ∈ ball w₀ ρ, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (V w) z - L‖ ≤ κ * ‖L‖
  cauchyRiemann : ∀ w ∈ ball w₀ ρ, ∀ z ∈ ball (0 : ℂ) 1,
    fderiv ℝ (V w) z 1 + J.inChart y (V w z) (fderiv ℝ (V w) z Complex.I) = 0
  dist_le : ∀ w ∈ ball w₀ ρ, ∀ w' ∈ ball w₀ ρ, ∀ z ∈ ball (0 : ℂ) 1,
    dist (V w z) (V w' z) ≤ K * dist w w'

/-- **Small discs in the leaves near a point.** Near a point `e (w₀, c)` of a foliation, and for a
small radius `R`, the rescaled leaves are close to the point, with derivative close to `R • L`,
where `L` is the derivative of the leaf at the point. They are Lipschitz in the leaf parameter. -/
private theorem IsDiscFoliation.exists_isSmallDiscFamily (h : IsDiscFoliation J e) {w₀ : N}
    {c : ℂ} (hp : (w₀, c) ∈ e.source) {r κ ε : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hε : 0 < ε)
    {Q : N × ℂ → Prop} (hQ : ∀ᶠ p in 𝓝 (w₀, c), Q p) :
    ∃ R > 0, R ≤ ε ∧ ∃ ρ > 0, ∃ K : ℝ≥0,
      IsSmallDiscFamily J (e (w₀, c)) (leafDisc I e (e (w₀, c)) c R)
        (R • IsDiscFoliation.leafDeriv I e (e (w₀, c)) (w₀, c)) w₀ ρ r κ K ∧
      ∀ w ∈ ball w₀ ρ, ∀ z ∈ ball (0 : ℂ) 1,
        (w, c + R * z) ∈ IsDiscFoliation.chartSource I e (e (w₀, c)) ∧ Q (w, c + R * z) := by
  set y := e (w₀, c)
  have hp' : (w₀, c) ∈ IsDiscFoliation.chartSource I e y :=
    IsDiscFoliation.mem_chartSource_iff.2 ⟨hp, mem_extChartAt_source y⟩
  have hnhds := IsDiscFoliation.isOpen_chartSource.mem_nhds hp'
  set L := IsDiscFoliation.leafDeriv I e y (w₀, c)
  have hL : 0 < ‖L‖ := norm_pos_iff.2 (h.leafDeriv_ne_zero hp')
  obtain ⟨K, t, ht, hK⟩ := (h.contDiffOn_chart.contDiffAt hnhds).exists_lipschitzOnWith
  have hcont : ContinuousAt (extChartAt I y ∘ e) (w₀, c) :=
    h.contDiffOn_chart.continuousOn.continuousAt hnhds
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((((eventually_mem_set.2 hnhds).and hQ).and (eventually_mem_set.2 ht)).and
      ((Metric.tendsto_nhds.1 hcont r hr).and (Metric.tendsto_nhds.1
        (h.continuousOn_leafDeriv.continuousAt hnhds) (min 1 (κ * ‖L‖)) (by positivity))))
  set R := min ρ (min ε (r / (‖L‖ + 1)))
  have hR : 0 < R := by positivity
  have hmem {w : N} (hw : w ∈ ball w₀ ρ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      (w, c + R * z) ∈ ball (w₀, c) ρ := by
    rw [← ball_prod_same]
    refine ⟨hw, ?_⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hR.le]
    exact (mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hz)).trans_le (min_le_left _ _)
  have hRn (T : ℂ →L[ℝ] E) : ‖R • T‖ = R * ‖T‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
  have hspec {w : N} (hw : w ∈ ball w₀ ρ) :=
    h.leafDisc_spec fun z hz ↦ (hball _ (hmem hw hz)).1.1.1
  refine ⟨R, hR, (min_le_right _ _).trans (min_le_left _ _), ρ, hρ, K,
    ⟨fun w hw ↦ (hspec hw).1, fun w hw z hz ↦ ?_, fun w hw z hz ↦ ?_, fun w hw z hz ↦ ?_,
      fun w hw z hz ↦ ((hspec hw).2 z hz).2, fun w hw w' hw' z hz ↦ ?_⟩,
    fun w hw z hz ↦ (hball _ (hmem hw hz)).1.1⟩
  · exact mem_ball_iff_norm.1 (hball _ (hmem hw hz)).2.1
  · have hq2 := (hball _ (hmem hw hz)).2.2
    rw [dist_eq_norm] at hq2
    rw [((hspec hw).2 z hz).1, hRn]
    have h3 : R ≤ r / (‖L‖ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    refine le_trans ?_ ((le_div_iff₀ (by positivity)).1 h3)
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    linarith [norm_le_norm_add_norm_sub' (IsDiscFoliation.leafDeriv I e y (w, c + R * z)) L,
      hq2.trans_le (min_le_left _ _)]
  · have hq2 := (hball _ (hmem hw hz)).2.2
    rw [dist_eq_norm] at hq2
    rw [((hspec hw).2 z hz).1, ← smul_sub, hRn, hRn, mul_left_comm]
    gcongr
    exact (hq2.trans_le (min_le_right _ _)).le
  · refine (hK.dist_le_mul _ (hball _ (hmem hw hz)).1.2 _
      (hball _ (hmem hw' hz)).1.2).trans_eq ?_
    simp [Prod.dist_eq]

omit [NormedSpace ℝ N] in
/-- The values of `F` near `w₀`, rescaled: `F w = F w₀ + R * a w`. -/
private theorem exists_rescaled_parameter (F : N → ℂ) (w₀ : N) {R : ℝ} (hR : 0 < R) :
    ∃ a : N → ℂ, (∀ w, F w₀ + R * a w = F w) ∧
      (∀ w w', R * ‖a w' - a w‖ = dist (F w) (F w')) ∧
      (ContinuousAt F w₀ → ∀ᶠ w in 𝓝 w₀, a w ∈ ball (0 : ℂ) (1 / 2)) := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  refine ⟨fun w ↦ (F w - F w₀) / R, fun w ↦ by rw [mul_div_cancel₀ _ hR0, add_sub_cancel],
    fun w w' ↦ ?_, fun hF ↦ ?_⟩
  · rw [← sub_div, sub_sub_sub_cancel_right, norm_div, Complex.norm_of_nonneg hR.le,
      mul_div_cancel₀ _ hR.ne', dist_comm, dist_eq_norm]
  · exact ContinuousAt.eventually_mem (by fun_prop) (isOpen_ball.mem_nhds (by simp))

omit [NormedSpace ℝ N] in
/-- **Joining points on nearby discs of a family.** There is `r > 0` with the following property.
Let `V w` be a family of small pseudoholomorphic discs, Lipschitz in `w`, and let `w n` and `w' n`
be parameters, `w n` converging to `w₀`, much closer to each other than `a n` is to `b n`. Then
there are pseudoholomorphic discs `u n`, converging in `C¹` to `V w₀`, which for large `n` pass
through the point `V (w n) (a n)` at `a n` and through `V (w' n) (b n)` at `b n`. -/
private theorem IsSmallDiscFamily.exists_pos_forall_exists_tendsto [I.Boundaryless]
    [FiniteDimensional ℝ E] (J : SmoothAlmostComplexStructure I Y) (y : Y) :
    ∃ r₀ > 0, ∀ {V : N → ℂ → E} {L : ℂ →L[ℝ] E} {w₀ : N} {ρ r κ : ℝ} {K : ℝ≥0},
      IsSmallDiscFamily J y V L w₀ ρ r κ K → r ≤ r₀ → ∀ {w w' : ℕ → N} {a b : ℕ → ℂ} {R : ℝ},
      (∀ n, w n ∈ ball w₀ ρ) → (∀ n, w' n ∈ ball w₀ ρ) → Tendsto w atTop (𝓝 w₀) →
      (∀ n, a n ∈ ball 0 1) → (∀ n, b n ∈ ball 0 1) → 0 < R →
      (∀ n : ℕ, n * dist (w n) (w' n) ≤ R * ‖b n - a n‖) →
      ∃ u : ℕ → ℂ → E, (∀ n, ContDiffOn ℝ 1 (u n) (ball 0 1)) ∧
        (∀ n, ∀ z ∈ ball (0 : ℂ) 1,
          fderiv ℝ (u n) z 1 + J.inChart y (u n z) (fderiv ℝ (u n) z Complex.I) = 0) ∧
        (∀ᶠ n in atTop, u n (a n) = V (w n) (a n) ∧ u n (b n) = V (w' n) (b n)) ∧
        TendstoUniformlyOn u (V w₀) atTop (ball 0 1) ∧
        TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ (V w₀)) atTop (ball 0 1) := by
  obtain ⟨r₀, hr₀, H⟩ :=
    ((J.contDiffAt_inChart y (mem_extChartAt_target y)).of_le (by simp) :
      ContDiffAt ℝ 1 (J.inChart y) (extChartAt I y y)
      ).exists_pos_forall_exists_tendstoUniformlyOn_apply_eq
    (by filter_upwards [extChartAt_target_mem_nhds (I := I) y] with z hz w
        using J.inChart_inChart y hz w)
  refine ⟨r₀, hr₀, fun {V L w₀ ρ r κ K} hV hr w w' a b R hw hw' hwlim ha hb hR hlt ↦ ?_⟩
  have h0 : w₀ ∈ ball w₀ ρ := mem_ball_self (pos_of_mem_ball (hw 0))
  refine H (fun n ↦ V (w n)) (V w₀) (fun n ↦ hV.contDiffOn _ (hw n))
    (fun n z hz ↦ (hV.norm_sub_lt _ (hw n) z hz).trans_le hr)
    (fun n z hz ↦ (hV.norm_fderiv_le _ (hw n) z hz).trans hr)
    (fun n ↦ hV.cauchyRiemann _ (hw n)) (Metric.tendstoUniformlyOn_iff.2 fun η hη ↦ ?_) a b _
    ha hb (isLittleO_iff.2 fun η hη ↦ ?_)
  · have h1 : Tendsto (fun n ↦ K * dist w₀ (w n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := w₀).dist hwlim).const_mul (K : ℝ)
    filter_upwards [h1.eventually_lt_const hη] with n hn z hz
    exact (hV.dist_le _ h0 _ (hw n) z hz).trans_lt hn
  · filter_upwards [eventually_ge_atTop ⌈K * R / η⌉₊] with n hn
    have h1 := hV.dist_le _ (hw n) _ (hw' n) _ (hb n)
    have h3 : K * R ≤ n * η := (div_le_iff₀ hη).1 (Nat.ceil_le.1 hn)
    rw [← dist_eq_norm, dist_comm]
    refine h1.trans (le_of_mul_le_mul_right ?_ hR)
    calc K * dist (w n) (w' n) * R = K * R * dist (w n) (w' n) := by ring
      _ ≤ n * η * dist (w n) (w' n) := by gcongr
      _ = η * (n * dist (w n) (w' n)) := by ring
      _ ≤ η * (R * ‖b n - a n‖) := mul_le_mul_of_nonneg_left (hlt n) hη.le
      _ = η * ‖b n - a n‖ * R := by ring

end Leaves

/-! ### Continuous sheets are Lipschitz -/

namespace PositiveCohomologyAssignment

variable {N E H Y : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y} {Z : Set Y}
  (A : PositiveCohomologyAssignment J Z) {e : OpenPartialHomeomorph (N × ℂ) Y}

include A

/-- **Discs close to a normal disc of a sheet chart meet `Z` at most once.** If pseudoholomorphic
discs `u n` converge in `C¹` to a small normal disc `V` of a sheet chart of `Z`, then for large `n`
the disc `u n` has at most one parameter `‖z‖ < s` over `Z`, for every `s < 1`: its charge is that
of `V`, and each intersection contributes at least as much. -/
private theorem exists_pos_forall_eventually_subsingleton (hE : 4 ≤ finrank ℝ E)
    (hZc : IsClosed Z) {y : Y} {U : Set Y} (hU : U ∈ 𝓝 y)
    (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {w₀ : N} {δ ε : ℝ}
    (h : IsSheetChart e Z w₀ δ ε) (hy : e.target ∈ 𝓝 y) :
    ∃ r > 0, ∃ κ > 0, ∀ (V : ℂ → E) (L : ℂ →L[ℝ] E), L ≠ 0 →
      L 1 + J.inChart y (extChartAt I y y) (L Complex.I) = 0 → ContDiffOn ℝ 1 V (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖V z - extChartAt I y y‖ < r) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z‖ ≤ r) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ V z - L‖ ≤ κ * ‖L‖) →
      ∀ {R s : ℝ}, 0 < R → R ≤ ε → 0 < s → s < 1 →
      (∀ z ∈ ball (0 : ℂ) 1, (extChartAt I y).symm (V z) = e (w₀, R * z)) →
      ∀ {u : ℕ → ℂ → E}, (∀ n, ContDiffOn ℝ 1 (u n) (ball 0 1)) →
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1,
        fderiv ℝ (u n) z 1 + J.inChart y (u n z) (fderiv ℝ (u n) z Complex.I) = 0) →
      TendstoLocallyUniformlyOn u V atTop (ball 0 1) →
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ V) atTop (ball 0 1) →
      ∀ᶠ n in atTop, {z ∈ ball (0 : ℂ) s | (extChartAt I y).symm (u n z) ∈ Z}.Subsingleton := by
  obtain ⟨r, hr, κ, hκ, H⟩ :=
    A.exists_pos_forall_eventually_finite_preimage_and_charge_eq hE hZc hU hZ hy
  refine ⟨r, hr, κ, hκ, fun V L hL hLJ hV hVr hDV hVL R s hR hRε hs hs1 hVe u hu hucr huV hduV ↦ ?_⟩
  have h0 := mem_ball_self (x := w₀) h.base_pos
  have hRs : 0 < R * s := by positivity
  have hRsε : R * s ≤ ε := (mul_le_of_le_one_right hR.le hs1.le).trans hRε
  obtain ⟨hσ, hev⟩ := H V L hL hLJ hV hVr hDV hVL hs (half_lt_self hs) hs1 (fun z hz hzZ ↦ by
      have hsrc := h.mk_mul_mem_source h0 hR hRε (.mk z (mem_ball_zero_iff.1 hz))
      rw [Complex.UnitDisc.coe_mk] at hsrc
      rw [hVe z hz, h.mem_iff _ (e.map_source hsrc), e.left_inv hsrc] at hzZ
      obtain rfl : z = 0 := by simpa [hR.ne'] using hzZ
      simpa using hs) hu hucr huV hduV (h.disc h0 hRs hRsε) fun z ↦ by
    rw [hVe _ (ball_subset_ball hs1.le (Complex.UnitDisc.ofReal_mul_coe_mem_ball hs z)),
      h.disc_apply]
    push_cast
    rw [mul_assoc]
  filter_upwards [hev] with n ⟨τ, hτf, hτ, hhol, hτe, hch⟩
  rw [← Set.not_nontrivial_iff]
  rintro ⟨z, ⟨hz, hzZ⟩, z', ⟨hz', hzZ'⟩, hne⟩
  have hmk {z : ℂ} (hz : z ∈ ball (0 : ℂ) s) : ‖z / s‖ < 1 := by
    rw [norm_div, Complex.norm_of_nonneg hs.le, div_lt_one hs]
    exact mem_ball_zero_iff.1 hz
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hZτ {z : ℂ} (hz : z ∈ ball (0 : ℂ) s) (hzZ : (extChartAt I y).symm (u n z) ∈ Z) :
      Complex.UnitDisc.mk (z / s) (hmk hz) ∈ hτf.toFinset := by
    rw [hτf.mem_toFinset, mem_preimage, hτ, Complex.UnitDisc.coe_mk, mul_div_cancel₀ _ hs0]
    exact hzZ
  have h2 : (1 : ℤ) < hτf.toFinset.card := Nat.one_lt_cast.2 <|
    Finset.one_lt_card.2 ⟨_, hZτ hz hzZ, _, hZτ hz' hzZ', fun h ↦
      hne ((div_left_inj₀ hs0).1 (by simpa using congrArg ((↑) : 𝔻 → ℂ) h))⟩
  have h3 := h.card_mul_charge_normalDisc_le_charge A hτf.isCompact _ (fun z ↦ (hτ z).symm) hhol
    hτf.toFinset (by simp) fun z _ ↦ hτe ⟨z, rfl⟩
  have h4 := A.card_le_charge hτf.isCompact _ (fun z ↦ (hτ z).symm) hhol hτf.toFinset (by simp)
  rw [hch, h.charge_disc A h0 hRs hRsε] at h3 h4
  nlinarith

/-- **A continuous sheet of the support of a positive cohomology assignment is Lipschitz.** Let `Z`
be a closed subset of an almost complex manifold `(Y, J)` without boundary, modelled on a space of
dimension at least `4`, carrying a positive cohomology assignment. Let `e` be a foliation by
`J`-holomorphic discs, and suppose that near the point `e (w₀, F w₀)` the set `Z` has finite
two-dimensional Hausdorff measure, in the chart there, and is the graph `{z = F w}` of a function
`F` which is continuous at `w₀`. Then `F` is Lipschitz near `w₀`. -/
theorem exists_lipschitzOnWith_of_continuousAt (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    (h : IsDiscFoliation J e) {w₀ : N} {F : N → ℂ} (hp : (w₀, F w₀) ∈ e.source) {U : Set Y}
    (hU : U ∈ 𝓝 (e (w₀, F w₀)))
    (hZ : μH[2] (extChartAt I (e (w₀, F w₀)) '' (Z ∩ U)) ≠ ⊤) (hF : ContinuousAt F w₀)
    (hFZ : ∀ᶠ p in 𝓝 (w₀, F w₀), e p ∈ Z ↔ p.2 = F p.1) :
    ∃ K, ∃ t ∈ 𝓝 w₀, LipschitzOnWith K F t := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hFc := OpenPartialHomeomorph.eventually_continuousAt_of_eventually_mem_iff hZc hp hF hFZ
  obtain ⟨e', δ, ε, hsh, hy, he'⟩ := exists_isSheetChart_of_eventually_mem_iff hp hFc hFZ
  set y := e (w₀, F w₀)
  obtain ⟨r₁, hr₁, κ, hκ, H₁⟩ := A.exists_pos_forall_eventually_subsingleton hE hZc hU hZ hsh hy
  obtain ⟨r₂, hr₂, H₂⟩ := IsSmallDiscFamily.exists_pos_forall_exists_tendsto (N := N) J y
  obtain ⟨R, hR, hRε, ρ, hρ, K, hV, hVQ⟩ :=
    h.exists_isSmallDiscFamily (I := I) hp (lt_min hr₁ hr₂) hκ hsh.fiber_pos hFZ
  set V := leafDisc I e y (F w₀) R
  have h0 := mem_ball_self (x := w₀) hρ
  have hsymm {w : N} (hw : w ∈ ball w₀ ρ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      (extChartAt I y).symm (V w z) = e (w, F w₀ + R * z) := by
    simp only [V, leafDisc_apply]
    exact (extChartAt I y).left_inv (IsDiscFoliation.mem_chartSource_iff.1 (hVQ w hw z hz).1).2
  -- The parameter `a w` of the point of `Z` on the leaf over `w`.
  obtain ⟨a, ha, hdist, ha0⟩ := exists_rescaled_parameter F w₀ hR
  obtain ⟨ρ', hρ', hFρ⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_mem_set.2 (ball_mem_nhds w₀ hρ)).and (ha0 hF))
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hVZ {w : N} (hw : w ∈ ball w₀ ρ') : (extChartAt I y).symm (V w (a w)) ∈ Z := by
    obtain ⟨hwρ, hwa⟩ := hFρ w hw
    rw [hsymm hwρ (hsub hwa), (hVQ w hwρ _ (hsub hwa)).2, ha]
  -- If `F` is not Lipschitz, join points of `Z` on nearby leaves by pseudoholomorphic discs.
  by_contra! hno
  obtain ⟨w, w', hw, hw', hwlim, -, hlt⟩ :=
    exists_seq_tendsto_lt_dist_of_forall_not_lipschitzOnWith hno (ball_mem_nhds w₀ hρ')
  obtain ⟨u, hu, hucr, huab, huV, hduV⟩ := H₂ hV (min_le_right _ _) (fun n ↦ (hFρ _ (hw n)).1)
    (fun n ↦ (hFρ _ (hw' n)).1) hwlim (fun n ↦ hsub (hFρ _ (hw n)).2)
    (fun n ↦ hsub (hFρ _ (hw' n)).2) hR fun n ↦ (hlt n).le.trans_eq (hdist _ _).symm
  have hp' : (w₀, F w₀) ∈ IsDiscFoliation.chartSource I e y :=
    IsDiscFoliation.mem_chartSource_iff.2 ⟨hp, mem_extChartAt_source y⟩
  have hev := H₁ (V w₀) _ (smul_ne_zero hR.ne' (h.leafDeriv_ne_zero hp'))
    (by simp only [smul_apply, map_smul, ← smul_add]; rw [h.leafDeriv_cauchyRiemann hp', smul_zero])
    (hV.contDiffOn _ h0) (fun z hz ↦ (hV.norm_sub_lt _ h0 z hz).trans_le (min_le_left _ _))
    (fun z hz ↦ (hV.norm_fderiv_le _ h0 z hz).trans (min_le_left _ _))
    (hV.norm_fderiv_sub_le _ h0) hR hRε (s := 1 / 2) (by norm_num) (by norm_num)
    (fun z hz ↦ (hsymm h0 hz).trans (he' _ _).symm) hu hucr huV.tendstoLocallyUniformlyOn hduV
  -- They meet `Z` in two points, but for large `n` at most once.
  obtain ⟨n, ⟨hua, hub⟩, hn⟩ := (huab.and hev).exists
  have haa : a (w n) = a (w' n) := hn ⟨(hFρ _ (hw n)).2, by rw [hua]; exact hVZ (hw n)⟩
    ⟨(hFρ _ (hw' n)).2, by rw [hub]; exact hVZ (hw' n)⟩
  have h1 := hlt n
  rw [← hdist, haa, sub_self, norm_zero, mul_zero] at h1
  exact h1.not_ge (by positivity)

end PositiveCohomologyAssignment

/-! ### Continuous sheets are pseudoholomorphic -/

section FourManifold

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y} {Z : Set Y}
  {e : OpenPartialHomeomorph (ℂ × ℂ) Y}

omit [I.Boundaryless] in
/-- **A foliation in complex coordinates of the chart.** In dimension four, a foliation is near a
point `p`, after a linear change of the parameters which maps every vertical line `{w} × ℂ` to a
vertical line by a translation, tangent at the point to a real-linear isomorphism
`P : ℂ × ℂ → E` that carries `i` to `J` at the point. -/
private theorem IsDiscFoliation.exists_hasStrictFDerivAt_comp (h : IsDiscFoliation J e)
    (hE : finrank ℝ E = 4) {p : ℂ × ℂ} (hp : p ∈ e.source) :
    ∃ (P : (ℂ × ℂ) ≃L[ℝ] E) (T : ℂ →L[ℝ] ℂ × ℂ),
      (∀ q, J.inChart (e p) (extChartAt I (e p) (e p)) (P q) = P (Complex.I • q)) ∧
      HasStrictFDerivAt (fun q : ℂ × ℂ ↦ extChartAt I (e p) (e (p + (T q.1 + (0, q.2)))))
        (P : ℂ × ℂ →L[ℝ] E) 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  set y := e p
  have hp' : p ∈ IsDiscFoliation.chartSource I e y :=
    IsDiscFoliation.mem_chartSource_iff.2 ⟨hp, mem_extChartAt_source y⟩
  obtain ⟨P, hPJ, hPD⟩ := exists_continuousLinearEquiv_prod_apply_zero_mk hE
    (J.inChart_inChart y (mem_extChartAt_target y)) (h.leafDeriv_cauchyRiemann hp')
    (h.leafDeriv_ne_zero hp')
  set D := fderiv ℝ (extChartAt I y ∘ e) p
  -- The derivative `D` is an isomorphism, and agrees with `P` on vertical vectors.
  let M : (ℂ × ℂ) ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveOfFinrankEq (D : ℂ × ℂ →ₗ[ℝ] E)
    (h.injective_fderiv_chart hp') (by rw [hE, finrank_prod, Complex.finrank_real_complex])
  let T : ℂ →L[ℝ] ℂ × ℂ := (M.symm.toLinearMap ∘ₗ P.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.inl ℝ ℂ ℂ).toContinuousLinearMap
  have hM (q : ℂ × ℂ) : M q = D q := by
    rw [← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofInjectiveOfFinrankEq,
      ContinuousLinearMap.coe_coe]
  have hT (a : ℂ) : D (T a) = P (a, 0) := by
    rw [← hM]
    simp [T]
  refine ⟨P, T, hPJ, ?_⟩
  have hD : HasStrictFDerivAt (extChartAt I y ∘ e) D p :=
    (h.contDiffOn_chart.contDiffAt (IsDiscFoliation.isOpen_chartSource.mem_nhds hp')
      ).hasStrictFDerivAt_fderiv one_ne_zero
  let S : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    T ∘L ContinuousLinearMap.fst ℝ ℂ ℂ + .inr ℝ ℂ ℂ ∘L ContinuousLinearMap.snd ℝ ℂ ℂ
  have hS (q : ℂ × ℂ) : S q = T q.1 + (0, q.2) := by simp [S]
  simp only [← hS]
  refine (HasStrictFDerivAt.comp (0 : ℂ × ℂ) (g := extChartAt I y ∘ e) (f := fun q ↦ p + S q)
    (by simpa using hD) (S.hasStrictFDerivAt.const_add p)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, hS, map_add, hT, ← IsDiscFoliation.leafDeriv_apply, ← hPD,
    ← map_add]
  simp

namespace PositiveCohomologyAssignment

/-- **A continuous sheet of the support of a positive cohomology assignment is a `J`-holomorphic
disc.** Let `Z` be a closed subset of an almost complex four-manifold `(Y, J)` without boundary,
carrying a positive cohomology assignment. Let `e` be a foliation by `J`-holomorphic discs, and
suppose that near the point `y = e (w₀, F w₀)` the set `Z` has finite two-dimensional Hausdorff
measure, in the chart there, and is the graph `{z = F w}` of a function `F` which is continuous at
`w₀`. Then for some neighbourhood `U` of `y` the set `Z ∩ U` is the image of the unit disc under a
smooth embedding `u` with `u 0 = y` which is immersive and pseudoholomorphic. -/
theorem exists_isEmbedding_isPseudoholomorphicOn_of_continuousAt [MeasurableSpace E] [BorelSpace E]
    (A : PositiveCohomologyAssignment J Z) (hE : finrank ℝ E = 4) (hZc : IsClosed Z)
    (h : IsDiscFoliation J e) {w₀ : ℂ} {F : ℂ → ℂ} (hp : (w₀, F w₀) ∈ e.source) {U : Set Y}
    (hU : U ∈ 𝓝 (e (w₀, F w₀)))
    (hZ : μH[2] (extChartAt I (e (w₀, F w₀)) '' (Z ∩ U)) ≠ ⊤) (hF : ContinuousAt F w₀)
    (hFZ : ∀ᶠ p in 𝓝 (w₀, F w₀), e p ∈ Z ↔ p.2 = F p.1) :
    ∃ (u : ℂ → Y) (V : Set Y), IsOpen V ∧ u 0 = e (w₀, F w₀) ∧ u '' ball 0 1 = Z ∩ V ∧
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u (ball 0 1) ∧ IsEmbedding (fun z : ball (0 : ℂ) 1 ↦ u z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) I u z) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  obtain ⟨K, t, ht, hK⟩ := A.exists_lipschitzOnWith_of_continuousAt hE.ge hZc h hp hU hZ hF hFZ
  obtain ⟨P, T, hPJ, hf⟩ := h.exists_hasStrictFDerivAt_comp (I := I) hE hp
  set y := e (w₀, F w₀)
  -- The sheet is the graph of `g` in the coordinates adapted to `P`.
  let α : ℂ → ℂ := fun a ↦ w₀ + (T a).1
  have hα : Tendsto α (𝓝 0) (𝓝 w₀) := Continuous.tendsto' (by fun_prop) _ _ (by simp [α])
  let g : ℂ → ℂ := fun a ↦ F (α a) - (F w₀ + (T a).2)
  let l : ℂ →L[ℝ] ℂ := .fst ℝ ℂ ℂ ∘L T
  let m : ℂ →L[ℝ] ℂ := .snd ℝ ℂ ℂ ∘L T
  have hαL : LipschitzWith ‖l‖₊ α := .of_dist_le_mul fun a b ↦ by
    simpa [α, l, dist_eq_norm, ← Prod.fst_sub, ← map_sub] using l.le_opNorm (a - b)
  have hmL : LipschitzWith ‖m‖₊ fun a ↦ F w₀ + (T a).2 := .of_dist_le_mul fun a b ↦ by
    simpa [m, dist_eq_norm, ← Prod.snd_sub, ← map_sub] using m.le_opNorm (a - b)
  have hg : LipschitzOnWith (K * ‖l‖₊ + ‖m‖₊) g (α ⁻¹' t) :=
    (hK.comp hαL.lipschitzOnWith (mapsTo_preimage _ _)).sub hmL.lipschitzOnWith
  have hc : Tendsto (fun q : ℂ × ℂ ↦ (w₀, F w₀) + (T q.1 + (0, q.2))) (𝓝 0) (𝓝 (w₀, F w₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hsrc : ∀ᶠ q in 𝓝 (0 : ℂ × ℂ),
      e ((w₀, F w₀) + (T q.1 + (0, q.2))) ∈ (extChartAt I y).source :=
    ((e.continuousAt hp).tendsto.comp hc).eventually (extChartAt_source_mem_nhds (I := I) y)
  obtain ⟨F', t', L, ht', hF', hF0', hF'Z⟩ := hf.exists_lipschitzOnWith_eventually_mem_iff
    (hα.eventually_mem ht) hg (by simp [g, α]) (S := (extChartAt I y).symm ⁻¹' Z) (by
      filter_upwards [hc.eventually hFZ, hsrc] with q hq hqs
      rw [mem_preimage, (extChartAt I y).left_inv hqs, hq]
      simp only [g, α, Prod.fst_add, Prod.snd_add, add_zero, eq_sub_iff_add_eq]
      rw [← add_assoc, add_comm q.2])
  refine A.exists_isEmbedding_isPseudoholomorphicOn_of_lipschitzOnWith hPJ ht' hF' hF0' ?_
  simpa using hF'Z

end PositiveCohomologyAssignment

end FourManifold

end TauCeti
