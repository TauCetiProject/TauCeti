/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Binary
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Operator.NonlinearRightInverse
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Topology.MetricSpace.Contracting
import TauCeti.Geometry.Manifold.ModelWithCorners.Boundaryless
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Ultrametric

/-!
# Powers and commutators on small balls in a Lie group

In a complete ultrametric chart at the identity, powers with exponent nonzero in the
field scale sufficiently small balls by the norm of the exponent. Commutators shrink
them by an arbitrarily small factor. In particular, commutators on a sufficiently
small ball are fourth powers in that ball even over the 2-adics.

The strict derivatives of products and powers and the estimates for commutators need neither
completeness nor an ultrametric norm. They hold over any nontrivially normed field `𝕜`, at
smoothness at least `minSmoothness 𝕜 1`: `C¹` over `ℝ` or `ℂ`, and analytic over other fields.

The argument uses strict differentiation as in the chart estimates for left translations
in `TauCeti.Geometry.Lie.Haar.Ultrametric`. Compare Schneider, *p-Adic Lie Groups*, Theorem 27.1.
-/

public section

open TauCeti Filter Metric Set Topology
open scoped Manifold ContDiff commutatorElement

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G]

local notation "e" => extChartAt I (1 : G)

/-- At an interior identity, multiplication in coordinates has strict derivative addition. -/
theorem hasStrictFDerivAt_extChartAt_mul [MulOneClass G] {n : ℕ∞ω} [ContMDiffMul I n G]
    (hn : minSmoothness 𝕜 1 ≤ n) (h₁ : I.IsInteriorPoint (1 : G)) :
    HasStrictFDerivAt (fun z : E × E ↦ e ((e).symm z.1 * (e).symm z.2))
      (ContinuousLinearMap.fst 𝕜 E E + ContinuousLinearMap.snd 𝕜 E E) (e 1, e 1) := by
  have h : HasFDerivAt (fun a ↦ e ((e).symm a)) (ContinuousLinearMap.id 𝕜 E) (e 1) := by
    refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp h₁)] with a ha
    exact (e).right_inv ha
  refine ContMDiffAt.hasStrictFDerivAt_extChartAt_of_slices (I := I) (J := I) (K := I)
    (x := (1 : G)) (y := 1) (z := 1) (m := fun z ↦ z.1 * z.2)
    (contMDiffAt_fst.mul contMDiffAt_snd) hn (one_mul _) h₁ h₁ _ ?_ ?_
  · simp only [mul_one]
    exact h.congr_fderiv (by ext; simp)
  · simp only [one_mul]
    exact h.congr_fderiv (by ext; simp)

section Monoid

variable [Monoid G]

private theorem eventually_pow_mem_extChartAt_source {m : ℕ∞ω} [ContMDiffMul I m G] (n : ℕ) :
    ∀ᶠ a in 𝓝 (e 1), (e).symm a ^ n ∈ (e).source := by
  have : ContinuousMul G := continuousMul_of_contMDiffMul I m
  exact extChartAt_preimage_mem_nhds (I := I) (x := (1 : G))
    ((continuousAt_id.pow n).preimage_mem_nhds (t := (e).source)
      (by simp only [Pi.pow_apply, id_eq, one_pow]; exact extChartAt_source_mem_nhds _))

/-- At an interior identity, taking the `n`-th power in coordinates has strict derivative
multiplication by `n`. -/
theorem hasStrictFDerivAt_extChartAt_pow {m : ℕ∞ω} [ContMDiffMul I m G]
    (hm : minSmoothness 𝕜 1 ≤ m) (h₁ : I.IsInteriorPoint (1 : G)) (n : ℕ) :
    HasStrictFDerivAt (fun a ↦ e ((e).symm a ^ n)) ((n : 𝕜) • ContinuousLinearMap.id 𝕜 E)
      (e 1) := by
  induction n with
  | zero => simpa using (hasStrictFDerivAt_const (𝕜 := 𝕜) (e 1) (e 1))
  | succ n ih =>
    have hmul := hasStrictFDerivAt_extChartAt_mul I G hm h₁
    have h := HasStrictFDerivAt.comp (e 1) (g := fun z : E × E ↦ e ((e).symm z.1 * (e).symm z.2))
      (by simpa only [extChartAt_to_inv, one_pow, id_eq] using hmul)
      (ih.prodMk (hasStrictFDerivAt_id (𝕜 := 𝕜) (e 1)))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext
      simp [add_smul]
    · filter_upwards [eventually_pow_mem_extChartAt_source I G (m := m) n] with a ha
      rw [(e).left_inv ha, id_eq, pow_succ]

variable [ContMDiffMul I ω G]

include I in
/-- If `‖p‖ < 1`, every element sufficiently close to the
identity tends to the identity under iteration of the p-th power map. -/
theorem eventually_tendsto_pow_pow
    {p : ℕ} (hlt : ‖(p : 𝕜)‖ < 1) :
    ∀ᶠ g : G in 𝓝 1, Tendsto (fun n : ℕ ↦ g ^ p ^ n) atTop (𝓝 1) := by
  by_cases hp : p = 0
  · subst p
    refine Eventually.of_forall fun g ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [zero_pow hn.ne']
  have h𝕜 : ¬ IsRCLikeNormedField 𝕜 := by
    intro h
    let := h.rclike 𝕜
    rw [RCLike.norm_natCast] at hlt
    exact hlt.not_ge (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)
  have : I.Boundaryless := ⟨I.range_eq_univ_of_not_isRCLikeNormedField h𝕜⟩
  obtain ⟨c, hc, hc1⟩ := exists_between hlt
  have hc0 := (norm_nonneg _).trans hc.le
  have hd := I.hasStrictFDerivAt_extChartAt_pow G (m := ω) le_top
    BoundarylessManifold.isInteriorPoint p
  obtain ⟨s, hs, h⟩ := hd.exists_lipschitzOnWith_of_nnNorm_lt ⟨c, hc0⟩ (by
    apply NNReal.coe_lt_coe.mp
    rw [coe_nnNorm, norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      ContinuousLinearMap.norm_id_le) hc)
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hs (eventually_pow_mem_extChartAt_source I G (m := ω) p))
  let f := fun a ↦ e ((e).symm a ^ p)
  have hfix : f (e 1) = e 1 := by simp [f]
  have hl : LipschitzOnWith ⟨c, hc0⟩ f (closedBall (e 1) r) :=
    h.mono fun _ ha ↦ (hsub ha).1
  have h0 := mem_closedBall_self (x := e 1) hr.le
  have hm : MapsTo f (closedBall (e 1) r) (closedBall (e 1) r) := by
    intro a ha
    have hd := hl.dist_le_mul a ha _ h0
    rw [hfix] at hd
    exact mem_closedBall.mpr (hd.trans
      ((mul_le_of_le_one_left dist_nonneg hc1.le).trans (mem_closedBall.mp ha)))
  filter_upwards [extChartAt_symm_image_closedBall_mem_nhds (I := I) (x := (1 : G)) hr]
    with g hg
  obtain ⟨a, ha, rfl⟩ := hg
  have ht := hl.tendsto_iterate_of_isFixedPt (NNReal.coe_lt_one.mp hc1) hm ha h0 hfix
  have hlim := (continuousAt_extChartAt_symm (I := I) (1 : G)).tendsto.comp ht
  rw [extChartAt_to_inv] at hlim
  refine hlim.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ p, pow_mul, ← ih]
    exact (e).left_inv (hsub (hm.iterate n ha)).2

variable [IsUltrametricDist E]

/-- Sufficiently small closed chart balls around the identity map onto balls with
radius multiplied by `‖n‖` under the `n`-th power map, provided `n` is nonzero in the field. -/
theorem eventually_image_pow_extChartAt_symm_closedBall [CompleteSpace E]
    {n : ℕ} (hn : (n : 𝕜) ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), (fun g : G ↦ g ^ n) '' ((e).symm '' closedBall (e 1) r) =
      (e).symm '' closedBall (e 1) (‖(n : 𝕜)‖ * r) := by
  let f := fun a ↦ (n : 𝕜)⁻¹ • e ((e).symm a ^ n)
  have hf : HasStrictFDerivAt f (ContinuousLinearMap.id 𝕜 E) (e 1) := by
    have hd := I.hasStrictFDerivAt_extChartAt_pow G (m := ω) le_top
      BoundarylessManifold.isInteriorPoint n
    exact (hd.const_smul (n : 𝕜)⁻¹).congr_fderiv (inv_smul_smul₀ hn _)
  obtain ⟨s, hs, h⟩ := hf.approximates_deriv_on_nhds (c := 1 / 2) (Or.inr (by norm_num))
  filter_upwards [eventually_closedBall_subset hs,
    eventually_closedBall_subset (eventually_pow_mem_extChartAt_source I G (m := ω) n)]
    with r hr hr'
  have heq := (h.mono_set hr).image_closedBall_eq_of_isUltrametricDist (by norm_num)
  have h0 : (n : 𝕜) • f (e 1) = e 1 := by simp [f, smul_inv_smul₀ hn]
  have him := smul_image_closedBall hn (f (e 1)) r
  rw [h0, ← heq] at him
  rw [← him, image_image, image_image, image_image]
  refine image_congr fun a ha ↦ ?_
  simp only [f, smul_inv_smul₀ hn]
  exact ((e).left_inv (hr' ha)).symm

end Monoid

section Commutator

variable [Group G] {n : ℕ∞ω} [LieGroup I n G]

/-- In coordinates at the identity the commutator has zero strict derivative. -/
theorem hasStrictFDerivAt_extChartAt_commutatorElement (hn : minSmoothness 𝕜 1 ≤ n) :
    HasStrictFDerivAt (fun z : E × E ↦ e ⁅(e).symm z.1, (e).symm z.2⁆)
      (0 : E × E →L[𝕜] E) (e 1, e 1) := by
  have h₁ := ContMDiffMul.isInteriorPoint (I := I) (n := n)
    (ENat.one_le_iff_ne_zero_withTop.1 (le_minSmoothness.trans hn)) (1 : G)
  refine ContMDiffAt.hasStrictFDerivAt_extChartAt_of_slices (I := I) (J := I) (K := I) (n := n)
    (x := (1 : G)) (y := 1) (z := 1) (m := fun z ↦ ⁅z.1, z.2⁆) ?_ hn (by simp) h₁ h₁ _ ?_ ?_
  · simp only [commutatorElement_def]
    exact ((contMDiffAt_fst.mul contMDiffAt_snd).mul contMDiffAt_fst.inv).mul contMDiffAt_snd.inv
  all_goals simpa using (hasFDerivAt_const (𝕜 := 𝕜) (e 1) (e 1))

/-- Near the identity, a commutator `⁅x, y⁆` lies in the chart at the identity, and its distance
from the identity there is at most that of `y` times any prescribed positive factor. -/
theorem eventually_norm_extChartAt_commutatorElement_sub_le (hn : minSmoothness 𝕜 1 ≤ n)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ z : E × E in 𝓝 (e 1, e 1), ⁅(e).symm z.1, (e).symm z.2⁆ ∈ (e).source ∧
      ‖e ⁅(e).symm z.1, (e).symm z.2⁆ - e 1‖ ≤ c * ‖z.2 - e 1‖ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
  let m := fun z : E × E ↦ ⁅(e).symm z.1, (e).symm z.2⁆
  have hm : m (e 1, e 1) = 1 := by simp [m]
  have ht : ∀ᶠ z in 𝓝 (e 1, e 1), m z ∈ (e).source := by
    have h := continuousAt_extChartAt_symm (I := I) (1 : G)
    have h₁ := h.comp (x := (e 1, e 1)) continuousAt_fst
    have h₂ := h.comp (x := (e 1, e 1)) continuousAt_snd
    have hcont : ContinuousAt m (e 1, e 1) :=
      ((h₁.mul h₂).mul h₁.inv).mul h₂.inv
    exact hcont.eventually (by rw [hm]; exact extChartAt_source_mem_nhds _)
  have hd := hasStrictFDerivAt_extChartAt_commutatorElement I G hn
  obtain ⟨s, hs, h⟩ := hd.approximates_deriv_on_nhds (c := ⟨c, hc.le⟩) (Or.inr hc)
  -- Compare the commutators at `(a, b)` and at `(a, e 1)`; the second is trivial.
  have hs' : ∀ᶠ z : E × E in 𝓝 (e 1, e 1), (z.1, e 1) ∈ s :=
    (continuousAt_fst.prodMk continuousAt_const).eventually hs
  filter_upwards [hs, hs', ht] with ⟨a, b⟩ hab ha hsource
  refine ⟨hsource, ?_⟩
  -- The approximation bound coerces the nonnegative constant ⟨c, hc.le⟩ back to ℝ.
  simpa using! h (a, b) hab (a, e 1) ha

include I in
/-- Arbitrarily small neighbourhoods of the identity are closed under commutators. -/
theorem exists_mem_nhds_one_forall_commutatorElement_mem (hn : minSmoothness 𝕜 1 ≤ n) {U : Set G}
    (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), V ⊆ U ∧ ∀ x ∈ V, ∀ y ∈ V, ⁅x, y⁆ ∈ V := by
  obtain ⟨r, hr, hcomm⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_norm_extChartAt_commutatorElement_sub_le I G hn one_pos)
  obtain ⟨s, hs, hsU⟩ := Metric.mem_nhds_iff.1 (extChartAt_preimage_mem_nhds (I := I) hU)
  have ht : 0 < min r s := lt_min hr hs
  refine ⟨{g | g ∈ (e).source ∧ e g ∈ ball (e 1) (min r s)}, ?_, fun g ⟨hg, hgr⟩ ↦ ?_, ?_⟩
  · exact inter_mem (extChartAt_source_mem_nhds (I := I) (1 : G))
      ((continuousAt_extChartAt (I := I) (1 : G)).preimage_mem_nhds (ball_mem_nhds _ ht))
  · simpa only [mem_preimage, (e).left_inv hg] using
      hsU (ball_subset_ball (min_le_right r s) hgr)
  · rintro x ⟨hx, hxr⟩ y ⟨hy, hyr⟩
    have h := hcomm (e x, e y) (by
      rw [← ball_prod_same]
      exact mk_mem_prod (ball_subset_ball (min_le_left r s) hxr)
        (ball_subset_ball (min_le_left r s) hyr))
    simp only [(e).left_inv hx, (e).left_inv hy, one_mul] at h
    exact ⟨h.1, mem_ball_iff_norm.2 (h.2.trans_lt (mem_ball_iff_norm.1 hyr))⟩

/-- The commutators of elements of a small chart ball lie in the ball scaled by
any prescribed positive factor. -/
theorem eventually_commutatorElement_mem_extChartAt_symm_closedBall
    (hn : minSmoothness 𝕜 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ (e).symm '' closedBall (e 1) r,
      ∀ y ∈ (e).symm '' closedBall (e 1) r,
        ⁅x, y⁆ ∈ (e).symm '' closedBall (e 1) (c * r) := by
  filter_upwards [eventually_closedBall_subset
    (eventually_norm_extChartAt_commutatorElement_sub_le I G hn hc)] with r hr
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hab : (a, b) ∈ closedBall (e 1, e 1) r := by
    rw [← closedBall_prod_same]
    exact mk_mem_prod ha hb
  obtain ⟨hsource, hle⟩ := hr hab
  exact ⟨_, mem_closedBall_iff_norm.2 (hle.trans (mul_le_mul_of_nonneg_left
    (mem_closedBall_iff_norm.1 hb) hc.le)), (e).left_inv hsource⟩

end Commutator

variable [Group G] [LieGroup I ω G]

/-- On sufficiently small chart balls every commutator is a single `n`-th power
of an element of the same ball, for any fixed exponent nonzero in the field. -/
theorem eventually_exists_pow_eq_commutatorElement [CompleteSpace E]
    {n : ℕ} (hn : (n : 𝕜) ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ (e).symm '' closedBall (e 1) r,
      ∀ y ∈ (e).symm '' closedBall (e 1) r,
        ∃ z ∈ (e).symm '' closedBall (e 1) r, z ^ n = ⁅x, y⁆ := by
  have hn' := norm_pos_iff.mpr hn
  let T := (n : 𝕜) • ContinuousLinearMap.id 𝕜 E
  have hanti : AntilipschitzWith ‖(n : 𝕜)‖₊⁻¹ T := by
    rw [← nnNorm_inv]
    exact (lipschitzWith_smul (n : 𝕜)⁻¹).to_rightInverse (inv_smul_smul₀ hn)
  have honto : Function.Surjective T := MulAction.surjective₀ hn
  let R : T.NonlinearRightInverse := .ofAntilipschitzWith hanti honto
  have h₁ := ContMDiffMul.isInteriorPoint (I := I) (n := ω) (by simp) (1 : G)
  obtain ⟨s, hs, h⟩ := (I.hasStrictFDerivAt_extChartAt_pow G (m := ω) le_top h₁
    n).approximates_deriv_on_nhds (c := ‖(n : 𝕜)‖₊ / 2) (Or.inr (by simpa using half_pos hn'))
  filter_upwards [eventually_closedBall_subset hs,
    eventually_closedBall_subset (eventually_pow_mem_extChartAt_source I G (m := ω) n),
    eventually_commutatorElement_mem_extChartAt_symm_closedBall I G (n := ω) le_top
      (half_pos hn')]
    with r hr ht hc x hx y hy
  obtain ⟨a, ha, he⟩ := hc x hx y hy
  have hr0 := dist_nonneg.trans (mem_closedBall.mp hx.choose_spec.1)
  have hsurj := h.surjOn_closedBall_of_nonlinearRightInverse R hr0 hr
  have hR : R.nnNorm = ‖(n : 𝕜)‖₊⁻¹ :=
    ContinuousLinearMap.NonlinearRightInverse.ofAntilipschitzWith_nnNorm hanti honto
  simp only [hR, NNReal.coe_inv, coe_nnNorm, inv_inv, NNReal.coe_div, NNReal.coe_ofNat,
    sub_half, extChartAt_to_inv, one_pow] at hsurj
  obtain ⟨b, hb, hba⟩ := hsurj ha
  exact ⟨_, mem_image_of_mem _ hb, ((e).left_inv (ht hb)).symm.trans
    ((congrArg (e).symm hba).trans he)⟩

end ModelWithCorners
