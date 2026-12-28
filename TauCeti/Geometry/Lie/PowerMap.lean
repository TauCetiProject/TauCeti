/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Binary
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.MulAction
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.ModelWithCorners.Boundaryless
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Ultrametric

/-!
# Powers and commutators on small balls in an analytic Lie group

In a complete ultrametric chart at the identity, powers with exponent nonzero in the
field scale sufficiently small balls by the norm of the exponent. Commutators shrink
them by an arbitrarily small factor. In particular, commutators on a sufficiently
small ball are fourth powers in that ball even over the 2-adics.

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

section Monoid

variable [Monoid G] [ContMDiffMul I ω G]

section Differential

variable [I.Boundaryless]

/-- In coordinates at the identity, multiplication has strict derivative addition. -/
theorem hasStrictFDerivAt_extChartAt_mul :
    HasStrictFDerivAt (fun z : E × E ↦ e ((e).symm z.1 * (e).symm z.2))
      (ContinuousLinearMap.fst 𝕜 E E + ContinuousLinearMap.snd 𝕜 E E) (e 1, e 1) := by
  have h : HasFDerivAt (fun a ↦ e ((e).symm a)) (ContinuousLinearMap.id 𝕜 E) (e 1) := by
    apply (hasFDerivAt_id _).congr_of_eventuallyEq
    filter_upwards [extChartAt_target_mem_nhds (I := I) (1 : G)] with a ha using (e).right_inv ha
  refine ContMDiffAt.hasStrictFDerivAt_extChartAt_of_slices (I := I) (J := I) (K := I)
    (x := (1 : G)) (y := 1) (z := 1) (m := fun z ↦ z.1 * z.2)
    (contMDiffAt_fst.mul contMDiffAt_snd) (one_mul _) _ ?_ ?_
  · simp only [mul_one]
    exact h.congr_fderiv (by ext; simp)
  · simp only [one_mul]
    exact h.congr_fderiv (by ext; simp)

/-- In coordinates at the identity, taking the `n`-th power has strict derivative
multiplication by `n`. -/
theorem hasStrictFDerivAt_extChartAt_pow (n : ℕ) :
    HasStrictFDerivAt (fun a ↦ e ((e).symm a ^ n)) ((n : 𝕜) • ContinuousLinearMap.id 𝕜 E)
      (e 1) := by
  induction n with
  | zero => simpa using (hasStrictFDerivAt_const (𝕜 := 𝕜) (e 1) (e 1))
  | succ n ih =>
    have hm := hasStrictFDerivAt_extChartAt_mul I G
    have h := HasStrictFDerivAt.comp (e 1) (g := fun z : E × E ↦ e ((e).symm z.1 * (e).symm z.2))
      (by simpa only [extChartAt_to_inv, one_pow, id_eq] using hm)
      (ih.prodMk (hasStrictFDerivAt_id (𝕜 := 𝕜) (e 1)))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext
      simp [add_smul]
    · have : ContinuousMul G := continuousMul_of_contMDiffMul I ω
      have hc := (continuousAt_extChartAt_symm (I := I) (1 : G)).pow n
      filter_upwards [hc.preimage_mem_nhds (t := (e).source)
        (by rw [Pi.pow_apply, extChartAt_to_inv, one_pow]; exact extChartAt_source_mem_nhds _)]
        with a ha
      simp only [mem_preimage, Pi.pow_apply] at ha
      rw [(e).left_inv ha, id_eq, pow_succ]

include I in
/-- If the norm of `p` is less than one, every element sufficiently close to the
identity tends to the identity under iteration of the p-th power map. -/
theorem eventually_tendsto_pow_pow {p : ℕ} (hlt : ‖(p : 𝕜)‖ < 1) :
    ∀ᶠ g : G in 𝓝 1, Tendsto (fun n : ℕ ↦ g ^ p ^ n) atTop (𝓝 1) := by
  have : ContinuousMul G := continuousMul_of_contMDiffMul I ω
  obtain ⟨c, hc, hc1⟩ := exists_between hlt
  have hc0 := (norm_nonneg _).trans hc.le
  have hd := I.hasStrictFDerivAt_extChartAt_pow G p
  obtain ⟨s, hs, h⟩ := hd.exists_lipschitzOnWith_of_nnNorm_lt ⟨c, hc0⟩ (by
    apply NNReal.coe_lt_coe.mp
    rw [coe_nnNorm, norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      ContinuousLinearMap.norm_id_le) hc)
  have ht : ∀ᶠ a in 𝓝 (e 1), (e).symm a ^ p ∈ (e).source := by
    apply ((continuousAt_extChartAt_symm (I := I) (1 : G)).pow p).eventually
    rw [Pi.pow_apply, extChartAt_to_inv, one_pow]
    exact extChartAt_source_mem_nhds _
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hs ht)
  filter_upwards [extChartAt_symm_image_closedBall_mem_nhds (I := I) (x := (1 : G)) hr]
    with g hg
  have hmem (n : ℕ) : g ^ p ^ n ∈ (e).symm '' closedBall (e 1) (c ^ n * r) := by
    induction n with
    | zero => simpa using hg
    | succ n ih =>
      obtain ⟨a, ha, he⟩ := ih
      have ha' := hsub (closedBall_subset_closedBall
        (mul_le_of_le_one_left hr.le (pow_le_one₀ hc0 hc1.le)) ha)
      rw [pow_succ p, pow_mul, ← he, pow_succ', mul_assoc]
      refine ⟨_, mem_closedBall.mpr ?_, (e).left_inv ha'.2⟩
      have hle := h.dist_le_mul a ha'.1 (e 1) (mem_of_mem_nhds hs)
      rw [extChartAt_to_inv, one_pow] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp ha) hc0)
  have hlim : Tendsto (fun n : ℕ ↦ c ^ n * r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const r
  refine tendsto_def.mpr fun s hs ↦ ?_
  have hcont := continuousAt_extChartAt_symm (I := I) (1 : G)
  have hs' := hcont.preimage_mem_nhds (t := s) (by rwa [extChartAt_to_inv])
  filter_upwards [hlim.eventually (eventually_closedBall_subset hs')] with n hn
  exact image_subset_iff.mpr hn (hmem n)

end Differential

variable [IsUltrametricDist E]

/-- Sufficiently small closed chart balls around the identity map onto balls with
radius multiplied by `‖n‖` under the `n`-th power map, provided `n` is nonzero in the field. -/
theorem eventually_image_pow_extChartAt_symm_closedBall [CompleteSpace E]
    {n : ℕ} (hn : (n : 𝕜) ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), (fun g : G ↦ g ^ n) '' ((e).symm '' closedBall (e 1) r) =
      (e).symm '' closedBall (e 1) (‖(n : 𝕜)‖ * r) := by
  have : ContinuousMul G := continuousMul_of_contMDiffMul I ω
  let f := fun a ↦ (n : 𝕜)⁻¹ • e ((e).symm a ^ n)
  have hf : HasStrictFDerivAt f (ContinuousLinearMap.id 𝕜 E) (e 1) := by
    exact ((hasStrictFDerivAt_extChartAt_pow I G n).const_smul (n : 𝕜)⁻¹).congr_fderiv
      (inv_smul_smul₀ hn _)
  obtain ⟨s, hs, h⟩ := hf.approximates_deriv_on_nhds (c := 1 / 2) (Or.inr (by norm_num))
  have ht : ∀ᶠ a in 𝓝 (e 1), (e).symm a ^ n ∈ (e).source := by
    apply ((continuousAt_extChartAt_symm (I := I) (1 : G)).pow n).eventually
    rw [Pi.pow_apply, extChartAt_to_inv, one_pow]
    exact extChartAt_source_mem_nhds _
  filter_upwards [eventually_closedBall_subset hs, eventually_closedBall_subset ht] with r hr hr'
  have heq := (h.mono_set hr).image_closedBall_eq_of_isUltrametricDist (by norm_num)
  have h0 : (n : 𝕜) • f (e 1) = e 1 := by simp [f, smul_inv_smul₀ hn]
  have him := smul_image_closedBall hn (f (e 1)) r
  rw [h0, ← heq] at him
  rw [← him, image_image, image_image, image_image]
  refine image_congr fun a ha ↦ ?_
  simp only [f, smul_inv_smul₀ hn]
  exact ((e).left_inv (hr' ha)).symm

end Monoid

variable [Group G] [LieGroup I ω G]

section Differential

variable [I.Boundaryless]

/-- In coordinates at the identity the commutator has zero strict derivative. -/
theorem hasStrictFDerivAt_extChartAt_commutatorElement :
    HasStrictFDerivAt (fun z : E × E ↦ e ⁅(e).symm z.1, (e).symm z.2⁆)
      (0 : E × E →L[𝕜] E) (e 1, e 1) := by
  refine ContMDiffAt.hasStrictFDerivAt_extChartAt_of_slices (I := I) (J := I) (K := I)
    (x := (1 : G)) (y := 1) (z := 1) (m := fun z ↦ ⁅z.1, z.2⁆) ?_ (by simp) _ ?_ ?_
  · simp only [commutatorElement_def]
    exact ((contMDiffAt_fst.mul contMDiffAt_snd).mul contMDiffAt_fst.inv).mul contMDiffAt_snd.inv
  all_goals simpa using (hasFDerivAt_const (𝕜 := 𝕜) (e 1) (e 1))

/-- The commutators of elements of a small chart ball lie in the ball scaled by
any prescribed positive factor. -/
theorem eventually_commutatorElement_mem_extChartAt_symm_closedBall
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ (e).symm '' closedBall (e 1) r,
      ∀ y ∈ (e).symm '' closedBall (e 1) r,
        ⁅x, y⁆ ∈ (e).symm '' closedBall (e 1) (c * r) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ω
  let m := fun z : E × E ↦ ⁅(e).symm z.1, (e).symm z.2⁆
  have hm : m (e 1, e 1) = 1 := by simp [m]
  have ht : ∀ᶠ z in 𝓝 (e 1, e 1), m z ∈ (e).source := by
    have h := continuousAt_extChartAt_symm (I := I) (1 : G)
    have h₁ := h.comp (x := (e 1, e 1)) continuousAt_fst
    have h₂ := h.comp (x := (e 1, e 1)) continuousAt_snd
    have hcont : ContinuousAt m (e 1, e 1) :=
      ((h₁.mul h₂).mul h₁.inv).mul h₂.inv
    exact hcont.eventually (by rw [hm]; exact extChartAt_source_mem_nhds _)
  have hd := hasStrictFDerivAt_extChartAt_commutatorElement I G
  obtain ⟨s, hs, h⟩ := hd.approximates_deriv_on_nhds (c := ⟨c, hc.le⟩) (Or.inr hc)
  filter_upwards [eventually_closedBall_subset (inter_mem hs ht)] with r hr
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hab : (a, b) ∈ closedBall (e 1, e 1) r := by
    rw [← closedBall_prod_same]
    exact mk_mem_prod ha hb
  refine ⟨e (m (a, b)), mem_closedBall_iff_norm.mpr ?_, (e).left_inv (hr hab).2⟩
  have hle := h (a, b) (hr hab).1 (e 1, e 1) (mem_of_mem_nhds hs)
  simp at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hab) hc.le)

end Differential

variable [IsUltrametricDist E]

/-- On sufficiently small chart balls every commutator is a single `n`-th power
of an element of the same ball, for any fixed exponent nonzero in the field. -/
theorem eventually_exists_pow_eq_commutatorElement [CompleteSpace E]
    {n : ℕ} (hn : (n : 𝕜) ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ (e).symm '' closedBall (e 1) r,
      ∀ y ∈ (e).symm '' closedBall (e 1) r,
        ∃ z ∈ (e).symm '' closedBall (e 1) r, z ^ n = ⁅x, y⁆ := by
  filter_upwards [eventually_image_pow_extChartAt_symm_closedBall I G hn,
    eventually_commutatorElement_mem_extChartAt_symm_closedBall I G (norm_pos_iff.mpr hn)]
    with r hr hc x hx y hy
  have h := hc x hx y hy
  rw [← hr] at h
  exact h

end ModelWithCorners
