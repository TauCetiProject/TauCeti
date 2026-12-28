/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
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

open Filter Metric Set Topology
open scoped Manifold ContDiff commutatorElement

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ω G]

local notation "e" => extChartAt I (1 : G)

section Differential

variable [I.Boundaryless]

-- Identify a binary chart derivative by restricting to the two axes.
omit [LieGroup I ω G] in
private theorem hasStrictFDerivAt_binary [IsManifold I ω G] {m : G × G → G}
    (hm : ContMDiffAt (I.prod I) I ω m (1, 1)) (h1 : m (1, 1) = 1)
    (L : E × E →L[𝕜] E)
    (hl : HasFDerivAt (fun a ↦ e (m ((e).symm a, 1)))
      (L.comp (ContinuousLinearMap.inl 𝕜 E E)) (e 1))
    (hr : HasFDerivAt (fun b ↦ e (m (1, (e).symm b)))
      (L.comp (ContinuousLinearMap.inr 𝕜 E E)) (e 1)) :
    HasStrictFDerivAt (fun z : E × E ↦ e (m ((e).symm z.1, (e).symm z.2))) L (e 1, e 1) := by
  have hs : ContMDiffAt 𝓘(𝕜, E) I ω (e).symm (e 1) :=
    (contMDiffOn_extChartAt_symm (1 : G)).contMDiffAt (extChartAt_target_mem_nhds _)
  have hp : ContMDiffAt 𝓘(𝕜, E × E) (I.prod I) ω
      (fun z : E × E ↦ ((e).symm z.1, (e).symm z.2)) (e 1, e 1) :=
    (hs.comp (e 1, e 1) (f := Prod.fst) contDiffAt_fst.contMDiffAt).prodMk
      (hs.comp (e 1, e 1) (f := Prod.snd) contDiffAt_snd.contMDiffAt)
  have hmp := ContMDiffAt.comp (g := m) (e 1, e 1)
    (by simpa only [extChartAt_to_inv] using hm) hp
  have hc : ContMDiffAt I 𝓘(𝕜, E) ω e (m ((e).symm (e 1), (e).symm (e 1))) := by
    rw [extChartAt_to_inv, h1]
    exact contMDiffAt_extChartAt
  have h := (contMDiffAt_iff_contDiffAt.mp
    (hc.comp (e 1, e 1) hmp)).analyticAt.hasStrictFDerivAt
  apply h.congr_fderiv
  have hL := h.hasFDerivAt.comp (f := fun a ↦ (a, e 1)) (e 1) (hasFDerivAt_prodMk_left (e 1) (e 1))
  have hR := h.hasFDerivAt.comp (e 1) (hasFDerivAt_prodMk_right (e 1) (e 1))
  simp only [Function.comp_def, extChartAt_to_inv] at hL hR
  refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
  rw [show (a, b) = (a, (0 : E)) + (0, b) by simp, map_add, map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun (hL.unique hl) a)
    (DFunLike.congr_fun (hR.unique hr) b)

/-- In coordinates at the identity, multiplication has strict derivative addition. -/
theorem hasStrictFDerivAt_extChartAt_mul :
    HasStrictFDerivAt (fun z : E × E ↦ e ((e).symm z.1 * (e).symm z.2))
      (ContinuousLinearMap.fst 𝕜 E E + ContinuousLinearMap.snd 𝕜 E E) (e 1, e 1) := by
  have h : HasFDerivAt (fun a ↦ e ((e).symm a)) (ContinuousLinearMap.id 𝕜 E) (e 1) := by
    apply (hasFDerivAt_id _).congr_of_eventuallyEq
    filter_upwards [extChartAt_target_mem_nhds (I := I) (1 : G)] with a ha using (e).right_inv ha
  refine hasStrictFDerivAt_binary I G (m := fun z ↦ z.1 * z.2)
    (contMDiffAt_fst.mul contMDiffAt_snd) (one_mul _) _ ?_ ?_
  · simp only [mul_one]
    exact h.congr_fderiv (by ext; simp)
  · simp only [one_mul]
    exact h.congr_fderiv (by ext; simp)

/-- In coordinates at the identity the commutator has zero strict derivative. -/
theorem hasStrictFDerivAt_extChartAt_commutatorElement :
    HasStrictFDerivAt (fun z : E × E ↦ e ⁅(e).symm z.1, (e).symm z.2⁆)
      (0 : E × E →L[𝕜] E) (e 1, e 1) := by
  refine hasStrictFDerivAt_binary I G (m := fun z ↦ ⁅z.1, z.2⁆) ?_ (by simp) _ ?_ ?_
  · simp only [commutatorElement_def]
    exact ((contMDiffAt_fst.mul contMDiffAt_snd).mul contMDiffAt_fst.inv).mul contMDiffAt_snd.inv
  all_goals simpa using (hasFDerivAt_const (𝕜 := 𝕜) (e 1) (e 1))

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
    · have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ω
      have hc := (continuousAt_extChartAt_symm (I := I) (1 : G)).pow n
      filter_upwards [hc.preimage_mem_nhds (t := (e).source)
        (by rw [Pi.pow_apply, extChartAt_to_inv, one_pow]; exact extChartAt_source_mem_nhds _)]
        with a ha
      simp only [mem_preimage, Pi.pow_apply] at ha
      rw [(e).left_inv ha, id_eq, pow_succ]

end Differential

variable [IsUltrametricDist E]

/-- Sufficiently small closed chart balls around the identity map onto balls with
radius multiplied by `‖n‖` under the `n`-th power map, provided `n` is nonzero in the field. -/
theorem eventually_image_pow_extChartAt_symm_closedBall [CompleteSpace E]
    {n : ℕ} (hn : (n : 𝕜) ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), (fun g : G ↦ g ^ n) '' ((e).symm '' closedBall (e 1) r) =
      (e).symm '' closedBall (e 1) (‖(n : 𝕜)‖ * r) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ω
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

end TauCeti.Lie
