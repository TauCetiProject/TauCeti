/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.PartialDiffeomorph
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.Flow.Straightening
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.OpenPartialHomeomorph.Basic

/-!
# Straightening charts along a closed orbit

Let `p` be an interior point of a `C^n` manifold `M` with finite-dimensional model `E`. Suppose
`v` is `C^m` near `p`, with `1 ≤ m` and `m + 1 ≤ n`, and `v p ≠ 0`, as on a closed orbit of least
period `T₀ > 0` (`ContMDiffAt.apply_ne_zero_of_forall_flowOf_ne`). A `C^m` partial diffeomorphism
`φ` centred at `p` carries `v` to a constant field `u`
(`TauCeti.exists_partialDiffeomorph_mfderiv_eq_const`). In such a chart the trajectories are
the lines `z + t • u` while they stay in the chart
(`PartialDiffeomorph.flowOf_symm_eq_symm_add_smul`), and the trajectory of `p` runs along the axis
`ℝ • u`: up to a short time `σ < T₀` it is the image under `φ⁻¹` of the axis segment `[0, σ] • u`,
which lies in a prescribed ball around `0` (`TauCeti.exists_partialDiffeomorph_axis`).

For a supplied straightening chart the trajectory formula holds for either sign of the time
without a finite-dimensionality assumption. The derivative formula needs a complete model space
and only requires the model field to be `C¹` on the target of the chart.

These charts are where the flow-box perturbations of the Kupka–Smale argument are built: a field
on `E` perturbing `u` near the axis segment is transplanted through `φ` to `M`, and its flow is read
off through `φ` as long as the trajectories stay in the target of `φ`
(`TauCeti.flowOf_eq_symm_smul_of_axis`).

On a Hausdorff manifold, suppose the trajectory does not return to its initial point in `(0, T₀)`
and the field is `C¹` at the points of the trajectory in the open axis segment `(0, σ) • u`. This
segment has a neighbourhood whose image under the inverse chart avoids the trajectory from `σ`
through `T₀`. Both shift and dilation use this separation. It works in any topological chart.

## Main results

* `TauCeti.flowOf_eq_symm_smul_of_axis`: a trajectory running along the axis in a chart, and the
  derivative of its time map, read on the manifold.
* `PartialDiffeomorph.flowOf_symm_eq_symm_add_smul`: in a straightening chart the trajectories are
  straight lines.
* `IsMIntegralCurveOn.exists_isOpen_image_symm_subset_sdiff`: localize a perturbation away from
  the tail of an integral curve.
* `TauCeti.exists_partialDiffeomorph_axis`: a centred straightening chart along the trajectory of a
  non-rest point.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2 (flow boxes along closed orbits).
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4.
-/

public section

noncomputable section

open Filter Function Metric Set TauCeti
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T₀ : ℝ} {u : E}

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- **A trajectory along the axis, read through a centred partial diffeomorphism.** Let `φ` be a
partial diffeomorphism with `φ p = 0`, carrying `w` to a field `F` that is `C¹` on `φ.target`,
whose trajectory through `0` runs along the axis segment `uIcc 0 σ • u` inside the target of `φ`.
Then up to time `σ` the trajectory of `w` through `p` is the image of that segment under `φ⁻¹`,
and if the time-`σ` map of `F` has derivative `L` at `0`, then that of `w` has derivative
`dφ⁻¹ ∘ L ∘ dφ_p` at `p`. -/
theorem TauCeti.flowOf_eq_symm_smul_of_axis [CompleteSpace E]
    {n : ℕ∞ω} (hn : n ≠ 0) (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) {p : M}
    (hpφ : p ∈ φ.source) (hφp : φ p = 0) {w : (x : M) → TangentSpace I x} {F : E → E}
    (hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun z : E ↦ (⟨z, F z⟩ : TangentBundle 𝓘(ℝ, E) E)) φ.target)
    (hrel : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (w y) = F (φ y)) {σ : ℝ}
    (htarget : ∀ t ∈ uIcc 0 σ, t • u ∈ φ.target)
    (haxis : ∀ t ∈ uIcc 0 σ, (t, (0 : E)) ∈ flowDomain (I := 𝓘(ℝ, E)) F ∧
      flowOf (I := 𝓘(ℝ, E)) F t 0 = t • u)
    {L : E →L[ℝ] E} (hL : HasFDerivAt (flowOf (I := 𝓘(ℝ, E)) F σ) L 0) :
    (∀ t ∈ uIcc 0 σ, (t, p) ∈ flowDomain w ∧ flowOf w t p = φ.symm (t • u)) ∧
      ∀ ξ : TangentSpace I p, @Eq E (mfderiv I I (flowOf w σ) p ξ)
        (mfderiv 𝓘(ℝ, E) I φ.symm (σ • u) (L (mfderiv I 𝓘(ℝ, E) φ p ξ))) := by
  have htgt {t : ℝ} (ht : t ∈ uIcc 0 σ) :
      ∀ s ∈ uIcc 0 t, flowOf (I := 𝓘(ℝ, E)) F s (φ p) ∈ φ.target := fun s hs ↦ by
    have hsσ : s ∈ uIcc 0 σ := uIcc_subset_uIcc_left ht hs
    rw [hφp, (haxis s hsσ).2]
    exact htarget s hsσ
  refine ⟨fun t ht ↦ ?_, fun ξ ↦ ?_⟩
  · have h := φ.flowOf_eq_symm_flowOf hn hF hrel hpφ (hφp ▸ (haxis t ht).1) (htgt ht)
    rwa [hφp, (haxis t ht).2] at h
  · have hσσ : σ ∈ uIcc 0 σ := right_mem_uIcc
    rw [(φ.hasMFDerivAt_flowOf hn hF hrel hpφ (hφp ▸ (haxis σ hσσ).1) (htgt hσσ)
      (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) (hφp ▸ hL.hasMFDerivAt)).mfderiv,
      hφp, (haxis σ hσσ).2]
    -- The rewrites only changed the base points of tangent spaces, which are all definitionally
    -- `E`, so the two sides agree by `rfl`.
    rfl

/-- **Trajectories in a straightening chart.** Let a partial diffeomorphism `φ` onto an open subset
of the model space carry `v` to the constant field `u`. If the segment from `z`
to `z + t • u`, for either sign of `t`, lies in the target of `φ`, then the trajectory of `φ⁻¹ z` is
defined up to time `t` and its time-`t` point is `φ⁻¹ (z + t • u)`. -/
theorem PartialDiffeomorph.flowOf_symm_eq_symm_add_smul
    {n : ℕ∞ω} (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) (hn : n ≠ 0)
    {v : (x : M) → TangentSpace I x}
    (hφv : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) {t : ℝ}
    {z : E} (hz : ∀ s ∈ uIcc 0 t, z + s • u ∈ φ.target) :
    (t, φ.symm z) ∈ flowDomain v ∧ flowOf v t (φ.symm z) = φ.symm (z + t • u) := by
  have hz0 : z ∈ φ.target := by simpa using hz 0 left_mem_uIcc
  have h := φ.flowOf_eq_symm_flowOf hn
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn hφv
    (φ.map_target hz0) ((isCompleteVectorField_const u).mem_flowDomain t _) fun s hs ↦ by
      rw [φ.right_inv hz0, flowOf_const]
      exact hz s hs
  rwa [φ.right_inv hz0, flowOf_const] at h

/-- **A chart neighbourhood avoiding the rest of a trajectory.** On a Hausdorff manifold, suppose
an integral curve `γ` on `[0, T₀]` does not return to its initial point in `(0, T₀)`. Let `z`
parametrize the curve in a chart `φ` on `(0, σ)`, over the interior of `N`. If the field is `C¹` at
those points of the curve, the chart segment has an open neighbourhood in the chart target
whose image under `φ⁻¹` lies in `N` and misses the trajectory on `[σ, T₀]`. -/
theorem IsMIntegralCurveOn.exists_isOpen_image_symm_subset_sdiff [IsManifold I 1 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} (hγ : IsMIntegralCurveOn γ v (Icc 0 T₀))
    {Y : Type*} [TopologicalSpace Y] (φ : OpenPartialHomeomorph M Y) (z : ℝ → Y)
    {σ : ℝ} {N : Set M} (hv : ∀ t ∈ Ioo 0 σ, CMDiffAt 1 (T% v) (γ t))
    (hmin : ∀ t ∈ Ioo 0 T₀, γ t ≠ γ 0)
    (hz : MapsTo z (Ioo 0 σ) (φ.target ∩ φ.symm ⁻¹' interior N))
    (hchart : EqOn γ (φ.symm ∘ z) (Ioo 0 σ)) :
    ∃ V : Set Y, IsOpen V ∧ MapsTo z (Ioo 0 σ) V ∧ V ⊆ φ.target ∧
      φ.symm '' V ⊆ N \ γ '' Icc σ T₀ := by
  rcases le_or_gt σ 0 with hσ | hσ
  · refine ⟨∅, isOpen_empty, ?_, empty_subset _, by simp⟩
    simp [Ioo_eq_empty_of_le hσ, MapsTo]
  have htail := isCompact_Icc.image_of_continuousOn
    (hγ.continuousOn.mono (Icc_subset_Icc_left (b := T₀) hσ.le))
  refine φ.exists_isOpen_image_symm_subset_sdiff z _ htail.isClosed ?_ hz hchart
  refine disjoint_image_image fun s hs t ht hst ↦ ?_
  -- An intersection would force the shifted trajectory to agree back to the initial point.
  have hlt := hs.2.trans_le ht.1
  have hfirst := hγ.mono (Icc_subset_Icc_right (hlt.le.trans ht.2))
  have hshift : IsMIntegralCurveOn (γ ∘ (· + (t - s))) v (Icc 0 s) :=
    (hγ.comp_add _).mono fun r hr ↦ ⟨add_nonneg hr.1 (sub_nonneg.mpr hlt.le),
      by linarith [hr.2, ht.2]⟩
  have heq := (hfirst.mono Ioc_subset_Icc_self).eqOn_of_isPreconnected
    (hshift.mono Ioc_subset_Icc_self) isPreconnected_Ioc (right_mem_Ioc.mpr hs.1)
    (fun r hr ↦ hv r ⟨hr.1, hr.2.trans_lt hs.2⟩)
    (by simpa only [comp_apply, add_sub_cancel] using hst)
  -- Only continuity is needed at zero.
  have heq₀ := heq.of_subset_closure hfirst.continuousOn hshift.continuousOn Ioc_subset_Icc_self
    (closure_Ioc hs.1.ne).ge (left_mem_Icc.mpr hs.1.le)
  apply hmin (t - s) ⟨sub_pos.mpr hlt, (sub_lt_self _ hs.1).trans_le ht.2⟩
  simpa only [comp_apply, zero_add] using heq₀.symm

/-- **A centred straightening chart along a trajectory.** On a `C^n` manifold with a
finite-dimensional model, let `v` be `C^m` near an interior point `p`, with `1 ≤ m`, `m + 1 ≤ n` and
`v p ≠ 0`. Given `T₀ > 0` and a neighbourhood `N` of `p`, there are a `C^m` partial diffeomorphism
`φ` with `φ p = 0` carrying `v` to a constant field `u`, a functional `ℓ` with `ℓ u = 1`, a ball
`ball 0 r` in the target of `φ` which `φ⁻¹` maps into the interior of `N`, and a time `0 < σ < T₀`
such that the axis segment `[0, σ] • u` lies in the ball and `φ⁻¹` carries it onto the trajectory
of `p` up to time `σ`, the time-`σ` map of `v` having derivative `dφ⁻¹ ∘ dφ_p` at `p`. For a
trajectory that does not return to `p` in `(0, T₀)`, as on a closed orbit of least period `T₀`,
`ContMDiffAt.apply_ne_zero_of_forall_flowOf_ne` gives `v p ≠ 0`. -/
theorem TauCeti.exists_partialDiffeomorph_axis [FiniteDimensional ℝ E]
    {m : ℕ∞} {n : ℕ∞ω} (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) + 1 ≤ n)
    [IsManifold I 1 M] [IsManifold I n M]
    {v : (x : M) → TangentSpace I x} {U : Set M} {p : M}
    (hp : I.IsInteriorPoint p) (hv : ContMDiffOn I I.tangent m (T% v) U) (hU : U ∈ 𝓝 p)
    (hvp : v p ≠ 0) (hT₀ : 0 < T₀) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E m) (u : E) (ℓ : StrongDual ℝ E) (r σ : ℝ),
      p ∈ φ.source ∧ φ p = 0 ∧ ℓ u = 1 ∧ (∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) ∧
      ball (0 : E) r ⊆ φ.target ∩ φ.symm ⁻¹' interior N ∧ 0 < σ ∧ σ < T₀ ∧
      (∀ τ ∈ Icc 0 σ, τ • u ∈ ball (0 : E) r) ∧
      (∀ t ∈ Icc 0 σ, (t, p) ∈ flowDomain v ∧ flowOf v t p = φ.symm (t • u)) ∧
      ∀ ξ : TangentSpace I p, @Eq E (mfderiv I I (flowOf v σ) p ξ)
        (mfderiv 𝓘(ℝ, E) I φ.symm (σ • u) (mfderiv I 𝓘(ℝ, E) φ p ξ)) := by
  -- A partial diffeomorphism `φ` centred at `p` carries `v` to a constant field `u`.
  obtain ⟨φ, u, hpφ, hφp, hu, hφv⟩ :=
    exists_partialDiffeomorph_mfderiv_eq_const hm hmn hp hv hU hvp
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu
  -- A ball around `0 = φ p` in the target of `φ`, which `φ⁻¹` maps into the interior of `N`.
  have hO : φ.target ∩ φ.symm ⁻¹' interior N ∈ 𝓝 (0 : E) := by
    refine (φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm isOpen_interior).mem_nhds
      ⟨hφp ▸ φ.map_source hpφ, ?_⟩
    rw [mem_preimage, φ.coe_toOpenPartialHomeomorph_symm, ← hφp, φ.symm_apply_apply hpφ]
    exact mem_interior_iff_mem_nhds.2 hN
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨σ, hball, hσ, hσT⟩ :=
    ((eventually_nhdsGT_forall_Icc_smul_mem (ball_mem_nhds 0 hr) u).and (Ioo_mem_nhdsGT hT₀)).exists
  -- In `φ`, the flow of `v` is translation along `u`.
  have hm0 : (m : ℕ∞ω) ≠ 0 := by simpa using (zero_lt_one.trans_le hm).ne'
  obtain ⟨hv_axis, hv_deriv⟩ := flowOf_eq_symm_smul_of_axis hm0 φ hpφ hφp (w := v)
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn hφv (σ := σ)
    (by rw [uIcc_of_le hσ.le]; exact fun t ht ↦ (hrO (hball t ht)).1)
    (fun t _ ↦ ⟨(isCompleteVectorField_const u).mem_flowDomain t 0, by rw [flowOf_const, zero_add]⟩)
    (L := ContinuousLinearMap.id ℝ E)
    (by rw [funext (flowOf_const u σ)]; exact (hasFDerivAt_id (0 : E)).add_const (σ • u))
  rw [uIcc_of_le hσ.le] at hv_axis
  exact ⟨φ, u, ℓ, r, σ, hpφ, hφp, hℓ, hφv, hrO, hσ, hσT, hball, hv_axis, hv_deriv⟩
