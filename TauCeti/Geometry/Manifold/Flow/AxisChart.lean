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
import TauCeti.Topology.Algebra.Module.AddSMul

/-!
# Straightening charts along a closed orbit

Let `v` be a smooth vector field on a manifold `M` modelled on a finite-dimensional space `E`, not
vanishing at `p`, as at every point of a closed orbit of least period `T₀ > 0`
(`ContMDiffAt.apply_ne_zero_of_forall_flowOf_ne`). Then a partial diffeomorphism `φ` centred at `p`
carries `v` to a constant field `u` (`TauCeti.exists_partialDiffeomorph_mfderiv_eq_const`). In such
a chart the trajectories are the lines `z + t • u` while they stay in the chart
(`PartialDiffeomorph.flowOf_symm_eq_symm_add_smul`), and the trajectory of `p` runs along the axis
`ℝ • u`: up to a short time `σ < T₀` it is the image under `φ⁻¹` of the axis segment `[0, σ] • u`,
which lies in a prescribed ball around `0` (`TauCeti.exists_partialDiffeomorph_axis`).

For a given straightening chart the trajectory formula also holds on manifolds with boundary,
for either sign of the time, without a finite-dimensionality assumption. Its derivative
analogue uses a complete model space.

These charts are where the flow-box perturbations of the Kupka–Smale argument are built: a field
on `E` perturbing `u` near the axis segment is transplanted through `φ` to `M`, and its flow is read
off through `φ` as long as the trajectories stay in the target of `φ`
(`TauCeti.flowOf_eq_symm_smul_of_axis`).

## Main results

* `TauCeti.flowOf_eq_symm_smul_of_axis`: a trajectory running along the axis in a chart, and the
  derivative of its time map, read on the manifold.
* `PartialDiffeomorph.flowOf_symm_eq_symm_add_smul`: in a straightening chart the trajectories are
  straight lines.
* `PartialDiffeomorph.exists_isOpen_forall_flowOf_ne_symm`: an open neighbourhood of the open
  segment `(0, σ) • u` whose image under `φ⁻¹` avoids the trajectory at times in `[σ, T₀]` when
  there is no early return.
* `TauCeti.exists_partialDiffeomorph_axis`: a centred straightening chart along the trajectory of a
  non-rest point.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2 (flow boxes along closed orbits).
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T₀ : ℝ} {u : E}

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- **A trajectory along the axis, read through a centred partial diffeomorphism.** Let `φ` be a
partial diffeomorphism with `φ p = 0`, carrying a `C¹` field `w` on `M` to a `C¹` field `F` on `E`
whose trajectory through `0` runs along the axis segment `uIcc 0 σ • u` inside the target of `φ`.
Then up to time `σ` the trajectory of `w` through `p` is the image of that segment under `φ⁻¹`,
and if the time-`σ` map of `F` has derivative `L` at `0`, then that of `w` has derivative
`dφ⁻¹ ∘ L ∘ dφ_p` at `p`. -/
theorem flowOf_eq_symm_smul_of_axis [IsManifold I 1 M] [CompleteSpace E]
    {n : ℕ∞ω} (hn : n ≠ 0) (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) {p : M}
    (hpφ : p ∈ φ.source) (hφp : φ p = 0) {w : (x : M) → TangentSpace I x} {F : E → E}
    (hw : CMDiff 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)))
    (hF : CMDiff 1 (fun z : E ↦ (⟨z, F z⟩ : TangentBundle 𝓘(ℝ, E) E)))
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
  · have h := φ.flowOf_eq_symm_flowOf hn hw hF hrel hpφ (hφp ▸ (haxis t ht).1) (htgt ht)
    rwa [hφp, (haxis t ht).2] at h
  · have hσσ : σ ∈ uIcc 0 σ := right_mem_uIcc
    rw [(φ.hasMFDerivAt_flowOf hn hw hF hrel hpφ (hφp ▸ (haxis σ hσσ).1) (htgt hσσ)
      (hφp ▸ hL.hasMFDerivAt)).mfderiv, hφp, (haxis σ hσσ).2]
    -- The rewrites only changed the base points of tangent spaces, which are all definitionally
    -- `E`, so the two sides agree by `rfl`.
    rfl

/-- **Trajectories in a straightening chart.** Let a partial diffeomorphism `φ` onto an open subset
of the model space carry a `C¹` vector field `v` to the constant field `u`. If the segment from `z`
to `z + t • u`, for either sign of `t`, lies in the target of `φ`, then the trajectory of `φ⁻¹ z` is
defined up to time `t` and its time-`t` point is `φ⁻¹ (z + t • u)`. -/
theorem _root_.PartialDiffeomorph.flowOf_symm_eq_symm_add_smul [IsManifold I 1 M]
    {n : ℕ∞ω} (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) (hn : n ≠ 0)
    {v : (x : M) → TangentSpace I x} (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hφv : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) {t : ℝ}
    {z : E} (hz : ∀ s ∈ uIcc 0 t, z + s • u ∈ φ.target) :
    (t, φ.symm z) ∈ flowDomain v ∧ flowOf v t (φ.symm z) = φ.symm (z + t • u) := by
  have hz0 : z ∈ φ.target := by simpa using hz 0 left_mem_uIcc
  have h := φ.flowOf_eq_symm_flowOf hn hv (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const)
    hφv (φ.map_target hz0) ((isCompleteVectorField_const u).mem_flowDomain t _) fun s hs ↦ by
      rw [φ.right_inv hz0, flowOf_const]
      exact hz s hs
  rwa [φ.right_inv hz0, flowOf_const] at h

/-- **The flow box away from the rest of the trajectory.** In a chart `φ` in which the trajectory
of `p` runs along the open segment `(0, σ) • u`, suppose the trajectory exists at time `T₀`
and has no return in `(0, T₀)`. Then some open set `V` contains that segment and no point
`φ⁻¹ z` with `z ∈ V` lies on the trajectory of `p` at a time in `[σ, T₀]`. -/
theorem _root_.PartialDiffeomorph.exists_isOpen_forall_flowOf_ne_symm [IsManifold I 1 M]
    {n : ℕ∞ω} (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {p : M} {T₀ σ : ℝ}
    (hP : (T₀, p) ∈ flowDomain v) (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p)
    (htarget : ∀ τ ∈ Ioo 0 σ, τ • u ∈ φ.target)
    (haxis : ∀ τ ∈ Ioo 0 σ, flowOf v τ p = φ.symm (τ • u)) :
    ∃ V : Set E, IsOpen V ∧ (∀ τ ∈ Ioo 0 σ, τ • u ∈ V) ∧
      ∀ z ∈ V, ∀ t ∈ Icc σ T₀, flowOf v t p ≠ φ.symm z := by
  rcases le_or_gt σ 0 with hσ | hσ
  · exact ⟨∅, isOpen_empty, fun _ h ↦ (hσ.not_gt (h.1.trans h.2)).elim, fun _ h ↦ h.elim⟩
  set R := (fun t ↦ flowOf v t p) '' Icc σ T₀
  have hR : IsCompact R := isCompact_Icc.image_of_continuousOn
    ((isMIntegralCurveOn_flowOf hv p).continuousOn.mono fun t ht ↦
      uIcc_subset_setOf_mem_flowDomain hP (Icc_subset_uIcc ⟨hσ.le.trans ht.1, ht.2⟩))
  refine ⟨φ.target ∩ φ.symm ⁻¹' Rᶜ, φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage
    φ.symm.open_source hR.isClosed.isOpen_compl, fun τ hτ ↦ ⟨htarget τ hτ, ?_⟩,
    fun z hz t ht h ↦ hz.2 ⟨t, ht, h⟩⟩
  -- The trajectory meets `φ⁻¹ (τ • u) = Φ_τ(p)` only at time `τ < σ`.
  rintro ⟨t, ht, hts⟩
  rw [← haxis τ hτ] at hts
  exact flowOf_ne_flowOf_of_lt hv hmin hτ.1 (hτ.2.trans_le ht.1) ht.2 hts.symm

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- **A centred straightening chart along a trajectory.** Let `v` be a smooth field with `v p ≠ 0`,
let `T₀ > 0`, and let `N` be a neighbourhood of `p`. There are a smooth partial diffeomorphism `φ`
with `φ p = 0` carrying `v` to a constant field `u`, a functional `ℓ` with `ℓ u = 1`, a ball
`ball 0 r` in the target of `φ` which `φ⁻¹` maps into the interior of `N`, and a time `0 < σ < T₀`
such that the axis segment `[0, σ] • u` lies in the ball and `φ⁻¹` carries it onto the trajectory
of `p` up to time `σ`, the time-`σ` map of `v` having derivative `dφ⁻¹ ∘ dφ_p` at `p`. For a
trajectory that does not return to `p` in `(0, T₀)`, as on a closed orbit of least period `T₀`,
`ContMDiffAt.apply_ne_zero_of_forall_flowOf_ne` gives `v p ≠ 0`. -/
theorem exists_partialDiffeomorph_axis {v : (x : M) → TangentSpace I x} {p : M}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (hvp : v p ≠ 0)
    (hT₀ : 0 < T₀) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (u : E) (ℓ : StrongDual ℝ E) (r σ : ℝ),
      p ∈ φ.source ∧ φ p = 0 ∧ ℓ u = 1 ∧ (∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) ∧
      ball (0 : E) r ⊆ φ.target ∩ φ.symm ⁻¹' interior N ∧ 0 < σ ∧ σ < T₀ ∧
      (∀ τ ∈ Icc 0 σ, τ • u ∈ ball (0 : E) r) ∧
      (∀ t ∈ Icc 0 σ, (t, p) ∈ flowDomain v ∧ flowOf v t p = φ.symm (t • u)) ∧
      ∀ ξ : TangentSpace I p, @Eq E (mfderiv I I (flowOf v σ) p ξ)
        (mfderiv 𝓘(ℝ, E) I φ.symm (σ • u) (mfderiv I 𝓘(ℝ, E) φ p ξ)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  -- A partial diffeomorphism `φ` centred at `p` carries `v` to a constant field `u`.
  obtain ⟨φ, u, hpφ, hφp, hu, hφv⟩ := exists_partialDiffeomorph_mfderiv_eq_const (m := ⊤)
    (n := ∞) le_top (by simp) hv.contMDiffOn univ_mem hvp
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu
  -- A ball around `0 = φ p` in the target of `φ`, which `φ⁻¹` maps into the interior of `N`.
  have hO : φ.target ∩ φ.symm ⁻¹' interior N ∈ 𝓝 (0 : E) := by
    refine (φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage φ.symm.open_source
      isOpen_interior).mem_nhds ⟨hφp ▸ φ.map_source hpφ, ?_⟩
    rw [mem_preimage, ← hφp, PartialDiffeomorph.symm_toPartialEquiv, φ.left_inv hpφ]
    exact mem_interior_iff_mem_nhds.2 hN
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨σ, hball, hσ, hσT⟩ :=
    ((eventually_nhdsGT_forall_Icc_smul_mem (ball_mem_nhds 0 hr) u).and (Ioo_mem_nhdsGT hT₀)).exists
  -- In `φ`, the flow of `v` is translation along `u`.
  obtain ⟨hv_axis, hv_deriv⟩ := flowOf_eq_symm_smul_of_axis (by simp) φ hpφ hφp hv1
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) hφv (σ := σ)
    (by rw [uIcc_of_le hσ.le]; exact fun t ht ↦ (hrO (hball t ht)).1)
    (fun t _ ↦ ⟨(isCompleteVectorField_const u).mem_flowDomain t 0, by rw [flowOf_const, zero_add]⟩)
    (L := ContinuousLinearMap.id ℝ E)
    (by rw [funext (flowOf_const u σ)]; exact (hasFDerivAt_id (0 : E)).add_const (σ • u))
  rw [uIcc_of_le hσ.le] at hv_axis
  exact ⟨φ, u, ℓ, r, σ, hpφ, hφp, hℓ, hφv, hrO, hσ, hσT, hball, hv_axis, hv_deriv⟩

end TauCeti
