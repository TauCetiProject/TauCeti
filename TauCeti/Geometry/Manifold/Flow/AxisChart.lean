/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.PartialDiffeomorph
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.Flow.Straightening

/-!
# Straightening charts along a closed orbit

Let `v` be a smooth vector field on a manifold `M` modelled on a finite-dimensional space `E`, with
a closed orbit through `p` of least period `T₀ > 0`. Near `p` the field does not vanish, so a
partial diffeomorphism `φ` centred at `p` carries it to a constant field `u`
(`TauCeti.exists_partialDiffeomorph_mfderiv_eq_const`). In such a chart the orbit runs along the
axis `ℝ • u`: up to a short time `σ < T₀` it is the image under `φ⁻¹` of the axis segment
`[0, σ] • u`, which lies in a prescribed ball around `0`
(`TauCeti.exists_partialDiffeomorph_axis`).

These charts are where the flow-box perturbations of the Kupka–Smale argument are built: a field
on `E` perturbing `u` near the axis segment is transplanted through `φ` to `M`, and its flow is read
off through `φ` as long as the trajectories stay in the target of `φ`
(`TauCeti.flowOf_eq_symm_smul_of_axis`).

## Main results

* `TauCeti.exists_forall_smul_mem_ball`: a short initial segment of the axis lies in a given ball.
* `TauCeti.flowOf_eq_symm_smul_of_axis`: a trajectory running along the axis in a chart, and the
  derivative of its time map, read on the manifold.
* `TauCeti.exists_partialDiffeomorph_axis`: a centred straightening chart along a closed orbit.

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

/-- A short initial segment `[0, σ] • u` of the axis, with `σ < T₀`, lies in a given ball around
`0`. -/
theorem exists_forall_smul_mem_ball {r : ℝ} (hr : 0 < r) (hT₀ : 0 < T₀) :
    ∃ σ, 0 < σ ∧ σ < T₀ ∧ ∀ τ ∈ Icc 0 σ, τ • u ∈ ball (0 : E) r := by
  refine ⟨min (r / (2 * (‖u‖ + 1))) (T₀ / 2), lt_min (by positivity) (by positivity),
    (min_le_right _ _).trans_lt (by linarith), fun τ hτ ↦ ?_⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hτ.1]
  calc τ * ‖u‖ ≤ r / (2 * (‖u‖ + 1)) * (‖u‖ + 1) := by
        gcongr
        · exact hτ.2.trans (min_le_left _ _)
        · linarith
    _ = r / 2 := by field_simp
    _ < r := by linarith

variable [FiniteDimensional ℝ E] {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- **A trajectory along the axis, read through a centred partial diffeomorphism.** Let `φ` be a
partial diffeomorphism with `φ p = 0`, carrying a `C¹` field `w` on `M` to a `C¹` field `F` on `E`
whose trajectory through `0` runs along the axis segment `[0, σ] • u` inside the target of `φ`.
Then up to time `σ` the trajectory of `w` through `p` is the image of that segment under `φ⁻¹`,
and if the time-`σ` map of `F` has derivative `L` at `0`, then that of `w` has derivative
`dφ⁻¹ ∘ L ∘ dφ_p` at `p`. -/
theorem flowOf_eq_symm_smul_of_axis [IsManifold I 1 M] [BoundarylessManifold I M]
    {n : ℕ∞ω} (hn : n ≠ 0) (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) {p : M}
    (hpφ : p ∈ φ.source) (hφp : φ p = 0) {w : (x : M) → TangentSpace I x} {F : E → E}
    (hw : CMDiff 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)))
    (hF : CMDiff 1 (fun z : E ↦ (⟨z, F z⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hrel : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (w y) = F (φ y)) {σ : ℝ} (hσ : 0 ≤ σ)
    (htarget : ∀ t ∈ Icc 0 σ, t • u ∈ φ.target)
    (haxis : ∀ t ∈ Icc 0 σ, (t, (0 : E)) ∈ flowDomain (I := 𝓘(ℝ, E)) F ∧
      flowOf (I := 𝓘(ℝ, E)) F t 0 = t • u)
    {L : E →L[ℝ] E} (hL : HasFDerivAt (flowOf (I := 𝓘(ℝ, E)) F σ) L 0) :
    (∀ t ∈ Icc 0 σ, (t, p) ∈ flowDomain w ∧ flowOf w t p = φ.symm (t • u)) ∧
      ∀ ξ : TangentSpace I p, @Eq E (mfderiv I I (flowOf w σ) p ξ)
        (mfderiv 𝓘(ℝ, E) I φ.symm (σ • u) (L (mfderiv I 𝓘(ℝ, E) φ p ξ))) := by
  have htgt {t : ℝ} (ht : t ∈ Icc 0 σ) :
      ∀ s ∈ uIcc 0 t, flowOf (I := 𝓘(ℝ, E)) F s (φ p) ∈ φ.target := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    have hsσ : s ∈ Icc 0 σ := ⟨hs.1, hs.2.trans ht.2⟩
    rw [hφp, (haxis s hsσ).2]
    exact htarget s hsσ
  refine ⟨fun t ht ↦ ?_, fun ξ ↦ ?_⟩
  · have h := φ.flowOf_eq_symm_flowOf hn hw hF hrel hpφ (hφp ▸ (haxis t ht).1) (htgt ht)
    rwa [hφp, (haxis t ht).2] at h
  · have hσσ : σ ∈ Icc 0 σ := ⟨hσ, le_rfl⟩
    rw [(φ.hasMFDerivAt_flowOf hn hw hF hrel hpφ (hφp ▸ (haxis σ hσσ).1) (htgt hσσ)
      (hφp ▸ hL.hasMFDerivAt)).mfderiv, hφp, (haxis σ hσσ).2]
    -- The rewrites only changed the base points of tangent spaces, which are all definitionally
    -- `E`, so the two sides agree by `rfl`.
    rfl

variable [I.Boundaryless] [IsManifold I ∞ M]

/-- **A centred straightening chart along a closed orbit.** Let `v` be a smooth field with a closed
orbit through `p` of least period `T₀ > 0`, and `N` a neighbourhood of `p`. There are a smooth
partial diffeomorphism `φ` with `φ p = 0` carrying `v` to a constant field `u`, a functional `ℓ`
with `ℓ u = 1`, a ball `ball 0 r` in the target of `φ` which `φ⁻¹` maps into the interior of `N`,
and a time `0 < σ < T₀` such that the axis segment `[0, σ] • u` lies in the ball and `φ⁻¹` carries
it onto the orbit of `p` up to time `σ`, the time-`σ` map of `v` having derivative `dφ⁻¹ ∘ dφ_p`
at `p`. -/
theorem exists_partialDiffeomorph_axis {v : (x : M) → TangentSpace I x} {p : M}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hT₀ : 0 < T₀) (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (u : E) (ℓ : StrongDual ℝ E) (r σ : ℝ),
      p ∈ φ.source ∧ φ p = 0 ∧ ℓ u = 1 ∧ (∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) ∧
      ball (0 : E) r ⊆ φ.target ∩ φ.symm ⁻¹' interior N ∧ 0 < σ ∧ σ < T₀ ∧
      (∀ τ ∈ Icc 0 σ, τ • u ∈ ball (0 : E) r) ∧
      (∀ t ∈ Icc 0 σ, (t, p) ∈ flowDomain v ∧ flowOf v t p = φ.symm (t • u)) ∧
      ∀ ξ : TangentSpace I p, @Eq E (mfderiv I I (flowOf v σ) p ξ)
        (mfderiv 𝓘(ℝ, E) I φ.symm (σ • u) (mfderiv I 𝓘(ℝ, E) φ p ξ)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  -- The orbit is not a rest point, so `v p ≠ 0`, and a partial diffeomorphism `φ` centred at `p`
  -- carries `v` to a constant field `u`.
  have hvp : v p ≠ 0 := apply_ne_zero_of_forall_flowOf_ne hv1 hT₀ hmin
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
  obtain ⟨σ, hσ, hσT, hball⟩ := exists_forall_smul_mem_ball (u := u) hr hT₀
  -- In `φ`, the flow of `v` is translation along `u`.
  obtain ⟨hv_axis, hv_deriv⟩ := flowOf_eq_symm_smul_of_axis (by simp) φ hpφ hφp hv1
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) hφv hσ.le
    (fun t ht ↦ (hrO (hball t ht)).1) (fun t _ ↦ ⟨(isCompleteVectorField_const u).mem_flowDomain
      t 0, by rw [flowOf_const, zero_add]⟩) (L := ContinuousLinearMap.id ℝ E)
    (by rw [funext (flowOf_const u σ)]; exact (hasFDerivAt_id (0 : E)).add_const (σ • u))
  exact ⟨φ, u, ℓ, r, σ, hpφ, hφp, hℓ, hφv, hrO, hσ, hσT, hball, hv_axis, hv_deriv⟩

end TauCeti
