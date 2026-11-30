/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.Flow.PartialDiffeomorph
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.Flow.Straightening
import TauCeti.Geometry.Manifold.Flow.Transverse.Shift
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph

/-!
# Translating the time-`T₀` map of a trajectory by a flow-box shift

Let `v` be a smooth vector field on a smooth manifold with finite-dimensional boundaryless model,
and let the trajectory of `p` be defined up to a time `T₀ > 0` without returning to `p` in
`(0, T₀)`, as for a closed orbit of least period `T₀`. This file perturbs `v` near `p`, by a
finite-dimensional family of compactly supported fields, so that the perturbed time-`T₀` map near
`p` is the time-`T₀` map of `v` after a translation in every direction transverse to the field.

**The perturbation.** A partial diffeomorphism `φ` centred at `p` straightens `v` to a constant
field `u`, and up to a short time `σ < T₀` the trajectory of `p` is the image under `φ⁻¹` of the
axis segment `[0, σ] • u` (`TauCeti.exists_partialDiffeomorph_flowOf_eq_symm_smul`). Fix `ℓ` with
`ℓ u = 1`, so that `P w = w - ℓ w • u` projects onto the transverse hyperplane `ker ℓ`. The cut-off
transverse shift fields of `TauCeti.Geometry.Manifold.Flow.Transverse.Shift` form a smooth family
`Z : E → (E →L[ℝ] E)`, supported in a compact part of the flow box, such that the time-`σ` map of
`u + Z(·) w` is `z ↦ z + σ • u + P w` for small `w` and `z`
(`TauCeti.exists_contDiff_flowOf_add_apply_eq`). It is transplanted through `φ` to a family `W` of
smooth vector fields on the manifold, linear in `w`
(`PartialDiffeomorph.exists_linearMap_contMDiff_mfderiv_apply_eq`), whose time-`σ` maps are
`φ⁻¹ z ↦ φ⁻¹ (z + σ • u + P w)` (`TauCeti.exists_linearMap_flowOf_add_symm_eq_symm_add`).

The support of `W` avoids the rest of the trajectory, `{Φ_t(p) : σ ≤ t ≤ T₀}`: this is where the
absence of returns to `p` enters, since the trajectory then meets each point of the axis segment
`(0, σ) • u` only once (`TauCeti.flowOf_ne_flowOf_of_lt`). So a point near `p` first crosses the
flow box, where the perturbed field translates it by `P w`, and then follows `v`, which is
unperturbed near the rest of the trajectory (`TauCeti.mfderiv_flowOf_add_eq_of_eqOn`). Flowing the
translated point through the box by `v` instead gives the same point, so

`Φ^{v + W w}_{T₀}(φ⁻¹ z) = Φ^v_{T₀}(φ⁻¹ (z + P w))`

for all small `w` and `z` (`TauCeti.exists_linearMap_flowOf_add_eq_flowOf_add_sub`). Through the
straightening chart, the parameter `w` therefore moves the time-`T₀` image of every point near `p`
in every direction of `ker ℓ`, which is transverse to `v`. In particular the derivative `D` of
`w ↦ Φ^{v + W w}_{T₀}(p)` at `w = 0` is `dΦ^v_{T₀} ∘ dφ⁻¹ ∘ P`, and since `dφ⁻¹ u = v p` and
`dΦ^v_{T₀}` is invertible and carries `v p` to the field at `Φ^v_{T₀}(p)`, the range of `D` and that
field span the tangent space at `Φ^v_{T₀}(p)`
(`TauCeti.exists_linearMap_hasMFDerivAt_flowOf_add_and_range_sup_span_eq_top`).

This is the flow-box translation step of the Kupka–Smale theorem for closed orbits. For a closed
orbit of period `T₀` it is the input which makes the fixed-point equation `Φ^{v + W w}_{T₀}(x) = x`,
read on a transverse section through `p`, a submersion in the parameter `w`, so that parametric
transversality can be applied to it. The dilations of
`TauCeti.Geometry.Manifold.Flow.DilationPerturbation` instead keep the orbit and rescale its
linearized return map.

## Main results

* `TauCeti.exists_linearMap_flowOf_add_symm_eq_symm_add`: in a chart straightening `v`, a smooth
  family `W` of compactly supported vector fields, linear in `w`, whose time-`σ` maps translate by
  `w - ℓ w • u` across the flow box.
* `TauCeti.exists_linearMap_flowOf_add_eq_flowOf_add_sub`: a smooth family `W` of compactly
  supported vector fields near `p`, linear in `w`, such that the time-`T₀` map of `v + W w` near
  `p` is the time-`T₀` map of `v` after the translation by `w - ℓ w • u` in a chart straightening
  `v`.
* `TauCeti.exists_linearMap_hasMFDerivAt_flowOf_add_and_range_sup_span_eq_top`: the derivative of
  `w ↦ Φ^{v + W w}_{T₀}(p)` at `w = 0`, together with the field, spans the tangent space.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2 (local perturbations of closed orbits in flow boxes).
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (the Kupka–Smale theorem).
-/

public section

noncomputable section

open Function Metric Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [I.Boundaryless] [IsManifold I ∞ M]

/-- **Flow-box shifts on a manifold.** Let a smooth partial diffeomorphism `φ` onto an open subset
of the model space carry a `C¹` vector field `v` to the constant field `u`, let `ℓ u = 1` and
`σ > 0`, let `U ⊆ φ.target` be an open set containing the axis segment `[0, σ] • u`, and `V` an
open set containing the open segment `(0, σ) • u`. There is a family `W` of smooth vector fields,
linear in `w ∈ E` and vanishing outside a compact subset of `φ⁻¹ (U ∩ V)`, such that for all small
`w` and `z` the time-`σ` map of `v + W w` carries `φ⁻¹ z` to `φ⁻¹ (z + σ • u + (w - ℓ w • u))`. -/
theorem exists_linearMap_flowOf_add_symm_eq_symm_add {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) {u : E}
    (hφv : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) {ℓ : StrongDual ℝ E} (hℓ : ℓ u = 1)
    {σ : ℝ} (hσ : 0 < σ) {U V : Set E} (hU : IsOpen U) (hUφ : U ⊆ φ.target)
    (hσU : ∀ τ ∈ Icc 0 σ, τ • u ∈ U) (hV : IsOpen V) (hσV : ∀ τ ∈ Ioo 0 σ, τ • u ∈ V) :
    ∃ W : E →ₗ[ℝ] ((x : M) → TangentSpace I x),
      (∀ w, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W w x⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ φ.symm '' (U ∩ V), IsCompact K ∧ ∀ w, ∀ x ∉ K, W w x = 0) ∧
      ∃ δ > 0, ∀ w z : E, ‖w‖ < δ → ‖z‖ < δ →
        (σ, φ.symm z) ∈ flowDomain (v + W w) ∧
          flowOf (v + W w) σ (φ.symm z) = φ.symm (z + σ • u + (w - ℓ w • u)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  -- The cut-off shift family `Z` in the flow box, transplanted through `φ`.
  obtain ⟨Z, hZ, hZc, hZsupp, -, δ, hδ, hflowE⟩ :=
    exists_contDiff_flowOf_add_apply_eq hℓ (v := fun _ ↦ u)
      (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) hU (fun _ _ ↦ rfl) hσ hσU hV hσV
  have hZt : tsupport Z ⊆ φ.target := fun z hz ↦ hUφ (hZsupp hz).1
  obtain ⟨W, hW, hWK, hWφ⟩ :=
    φ.exists_linearMap_contMDiff_mfderiv_apply_eq (m := ∞) (by simp) hZ hZc hZt
  refine ⟨W, hW, ⟨φ.symm '' tsupport Z, image_mono hZsupp,
    hZc.isCompact.image_of_continuousOn (φ.symm.contMDiffOn.continuousOn.mono hZt), hWK⟩, δ, hδ,
    fun w z hw hz ↦ ?_⟩
  -- On the source of `φ`, the field `v + W w` is carried to `x ↦ u + Z x w`, whose trajectory of
  -- `z` stays in `U` up to time `σ`.
  obtain ⟨hE_traj, hE_eq⟩ := hflowE w z hw hz
  have hzt : z ∈ φ.target :=
    hUφ (flowOf_zero (I := 𝓘(ℝ, E)) _ z ▸ (hE_traj 0 ⟨le_rfl, hσ.le⟩).2)
  have hF : CMDiff 1 (fun x : E ↦ (⟨x, u + Z x w⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.2
      ((contDiff_const.add (hZ.clm_apply contDiff_const)).of_le (by simp))
  obtain ⟨hdom, heq⟩ := φ.flowOf_eq_symm_flowOf (by simp) (hv.add_section ((hW w).of_le (by simp)))
    hF (fun x hx ↦ by
      rw [Pi.add_apply, map_add, hφv x hx, hWφ w x hx]
      -- The tangent spaces of `E` are definitionally `E`, so the sums agree by `rfl`.
      rfl) (φ.map_target hzt) (by rw [φ.right_inv hzt]; exact (hE_traj σ ⟨hσ.le, le_rfl⟩).1)
    fun s hs ↦ by
      rw [φ.right_inv hzt]
      rw [uIcc_of_le hσ.le] at hs
      exact hUφ (hE_traj s hs).2
  rw [φ.right_inv hzt, hE_eq] at heq
  exact ⟨hdom, heq⟩

omit [FiniteDimensional ℝ E] in
/-- **The flow box away from the rest of the trajectory.** In a chart `φ` in which the trajectory
of `p` runs along the axis segment `[0, σ] • u` up to time `σ`, let `p` not return to itself in
`(0, T₀)`, with `σ ≤ T₀`. Then some open set `V` contains the open segment `(0, σ) • u`, and no
point `φ⁻¹ z` with `z ∈ V` lies on the trajectory of `p` between the times `σ` and `T₀`. -/
private theorem exists_isOpen_forall_flowOf_ne_symm {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {p : M} {T₀ σ : ℝ}
    (hP : (T₀, p) ∈ flowDomain v) (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p)
    (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) {u : E} (hσ : 0 ≤ σ)
    (htarget : ∀ τ ∈ Ioo 0 σ, τ • u ∈ φ.target)
    (haxis : ∀ τ ∈ Ioo 0 σ, flowOf v τ p = φ.symm (τ • u)) :
    ∃ V : Set E, IsOpen V ∧ (∀ τ ∈ Ioo 0 σ, τ • u ∈ V) ∧
      ∀ z ∈ V, ∀ t ∈ Icc σ T₀, flowOf v t p ≠ φ.symm z := by
  set R := (fun t ↦ flowOf v t p) '' Icc σ T₀
  have hR : IsCompact R := isCompact_Icc.image_of_continuousOn
    ((isMIntegralCurveOn_flowOf hv p).continuousOn.mono fun t ht ↦
      uIcc_subset_setOf_mem_flowDomain hP (Icc_subset_uIcc ⟨hσ.trans ht.1, ht.2⟩))
  refine ⟨φ.target ∩ φ.symm ⁻¹' Rᶜ, φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage
    φ.symm.open_source hR.isClosed.isOpen_compl, fun τ hτ ↦ ⟨htarget τ hτ, ?_⟩,
    fun z hz t ht h ↦ hz.2 ⟨t, ht, h⟩⟩
  -- The trajectory meets `φ⁻¹ (τ • u) = Φ_τ(p)` only at time `τ < σ`.
  rintro ⟨t, ht, hts⟩
  rw [← haxis τ hτ] at hts
  exact flowOf_ne_flowOf_of_lt hv hmin hτ.1 (hτ.2.trans_le ht.1) ht.2 hts.symm

/-- **Leaving the flow box away from a closed set.** In a chart `φ` in which the trajectory of `p`
passes `φ⁻¹ (σ • u)` at time `σ`, let the rest of the trajectory, up to time `T₀`, avoid a closed
set `K`. Then for all small `y` the segment `y + [0, σ] • u` lies in the target of `φ`, and the
trajectory of `φ⁻¹ (y + σ • u)` is defined and avoids `K` up to time `T₀ - σ`. -/
private theorem exists_pos_forall_flowOf_symm_add_smul_mem_compl
    {v : (x : M) → TangentSpace I x} (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) {p : M} {u : E} {σ T₀ r : ℝ} {K : Set M}
    (hK : IsClosed K) (hσ : 0 ≤ σ) (hσT : σ ≤ T₀) (hP : (T₀, p) ∈ flowDomain v)
    (hrφ : ball (0 : E) r ⊆ φ.target) (hball : ∀ τ ∈ Icc 0 σ, τ • u ∈ ball (0 : E) r)
    (hσp : flowOf v σ p = φ.symm (σ • u)) (hKR : ∀ t ∈ Icc σ T₀, flowOf v t p ∉ K) :
    ∃ ε > 0, ∀ y : E, ‖y‖ < ε → (∀ τ ∈ Icc 0 σ, y + τ • u ∈ φ.target) ∧
      (T₀ - σ, φ.symm (y + σ • u)) ∈ flowDomain v ∧
      MapsTo (fun s ↦ flowOf v s (φ.symm (y + σ • u))) (uIcc 0 (T₀ - σ)) Kᶜ := by
  have hdom {t : ℝ} (ht : t ∈ Icc 0 T₀) : (t, p) ∈ flowDomain v :=
    uIcc_subset_setOf_mem_flowDomain hP (Icc_subset_uIcc ht)
  have hσd : (σ, p) ∈ flowDomain v := hdom ⟨hσ, hσT⟩
  -- The trajectory of `Φ_σ(p)` up to time `T₀ - σ` avoids `K`, hence so do those of the points
  -- `φ⁻¹ (y + σ • u)` for small `y`, by the tube lemma.
  have htube : ∀ᶠ y in 𝓝 (0 : E), ∀ s ∈ uIcc 0 (T₀ - σ),
      (s, φ.symm (y + σ • u)) ∈ flowDomain v ∧ flowOf v s (φ.symm (y + σ • u)) ∈ Kᶜ := by
    have hc : ContinuousAt (fun y : E ↦ φ.symm (y + σ • u)) 0 := by
      refine ContinuousAt.comp (f := fun y : E ↦ y + σ • u) ?_ (by fun_prop)
      rw [zero_add]
      exact φ.symm.contMDiffOn.continuousOn.continuousAt
        (φ.open_target.mem_nhds (hrφ (hball σ ⟨hσ, le_rfl⟩)))
    refine hc.eventually
      (p := fun x ↦ ∀ s ∈ uIcc 0 (T₀ - σ), (s, x) ∈ flowDomain v ∧ flowOf v s x ∈ Kᶜ) ?_
    simp only [zero_add]
    rw [← hσp]
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun s hs ↦
      (continuous_swap.tendsto (flowOf v σ p, s)).eventually
        ((isOpen_setOf_mem_flowDomain_and_flowOf_mem hv hK.isOpen_compl).mem_nhds ?_)
    rw [uIcc_of_le (by linarith)] at hs
    have hσs := (mem_flowDomain_flowOf_iff hv hσd).2
      (hdom (t := σ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hsK : flowOf v s (flowOf v σ p) ∈ Kᶜ := by
      rw [(flowOf_add hv hσd hσs).2]
      exact hKR _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨hσs, hsK⟩
  -- Small translations `y` keep the segment `y + [0, σ] • u` in the ball.
  obtain ⟨ε₀, hε₀, h₀⟩ :=
    (isCompact_Icc.image (continuous_id.smul continuous_const)).exists_thickening_subset_open
      isOpen_ball (by rintro _ ⟨τ, hτ, rfl⟩; exact hball τ hτ)
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1 htube
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun y hy ↦ ⟨fun τ hτ ↦ hrφ (h₀ (mem_thickening_iff.2
    ⟨τ • u, ⟨τ, hτ, rfl⟩, by simpa [dist_eq_norm] using hy.trans_le (min_le_left _ _)⟩)), ?_⟩⟩
  have hyt := h₁ y (mem_ball_zero_iff.2 (hy.trans_le (min_le_right _ _)))
  exact ⟨(hyt _ right_mem_uIcc).1, fun s hs ↦ (hyt s hs).2⟩

/-- **Translating the time-`T₀` map by a flow-box shift.** Let `v` be a smooth vector field on a
smooth manifold with finite-dimensional boundaryless model, and let the trajectory of `p` be defined
up to time `T₀ > 0` and not return to `p` in `(0, T₀)`, as for a closed orbit of least period `T₀`.
For every neighbourhood `N` of `p` there are a smooth partial diffeomorphism `φ` centred at `p`
carrying `v` to a constant field `u`, a functional `ℓ` with `ℓ u = 1`, and a family `W` of smooth
vector fields, linear in `w ∈ E` and vanishing outside a compact subset of `N`, such that for all
small `w` and `z` the time-`T₀` map of `v + W w` at `φ⁻¹ z` is the time-`T₀` map of `v` at the point
`φ⁻¹ (z + (w - ℓ w • u))`, translated in the direction `w - ℓ w • u` transverse to the field. -/
theorem exists_linearMap_flowOf_add_eq_flowOf_add_sub {v : (x : M) → TangentSpace I x} {p : M}
    {T₀ : ℝ} (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p)
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (u : E) (ℓ : StrongDual ℝ E)
      (W : E →ₗ[ℝ] ((x : M) → TangentSpace I x)),
      p ∈ φ.source ∧ φ p = 0 ∧ ℓ u = 1 ∧ (∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) ∧
      (∀ w, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W w x⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ w, ∀ x ∉ K, W w x = 0) ∧
      ∃ δ > 0, ∀ w z : E, ‖w‖ < δ → ‖z‖ < δ →
        (T₀, φ.symm z) ∈ flowDomain (v + W w) ∧
          (T₀, φ.symm (z + (w - ℓ w • u))) ∈ flowDomain v ∧
          flowOf (v + W w) T₀ (φ.symm z) = flowOf v T₀ (φ.symm (z + (w - ℓ w • u))) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  -- In a chart `φ` centred at `p`, `v` is the constant field `u` and the trajectory of `p` runs
  -- along the axis segment `[0, σ] • u` up to time `σ`.
  obtain ⟨φ, u, ℓ, r, σ, hpφ, hφp, hℓ, hφv, hrO, hσ, hσT, hball, hv_axis, -⟩ :=
    exists_partialDiffeomorph_flowOf_eq_symm_smul hv
      (apply_ne_zero_of_forall_flowOf_ne hv1 hT₀ hmin) hT₀ hN
  -- The shift family `W` is supported in the ball, away from the rest of the trajectory, which
  -- does not meet the open axis segment `(0, σ) • u` since `p` does not return before time `T₀`.
  obtain ⟨V, hV, hσV, hVR⟩ := exists_isOpen_forall_flowOf_ne_symm hv1 hP hmin φ hσ.le
    (fun τ hτ ↦ (hrO (hball τ (Ioo_subset_Icc_self hτ))).1)
    fun τ hτ ↦ (hv_axis τ (Ioo_subset_Icc_self hτ)).2
  obtain ⟨W, hW, ⟨K, hKUV, hK, hWK⟩, δ₁, hδ₁, hshift⟩ :=
    exists_linearMap_flowOf_add_symm_eq_symm_add hv1 φ hφv hℓ hσ isOpen_ball
      (fun z hz ↦ (hrO hz).1) hball hV hσV
  obtain ⟨ε, hε, hεy⟩ := exists_pos_forall_flowOf_symm_add_smul_mem_compl hv1 φ hK.isClosed
    hσ.le hσT.le hP (fun z hz ↦ (hrO hz).1) hball (hv_axis σ ⟨hσ.le, le_rfl⟩).2
    fun t ht hK' ↦ by
      obtain ⟨z, hz, hzK⟩ := hKUV hK'
      exact hVR z hz.2 t ht hzK.symm
  set P : E →L[ℝ] E := 1 - ℓ.smulRight u
  set δ := min δ₁ (ε / (1 + ‖P‖))
  refine ⟨φ, u, ℓ, W, hpφ, hφp, hℓ, hφv, hW, ⟨K, fun x hx ↦ ?_, hK, hWK⟩, δ,
    lt_min hδ₁ (div_pos hε (by positivity)), fun w z hw hz ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hKUV hx
    exact interior_subset (hrO hz.1).2
  -- The translated point `y = z + P w` is small.
  set y := z + (w - ℓ w • u) with hy_def
  have hy : ‖y‖ < ε := calc
    ‖y‖ ≤ ‖z‖ + ‖P‖ * ‖w‖ := by
      rw [hy_def, show w - ℓ w • u = P w by simp [P]]
      exact (norm_add_le _ _).trans (by gcongr; exact P.le_opNorm w)
    _ < ε / (1 + ‖P‖) + ‖P‖ * (ε / (1 + ‖P‖)) := add_lt_add_of_lt_of_le
      (hz.trans_le (min_le_right _ _)) (by gcongr; exact (hw.trans_le (min_le_right _ _)).le)
    _ = ε := by field_simp
  obtain ⟨hy_box, hy_dom, hy_K⟩ := hεy y hy
  -- Both fields carry their initial points through the box to `φ⁻¹ (y + σ • u)`, and from there
  -- the perturbed field agrees with `v` along the trajectory.
  obtain ⟨hv_dom, hv_eq⟩ := φ.flowOf_symm_eq_symm_add_smul (by simp) hv1 hφv hσ.le hy_box
  obtain ⟨hv_dom', hv_eq'⟩ := flowOf_add hv1 hv_dom (hv_eq ▸ hy_dom)
  obtain ⟨hw_dom, hw_eq⟩ := hshift w z (hw.trans_le (min_le_left _ _))
    (hz.trans_le (min_le_left _ _))
  rw [show z + σ • u + (w - ℓ w • u) = y + σ • u by rw [hy_def]; abel] at hw_eq
  obtain ⟨hw_dom', hw_eq', -⟩ := mfderiv_flowOf_add_eq_of_eqOn hv1
    (hv1.add_section ((hW w).of_le (by simp))) hK.isClosed.isOpen_compl
    (fun x hx ↦ by rw [Pi.add_apply, hWK w x hx, add_zero]) hw_dom hw_eq hy_dom hy_K
  rw [add_sub_cancel] at hv_dom' hv_eq' hw_dom' hw_eq'
  exact ⟨hw_dom', hv_dom',
    hw_eq'.trans ((congrArg (flowOf v (T₀ - σ)) hv_eq).symm.trans hv_eq')⟩

/-- **The time-`T₀` image moves in every direction transverse to the field.** Let `v` be a smooth
vector field on a smooth manifold with finite-dimensional boundaryless model, and let the trajectory
of `p` be defined up to time `T₀ > 0` and not return to `p` in `(0, T₀)`. For every neighbourhood
`N` of `p` there is a family `W` of smooth vector fields, linear in `w ∈ E` and vanishing outside a
compact subset of `N`, such that the map `w ↦ Φ^{v + W w}_{T₀}(p)` has at `w = 0` a derivative `D`
whose range, together with the field `v` at `Φ^v_{T₀}(p)`, spans the tangent space there. -/
theorem exists_linearMap_hasMFDerivAt_flowOf_add_and_range_sup_span_eq_top
    {v : (x : M) → TangentSpace I x} {p : M} {T₀ : ℝ}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p)
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : E →ₗ[ℝ] ((x : M) → TangentSpace I x),
      (∀ w, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W w x⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ w, ∀ x ∉ K, W w x = 0) ∧
      ∃ D : E →L[ℝ] E, HasMFDerivAt 𝓘(ℝ, E) I (fun w ↦ flowOf (v + W w) T₀ p) 0 D ∧
        LinearMap.range (D : E →ₗ[ℝ] E) ⊔ (ℝ ∙ (v (flowOf v T₀ p) : E)) = ⊤ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  obtain ⟨φ, u, ℓ, W, hpφ, hφp, -, hφv, hW, hK, δ, hδ, hmain⟩ :=
    exists_linearMap_flowOf_add_eq_flowOf_add_sub hv hT₀ hP hmin hN
  refine ⟨W, hW, hK, ?_⟩
  set Q : E →L[ℝ] E := 1 - ℓ.smulRight u
  have hQ (w : E) : Q w = w - ℓ w • u := by simp [Q]
  have h0 : (0 : E) ∈ φ.target := hφp ▸ φ.map_source hpφ
  have hp0 : φ.symm 0 = p := by
    rw [← hφp]
    exact φ.left_inv hpφ
  -- Near `w = 0` the map is `Φ^v_{T₀} ∘ φ⁻¹ ∘ Q`.
  have hev : (fun w ↦ flowOf (v + W w) T₀ p) =ᶠ[𝓝 0] (flowOf v T₀ ∘ φ.symm ∘ Q) := by
    filter_upwards [ball_mem_nhds (0 : E) hδ] with w hw
    have h := (hmain w 0 (mem_ball_zero_iff.1 hw) (by simpa using hδ)).2.2
    rw [hp0, zero_add] at h
    rw [Function.comp_apply, Function.comp_apply, hQ]
    exact h
  have hA : HasMFDerivAt 𝓘(ℝ, E) I φ.symm (Q 0) (mfderiv 𝓘(ℝ, E) I φ.symm 0) := by
    rw [map_zero]
    exact (φ.symm.mdifferentiableAt (by simp) h0).hasMFDerivAt
  have hB : HasMFDerivAt I I (flowOf v T₀) (φ.symm (Q 0)) (mfderiv I I (flowOf v T₀) p) := by
    rw [map_zero, hp0]
    exact (mdifferentiableAt_flowOf_apply hv1 hP).hasMFDerivAt
  refine ⟨_, (hB.comp 0 (hA.comp 0 Q.hasFDerivAt.hasMFDerivAt)).congr_of_eventuallyEq hev, ?_⟩
  -- `dφ⁻¹` carries `u` to `v p`, and `dΦ^v_{T₀}` carries `v p` to `v (Φ^v_{T₀} p)`. The tangent
  -- spaces involved are all definitionally `E`, and the computation is carried out there.
  set A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I φ.symm 0
  set B : E →L[ℝ] E := mfderiv I I (flowOf v T₀) p
  set b : E := v p
  have hAu : A u = b := by
    have h := φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq (by simp) (Y := fun _ ↦ u) hφv h0
    rwa [hp0] at h
  set c : E := v (flowOf v T₀ p)
  have hBv : B b = c := mfderiv_flowOf_apply_self hv1 hP
  -- Every vector is `D η + ℓ η • v (Φ^v_{T₀} p)` for some `η`.
  rw [eq_top_iff]
  intro ξ _
  obtain ⟨ξ', rfl⟩ : ∃ ξ' : E, B ξ' = ξ := (bijective_mfderiv_flowOf hv1 hP).2 ξ
  obtain ⟨η, rfl⟩ : ∃ η : E, A η = ξ' := (φ.symm.isInvertible_mfderiv (by simp) h0).surjective ξ'
  have hsplit : B (A η) = B (A (Q η)) + ℓ η • c := by
    rw [hQ, map_sub, map_smul, hAu, map_sub, map_smul, hBv, sub_add_cancel]
  rw [hsplit]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ η)
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

end TauCeti
