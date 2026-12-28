/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.AxisChart
public import TauCeti.Geometry.Manifold.Flow.Transverse.Shift
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.OpenPartialHomeomorph.Support

/-!
# Flow-box translations of a closed orbit on a manifold

Let `v` be a `C¹` vector field on a smooth boundaryless manifold `M` with finite-dimensional
model `E`. Assume `v` is smooth near `p` and its trajectory from `p` exists up to `T₀ > 0` without
returning to `p`
in `(0, T₀)`, as for a closed orbit of least period `T₀`. This file perturbs `v` near `p` by a
linear family of smooth vector fields `w ↦ W · w`, `w ∈ E`, supported in a compact subset of any
prescribed set `N`, so that the perturbed time-`T₀` map near `p` is the time-`T₀` map of `v` after
a translation in every direction transverse to the field. The set `N` has to be a neighbourhood of
`Φ_t(p)` for all small `t > 0`. A neighbourhood of `p` has this property
(`ContMDiff.eventually_mem_nhds_flowOf`), but `N` need not contain `p`: it can lie on one side of a
hypersurface through `p`.

**The perturbation.** A partial diffeomorphism `φ` centred at `p` straightens `v` to a constant
field `u`, and up to a short time `σ < T₀` the trajectory of `p` is the image under `φ⁻¹` of the
axis segment `[0, σ] • u` (`TauCeti.exists_partialDiffeomorph_axis`). Fix `ℓ` with `ℓ u = 1`, so
that `P w = w - ℓ w • u` projects onto the transverse hyperplane `ker ℓ`. The cut-off transverse
shift fields of `TauCeti.Geometry.Manifold.Flow.Transverse.Shift` form a smooth family
`Z : E → (E →L[ℝ] E)`, supported in a compact part of the flow box, such that the time-`σ` map of
`u + Z(·) w` is `z ↦ z + σ • u + P w` for small `w` and `z`
(`TauCeti.exists_contDiff_flowOf_add_apply_eq`). It is transplanted through `φ` as
`W x = (dφ_x)⁻¹ ∘ Z (φ x)` (`PartialDiffeomorph.exists_contMDiff_mfderiv_apply_apply_eq`), whose
time-`σ` maps are `φ⁻¹ z ↦ φ⁻¹ (z + σ • u + P w)`
(`TauCeti.exists_linearMap_flowOf_add_symm_eq_symm_add`). The transplantation step
also works with a supplied `C^n` chart on a `C¹` manifold, giving `C^m` vector fields
for `m + 1 ≤ n`. Only the model field needs to be `C¹` to identify the flow in the chart.

The support of `W` avoids the rest of the trajectory, `{Φ_t(p) : σ ≤ t ≤ T₀}`: this is where the
absence of returns to `p` enters, since the trajectory then meets each point of the axis segment
`(0, σ) • u` only once (`IsMIntegralCurveOn.exists_isOpen_image_symm_subset_sdiff`). A point
near `p` first crosses the flow box, where the perturbed field translates it by `P w`, and then
follows `v`, which is unperturbed near the rest of the trajectory
(`TauCeti.mfderiv_flowOf_add_eq_of_eqOn`). Flowing the translated point through the box by `v`
instead gives the same point
(`PartialDiffeomorph.flowOf_symm_eq_symm_add_smul`), so

`Φ^{v + W · w}_{T₀}(φ⁻¹ z) = Φ^v_{T₀}(φ⁻¹ (z + P w))`

for all small `w` and `z` (`TauCeti.exists_linearMap_flowOf_add_eq_flowOf_add_sub`). In particular
the derivative `D` of `w ↦ Φ^{v + W · w}_{T₀}(p)` at `w = 0` is `dΦ^v_{T₀} ∘ dφ⁻¹ ∘ P`, and since
`dφ⁻¹ u = v p` and `dΦ^v_{T₀}` is invertible and carries `v p` to the field at `Φ^v_{T₀}(p)`,

`range D + ℝ ∙ v (Φ^v_{T₀}(p)) = T_{Φ^v_{T₀}(p)} M`

(`TauCeti.exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top`). This is the transversality
input of the Kupka–Smale argument for closed orbits: for a closed orbit of period `T₀`, since
`d/dt Φ_t(p) = v p`, the closed-orbit equation `Φ^{v + W · w}_t(x) = x` has, at
`(w, t, x) = (0, T₀, p)`, a derivative which is onto `T_p M` already in the directions of `w` and
`t`. This controls the closed orbits through points near `p` with period near `T₀`; orbits with
period near a multiple of `T₀` are not covered. The flow-box dilations of
`TauCeti.Geometry.Manifold.Flow.DilationPerturbation` instead keep the orbit fixed and rescale its
linearized return map, so they do not move the time-`T₀` image of `p`.

## Main results

* `TauCeti.exists_linearMap_flowOf_add_symm_eq_symm_add`: in a `C^n` chart straightening `v`, a
  compactly supported linear family of `C^m` perturbations for `m + 1 ≤ n`.
  The perturbed time-`σ` maps translate by `w - ℓ w • u` transversely across the flow box.
* `ContMDiff.eventually_mem_nhds_flowOf`: a neighbourhood of `p` is one of `Φ_t(p)` for small `t`.
* `TauCeti.exists_linearMap_flowOf_add_eq_flowOf_add_sub`: a smooth compactly supported linear
  family `W` of vector fields near `p` such that the time-`T₀` map of `v + W · w` near `p` is the
  time-`T₀` map of `v` after the translation by `w - ℓ w • u` in a chart straightening `v`.
* `TauCeti.exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top`: a compactly supported linear
  family of smooth perturbations of `v` near `p` whose time-`T₀` images of `p` move in every
  direction transverse to the field.
* `ContMDiff.exists_eventually_surjective_mfderiv_flowOf_add`: varying the parameter and time
  gives a surjective derivative for all nearby times and starting points at parameter zero.
* `ContMDiff.exists_forall_surjective_mfderiv_flowOf_add`: one finite family of shifts gives
  surjectivity simultaneously on a compact set of times and starting points.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2 (local perturbations of closed orbits in flow boxes).
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (the Kupka–Smale theorem).
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M]

/-- **Flow-box shifts on a C¹ manifold.** Let a `C^n` partial diffeomorphism `φ` onto
an open subset of the model space carry a vector field `v` to the constant field `u`. Suppose
`ℓ u = 1`, `σ > 0`, and the axis segment `[0, σ] • u` lies in the target of `φ`. Let `V` be any
neighbourhood of its middle third `[σ / 3, 2σ / 3] • u`. For `m + 1 ≤ n`, there is a family
`W x : E →L[ℝ] T_x M` such that every `x ↦ W x w` is a `C^m` vector field and `W` vanishes
outside a compact subset of `φ⁻¹ (φ.target ∩ V)`. For all small `w` and `z` the time-`σ` map of
`v + W · w` carries `φ⁻¹ z` to `φ⁻¹ (z + σ • u + (w - ℓ w • u))`. Taking `m = n = ∞`
gives smooth perturbations in a smooth chart. A `C¹` chart already gives continuous
perturbations, without any global regularity or boundary condition on `v`. -/
theorem exists_linearMap_flowOf_add_symm_eq_symm_add [IsManifold I 1 M]
    {m : ℕ∞} {n : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n)
    {v : (x : M) → TangentSpace I x}
    (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) {u : E}
    (hφv : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) {ℓ : StrongDual ℝ E} (hℓ : ℓ u = 1)
    {σ : ℝ} (hσ : 0 < σ) (hσφ : ∀ τ ∈ Icc 0 σ, τ • u ∈ φ.target)
    {V : Set E} (hσV : ∀ τ ∈ Icc (σ / 3) (2 * σ / 3), V ∈ 𝓝 (τ • u)) :
    ∃ W : (x : M) → E →L[ℝ] TangentSpace I x,
      (∀ w : E, ContMDiff I I.tangent m (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ φ.symm '' (φ.target ∩ V), IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∃ δ > 0, ∀ w z : E, ‖w‖ < δ → ‖z‖ < δ →
        (σ, φ.symm z) ∈ flowDomain (fun x ↦ v x + W x w) ∧
          flowOf (fun x ↦ v x + W x w) σ (φ.symm z) = φ.symm (z + σ • u + (w - ℓ w • u)) := by
  -- Outside the closed slab the shift vanishes, so the path can leave `V` there.
  set S := ℓ ⁻¹' Icc (σ / 3) (2 * σ / 3)
  have hS : IsClosed S := isClosed_Icc.preimage ℓ.continuous
  set U := φ.target ∩ (Sᶜ ∪ interior V)
  have hU : IsOpen U := φ.open_target.inter (hS.isOpen_compl.union isOpen_interior)
  have hσU (τ : ℝ) (hτ : τ ∈ Icc 0 σ) : τ • u ∈ U := by
    refine ⟨hσφ τ hτ, or_iff_not_imp_left.mpr fun h ↦ mem_interior_iff_mem_nhds.2 (hσV τ ?_)⟩
    simpa [S, hℓ] using h
  obtain ⟨Z, hZ, hZc, hZU, hZout, δ, hδ, hflowE⟩ := exists_contDiff_flowOf_add_apply_eq hℓ
    (v := fun _ : E ↦ u) hU (fun _ _ ↦ rfl) hσ hσU
  have hZS : tsupport Z ⊆ S :=
    hS.tsupport_subset_iff.2 (fun z hz ↦ hZout z (fun h ↦ hz (Ioo_subset_Icc_self h)))
  have hZt : tsupport Z ⊆ φ.target := hZU.trans inter_subset_left
  have hZV : tsupport Z ⊆ φ.target ∩ V := fun z hz ↦
    ⟨hZt hz, interior_subset ((hZU hz).2.resolve_left (not_not.mpr (hZS hz)))⟩
  -- The family `Z` transplanted through `φ`.
  obtain ⟨W, hW, hWφ, hW0⟩ :=
    φ.exists_contMDiff_mfderiv_apply_apply_eq hmn (hZ.of_le (by simp)) hZc hZt
  refine ⟨W, hW, ⟨φ.symm '' tsupport Z, image_mono hZV,
    φ.toOpenPartialHomeomorph.isCompact_symm_image_tsupport_of_hasCompactSupport hZc hZt, hW0⟩,
    δ, hδ, fun w z hw hz ↦ ?_⟩
  -- On the source of `φ`, the field `v + W · w` is carried to `x ↦ u + Z x w`, whose trajectory of
  -- `z` stays in `U` up to time `σ`.
  obtain ⟨hE_dom, hE_traj, hE_eq⟩ := hflowE w z hw hz
  have hzt : z ∈ φ.target :=
    flowOf_zero (I := 𝓘(ℝ, E)) _ z ▸ (hE_traj 0 ⟨le_rfl, hσ.le⟩).1
  have hF : CMDiff 1 (fun x : E ↦ (⟨x, u + Z x w⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.2
      ((contDiff_const.add (hZ.clm_apply contDiff_const)).of_le (by simp))
  have hn : n ≠ 0 := ne_bot_of_le_ne_bot (by simp) hmn
  obtain ⟨hdom, heq⟩ := φ.flowOf_eq_symm_flowOf hn (X := fun x ↦ v x + W x w)
    hF.contMDiffOn (fun x hx ↦ by
      rw [map_add, hφv x hx, hWφ x hx w]
      -- The tangent spaces of `E` are definitionally `E`, so the sums agree by `rfl`.
      rfl) (φ.map_target hzt) (by rw [φ.right_inv hzt]; exact hE_dom)
    fun s hs ↦ by
      rw [φ.right_inv hzt]
      exact (hE_traj s (by rwa [uIcc_of_le hσ.le] at hs)).1
  exact ⟨hdom, by rwa [φ.right_inv hzt, hE_eq] at heq⟩

variable [BoundarylessManifold I M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- A neighbourhood of `p` is a neighbourhood of the points `Φ_t(p)` for all small times `t`, in
particular for the small positive times at which flow-box shifts are localized. -/
theorem _root_.ContMDiff.eventually_mem_nhds_flowOf [CompleteSpace E]
    {v : (x : M) → TangentSpace I x} (hv : CMDiff 1 (T% v)) {p : M} {N : Set M} (hN : N ∈ 𝓝 p) :
    ∀ᶠ t in 𝓝 0, N ∈ 𝓝 (flowOf v t p) := by
  have h : ContinuousAt (fun t ↦ flowOf v t p) 0 :=
    (contMDiffAt_flowOf_comp (n := 1) le_rfl hv contMDiffAt_id contMDiffAt_const
      (mem_flowDomain_zero (hv p))).continuousAt
  exact h.eventually (eventually_mem_nhds_iff.2 (by simpa only [flowOf_zero] using hN))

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

omit [FiniteDimensional ℝ E] in
/-- For small `w` and `z` the vector `z + P w` is small. -/
private theorem exists_pos_forall_norm_add_apply_lt (P : E →L[ℝ] E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w z : E, ‖w‖ < δ → ‖z‖ < δ → ‖z + P w‖ < ε := by
  have h : Continuous fun q : E × E ↦ q.2 + P q.1 := by fun_prop
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 (h.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, fun w z hw hz ↦ ?_⟩
  simpa using hδε (x := (w, z)) (by simpa using ⟨hw, hz⟩)

/-- **Translating the time-`T₀` map by a flow-box shift.** On a finite-dimensional smooth
boundaryless manifold let `v` be `C¹` and smooth near `p`. Let the trajectory of `p` be defined
up to time `T₀ > 0` and not return to `p` in `(0, T₀)`, as for a closed orbit of least period `T₀`.
Let `N` be a neighbourhood of `Φ_t(p)` for all small `t > 0`; it need not contain `p`, so the
perturbation can be placed on one side of a hypersurface through `p`. There are a smooth partial
diffeomorphism `φ` centred at `p` carrying `v` to a constant field `u`, a functional `ℓ` with
`ℓ u = 1`, and a family
`W x : E →L[ℝ] T_x M` of smooth vector fields `x ↦ W x w`, vanishing outside a compact subset of
`N`, such that for all small `w` and `z` the time-`T₀` map of `v + W · w` at `φ⁻¹ z` is the
time-`T₀` map of `v` at the point `φ⁻¹ (z + (w - ℓ w • u))`, translated in the direction
`w - ℓ w • u` transverse to the field. -/
theorem exists_linearMap_flowOf_add_eq_flowOf_add_sub {v : (x : M) → TangentSpace I x} {p : M}
    {T₀ : ℝ} (hv : CMDiff 1 (T% v)) {U : Set M}
    (hvU : ContMDiffOn I I.tangent ∞ (T% v) U) (hU : U ∈ 𝓝 p)
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p)
    {N : Set M} (hN : ∀ᶠ t in 𝓝[>] 0, N ∈ 𝓝 (flowOf v t p)) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (u : E) (ℓ : StrongDual ℝ E)
      (W : (x : M) → E →L[ℝ] TangentSpace I x),
      p ∈ φ.source ∧ φ p = 0 ∧ ℓ u = 1 ∧ (∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) ∧
      (∀ w : E, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∃ δ > 0, ∀ w z : E, ‖w‖ < δ → ‖z‖ < δ →
        (T₀, φ.symm z) ∈ flowDomain (fun x ↦ v x + W x w) ∧
          (T₀, φ.symm (z + (w - ℓ w • u))) ∈ flowDomain v ∧
          flowOf (fun x ↦ v x + W x w) T₀ (φ.symm z) =
            flowOf v T₀ (φ.symm (z + (w - ℓ w • u))) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  -- Straighten the trajectory up to time `σ` in a chart centred at `p`, with `N` a neighbourhood of
  -- the trajectory during `(0, σ]`.
  obtain ⟨T₁, hT₁, hNT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hN
  obtain ⟨φ, u, ℓ, r, σ, hpφ, hφp, hℓ, hφv, hrO, hσ, hσT', hball, hv_axis, -⟩ :=
    exists_partialDiffeomorph_axis (m := ⊤) (n := ∞) le_top (by simp)
      BoundarylessManifold.isInteriorPoint hvU hU
      (hv.contMDiffAt.apply_ne_zero_of_forall_flowOf_ne hT₀ hmin) (lt_min hT₀ hT₁) univ_mem
  obtain ⟨hσT, hσT₁⟩ := lt_min_iff.1 hσT'
  -- Localize the shift in `N` away from the rest of the trajectory.
  have hcurve := (isMIntegralCurveOn_flowOf hv p).mono
    (Icc_subset_uIcc.trans (uIcc_subset_setOf_mem_flowDomain hP))
  obtain ⟨V, hV, hσV, -, hVR⟩ := hcurve.exists_isOpen_image_symm_subset_sdiff
    φ.toOpenPartialHomeomorph (fun t : ℝ ↦ t • u) (σ := σ) (fun _ _ ↦ hv.contMDiffAt)
    (by simpa only [flowOf_zero] using hmin)
    (fun τ hτ ↦ ⟨(hrO (hball τ (Ioo_subset_Icc_self hτ))).1, mem_interior_iff_mem_nhds.2 (by
      have h : N ∈ 𝓝 (flowOf v τ p) := hNT ⟨hτ.1, hτ.2.trans hσT₁⟩
      rwa [(hv_axis τ (Ioo_subset_Icc_self hτ)).2] at h)⟩)
    fun τ hτ ↦ (hv_axis τ (Ioo_subset_Icc_self hτ)).2
  obtain ⟨W, hW, ⟨K, hKUV, hK, hWK⟩, δ₁, hδ₁, hshift⟩ :=
    exists_linearMap_flowOf_add_symm_eq_symm_add (m := ⊤) (by simp) φ hφv hℓ hσ
      (fun τ hτ ↦ (hrO (hball τ hτ)).1) (V := V) fun τ hτ ↦
        hV.mem_nhds (hσV (Icc_subset_Ioo (by positivity) (by linarith) hτ))
  have hKN := hKUV.trans ((image_mono inter_subset_right).trans hVR)
  obtain ⟨ε, hε, hεy⟩ := exists_pos_forall_flowOf_symm_add_smul_mem_compl hv φ hK.isClosed
    hσ.le hσT.le hP (fun z hz ↦ (hrO hz).1) hball (hv_axis σ ⟨hσ.le, le_rfl⟩).2
    fun t ht h ↦ (hKN h).2 ⟨t, ht, rfl⟩
  set P : E →L[ℝ] E := 1 - ℓ.smulRight u
  obtain ⟨δ₂, hδ₂, hP_lt⟩ := exists_pos_forall_norm_add_apply_lt P hε
  refine ⟨φ, u, ℓ, W, hpφ, hφp, hℓ, hφv, hW, ⟨K, hKN.trans sdiff_subset, hK, hWK⟩, min δ₁ δ₂,
    lt_min hδ₁ hδ₂, fun w z hw hz ↦ ?_⟩
  obtain ⟨hw_dom, hw_eq⟩ := hshift w z (hw.trans_le (min_le_left _ _))
    (hz.trans_le (min_le_left _ _))
  -- Express both endpoints using the projection `P` to estimate the translated point.
  rw [show w - ℓ w • u = P w by simp [P]] at hw_eq ⊢
  set y := z + P w with hy_def
  obtain ⟨hy_box, hy_dom, hy_K⟩ := hεy y
    (hP_lt w z (hw.trans_le (min_le_right _ _)) (hz.trans_le (min_le_right _ _)))
  -- Both fields carry their initial points through the box to `φ⁻¹ (y + σ • u)`, and from there
  -- the perturbed field agrees with `v` along the trajectory.
  obtain ⟨hv_dom, hv_eq⟩ := φ.flowOf_symm_eq_symm_add_smul (by simp) hφv
    (t := σ) (z := y) (by simpa only [uIcc_of_le hσ.le] using hy_box)
  obtain ⟨hv_dom', hv_eq'⟩ := flowOf_add hv hv_dom (hv_eq ▸ hy_dom)
  rw [add_right_comm z, ← hy_def] at hw_eq
  obtain ⟨hw_dom', hw_eq', -⟩ := mfderiv_flowOf_add_eq_of_eqOn hv (w := fun x ↦ v x + W x w)
    (hv.add_section ((hW w).of_le (by simp))) hK.isClosed.isOpen_compl
    (fun x hx ↦ by dsimp only; rw [hWK x hx, zero_apply, add_zero]) hw_dom hw_eq hy_dom hy_K
  rw [add_sub_cancel] at hv_dom' hv_eq' hw_dom' hw_eq'
  exact ⟨hw_dom', hv_dom',
    hw_eq'.trans ((congrArg (flowOf v (T₀ - σ)) hv_eq).symm.trans hv_eq')⟩

/-- **Flow-box translations move the time-`T₀` image transversally.** On a smooth boundaryless
manifold with finite-dimensional model `E`, let `v` be `C¹` and smooth near `p`. Let its trajectory
from `p` be defined up to time `T₀ > 0` and not return to `p` in `(0, T₀)`, as for a closed orbit of
least period `T₀`. For every `N` which is a neighbourhood of `Φ_t(p)` for all small `t > 0` there is
a linear family `W` of smooth vector fields, vanishing outside a compact subset of `N`, such that
for all small `w` the trajectory of `p` under the perturbed field `v + W · w` is defined up to time
`T₀`, and the derivative `D` at `w = 0` of its time-`T₀` image `w ↦ Φ^{v + W · w}_{T₀}(p)` has range
transverse to the field: `range D + ℝ ∙ v (Φ^v_{T₀}(p))` is the whole tangent space at
`Φ^v_{T₀}(p)`. For a closed orbit, `Φ^v_{T₀}(p) = p`, this is `range D + ℝ ∙ v p = T_p M`. -/
theorem exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top {v : (x : M) → TangentSpace I x}
    {p : M} {T₀ : ℝ} (hv : CMDiff 1 (T% v)) {U : Set M}
    (hvU : ContMDiffOn I I.tangent ∞ (T% v) U) (hU : U ∈ 𝓝 p)
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p)
    {N : Set M} (hN : ∀ᶠ t in 𝓝[>] 0, N ∈ 𝓝 (flowOf v t p)) :
    ∃ W : (x : M) → E →L[ℝ] TangentSpace I x,
      (∀ w : E, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      (∀ᶠ w in 𝓝 (0 : E), (T₀, p) ∈ flowDomain (fun x ↦ v x + W x w)) ∧
      ∃ D : E →L[ℝ] TangentSpace I (flowOf v T₀ p),
        HasMFDerivAt 𝓘(ℝ, E) I (fun w ↦ flowOf (fun x ↦ v x + W x w) T₀ p) 0 D ∧
        LinearMap.range (D : E →ₗ[ℝ] TangentSpace I (flowOf v T₀ p)) ⊔
          (ℝ ∙ v (flowOf v T₀ p)) = ⊤ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hn : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨φ, u, ℓ, W, hpφ, hφp, -, hφv, hW, hK, δ, hδ, hmain⟩ :=
    exists_linearMap_flowOf_add_eq_flowOf_add_sub hv hvU hU hT₀ hP hmin hN
  set P : E →L[ℝ] E := 1 - ℓ.smulRight u
  have h0 : (0 : E) ∈ φ.target := hφp ▸ φ.map_source hpφ
  have hp0 : φ.symm 0 = p := by
    rw [← hφp]
    exact φ.left_inv hpφ
  -- Near `w = 0` the time-`T₀` image is `Φ^v_{T₀} ∘ φ⁻¹ ∘ P`.
  have hev : ∀ᶠ w in 𝓝 (0 : E), (T₀, p) ∈ flowDomain (fun x ↦ v x + W x w) ∧
      flowOf (fun x ↦ v x + W x w) T₀ p = flowOf v T₀ (φ.symm (P w)) := by
    filter_upwards [ball_mem_nhds (0 : E) hδ] with w hw
    obtain ⟨hdom, -, heq⟩ := hmain w 0 (mem_ball_zero_iff.1 hw) (by simpa using hδ)
    rw [hp0] at hdom
    rw [hp0, zero_add] at heq
    exact ⟨hdom, heq.trans (by simp [P])⟩
  have hA : HasMFDerivAt 𝓘(ℝ, E) I φ.symm (P 0) (mfderiv 𝓘(ℝ, E) I φ.symm 0) := by
    rw [map_zero]
    exact (φ.symm.mdifferentiableAt hn h0).hasMFDerivAt
  have hP0 : (T₀, φ.symm 0) ∈ flowDomain v := by rwa [hp0]
  have hB : HasMFDerivAt I I (flowOf v T₀) (φ.symm (P 0))
      (mfderiv I I (flowOf v T₀) (φ.symm 0)) := by
    rw [map_zero]
    exact (mdifferentiableAt_flowOf_apply hv hP0).hasMFDerivAt
  set A := mfderiv I I (flowOf v T₀) (φ.symm 0)
  set B := mfderiv 𝓘(ℝ, E) I φ.symm 0
  refine ⟨W, hW, hK, hev.mono fun w hw ↦ hw.1, A.comp (B.comp P),
    (hB.comp 0 (hA.comp 0 P.hasFDerivAt.hasMFDerivAt)).congr_of_eventuallyEq
      (hev.mono fun w hw ↦ hw.2), ?_⟩
  -- `A ∘ B` is onto and carries `u` to `v (Φ^v_{T₀} p)`.
  have hAB : Function.Surjective (A.comp B) :=
    (bijective_mfderiv_flowOf hv hP0).2.comp (φ.symm.isInvertible_mfderiv hn h0).bijective.2
  have hu : A (B u) = v (flowOf v T₀ p) := by
    rw [φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn (Y := fun _ ↦ u) hφv h0]
    exact (mfderiv_flowOf_apply_self hv hP0).trans (congrArg (fun q ↦ v (flowOf v T₀ q)) hp0)
  rw [← hu]
  -- `A ∘ B` read as a map out of `E`, the type of the tangent space of `E` at `0`.
  exact ContinuousLinearMap.range_comp_sub_smulRight_sup_span_eq_top
    (A.comp B : E →L[ℝ] TangentSpace I (flowOf v T₀ p)) hAB ℓ u

variable {v : (x : M) → TangentSpace I x} {p : M} {T₀ : ℝ}

/-- **Surjectivity near one trajectory.** Suppose a C¹ field is smooth near `p` and the
trajectory of `p` exists through `T₀ > 0` with no earlier positive return. A linear family
of smooth shifts makes the endpoint derivative in parameter and time surjective at parameter zero
for all pairs near `(T₀, p)`. It is supported in a compact subset of any prescribed set `N` which is
a neighbourhood of the trajectory at all small positive times. -/
theorem _root_.ContMDiff.exists_eventually_surjective_mfderiv_flowOf_add
    (hv : CMDiff 1 (T% v)) {B : Set M} (hvB : ContMDiffOn I I.tangent ∞ (T% v) B)
    (hB : B ∈ 𝓝 p) (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M}
    (hN : ∀ᶠ t in 𝓝[>] 0, N ∈ 𝓝 (flowOf v t p)) :
    ∃ W : (x : M) → E →L[ℝ] TangentSpace I x,
      (∀ w : E, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∀ᶠ z in 𝓝 (T₀, p), Surjective (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ)) I
        (fun q ↦ flowOf (fun x ↦ v x + W x q.1) q.2 z.2) (0, z.1)) := by
  obtain ⟨W, hW, hK, -, D, hD, hDrange⟩ :=
    exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top hv hvB hB hT₀ hP hmin hN
  let V : E → (x : M) → TangentSpace I x := fun w x ↦ v x + W x w
  have hV0 : V 0 = v := by ext x; simp [V]
  have hVs := hv.add_clm_apply_param (W := W) (fun w ↦ (hW w).of_le (by simp))
  have hP' : (T₀, p) ∈ flowDomain (V 0) := by rwa [hV0]
  have hs := (hVs.surjective_mfderiv_flowOf_param_iff hP' hD).2 (by rwa [hV0])
  refine ⟨W, hW, hK, ?_⟩
  have hc : ContinuousAt (fun z : ℝ × M ↦ ((0 : E), z)) (T₀, p) :=
    continuousAt_const.prodMk continuousAt_id
  exact (hc.eventually (hVs.eventually_surjective_mfderiv_flowOf_param
    BoundarylessManifold.isInteriorPoint hP' hs)).mono fun _ h ↦ h.2

/-- **Surjectivity on a compact family of trajectories.** Suppose a C¹ field is smooth near
the initial points of the trajectories in `S`. Each trajectory must exist through its prescribed
positive time and have no earlier positive return, and `N` must be a neighbourhood of each of them
at all small positive times. One finite sum of smooth shifts supported in a compact subset of `N`
gives a surjective endpoint derivative in parameter and time at parameter zero throughout `S`. -/
theorem _root_.ContMDiff.exists_forall_surjective_mfderiv_flowOf_add
    (hv : CMDiff 1 (T% v)) {B : Set M} (hvB : ContMDiffOn I I.tangent ∞ (T% v) B)
    {S : Set (ℝ × M)} (hS : IsCompact S)
    (hSv : ∀ z ∈ S, 0 < z.1 ∧ z ∈ flowDomain v ∧ ∀ t ∈ Ioo 0 z.1, flowOf v t z.2 ≠ z.2)
    (hB : B ∈ 𝓝ˢ (Prod.snd '' S)) {N : Set M}
    (hN : ∀ z ∈ S, ∀ᶠ t in 𝓝[>] 0, N ∈ 𝓝 (flowOf v t z.2)) :
    ∃ (n : ℕ) (W : (x : M) → (Fin n → E) →L[ℝ] TangentSpace I x),
      (∀ w, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∀ z ∈ S, Surjective (mfderiv (𝓘(ℝ, Fin n → E).prod 𝓘(ℝ)) I
        (fun q ↦ flowOf (fun x ↦ v x + W x q.1) q.2 z.2) (0, z.1)) := by
  choose! W₀ hW₀ hK₀ hO₀ using fun z (hz : z ∈ S) ↦
    hv.exists_eventually_surjective_mfderiv_flowOf_add hvB
      (mem_nhdsSet_iff_forall.1 hB _ (mem_image_of_mem Prod.snd hz))
      (hSv z hz).1 (hSv z hz).2.1 (hSv z hz).2.2
      (hN z hz)
  -- Finitely many of these neighbourhoods cover `S`; enumerate their centres as `σ i`.
  obtain ⟨t, htS, hcover⟩ := hS.elim_nhds_subcover _ hO₀
  set n := t.card
  set σ : Fin n → ℝ × M := fun i ↦ t.equivFin.symm i
  have hσS (i : Fin n) : σ i ∈ S := htS _ (t.equivFin.symm i).property
  -- The sum of these families, indexed by `Fin n → E`.
  let W (x : M) : (Fin n → E) →L[ℝ] TangentSpace I x :=
    LinearMap.toContinuousLinearMap (LinearMap.lsum ℝ (fun _ : Fin n ↦ E) ℝ
      (fun i ↦ (W₀ (σ i) x).toLinearMap))
  have hWapply (x : M) (w : Fin n → E) : W x w = ∑ i, W₀ (σ i) x (w i) := by
    simp [W, LinearMap.lsum_apply]
  have hW (w : Fin n → E) : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M)) := by
    simp_rw [hWapply]
    exact ContMDiff.sum_section fun i _ ↦ hW₀ _ (hσS i) (w i)
  refine ⟨n, W, hW, ?_, fun z hz ↦ ?_⟩
  · choose K hKN hKc hK using fun i ↦ hK₀ _ (hσS i)
    refine ⟨⋃ i, K i, iUnion_subset hKN, isCompact_iUnion hKc, fun x hx ↦ ?_⟩
    simp only [mem_iUnion, not_exists] at hx
    ext w
    simp [hWapply, hK _ x (hx _)]
  set V : (Fin n → E) → (x : M) → TangentSpace I x := fun w y ↦ v y + W y w
  have hV0 : V 0 = v := by ext y; simp [V]
  obtain ⟨z', hz't, hzz'⟩ := mem_iUnion₂.1 (hcover hz)
  set i := t.equivFin ⟨z', hz't⟩
  have hs : Surjective (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ)) I
      (fun q ↦ flowOf (fun x ↦ v x + W₀ (σ i) x q.1) q.2 z.2) (0, z.1)) := by
    rw [show σ i = z' by simp [σ, i]]
    exact hzz'
  -- Restricted to the `i`-th block of parameters, the sum is the `i`-th family.
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ E) i
  have hVi (u : E) : V (L u) = fun y ↦ v y + W₀ (σ i) y u := by
    funext y
    simp only [V, W, L, ContinuousLinearMap.single_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.lsum_piSingle, ContinuousLinearMap.coe_coe]
  rw [← L.map_zero]
  refine ContMDiff.surjective_mfderiv_flowOf_param_of_comp (V := V) (b := 0)
    (hv.add_clm_apply_param (fun w ↦ (hW w).of_le (by simp)))
    L.differentiableAt (by rw [map_zero, hV0]; exact (hSv z hz).2.1) ?_
  have heq : (fun q : E × ℝ ↦ flowOf (V (L q.1)) q.2 z.2) =
      fun q ↦ flowOf (fun x ↦ v x + W₀ (σ i) x q.1) q.2 z.2 := by
    funext q
    rw [hVi]
  rwa [heq]

end TauCeti
