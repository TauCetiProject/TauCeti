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
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph

/-!
# Flow-box translations of a closed orbit on a manifold

Let `v` be a smooth vector field on a smooth manifold `M` with finite-dimensional boundaryless
model `E`, and let the trajectory of `p` be defined up to a time `T₀ > 0` without returning to `p`
in `(0, T₀)`, as for a closed orbit of least period `T₀`. This file perturbs `v` near `p` by a
linear family of smooth vector fields `w ↦ W · w`, `w ∈ E`, supported in a compact subset of any
prescribed neighbourhood of `p`, so that the perturbed time-`T₀` map near `p` is the time-`T₀` map
of `v` after a translation in every direction transverse to the field.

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
also works with a supplied `C^n` chart on a boundaryless `C¹` manifold, giving `C^m` vector fields
for `1 ≤ m` and `m + 1 ≤ n`.

The support of `W` avoids the rest of the trajectory, `{Φ_t(p) : σ ≤ t ≤ T₀}`: this is where the
absence of returns to `p` enters, since the trajectory then meets each point of the axis segment
`(0, σ) • u` only once (`TauCeti.flowOf_ne_flowOf_of_lt`). So a point near `p` first crosses the
flow box, where the perturbed field translates it by `P w`, and then follows `v`, which is
unperturbed near the rest of the trajectory (`TauCeti.mfderiv_flowOf_add_eq_of_eqOn`). Flowing the
translated point through the box by `v` instead gives the same point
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
  compactly supported linear family of `C^m` perturbations for `1 ≤ m` and `m + 1 ≤ n`.
  The perturbed time-`σ` maps translate by `w - ℓ w • u` transversely across the flow box.
* `TauCeti.exists_linearMap_flowOf_add_eq_flowOf_add_sub`: a smooth compactly supported linear
  family `W` of vector fields near `p` such that the time-`T₀` map of `v + W · w` near `p` is the
  time-`T₀` map of `v` after the translation by `w - ℓ w • u` in a chart straightening `v`.
* `TauCeti.exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top`: a compactly supported linear
  family of smooth perturbations of `v` near `p` whose time-`T₀` images of `p` move in every
  direction transverse to the field.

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

/-- **Flow-box shifts on a boundaryless C¹ manifold.** Let a `C^n` partial diffeomorphism `φ` onto
an open subset of the model space carry a `C¹` vector field `v` to the constant field `u`. Suppose
`ℓ u = 1`, `σ > 0`, and the open sets `U ⊆ φ.target` and `V` contain the axis segments `[0, σ] • u`
and `(0, σ) • u`, respectively. For `1 ≤ m` and `m + 1 ≤ n`, there is a family
`W x : E →L[ℝ] T_x M` such that every `x ↦ W x w` is a `C^m` vector field and `W` vanishes
outside a compact subset of `φ⁻¹ (U ∩ V)`. For all small `w` and `z` the time-`σ` map of
`v + W · w` carries `φ⁻¹ z` to `φ⁻¹ (z + σ • u + (w - ℓ w • u))`. Taking `m = n = ∞`
gives smooth perturbations in a smooth chart. -/
theorem exists_linearMap_flowOf_add_symm_eq_symm_add [IsManifold I 1 M] [BoundarylessManifold I M]
    {m : ℕ∞} {n : ℕ∞ω} (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) + 1 ≤ n)
    {v : (x : M) → TangentSpace I x} (hv : CMDiff 1 (T% v))
    (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) {u : E}
    (hφv : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) {ℓ : StrongDual ℝ E} (hℓ : ℓ u = 1)
    {σ : ℝ} (hσ : 0 < σ) {U V : Set E} (hU : IsOpen U) (hUφ : U ⊆ φ.target)
    (hσU : ∀ τ ∈ Icc 0 σ, τ • u ∈ U) (hV : IsOpen V) (hσV : ∀ τ ∈ Ioo 0 σ, τ • u ∈ V) :
    ∃ W : (x : M) → E →L[ℝ] TangentSpace I x,
      (∀ w : E, ContMDiff I I.tangent m (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ φ.symm '' (U ∩ V), IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∃ δ > 0, ∀ w z : E, ‖w‖ < δ → ‖z‖ < δ →
        (σ, φ.symm z) ∈ flowDomain (fun x ↦ v x + W x w) ∧
          flowOf (fun x ↦ v x + W x w) σ (φ.symm z) = φ.symm (z + σ • u + (w - ℓ w • u)) := by
  -- The cut-off shift family `Z` in the flow box lives in `U'`, which away from the two ends of the
  -- axis segment, where `Z` vanishes anyway, lies in `V`.
  set U' : Set E := U ∩ ({z | ℓ z < σ / 4} ∪ {z | 3 * σ / 4 < ℓ z} ∪ V)
  have hU' : IsOpen U' := hU.inter (((isOpen_lt ℓ.continuous continuous_const).union
    (isOpen_lt continuous_const ℓ.continuous)).union hV)
  have hσU' (τ : ℝ) (hτ : τ ∈ Icc 0 σ) : τ • u ∈ U' := by
    refine ⟨hσU τ hτ, ?_⟩
    simp only [mem_union, mem_ofPred_eq, map_smul, hℓ, smul_eq_mul, mul_one]
    refine or_iff_not_imp_left.mpr fun h ↦ hσV τ ?_
    obtain ⟨h₁, h₂⟩ := not_or.mp h
    constructor <;> linarith
  obtain ⟨Z, hZ, hZc, hZU, hZout, δ, hδ, hflowE⟩ := exists_contDiff_flowOf_add_apply_eq hℓ
    (v := fun _ : E ↦ u) hU' (fun _ _ ↦ rfl) hσ hσU'
  -- The support of `Z` lies in the slab `σ / 3 ≤ ℓ z ≤ 2 σ / 3`, hence in `U ∩ V`.
  have hZslab : tsupport Z ⊆ ℓ ⁻¹' Icc (σ / 3) (2 * σ / 3) :=
    closure_minimal (fun z hz ↦ Ioo_subset_Icc_self (by_contra fun h ↦ hz (hZout z h)))
      (isClosed_Icc.preimage ℓ.continuous)
  have hZUV : tsupport Z ⊆ U ∩ V := fun z hz ↦ by
    obtain ⟨hzU, h⟩ := hZU hz
    refine ⟨hzU, h.resolve_left ?_⟩
    simp only [mem_union, mem_ofPred_eq, not_or]
    constructor <;> linarith [(hZslab hz).1, (hZslab hz).2]
  have hUt : U' ⊆ φ.target := fun z hz ↦ hUφ hz.1
  have hZt : tsupport Z ⊆ φ.target := fun z hz ↦ hUφ (hZUV hz).1
  -- The family `Z` transplanted through `φ`.
  obtain ⟨W, hW, hWφ, hW0⟩ :=
    φ.exists_contMDiff_mfderiv_apply_apply_eq hmn (hZ.of_le (by simp)) hZc hZt
  refine ⟨W, hW, ⟨φ.symm '' tsupport Z, image_mono hZUV,
    hZc.isCompact.image_of_continuousOn (φ.symm.contMDiffOn.continuousOn.mono hZt), hW0⟩, δ, hδ,
    fun w z hw hz ↦ ?_⟩
  -- On the source of `φ`, the field `v + W · w` is carried to `x ↦ u + Z x w`, whose trajectory of
  -- `z` stays in `U'` up to time `σ`.
  obtain ⟨hE_dom, hE_traj, hE_eq⟩ := hflowE w z hw hz
  have hzt : z ∈ φ.target :=
    hUt (flowOf_zero (I := 𝓘(ℝ, E)) _ z ▸ hE_traj 0 ⟨le_rfl, hσ.le⟩)
  have hF : CMDiff 1 (fun x : E ↦ (⟨x, u + Z x w⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.2
      ((contDiff_const.add (hZ.clm_apply contDiff_const)).of_le (by simp))
  have hn : n ≠ 0 := ne_bot_of_le_ne_bot (by simp) hmn
  obtain ⟨hdom, heq⟩ := φ.flowOf_eq_symm_flowOf hn (X := fun x ↦ v x + W x w)
    (hv.add_section ((hW w).of_le (by exact_mod_cast hm))) hF (fun x hx ↦ by
      rw [map_add, hφv x hx, hWφ x hx w]
      -- The tangent spaces of `E` are definitionally `E`, so the sums agree by `rfl`.
      rfl) (φ.map_target hzt) (by rw [φ.right_inv hzt]; exact hE_dom)
    fun s hs ↦ by
      rw [φ.right_inv hzt]
      exact hUt (hE_traj s (by rwa [uIcc_of_le hσ.le] at hs))
  exact ⟨hdom, by rwa [φ.right_inv hzt, hE_eq] at heq⟩

variable [I.Boundaryless] [IsManifold I ∞ M]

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
carrying `v` to a constant field `u`, a functional `ℓ` with `ℓ u = 1`, and a family
`W x : E →L[ℝ] T_x M` of smooth vector fields `x ↦ W x w`, vanishing outside a compact subset of
`N`, such that for all small `w` and `z` the time-`T₀` map of `v + W · w` at `φ⁻¹ z` is the
time-`T₀` map of `v` at the point `φ⁻¹ (z + (w - ℓ w • u))`, translated in the direction
`w - ℓ w • u` transverse to the field. -/
theorem exists_linearMap_flowOf_add_eq_flowOf_add_sub {v : (x : M) → TangentSpace I x} {p : M}
    {T₀ : ℝ} (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p)
    {N : Set M} (hN : N ∈ 𝓝 p) :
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
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  -- In a chart `φ` centred at `p`, `v` is the constant field `u` and the trajectory of `p` runs
  -- along the axis segment `[0, σ] • u` up to time `σ`.
  obtain ⟨φ, u, ℓ, r, σ, hpφ, hφp, hℓ, hφv, hrO, hσ, hσT, hball, hv_axis, -⟩ :=
    exists_partialDiffeomorph_axis hv
      (hv1.contMDiffAt.apply_ne_zero_of_forall_flowOf_ne hT₀ hmin) hT₀ hN
  -- The shift family `W` is supported in the ball, away from the rest of the trajectory, which
  -- does not meet the open axis segment `(0, σ) • u` since `p` does not return before time `T₀`.
  obtain ⟨V, hV, hσV, hVR⟩ := exists_isOpen_forall_flowOf_ne_symm hv1 hP hmin φ hσ.le
    (fun τ hτ ↦ (hrO (hball τ (Ioo_subset_Icc_self hτ))).1)
    fun τ hτ ↦ (hv_axis τ (Ioo_subset_Icc_self hτ)).2
  obtain ⟨W, hW, ⟨K, hKUV, hK, hWK⟩, δ₁, hδ₁, hshift⟩ :=
    exists_linearMap_flowOf_add_symm_eq_symm_add (m := ⊤) (by simp) (by simp) hv1 φ
      hφv hℓ hσ isOpen_ball (fun z hz ↦ (hrO hz).1) hball hV hσV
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
  obtain ⟨hw_dom', hw_eq', -⟩ := mfderiv_flowOf_add_eq_of_eqOn hv1 (w := fun x ↦ v x + W x w)
    (hv1.add_section ((hW w).of_le (by simp))) hK.isClosed.isOpen_compl
    (fun x hx ↦ by dsimp only; rw [hWK x hx, zero_apply, add_zero]) hw_dom hw_eq hy_dom hy_K
  rw [add_sub_cancel] at hv_dom' hv_eq' hw_dom' hw_eq'
  exact ⟨hw_dom', hv_dom',
    hw_eq'.trans ((congrArg (flowOf v (T₀ - σ)) hv_eq).symm.trans hv_eq')⟩

/-- **Flow-box translations move the time-`T₀` image transversally.** Let `v` be a smooth vector
field on a smooth manifold with finite-dimensional boundaryless model `E`, and let the trajectory of
`p` be defined up to time `T₀ > 0` and not return to `p` in `(0, T₀)`, as for a closed orbit of
least period `T₀`. For every neighbourhood `N` of `p` there is a linear family `W` of smooth vector
fields, vanishing outside a compact subset of `N`, such that for all small `w` the trajectory of
`p` under the perturbed field `v + W · w` is defined up to time `T₀`, and the derivative `D` at
`w = 0` of its time-`T₀` image `w ↦ Φ^{v + W · w}_{T₀}(p)` has range transverse to the field:
`range D + ℝ ∙ v (Φ^v_{T₀}(p))` is the whole tangent space at `Φ^v_{T₀}(p)`. For a closed orbit,
`Φ^v_{T₀}(p) = p`, this is `range D + ℝ ∙ v p = T_p M`. -/
theorem exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top {v : (x : M) → TangentSpace I x}
    {p : M} {T₀ : ℝ} (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p)
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : (x : M) → E →L[ℝ] TangentSpace I x,
      (∀ w : E, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      (∀ᶠ w in 𝓝 (0 : E), (T₀, p) ∈ flowDomain (fun x ↦ v x + W x w)) ∧
      ∃ D : E →L[ℝ] TangentSpace I (flowOf v T₀ p),
        HasMFDerivAt 𝓘(ℝ, E) I (fun w ↦ flowOf (fun x ↦ v x + W x w) T₀ p) 0 D ∧
        LinearMap.range (D : E →ₗ[ℝ] TangentSpace I (flowOf v T₀ p)) ⊔
          (ℝ ∙ v (flowOf v T₀ p)) = ⊤ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  have hn : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨φ, u, ℓ, W, hpφ, hφp, -, hφv, hW, hK, δ, hδ, hmain⟩ :=
    exists_linearMap_flowOf_add_eq_flowOf_add_sub hv hT₀ hP hmin hN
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
    exact (mdifferentiableAt_flowOf_apply hv1 hP0).hasMFDerivAt
  set A := mfderiv I I (flowOf v T₀) (φ.symm 0)
  set B := mfderiv 𝓘(ℝ, E) I φ.symm 0
  refine ⟨W, hW, hK, hev.mono fun w hw ↦ hw.1, A.comp (B.comp P),
    (hB.comp 0 (hA.comp 0 P.hasFDerivAt.hasMFDerivAt)).congr_of_eventuallyEq
      (hev.mono fun w hw ↦ hw.2), ?_⟩
  -- `A ∘ B` is onto and carries `u` to `v (Φ^v_{T₀} p)`.
  have hAB : Function.Surjective (A.comp B) :=
    (bijective_mfderiv_flowOf hv1 hP0).2.comp (φ.symm.isInvertible_mfderiv hn h0).bijective.2
  have hu : A (B u) = v (flowOf v T₀ p) := by
    rw [φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn (Y := fun _ ↦ u) hφv h0]
    exact (mfderiv_flowOf_apply_self hv1 hP0).trans (congrArg (fun q ↦ v (flowOf v T₀ q)) hp0)
  rw [← hu]
  -- `A ∘ B` read as a map out of `E`, the type of the tangent space of `E` at `0`.
  exact ContinuousLinearMap.range_comp_sub_smulRight_sup_span_eq_top
    (A.comp B : E →L[ℝ] TangentSpace I (flowOf v T₀ p)) hAB ℓ u

end TauCeti
