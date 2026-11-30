/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.AxisChart
public import TauCeti.Geometry.Manifold.Flow.Transverse.Shift
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph

/-!
# Flow-box translations of a closed orbit on a manifold

Let `v` be a smooth vector field on a smooth manifold `M` with finite-dimensional boundaryless
model `E`, with a closed orbit through `p` of least period `T₀ > 0`. This file perturbs `v` near
`p` by a linear family of smooth vector fields `w ↦ W · w`, `w ∈ E`, supported in a compact subset
of any prescribed neighbourhood of `p`, so that the time-`T₀` image of `p` under the perturbed
field `v + W · w` moves in every direction transverse to the orbit as `w` varies:
the derivative `D` in `w` at `w = 0` of `w ↦ Φ^{v + W · w}_{T₀}(p)` satisfies

`range D + ℝ ∙ v p = T_p M`

(`TauCeti.exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top`). This is the transversality
input of the Kupka–Smale argument for closed orbits: since `d/dt Φ_t(p) = v p`, the closed-orbit
equation `Φ^{v + W · w}_t(x) = x` has, at `(w, t, x) = (0, T₀, p)`, a derivative which is onto
`T_p M` already in the directions of `w` and `t`. This is the hypothesis under which parametric
transversality makes the closed orbits near `p` nondegenerate for almost every small `w`. The
flow-box dilations of `TauCeti.Geometry.Manifold.Flow.DilationPerturbation` instead keep the orbit
fixed and rescale its linearized return map, so they do not move the time-`T₀` image of `p`.

**Construction.** In a straightening chart `φ` centred at `p`
(`TauCeti.exists_partialDiffeomorph_axis`) the field is a constant `u`, and up to a time `σ < T₀`
the orbit runs along the axis segment `[0, σ] • u`. The transverse shift family `Z` of
`TauCeti.exists_contDiff_flowOf_add_apply_eq` perturbs `u` in the middle third of the segment, so
that the time-`σ` map of `u + Z · w` carries `0` to `σ • u + P w`, where `P = 1 - ℓ.smulRight u` is
the projection onto the transverse hyperplane `ker ℓ`. Its support is chosen inside an open set
`U` on which `φ⁻¹` avoids the rest of the orbit, after time `σ`, away from the two ends of the
segment, where `Z` vanishes anyway. The family is transplanted to `M` through `φ`, giving
`W x = (dφ_x)⁻¹ ∘ Z (φ x)`. Then for small `w`

`Φ^{v + W · w}_{T₀}(p) = Φ^v_{T₀ - σ}(φ⁻¹(σ • u + P w))`,

since the perturbed trajectory reaches `φ⁻¹(σ • u + P w)` at time `σ` and then follows `v` through
the region where `W` vanishes (`TauCeti.flowOf_eq_of_eqOn`). Its derivative at `w = 0` is
`D = dΦ^v_{T₀ - σ} ∘ dφ⁻¹ ∘ P`, and as `dΦ^v_{T₀ - σ} ∘ dφ⁻¹` is bijective and carries `u` to `v p`,
the range of `D` together with `v p` spans `T_p M`.

## Main results

* `TauCeti.exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top`: a compactly supported linear
  family of smooth perturbations of `v` near `p` whose time-`T₀` images of `p` move in every
  direction transverse to the orbit.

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
  [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] {T₀ : ℝ}

variable {v : (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] in
/-- If `L` is onto, then the range of `L ∘ (1 - ℓ.smulRight u)`, the restriction of `L` to the
hyperplane `ker ℓ` when `ℓ u = 1`, together with `L u` spans the codomain: every `η` is
`(η - ℓ η • u) + ℓ η • u`. -/
private theorem range_comp_sub_smulRight_sup_span_eq_top {F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] {L : E →L[ℝ] F} (hL : Surjective L) (ℓ : StrongDual ℝ E)
    (u : E) :
    LinearMap.range ((L.comp (1 - ℓ.smulRight u) : E →L[ℝ] F) : E →ₗ[ℝ] F) ⊔ (ℝ ∙ L u) = ⊤ := by
  refine eq_top_iff.2 fun ξ _ ↦ ?_
  obtain ⟨η, rfl⟩ := hL ξ
  refine Submodule.mem_sup.2 ⟨_, ⟨η, rfl⟩, ℓ η • L u,
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
  simp [map_sub]

/-- **The transverse shift family in a straightening chart along a closed orbit.** For a closed
orbit of a smooth field `v` through `p` of least period `T₀ > 0` and a neighbourhood `N` of `p`,
there are a chart `φ` centred at `p` carrying `v` to a constant field `u`, a functional `ℓ` with
`ℓ u = 1`, a time `0 < σ < T₀` with `Φ^v_σ(p) = φ⁻¹ (σ • u)`, and a smooth compactly supported
family `Z` of linear maps, supported in the target of `φ`, whose image `K` under `φ⁻¹` lies in `N`
and avoids the orbit at the times in `[σ, T₀]`, such that for small `w` the trajectory of `0` under
`u + Z · w` stays in the target of `φ` up to time `σ`, where it reaches `σ • u + (w - ℓ w • u)`. -/
private theorem exists_shift_flowBox
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {p : M}
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p)
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (u : E) (ℓ : StrongDual ℝ E) (σ : ℝ)
      (Z : E → E →L[ℝ] E),
      p ∈ φ.source ∧ φ p = 0 ∧ (∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) ∧
      0 < σ ∧ σ < T₀ ∧ σ • u ∈ φ.target ∧ flowOf v σ p = φ.symm (σ • u) ∧
      ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧ tsupport Z ⊆ φ.target ∧
      IsCompact (φ.symm '' tsupport Z) ∧ φ.symm '' tsupport Z ⊆ N ∧
      (∀ t ∈ Icc σ T₀, flowOf v t p ∉ φ.symm '' tsupport Z) ∧
      ∃ δ > 0, ∀ w : E, ‖w‖ < δ →
        (σ, 0) ∈ flowDomain (I := 𝓘(ℝ, E)) (fun z ↦ u + Z z w) ∧
        (∀ τ ∈ Icc 0 σ, flowOf (I := 𝓘(ℝ, E)) (fun z ↦ u + Z z w) τ 0 ∈ φ.target) ∧
        flowOf (I := 𝓘(ℝ, E)) (fun z ↦ u + Z z w) σ 0 = σ • u + (w - ℓ w • u) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  obtain ⟨φ, u, ℓ, r, σ, hpφ, hφp, hℓ, hφv, hrO, hσ, hσT, hball, hv_axis, -⟩ :=
    exists_partialDiffeomorph_axis hv hT₀ hmin hN
  have hσσ : σ ∈ Icc 0 σ := ⟨hσ.le, le_rfl⟩
  -- The rest of the orbit, after time `σ`, is compact.
  set R : Set M := (fun t ↦ flowOf v t p) '' Icc σ T₀
  have hR : IsCompact R :=
    isCompact_Icc.image_of_continuousOn ((isMIntegralCurveOn_flowOf hv1 p).continuousOn.mono
      fun t ht ↦ uIcc_subset_setOf_mem_flowDomain hP (Icc_subset_uIcc ⟨hσ.le.trans ht.1, ht.2⟩))
  -- The perturbation lives in `U`: near the two ends of the axis segment, where it will vanish,
  -- or where `φ⁻¹` avoids the rest of the orbit.
  set U : Set E := ball 0 r ∩
    ({z | ℓ z < σ / 4} ∪ {z | 3 * σ / 4 < ℓ z} ∪ (φ.target ∩ φ.symm ⁻¹' Rᶜ))
  have hUo : IsOpen U := isOpen_ball.inter (((isOpen_lt ℓ.continuous continuous_const).union
    (isOpen_lt continuous_const ℓ.continuous)).union
      (φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage φ.symm.open_source
        hR.isClosed.isOpen_compl))
  have hσU (τ : ℝ) (hτ : τ ∈ Icc 0 σ) : τ • u ∈ U := by
    refine ⟨hball τ hτ, ?_⟩
    simp only [mem_union, mem_ofPred_eq, map_smul, hℓ, smul_eq_mul, mul_one, mem_inter_iff,
      mem_preimage, mem_compl_iff]
    by_cases h₁ : τ < σ / 4
    · exact Or.inl (Or.inl h₁)
    by_cases h₂ : 3 * σ / 4 < τ
    · exact Or.inl (Or.inr h₂)
    refine Or.inr ⟨(hrO (hball τ hτ)).1, ?_⟩
    rintro ⟨t, ht, hts⟩
    rw [← (hv_axis τ hτ).2] at hts
    exact flowOf_ne_flowOf_of_lt hv1 hmin (by linarith) (by linarith [ht.1]) ht.2 hts.symm
  obtain ⟨Z, hZ, hZc, hZU, hZout, δ, hδ, hflow⟩ := exists_contDiff_flowOf_add_apply_eq hℓ
    (v := fun _ : E ↦ u) (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) hUo
    (fun _ _ ↦ rfl) hσ hσU
  have hUt : U ⊆ φ.target := fun z hz ↦ (hrO hz.1).1
  -- The support of `Z` lies in the slab `σ / 3 ≤ ℓ z ≤ 2 σ / 3`, where `U` avoids the orbit tail.
  have hZslab : tsupport Z ⊆ ℓ ⁻¹' Icc (σ / 3) (2 * σ / 3) :=
    closure_minimal (fun z hz ↦ Ioo_subset_Icc_self (by_contra fun h ↦ hz (hZout z h)))
      (isClosed_Icc.preimage ℓ.continuous)
  refine ⟨φ, u, ℓ, σ, Z, hpφ, hφp, hφv, hσ, hσT, hUt (hσU σ hσσ), (hv_axis σ hσσ).2, hZ, hZc,
    hZU.trans hUt, hZc.isCompact.image_of_continuousOn
      (φ.symm.contMDiffOn.continuousOn.mono (hZU.trans hUt)), ?_, ?_, δ, hδ, fun w hw ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact interior_subset (hrO (hZU hz).1).2
  · rintro t ht ⟨z, hz, hzt⟩
    obtain ⟨-, ((h | h) | ⟨-, h⟩)⟩ := hZU hz
    · linarith [(hZslab hz).1, show ℓ z < σ / 4 from h]
    · linarith [(hZslab hz).2, show 3 * σ / 4 < ℓ z from h]
    · exact h (hzt ▸ ⟨t, ht, rfl⟩)
  · obtain ⟨hdom, hU', heq⟩ := hflow w 0 hw (by simpa using hδ)
    exact ⟨hdom, fun τ hτ ↦ hUt (hU' τ hτ), by rw [heq, zero_add]⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The rest of the orbit after time `σ`.** If the flow of a `C¹` field `v` is defined at
`(T₀, p)` and `0 ≤ σ ≤ T₀`, then for the times `s` between `0` and `T₀ - σ` the trajectory of
`Φ^v_σ(p)` is defined up to time `s`, where it is `Φ^v_{σ + s}(p)`. -/
private theorem mem_flowDomain_flowOf_and_flowOf_eq_add [IsManifold I 1 M]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {p : M} (hP : (T₀, p) ∈ flowDomain v)
    {σ : ℝ} (hσ : 0 ≤ σ) (hσT : σ ≤ T₀) {s : ℝ} (hs : s ∈ uIcc 0 (T₀ - σ)) :
    (s, flowOf v σ p) ∈ flowDomain v ∧ flowOf v s (flowOf v σ p) = flowOf v (σ + s) p := by
  have hσdom : (σ, p) ∈ flowDomain v :=
    uIcc_subset_setOf_mem_flowDomain hP (Icc_subset_uIcc ⟨hσ, hσT⟩)
  rw [uIcc_of_le (by linarith)] at hs
  have hmem : σ + s ∈ uIcc 0 T₀ := Icc_subset_uIcc ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hd := (mem_flowDomain_flowOf_iff hv hσdom).2 (uIcc_subset_setOf_mem_flowDomain hP hmem)
  exact ⟨hd, (flowOf_add hv hσdom hd).2⟩

omit [IsManifold I ∞ M] in
/-- **The perturbed return through the flow box.** In the setting of `exists_shift_flowBox`, let `W`
be a family of `C¹` fields which `φ` carries to the family `Z` on its source and which vanish
outside `K = φ⁻¹ (tsupport Z)`. Then for all small `w` the perturbed field `v + W · w` carries `p`
at time `T₀` to `Φ^v_{T₀ - σ}(φ⁻¹ (σ • u + (w - ℓ w • u)))`: up to time `σ` the trajectory is read
off in the chart, and afterwards it follows `v` outside `K`. -/
private theorem eventually_flowOf_add_eq [IsManifold I 1 M]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {p : M} (hP : (T₀, p) ∈ flowDomain v)
    {φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞} {u : E}
    {ℓ : StrongDual ℝ E} {σ : ℝ} {Z : E → E →L[ℝ] E} (hpφ : p ∈ φ.source) (hφp : φ p = 0)
    (hφv : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) (hσ : 0 < σ) (hσT : σ < T₀)
    (hσt : σ • u ∈ φ.target) (hσp : flowOf v σ p = φ.symm (σ • u)) (hZ : ContDiff ℝ ∞ Z)
    (hK : IsCompact (φ.symm '' tsupport Z))
    (hKR : ∀ t ∈ Icc σ T₀, flowOf v t p ∉ φ.symm '' tsupport Z) {δ : ℝ} (hδ : 0 < δ)
    (hflow : ∀ w : E, ‖w‖ < δ →
      (σ, 0) ∈ flowDomain (I := 𝓘(ℝ, E)) (fun z ↦ u + Z z w) ∧
      (∀ τ ∈ Icc 0 σ, flowOf (I := 𝓘(ℝ, E)) (fun z ↦ u + Z z w) τ 0 ∈ φ.target) ∧
      flowOf (I := 𝓘(ℝ, E)) (fun z ↦ u + Z z w) σ 0 = σ • u + (w - ℓ w • u))
    {W : (x : M) → E →L[ℝ] TangentSpace I x}
    (hW : ∀ w : E, CMDiff 1 (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M)))
    (hWφ : ∀ x ∈ φ.source, ∀ w : E, mfderiv I 𝓘(ℝ, E) φ x (W x w) = Z (φ x) w)
    (hW0 : ∀ x ∉ φ.symm '' tsupport Z, W x = 0) :
    ∀ᶠ w in 𝓝 (0 : E), (T₀, p) ∈ flowDomain (fun x ↦ v x + W x w) ∧
      flowOf (fun x ↦ v x + W x w) T₀ p = flowOf v (T₀ - σ) (φ.symm (σ • u + (w - ℓ w • u))) := by
  have hn : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  set K := φ.symm '' tsupport Z
  have hX (w : E) : CMDiff 1 (fun x ↦ (⟨x, v x + W x w⟩ : TangentBundle I M)) :=
    hv.add_section (hW w)
  -- Up to time `σ` the perturbed trajectory of `p` is read off in the chart.
  have hfirst (w : E) (hw : ‖w‖ < δ) : (σ, p) ∈ flowDomain (fun x ↦ v x + W x w) ∧
      flowOf (fun x ↦ v x + W x w) σ p = φ.symm (σ • u + (w - ℓ w • u)) := by
    obtain ⟨hdom, ht, heq⟩ := hflow w hw
    have h := φ.flowOf_eq_symm_flowOf hn (X := fun x ↦ v x + W x w) (Y := fun z ↦ u + Z z w)
      (hX w) (contMDiff_vectorSpace_iff_contDiff.2
        (contDiff_const.add ((hZ.clm_apply contDiff_const).of_le (by simp))))
      (fun x hx ↦ by
        -- Both sides are `u + Z (φ x) w`, read in `T_{φ x} E` and in `E`.
        rw [map_add, hφv x hx, hWφ x hx w]
        rfl) hpφ (by rwa [hφp])
      (fun s hs ↦ by rw [hφp]; exact ht s (by rwa [uIcc_of_le hσ.le] at hs))
    rwa [hφp, heq] at h
  -- After time `σ` the trajectory of `v` from `Φ^v_σ(p)` is the rest of the orbit, which avoids
  -- `K`, and so do the trajectories of the nearby points.
  have htail {s : ℝ} (hs : s ∈ uIcc 0 (T₀ - σ)) :=
    mem_flowDomain_flowOf_and_flowOf_eq_add hv hP hσ.le hσT.le hs
  have hev := eventually_mem_flowDomain_and_mapsTo_flowOf hv hK.isClosed.isOpen_compl
    (htail right_mem_uIcc).1 fun s hs ↦ by
      dsimp only
      rw [(htail hs).2]
      rw [uIcc_of_le (by linarith)] at hs
      exact hKR _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hq : Tendsto (fun w : E ↦ φ.symm (σ • u + (w - ℓ w • u))) (𝓝 0) (𝓝 (flowOf v σ p)) := by
    have hc : Continuous (fun w : E ↦ σ • u + (w - ℓ w • u)) := by fun_prop
    rw [hσp]
    exact (φ.symm.mdifferentiableAt hn hσt).continuousAt.tendsto.comp (by simpa using hc.tendsto 0)
  filter_upwards [hq.eventually hev, ball_mem_nhds (0 : E) hδ] with w ⟨hdom, hmaps⟩ hw
  rw [mem_ball_zero_iff] at hw
  obtain ⟨h1dom, h1eq⟩ := hfirst w hw
  obtain ⟨h2dom, h2eq⟩ := flowOf_eq_of_eqOn hv (hX w) hK.isClosed.isOpen_compl
    (fun x hx ↦ by
      -- Both sides are `v x`, read with the additive structures of `T_x M` and of `E`.
      rw [hW0 x hx, zero_apply, add_zero]) hdom hmaps
  obtain ⟨h3dom, h3eq⟩ := flowOf_add (hX w) h1dom (by rwa [h1eq])
  rw [add_sub_cancel] at h3dom h3eq
  exact ⟨h3dom, by rw [← h3eq, h1eq, h2eq]⟩

/-- **Flow-box translations of a closed orbit.** Let `v` be a smooth vector field on a smooth
manifold with finite-dimensional boundaryless model `E`, with a closed orbit through `p` of least
period `T₀ > 0`. For every neighbourhood `N` of `p` there is a linear family `W` of smooth vector
fields, vanishing outside a compact subset of `N`, such that for all small `w` the trajectory of
`p` under the perturbed field `v + W · w` is defined up to time `T₀`, and the derivative `D` at
`w = 0` of its time-`T₀` image `w ↦ Φ^{v + W · w}_{T₀}(p)` has range transverse to the orbit:
`range D + ℝ ∙ v p` is all of `T_p M`. -/
theorem exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {p : M}
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : (x : M) → E →L[ℝ] TangentSpace I x,
      (∀ w : E, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      (∀ᶠ w in 𝓝 (0 : E), (T₀, p) ∈ flowDomain (fun x ↦ v x + W x w)) ∧
      ∃ D : E →L[ℝ] TangentSpace I p,
        HasMFDerivAt 𝓘(ℝ, E) I (fun w ↦ flowOf (fun x ↦ v x + W x w) T₀ p) 0 D ∧
        LinearMap.range (D : E →ₗ[ℝ] TangentSpace I p) ⊔ (ℝ ∙ v p) = ⊤ := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  have hn : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨φ, u, ℓ, σ, Z, hpφ, hφp, hφv, hσ, hσT, hσt, hσp, hZ, hZc, hZt, hK, hKN, hKR, δ, hδ,
    hflow⟩ := exists_shift_flowBox hv hT₀ hP hmin hN
  obtain ⟨W, hW, hWφ, hW0⟩ :=
    φ.exists_contMDiff_mfderiv_apply_apply_eq (m := ∞) (by simp) hZ hZc hZt
  have hmain := eventually_flowOf_add_eq hv1 hP hpφ hφp hφv hσ hσT hσt hσp hZ hK hKR hδ hflow
    (fun w ↦ (hW w).of_le (by simp)) hWφ hW0
  -- The time-`T₀` images are `Φ^v_{T₀ - σ} ∘ φ⁻¹ ∘ f` for the affine map `f w = σ • u + P w`,
  -- with `P` the projection onto `ker ℓ` along `u`.
  set P : E →L[ℝ] E := 1 - ℓ.smulRight u with hPdef
  obtain ⟨f, hf⟩ : ∃ f : E → E, f = fun w ↦ σ • u + P w := ⟨_, rfl⟩
  have hf0 : f 0 = σ • u := by simp [hf]
  have hft : f 0 ∈ φ.target := hf0 ▸ hσt
  have hfp : φ.symm (f 0) = flowOf v σ p := by rw [hf0, hσp]
  obtain ⟨hσdom', hσret⟩ :=
    mem_flowDomain_flowOf_and_flowOf_eq_add hv1 hP hσ.le hσT.le right_mem_uIcc
  have hdom : (T₀ - σ, φ.symm (f 0)) ∈ flowDomain v := hfp ▸ hσdom'
  have hret : flowOf v (T₀ - σ) (φ.symm (f 0)) = p := by
    rw [hfp, hσret, add_sub_cancel, hp]
  have hfd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) f 0 P := by
    subst hf
    exact hasMFDerivAt_iff_hasFDerivAt.2 (P.hasFDerivAt.const_add (σ • u))
  set A := mfderiv I I (flowOf v (T₀ - σ)) (φ.symm (f 0))
  set B := mfderiv 𝓘(ℝ, E) I φ.symm (f 0)
  have hD := (mdifferentiableAt_flowOf_apply hv1 hdom).hasMFDerivAt.comp 0
    ((φ.symm.mdifferentiableAt hn hft).hasMFDerivAt.comp 0 hfd)
  refine ⟨W, hW, ⟨_, hKN, hK, hW0⟩, hmain.mono fun w hw ↦ hw.1, A.comp (B.comp P),
    hD.congr_of_eventuallyEq (hmain.mono fun w hw ↦ ?_), ?_⟩
  · exact hw.2.trans (by simp [hf, hPdef])
  -- `A ∘ B` is onto and carries `u` to `v p`.
  have hAB : Function.Surjective (A.comp B) :=
    (bijective_mfderiv_flowOf hv1 hdom).2.comp (φ.symm.isInvertible_mfderiv hn hft).bijective.2
  have hu : A (B u) = v p := by
    rw [φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn (Y := fun _ ↦ u) hφv hft]
    exact (mfderiv_flowOf_apply_self hv1 hdom).trans (congrArg v hret)
  rw [← hu]
  -- `A ∘ B` read as a map out of `E`, the type of the tangent space of `E` at `f 0`.
  exact range_comp_sub_smulRight_sup_span_eq_top (L := (A.comp B : E →L[ℝ] TangentSpace I p))
    hAB ℓ u

end TauCeti
