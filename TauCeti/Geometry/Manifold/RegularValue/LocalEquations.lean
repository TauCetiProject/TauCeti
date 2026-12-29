/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LinearSlice
public import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Submanifolds defined by local regular equations

The equations cutting out a subset can depend on the neighbourhood. In particular, equations
for a projective variety take different forms in different affine charts. We use the submersion
normal form of `ContMDiffOn.exists_domChart_mem_maximalAtlas_of_surjective_mfderiv` and
`TauCeti.linearSliceChartedSpace` to give the subset an embedded manifold structure without
choosing global defining functions. Cut down to a product of balls, the inverse of such a slice
chart is a chart in which the equations are the second coordinate
(`ContMDiffOn.exists_openPartialHomeomorph_symm_snd_eq_of_isRegularPoint`).

For equations on a product of a parameter manifold and a space of unknowns, surjectivity of
the differential in the unknowns makes the projection to parameters a submersion. This gives
local families of solutions through every solution, even when some parameters have empty
fibres.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 5.12 and Corollary 5.14
  (level sets and the regular value theorem).
-/

public section

open Function Set Module Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 E H M F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {r : ℕ∞ω} [IsManifold I r M]

/-- A local system of regular equations admits a slice chart of the expected dimension.
The chart is defined inside the given open set, with the equations as its second component.
Its target model is linearly homeomorphic to the ambient model. -/
theorem _root_.ContMDiffOn.exists_sliceChart_of_isRegularPoint {g : M → F} {U : Set M} {x : M}
    (hg : ContMDiffOn I 𝓘(𝕜, F) r g U) (hU : IsOpen U) (hx : x ∈ U) (hr : 1 ≤ r)
    (hreg : IsRegularPoint I 𝓘(𝕜, F) g x) :
    ∃ e : OpenPartialHomeomorph M ((Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) × F),
      x ∈ e.source ∧ e.source ⊆ U ∧
      ContMDiffOn I 𝓘(𝕜, (Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) × F) r e e.source ∧
      ContMDiffOn 𝓘(𝕜, (Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) × F) I r e.symm e.target ∧
      (∀ y ∈ e.source, (e y).2 = g y) ∧
      Nonempty (((Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) × F) ≃L[𝕜] E) := by
  have : FiniteDimensional 𝕜 F := Module.Finite.of_surjective
    (mfderiv I 𝓘(𝕜, F) g x).toLinearMap (isRegularPoint_iff.mp hreg)
  obtain ⟨φ, L, hxφ, hφ, -, hEq⟩ :=
    hg.exists_domChart_mem_maximalAtlas_of_surjective_mfderiv hU hx hr
      (isRegularPoint_iff.mp hreg)
  let A := L.trans (ContinuousLinearEquiv.prodComm 𝕜 _ _)
  let ψ := φ.extendTrans I A.toHomeomorph
  have hs := φ.contMDiffOn_extendTrans hφ (Ψ := A.toHomeomorph) A.contDiff.contDiffOn
  have ht := φ.contMDiffOn_extendTrans_symm hφ (Ψ := A.toHomeomorph) A.symm.contDiff.contDiffOn
  have hsource : (ψ.restrOpen U hU).source = φ.source ∩ U := by
    rw [OpenPartialHomeomorph.restrOpen_source, φ.extendTrans_source]
  -- Restriction intersects the target with the inverse chart's preimage of U.
  refine ⟨ψ.restrOpen U hU, ?_, ?_, hs.mono ?_, ht.mono inter_subset_left,
    fun y hy ↦ ?_, ⟨A.symm⟩⟩
  · rw [hsource]
    exact ⟨hxφ, hx⟩
  · rw [hsource]
    exact inter_subset_right
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_left
  rw [hsource] at hy
  have hyφ : y ∈ φ.source := hy.1
  have hy' : y ∈ (φ.extend I).source := by rwa [φ.extend_source]
  -- The preferred chart on the vector-space target is the identity.
  simpa [ψ, A, extChartAt_model_space_eq_id, φ.left_inv hyφ] using
    (hEq ((φ.extend I).map_source hy')).symm

/-- **A regular equation is the normal coordinate of a chart on a product of balls.** If `g` is
`C^r`, `r ≥ 1`, on an open set `U` containing a regular point `x`, there is a chart `e` onto a
neighbourhood of `x` in `U`, defined on a product of balls `B(p₀, ρ) × B(g x, ρ)`, whose second
coordinate is `g`: `(e.symm y).2 = g y`. Both `e` and `e.symm` are `C^r` on their domains. It is
the inverse of the slice chart of `ContMDiffOn.exists_sliceChart_of_isRegularPoint`, cut down to a
ball about the image of `x`. -/
theorem _root_.ContMDiffOn.exists_openPartialHomeomorph_symm_snd_eq_of_isRegularPoint {g : M → F}
    {U : Set M} {x : M} (hg : ContMDiffOn I 𝓘(𝕜, F) r g U) (hU : IsOpen U) (hx : x ∈ U)
    (hr : 1 ≤ r) (hreg : IsRegularPoint I 𝓘(𝕜, F) g x) :
    ∃ (e : OpenPartialHomeomorph ((Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) × F) M)
      (p₀ : Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) (ρ : ℝ), 0 < ρ ∧
      e.source = Metric.ball p₀ ρ ×ˢ Metric.ball (g x) ρ ∧ x ∈ e.target ∧ e.target ⊆ U ∧
      ContMDiffOn 𝓘(𝕜, (Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) × F) I r e e.source ∧
      ContMDiffOn I 𝓘(𝕜, (Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) × F) r e.symm e.target ∧
      ∀ y ∈ e.target, (e.symm y).2 = g y := by
  obtain ⟨k, hx, hkU, hks, hkt, hk, -⟩ := hg.exists_sliceChart_of_isRegularPoint hU hx hr hreg
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 k.open_target _ (k.map_source hx)
  set e := k.symm.restrOpen (Metric.ball (k x) ρ) Metric.isOpen_ball
  have hsrc : e.source = Metric.ball (k x) ρ := by
    rw [OpenPartialHomeomorph.restrOpen_source, k.symm_source, inter_eq_right.2 hball]
  have htgt : e.target ⊆ k.source := by
    rintro y hy
    rw [← e.image_source_eq_target, hsrc] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact k.map_target (hball hq)
  refine ⟨e, (k x).1, ρ, hρ, ?_, ?_, fun y hy ↦ hkU (htgt hy),
    hkt.mono (hsrc ▸ hball), hks.mono htgt, fun y hy ↦ ?_⟩
  · rw [hsrc, ball_prod_same, ← hk x hx]
  · rw [← e.image_source_eq_target, hsrc]
    exact ⟨k x, Metric.mem_ball_self hρ, by simp [e, k.left_inv hx]⟩
  · rw [← e.image_source_eq_target, hsrc] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    have h := hk _ (k.map_target (hball hq))
    rw [k.right_inv (hball hq)] at h
    rw [e.left_inv (hsrc ▸ hq)]
    simpa only [e, OpenPartialHomeomorph.coe_restrOpen] using h

/-- A subset locally cut out by regular equations with values in a fixed vector space is an
embedded submanifold of the corresponding codimension, with the subspace topology. -/
theorem exists_isSmoothEmbedding_of_local_regular_equations {s : Set M} (hr : 1 ≤ r)
    (h : ∀ x ∈ s, ∃ (U : Set M) (g : M → F), IsOpen U ∧ x ∈ U ∧
      ContMDiffOn I 𝓘(𝕜, F) r g U ∧ IsRegularPoint I 𝓘(𝕜, F) g x ∧
      ∀ y ∈ U, y ∈ s ↔ g y = 0) :
    ∃ C : ChartedSpace (Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) s, letI := C
      IsManifold 𝓘(𝕜, Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) r s ∧
      IsSmoothEmbedding 𝓘(𝕜, Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) I r
        (Subtype.val : s → M) := by
  let K := Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜
  have charts (x : s) : ∃ e : OpenPartialHomeomorph M (K × F),
      x.val ∈ e.source ∧ IsSliceChart e (univ ×ˢ ({0} : Set F)) s ∧
      ContMDiffOn I 𝓘(𝕜, K × F) r e e.source ∧ ContMDiffOn 𝓘(𝕜, K × F) I r e.symm e.target ∧
      Nonempty ((K × F) ≃L[𝕜] E) := by
    obtain ⟨U, g, hU, hx, hg, hreg, heq⟩ := h x x.property
    obtain ⟨e, he, hsub, hs, hi, hval, hdim⟩ :=
      hg.exists_sliceChart_of_isRegularPoint hU hx hr hreg
    refine ⟨e, he, isSliceChart_iff.mpr fun y hy ↦ ?_, hs, hi, hdim⟩
    simp [heq y (hsub hy), hval y hy]
  choose e hcover he hs hi hdim using charts
  exact ⟨linearSliceChartedSpace e he hcover, isManifold_linearSliceChartedSpace e he
    (fun x _ hy ↦ (hs x).contMDiffAt ((e x).open_source.mem_nhds hy))
    (fun x _ hy ↦ (hi x).contMDiffAt ((e x).open_target.mem_nhds hy)) hcover,
    isSmoothEmbedding_subtypeVal_linearSliceChartedSpace e he
      (fun x ↦ Classical.choice (hdim x)) hs hi hcover⟩

variable {P G B : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P]
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 P G} [J.Boundaryless]
  [TopologicalSpace B] [ChartedSpace G B] [IsManifold J r B]

/-- **Families cut out by fibrewise regular equations.** Let a subset of `B × M` be given
locally by equations whose differential in the `M` variable is onto at each solution.
It has an embedded manifold structure of codimension `dim F` for which the parameter
projection is a submersion. The equations need only describe the set locally, and may
vary from point to point. -/
theorem exists_isSubmersion_fst_of_local_regular_equations {s : Set (B × M)} (hr : 1 ≤ r)
    (h : ∀ x ∈ s, ∃ (U : Set (B × M)) (g : B → M → F), IsOpen U ∧ x ∈ U ∧
      ContMDiffOn (J.prod I) 𝓘(𝕜, F) r (uncurry g) U ∧ IsRegularPoint I 𝓘(𝕜, F) (g x.1) x.2 ∧
      ∀ y ∈ U, y ∈ s ↔ g y.1 y.2 = 0) :
    ∃ C : ChartedSpace (Fin (finrank 𝕜 (P × E) - finrank 𝕜 F) → 𝕜) s, letI := C
      IsManifold 𝓘(𝕜, Fin (finrank 𝕜 (P × E) - finrank 𝕜 F) → 𝕜) r s ∧
      IsSmoothEmbedding 𝓘(𝕜, Fin (finrank 𝕜 (P × E) - finrank 𝕜 F) → 𝕜) (J.prod I) r
        (Subtype.val : s → B × M) ∧
      IsSubmersion 𝓘(𝕜, Fin (finrank 𝕜 (P × E) - finrank 𝕜 F) → 𝕜) J r
        (fun x : s ↦ x.val.1) := by
  have hr0 := ne_of_gt (zero_lt_one.trans_le hr)
  have total {x : B × M} {g : B → M → F}
      (hd : MDifferentiableAt (J.prod I) 𝓘(𝕜, F) (uncurry g) x)
      (hv : IsRegularPoint I 𝓘(𝕜, F) (g x.1) x.2) :
      IsRegularPoint (J.prod I) 𝓘(𝕜, F) (uncurry g) x := by
    exact IsRegularPoint.of_comp (f := uncurry g) (g := fun y ↦ (x.1, y)) (p := x.2) hv hd
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  obtain ⟨C, hM, he⟩ := exists_isSmoothEmbedding_of_local_regular_equations
    (s := s) (I := J.prod I) (F := F) hr fun x hx ↦ by
      obtain ⟨U, g, hU, hxU, hg, hv, heq⟩ := h x hx
      exact ⟨U, uncurry g, hU, hxU, hg,
        total ((hg.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt hr0) hv, heq⟩
  refine ⟨C, hM, he, (he.contMDiff.fst.isSubmersionOfComplement_of_surjective_mfderiv
    hr ?_).isSubmersion⟩
  intro x u
  obtain ⟨U, g, hU, hxU, hg, hv, heq⟩ := h x x.property
  have hd := (hg.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt hr0
  have hreg := total hd hv
  have hz : ∀ᶠ y : s in 𝓝 x, uncurry g y.val = 0 := by
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hxU)] with y hy
    exact (heq y hy).mp y.property
  have ht := hreg.range_mfderiv_eq_ker_mfderiv hz
    ((he.isImmersion.isImmersionAt x).mfderiv_injective hr0)
    (by rw [finrank_fin_fun, Nat.sub_add_cancel hreg.finrank_le])
  -- Correct the lift (u, 0) by a vertical vector to land in the kernel.
  let D := mfderiv (J.prod I) 𝓘(𝕜, F) (uncurry g) x.val
  obtain ⟨v, hv'⟩ := isRegularPoint_iff.mp hv (D (u, 0))
  have hk : (u, 0) - (0, v) ∈ D.ker :=
    LinearMap.mem_ker.mpr ((map_sub D (u, 0) (0, v)).trans (sub_eq_zero.mpr
      (hv'.symm.trans (hd.mfderiv_uncurry_apply_zero_mk v).symm)))
  obtain ⟨w, hw⟩ := ht.ge hk
  refine ⟨w, ?_⟩
  rw [(he.contMDiff x).mdifferentiableAt hr0 |>.mfderiv_fst_apply]
  -- The product tangent space is definitionally the product of the two model spaces.
  exact (congrArg (fun t : P × E ↦ t.1) hw).trans
    ((Prod.fst_sub _ _).trans (sub_zero u))

end TauCeti
