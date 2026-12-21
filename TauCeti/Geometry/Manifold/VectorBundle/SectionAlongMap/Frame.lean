/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Normed.Operator.ApproximateInverse
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Smoothing frames of a vector bundle along a map

Let `E` be a `C^n` vector bundle with model fibre `F` over a manifold `B`, let `f : Y → B` be a
`C^n` map from a σ-compact Hausdorff manifold with a finite-dimensional model, and let `G` be a
finite-dimensional real normed space. A *frame of `E` along `f`* is a family of linear
isomorphisms `φ y : G ≃ E (f y)`; it is continuous, or `C^n`, when
`(y, v) ↦ φ y v` is continuous, or `C^n`, into the total space. This file proves that every
continuous frame along `f` is close to a `C^n` frame, and that the `C^n` frame can be taken equal
to the given one near a closed set where the given frame is already `C^n`:

* `TauCeti.exists_contMDiff_frame_of_frame`: for every `ε > 0` there is a `C^n` frame `φ` with
  `‖φ₀(y)⁻¹ ∘ φ(y) - 1‖ < ε` at every `y`;
* `TauCeti.exists_contMDiff_frame_eventuallyEq_of_frame`: if moreover `φ₀` is `C^n` over an open
  set `U` containing a closed set `S`, then `φ` can be taken equal to `φ₀` near `S`.

For `ε ≤ 1` the segment from `1` to `φ₀(y)⁻¹ ∘ φ(y)` stays in the ball of radius one about the
identity, where every endomorphism is invertible, so composing it with `φ₀(y)` gives a homotopy of
continuous frames from `φ₀` to `φ`.

Continuous frames along maps arise topologically, for instance from the contractibility of the
domain (`TauCeti.exists_continuous_frame`), while the analysis of operators written in a frame,
such as Cauchy–Riemann operators along maps into an almost complex manifold, needs frames that can
be differentiated.

The proof is the usual partition-of-unity argument. Near a point `y₀`, read `φ₀ y₀` in the
trivialization of `E` at `f y₀` as an isomorphism `C : G ≃ F`; the frame
`y ↦ e.symm (f y) ∘ C` is `C^n` near `y₀` and agrees with `φ₀` at `y₀`. The condition
`‖φ₀(y)⁻¹ ∘ A - 1‖ < ε` on a linear map `A : G → E (f y)` is convex in `A`, so a smooth partition
of unity glues these local frames into a `C^n` family of linear maps satisfying it, and for
`ε ≤ 1` each of these maps is an isomorphism. The relative version interpolates between `φ₀` and
this frame by a cutoff equal to one near `S`, again a convex combination.

## References

* M. W. Hirsch, *Differential topology*, Graduate Texts in Mathematics 33, Springer (1976),
  Chapter 2, Section 2, on the approximation of continuous sections of vector bundles by smooth
  ones.
-/

public section

open Bundle Filter Set Function
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable
  {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y]
  [ChartedSpace HY Y] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ∞} [ContMDiffVectorBundle n F E IB]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {f : Y → B}

omit [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  [FiniteDimensional ℝ G] in
/-- In the trivialization `e` of `E` at a point `x`, the frame `y ↦ e.symm (f y) ∘ C` along `f`
is `C^n` over the preimage of the base set. -/
private theorem contMDiffOn_symmL_comp (hf : ContMDiff IY IB n f) (x : B) (C : G →L[ℝ] F) :
    ContMDiffOn (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      (fun q : Y × G ↦ TotalSpace.mk' F (f q.1) ((trivializationAt F E x).symmL ℝ (f q.1) (C q.2)))
      ((f ⁻¹' (trivializationAt F E x).baseSet) ×ˢ univ) := by
  have hg : ContMDiff (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n (fun q : Y × G ↦ (f q.1, C q.2)) :=
    (hf.comp contMDiff_fst).prodMk (C.contDiff.contMDiff.comp contMDiff_snd)
  refine ((trivializationAt F E x).contMDiffOn_symm.comp hg.contMDiffOn
    fun q (hq : q ∈ (f ⁻¹' (trivializationAt F E x).baseSet) ×ˢ univ) ↦
      (trivializationAt F E x).mem_target.2 hq.1).congr fun q hq ↦ ?_
  rw [Function.comp_apply, (trivializationAt F E x).symmL_apply hq.1]
  exact (trivializationAt F E x).mk_symm hq.1 (C q.2)

omit [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y] in
/-- **The local frames of the proof.** Near every point `y₀`, the frame `φ₀ y₀` read in the
trivialization `e` of `E` at `f y₀` gives the frame `y ↦ e.symm (f y) ∘ C`, `C^n` over the base set
and within `δ` of `φ₀` near `y₀`. -/
private theorem exists_mem_nhds_contMDiffOn_frame (hf : ContMDiff IY IB n f)
    {φ₀ : ∀ y, G ≃L[ℝ] E (f y)}
    (hφ₀ : Continuous fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ₀ q.1 q.2))
    {δ : ℝ} (hδ : 0 < δ) (y₀ : Y) :
    ∃ W ∈ 𝓝 y₀, ∃ A : ∀ y, G →L[ℝ] E (f y),
      ContMDiffOn (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
        (fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (A q.1 q.2)) (W ×ˢ univ) ∧
      ∀ y ∈ W, ‖((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A y - 1‖ < δ := by
  set e := trivializationAt F E (f y₀)
  have hy₀ : f y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f y₀)
  -- The reading of `φ₀ y₀` in `e`.
  let C : G ≃L[ℝ] F := (φ₀ y₀).trans (e.continuousLinearEquivAt ℝ (f y₀) hy₀)
  let A : ∀ y, G →L[ℝ] E (f y) := fun y ↦ (e.symmL ℝ (f y)).comp (C : G →L[ℝ] F)
  -- The reading `R y` of `φ₀ y` in `e`, and its comparison `K y` with the reading at `y₀`.
  let R : Y → G →L[ℝ] F := fun y ↦ (e.continuousLinearMapAt ℝ (f y)).comp (φ₀ y : G →L[ℝ] _)
  let K : Y → G →L[ℝ] G := fun y ↦ (C.symm : F →L[ℝ] G).comp (R y)
  have hR : ContinuousAt R y₀ := by
    refine continuousAt_clm_apply.2 fun v ↦ ?_
    have h := Manifold.continuousAt_sectionCoord ℝ (fun q : Y × G ↦ f q.1)
      (fun q ↦ φ₀ q.1 q.2) (x := f y₀) (t := (y₀, v)) hφ₀.continuousAt hy₀
    simpa [R, Function.comp_def] using h.comp (x := y₀) (Continuous.prodMk_left v).continuousAt
  have hRC : R y₀ = (C : G →L[ℝ] F) := by
    ext v
    simp [R, C, e.continuousLinearMapAt_apply_of_mem ℝ hy₀,
      Trivialization.continuousLinearEquivAt_apply]
  have hK₀ : K y₀ = 1 := by
    ext v
    simp [K, hRC]
  -- `y ↦ (K y)⁻¹` is continuous at `y₀`, where it is `1`.
  have hinv : Tendsto (fun y ↦ Ring.inverse (K y)) (𝓝 y₀) (𝓝 1) := by
    have hKc : ContinuousAt K y₀ := (continuous_const.clm_comp continuous_id).continuousAt.comp hR
    have h := NormedRing.inverse_continuousAt (1 : (G →L[ℝ] G)ˣ)
    rw [Units.val_one, ← hK₀] at h
    have h' := h.tendsto.comp hKc.tendsto
    rwa [hK₀, Ring.inverse_one] at h'
  -- Over the base set, `(K y)⁻¹` is the comparison of the local frame with `φ₀`.
  have hKA {y : Y} (hy : f y ∈ e.baseSet) :
      Ring.inverse (K y) = ((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A y := by
    let u : (G →L[ℝ] G)ˣ :=
      { val := K y
        inv := ((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A y
        val_inv := by
          ext v
          simp [K, R, A, e.continuousLinearMapAt_symmL hy]
        inv_val := by
          ext v
          rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
          dsimp only [K, R, A]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.apply_symm_apply, e.symmL_continuousLinearMapAt hy,
            ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.id_apply] }
    exact Ring.inverse_unit u
  refine ⟨f ⁻¹' e.baseSet ∩ {y | ‖Ring.inverse (K y) - 1‖ < δ},
    inter_mem (hf.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hy₀))
      ((hinv.sub_const 1).norm.eventually (gt_mem_nhds (by simpa using hδ))), A,
    (contMDiffOn_symmL_comp (E := E) hf (f y₀) (C : G →L[ℝ] F)).mono
      (prod_mono inter_subset_left subset_rfl),
    fun y hy ↦ by rw [← hKA hy.1]; exact hy.2⟩

/-- **Smoothing a frame along a map.** Let `E` be a `C^n` vector bundle over `B`, `f : Y → B` a
`C^n` map from a σ-compact Hausdorff manifold with finite-dimensional model, and `G` a
finite-dimensional real normed space. Every frame `φ₀ y : G ≃ E (f y)` along `f` which is
continuous into the total space is within `ε` of a frame `φ` along `f` which is `C^n` into the
total space: `‖φ₀(y)⁻¹ ∘ φ(y) - 1‖ < ε` for every `y`. -/
theorem exists_contMDiff_frame_of_frame (hf : ContMDiff IY IB n f)
    {φ₀ : ∀ y, G ≃L[ℝ] E (f y)}
    (hφ₀ : Continuous fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ₀ q.1 q.2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ∀ y, G ≃L[ℝ] E (f y),
      ContMDiff (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
        (fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) ∧
      ∀ y, ‖((φ y).trans (φ₀ y).symm : G →L[ℝ] G) - 1‖ < ε := by
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  choose W hW A hA hAδ using exists_mem_nhds_contMDiffOn_frame hf hφ₀ hδ
  -- A smooth partition of unity subordinate to the interiors of the neighbourhoods `W y₀`.
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IY isClosed_univ
    (fun y₀ ↦ interior (W y₀)) (fun _ ↦ isOpen_interior)
    fun y _ ↦ mem_iUnion.2 ⟨y, mem_interior_iff_mem_nhds.2 (hW y)⟩
  have hsub {i y : Y} (h : ρ i y ≠ 0) : y ∈ W i :=
    interior_subset (hρ i (subset_closure (mem_support.2 h)))
  -- The glued comparison with `φ₀` is a convex combination, hence within `δ` of the identity.
  let T : Y → G →L[ℝ] G := fun y ↦
    ∑ i ∈ ρ.finsupport y, ρ i y • (((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A i y)
  have hT (y : Y) : ‖T y - 1‖ < δ := by
    have : T y ∈ Metric.ball (1 : G →L[ℝ] G) δ :=
      (convex_ball _ _).sum_mem (fun i _ ↦ ρ.nonneg i y) (ρ.sum_finsupport y (mem_univ y))
        fun i hi ↦ mem_ball_iff_norm.2 (hAδ i y (hsub ((ρ.mem_finsupport y).1 hi)))
    exact mem_ball_iff_norm.1 this
  choose ψ hψ using fun y ↦ ContinuousLinearMap.isInvertible_of_norm_sub_one_lt_one
    ((hT y).trans_le (min_le_right _ _))
  have happly (y : Y) (v : G) : (ψ y).trans (φ₀ y) v = ∑ i ∈ ρ.finsupport y, ρ i y • A i y v := by
    have hψv : ψ y v = T y v := by rw [← hψ y, ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearEquiv.trans_apply, hψv]
    simp [T, map_sum, map_smul]
  refine ⟨fun y ↦ (ψ y).trans (φ₀ y), fun q ↦ ?_, fun y ↦ ?_⟩
  · -- Near `q`, the sum runs over the finitely many indices whose supports meet `q.1`.
    have hev : (fun p : Y × G ↦ TotalSpace.mk' F (f p.1) ((ψ p.1).trans (φ₀ p.1) p.2)) =ᶠ[𝓝 q]
        fun p ↦ TotalSpace.mk' F (f p.1) (∑ i ∈ ρ.fintsupport q.1, ρ i p.1 • A i p.1 p.2) := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (ρ.eventually_finsupport_subset q.1)] with p hp
      rw [happly]
      congr 1
      refine Finset.sum_subset hp fun i _ hi ↦ ?_
      rw [(ρ.mem_finsupport p.1).not, mem_support, not_not] at hi
      rw [hi, zero_smul]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    refine ContMDiffAt.sum_sectionAlong _ _ (hf.comp contMDiff_fst).contMDiffAt fun i hi ↦ ?_
    have hqi : q.1 ∈ interior (W i) := hρ i ((ρ.mem_fintsupport_iff q.1 i).1 hi)
    have hAq : ContMDiffAt (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
        (fun p : Y × G ↦ TotalSpace.mk' F (f p.1) (A i p.1 p.2)) q :=
      (hA i).contMDiffAt (prod_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hqi)
        interior_subset) univ_mem)
    exact ((ρ i).contMDiff.of_le (mod_cast le_top)).contMDiffAt.comp q
      contMDiffAt_fst |>.smul_totalSpace hAq
  · have : ((ψ y).trans (φ₀ y)).trans (φ₀ y).symm = ψ y := by ext v; simp
    rw [this, hψ]
    exact (hT y).trans_le (min_le_left _ _)

omit [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  [FiniteDimensional ℝ G] in
/-- A convex combination of the identity with an endomorphism within `ε` of it is within `ε` of
it. -/
private theorem norm_smul_one_add_smul_sub_one_lt {T : G →L[ℝ] G} {ε : ℝ} (hε : 0 < ε)
    (hT : ‖T - 1‖ < ε) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : ‖c • 1 + (1 - c) • T - 1‖ < ε := by
  have h := convex_ball (1 : G →L[ℝ] G) ε (Metric.mem_ball_self hε) (mem_ball_iff_norm.2 hT)
    hc.1 (sub_nonneg.2 hc.2) (add_sub_cancel c 1)
  exact mem_ball_iff_norm.1 h

/-- **Smoothing a frame along a map, relative to a closed set.** Under the hypotheses of
`TauCeti.exists_contMDiff_frame_of_frame`, suppose moreover that the frame `φ₀` is `C^n` into the
total space over an open set `U` containing a closed set `S`. Then the `C^n` frame `φ` within `ε`
of `φ₀` can be chosen equal to `φ₀` on a neighbourhood of `S`. -/
theorem exists_contMDiff_frame_eventuallyEq_of_frame (hf : ContMDiff IY IB n f)
    {φ₀ : ∀ y, G ≃L[ℝ] E (f y)}
    (hφ₀ : Continuous fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ₀ q.1 q.2))
    {U S : Set Y} (hU : IsOpen U) (hS : IsClosed S) (hSU : S ⊆ U)
    (hφ₀U : ContMDiffOn (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
      (fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ₀ q.1 q.2)) (U ×ˢ univ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ∀ y, G ≃L[ℝ] E (f y),
      ContMDiff (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
        (fun q : Y × G ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) ∧
      (∀ y, ‖((φ y).trans (φ₀ y).symm : G →L[ℝ] G) - 1‖ < ε) ∧
      ∀ᶠ y in 𝓝ˢ S, φ y = φ₀ y := by
  have : LocallyCompactSpace HY := IY.locallyCompactSpace
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace HY Y
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  obtain ⟨φ₁, hφ₁, hφ₁δ⟩ := exists_contMDiff_frame_of_frame hf hφ₀ hδ
  -- A cutoff `χ`, equal to one near `S`, with support in `U`.
  obtain ⟨V, hV, hSV, hVU⟩ := normal_exists_closure_subset hS hU hSU
  obtain ⟨χ, hχS, hχV, hχ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior IY (n := n) hS
    (hSV.trans (hV.subset_interior_iff.2 subset_closure))
  have hχU : tsupport χ ⊆ U :=
    (closure_minimal (fun y hy ↦ by_contra fun h ↦ (mem_support.1 hy) (hχV y h))
      isClosed_closure).trans hVU
  -- The interpolated comparison with `φ₀` is within `δ` of the identity.
  let T : Y → G →L[ℝ] G := fun y ↦
    χ y • 1 + (1 - χ y) • (((φ₁ y).trans (φ₀ y).symm : G ≃L[ℝ] G) : G →L[ℝ] G)
  have hT (y : Y) : ‖T y - 1‖ < δ := norm_smul_one_add_smul_sub_one_lt hδ (hφ₁δ y) (hχ01 y)
  choose ψ hψ using fun y ↦ ContinuousLinearMap.isInvertible_of_norm_sub_one_lt_one
    ((hT y).trans_le (min_le_right _ _))
  have happly (y : Y) (v : G) :
      (ψ y).trans (φ₀ y) v = χ y • φ₀ y v + (1 - χ y) • φ₁ y v := by
    have hψv : ψ y v = T y v := by rw [← hψ y, ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearEquiv.trans_apply, hψv]
    simp [T, map_add, map_smul]
  refine ⟨fun y ↦ (ψ y).trans (φ₀ y), fun q ↦ ?_, fun y ↦ ?_, ?_⟩
  · simp_rw [happly]
    by_cases hq : q.1 ∈ U
    · -- Over `U` both terms are `C^n`.
      have hq' : U ×ˢ (univ : Set G) ∈ 𝓝 q := prod_mem_nhds (hU.mem_nhds hq) univ_mem
      have hχq : ContMDiffAt (IY.prod 𝓘(ℝ, G)) 𝓘(ℝ) n (fun p : Y × G ↦ χ p.1) q :=
        (χ.contMDiff.comp contMDiff_fst).contMDiffAt
      have h1χq : ContMDiffAt (IY.prod 𝓘(ℝ, G)) 𝓘(ℝ) n (fun p : Y × G ↦ 1 - χ p.1) q :=
        contMDiffAt_const.sub hχq
      exact (hχq.smul_totalSpace (hφ₀U.contMDiffAt hq')).add_sectionAlong
        (h1χq.smul_totalSpace (hφ₁ q))
    · -- Off the support of `χ` the frame is `φ₁`.
      refine (hφ₁ q).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds fun h ↦ hq (hχU h))] with p hp
      rw [mem_preimage, mem_compl_iff, notMem_tsupport_iff_eventuallyEq] at hp
      simp [hp.self_of_nhds]
  · have : ((ψ y).trans (φ₀ y)).trans (φ₀ y).symm = ψ y := by ext v; simp
    rw [this, hψ]
    exact (hT y).trans_le (min_le_left _ _)
  · filter_upwards [hχS] with y hy
    ext v
    simp [happly, hy]

end TauCeti
