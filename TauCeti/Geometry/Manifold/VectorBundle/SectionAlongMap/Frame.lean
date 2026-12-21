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
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.Pullback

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
`y ↦ e.symm (f y) ∘ C` is `C^n` near `y₀` and agrees with `φ₀` at `y₀`. A family of linear maps
`A y : G → E (f y)` is a section over `Y` of the Hom bundle from the trivial bundle with fibre `G`
to the pullback `f *ᵖ E`, and the condition `‖φ₀(y)⁻¹ ∘ A - 1‖ < ε` is convex in `A`, so Mathlib's
`exists_contMDiffSection_forall_mem_convex_of_local` glues these local frames into a `C^n` family
of linear maps satisfying it. For `ε ≤ 1` each of these maps is an isomorphism
(`TauCeti.exists_frame_apply_eq_of_norm_sub_one_lt`). The relative version interpolates between
`φ₀` and this frame by a cutoff equal to one near `S`, again a convex combination.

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

omit [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  [ContMDiffVectorBundle n F E IB] in
/-- In the Hom bundle from the trivial bundle with fibre `G` to the pullback `g *ᵖ E`, a family
`A y : G →L E (g y)` is a section which is `C^n` at `y` exactly when `(y, v) ↦ A y v` is `C^n`
into the total space of `E` at every `(y, v)`. -/
private theorem contMDiffAt_hom_section_iff_frame [∀ b, IsTopologicalAddGroup (E b)]
    [∀ b, ContinuousSMul ℝ (E b)] (g : C(Y, B)) (hg : ContMDiff IY IB n g)
    (A : ∀ y, Trivial Y G y →L[ℝ] ((g : Y → B) *ᵖ E) y) (y : Y) :
    ContMDiffAt IY (IY.prod 𝓘(ℝ, G →L[ℝ] F)) n
        (fun y ↦ TotalSpace.mk' (G →L[ℝ] F) y (A y)) y ↔
      ∀ v : G, ContMDiffAt (IY.prod 𝓘(ℝ, G)) (IB.prod 𝓘(ℝ, F)) n
        (fun q : Y × G ↦ TotalSpace.mk' F (E := E) (g q.1) (A q.1 q.2)) (y, v) := by
  refine (contMDiffAt_hom_bundle_iff A y).trans (forall_congr' fun v ↦ ?_)
  rw [Bundle.Pullback.contMDiffAt_iff g (hg _)]
  -- The total space of the trivial bundle is `Y × G`.
  have hmk : ContMDiff (IY.prod 𝓘(ℝ, G)) (IY.prod 𝓘(ℝ, G)) n
      (fun q : Y × G ↦ (TotalSpace.mk' G q.1 q.2 : TotalSpace G (Trivial Y G))) :=
    fun q ↦ contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_fst, contMDiffAt_snd⟩
  have hprod : ContMDiff (IY.prod 𝓘(ℝ, G)) (IY.prod 𝓘(ℝ, G)) n
      (fun p : TotalSpace G (Trivial Y G) ↦ (p.proj, p.snd)) :=
    fun p ↦ (contMDiffAt_proj _).prodMk (contMDiffAt_totalSpace_iff.1 contMDiffAt_id).2
  exact ⟨fun h ↦ h.2.comp (y, v) (hmk _), fun h ↦ ⟨contMDiffAt_proj _, h.comp ⟨y, v⟩ (hprod _)⟩⟩

omit [FiniteDimensional ℝ G] in
/-- **Frames near a given frame.** Let `φ₀ i : G ≃ V i` be a family of isomorphisms and let `T i`
be endomorphisms of `G` within `min ε 1` of the identity. Then the maps `φ₀ i ∘ T i` are again
isomorphisms, within `ε` of `φ₀`: `‖φ₀(i)⁻¹ ∘ φ(i) - 1‖ < ε`. -/
theorem exists_frame_apply_eq_of_norm_sub_one_lt [CompleteSpace G] {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] [∀ i, TopologicalSpace (V i)]
    {φ₀ : ∀ i, G ≃L[ℝ] V i} {T : ι → G →L[ℝ] G} {ε : ℝ} (hT : ∀ i, ‖T i - 1‖ < min ε 1) :
    ∃ φ : ∀ i, G ≃L[ℝ] V i, (∀ i v, φ i v = φ₀ i (T i v)) ∧
      ∀ i, ‖((φ i).trans (φ₀ i).symm : G →L[ℝ] G) - 1‖ < ε := by
  have hsymm (i : ι) : ((φ₀ i).symm : V i →L[ℝ] G) ∘L ((φ₀ i : G →L[ℝ] V i) ∘L T i) = T i := by
    ext v
    simp
  choose φ hφ using fun i ↦ ContinuousLinearMap.isInvertible_of_norm_symm_comp_sub_id_lt_one
    (A := φ₀ i) (by rw [hsymm]; exact (hT i).trans_le (min_le_right _ _))
  refine ⟨φ, fun i v ↦ by rw [← ContinuousLinearEquiv.coe_coe, hφ i]; rfl, fun i ↦ ?_⟩
  have h : ((φ i).trans (φ₀ i).symm : G →L[ℝ] G) = T i := by
    rw [← hsymm i, ← hφ i]
    rfl
  rw [h]
  exact (hT i).trans_le (min_le_left _ _)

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
  -- The fibres of `E` are topological vector spaces, as the Hom bundle construction requires.
  have (b : B) : IsTopologicalAddGroup (E b) :=
    let e := (trivializationAt F E b).continuousLinearEquivAt ℝ b
      (FiberBundle.mem_baseSet_trivializationAt' b)
    e.toHomeomorph.isInducing.isTopologicalAddGroup e
  have (b : B) : ContinuousSMul ℝ (E b) :=
    let e := (trivializationAt F E b).continuousLinearEquivAt ℝ b
      (FiberBundle.mem_baseSet_trivializationAt' b)
    e.toHomeomorph.isInducing.continuousSMul continuous_id fun {c x} ↦ e.map_smul c x
  let g : C(Y, B) := ⟨f, hf.continuous⟩
  have := Bundle.Pullback.contMDiffVectorBundle (F := F) (E := E) (n := n) (f := g) hf
  -- A frame is a section of the Hom bundle from the trivial bundle with fibre `G` to `f *ᵖ E`, and
  -- `‖φ₀(y)⁻¹ ∘ A - 1‖ < δ` is a convex condition on its value `A` at `y`.
  set δ := min ε 1
  have hconv (y : Y) :
      Convex ℝ {A : G →L[ℝ] E (f y) | ‖((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A - 1‖ < δ} := by
    intro A hA A' hA' a b ha hb hab
    have h := convex_ball (1 : G →L[ℝ] G) δ (mem_ball_iff_norm.2 hA) (mem_ball_iff_norm.2 hA')
      ha hb hab
    rw [mem_ofPred_eq, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_smul]
    exact mem_ball_iff_norm.1 h
  have hloc (y₀ : Y) : ∃ U ∈ 𝓝 y₀, ∃ A : ∀ y, Trivial Y G y →L[ℝ] ((g : Y → B) *ᵖ E) y,
      ContMDiffOn IY (IY.prod 𝓘(ℝ, G →L[ℝ] F)) n (fun y ↦ TotalSpace.mk' (G →L[ℝ] F) y (A y)) U ∧
      ∀ y ∈ U, ‖((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A y - 1‖ < δ := by
    obtain ⟨W, hW, A, hA, hAδ⟩ := exists_mem_nhds_contMDiffOn_frame hf hφ₀ (lt_min hε one_pos) y₀
    refine ⟨interior W, interior_mem_nhds.2 hW, A, fun y hy ↦ ?_,
      fun y hy ↦ hAδ y (interior_subset hy)⟩
    refine ((contMDiffAt_hom_section_iff_frame g hf A y).2 fun v ↦
      hA.contMDiffAt ?_).contMDiffWithinAt
    exact prod_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset) univ_mem
  obtain ⟨A, hA⟩ := exists_contMDiffSection_forall_mem_convex_of_local IY
    (fun y ↦ Trivial Y G y →L[ℝ] ((g : Y → B) *ᵖ E) y) _ hconv hloc
  obtain ⟨φ, hφ, hφε⟩ := exists_frame_apply_eq_of_norm_sub_one_lt (φ₀ := φ₀)
    (T := fun y ↦ ((φ₀ y).symm : E (f y) →L[ℝ] G) ∘L A y) hA
  refine ⟨φ, fun q ↦ ?_, hφε⟩
  have h := (contMDiffAt_hom_section_iff_frame g hf A q.1).1 (A.contMDiff q.1) q.2
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ congrArg (TotalSpace.mk' F (f p.1))
    ((hφ p.1 p.2).trans ((φ₀ p.1).apply_symm_apply (A p.1 p.2))))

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
  obtain ⟨φ, hφ, hφε⟩ := exists_frame_apply_eq_of_norm_sub_one_lt (φ₀ := φ₀) fun y ↦
    norm_smul_one_add_smul_sub_one_lt hδ (hφ₁δ y) (hχ01 y)
  have happly (y : Y) (v : G) : φ y v = χ y • φ₀ y v + (1 - χ y) • φ₁ y v := by
    simp [hφ, map_add, map_smul]
  refine ⟨φ, fun q ↦ ?_, hφε, ?_⟩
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
  · filter_upwards [hχS] with y hy
    ext v
    simp [happly, hy]

end TauCeti
