/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Holder.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.ExtChartAt.CompactSpace
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder functions for the Riemannian distance are the `C^{0,α}` maps of a compact chart atlas

Let `M` be a `C¹` manifold, possibly with boundary or corners, with a continuous Riemannian metric
whose distance is the metric of `M`, and let `A` be a compact chart atlas of `M`. A map `M → F` is
`α`-Hölder for the Riemannian distance exactly when it is `α`-Hölder in the coordinates of every
piece of `A` (`TauCeti.CompactChartAtlas.forall_memChartHolder_iff_memHolder`), and the Hölder space
of the metric space `M` is the atlas Hölder space `C^{0,α}(M, F)`, with equivalent norms
(`TauCeti.CompactChartAtlas.CkHolderSpace.holderSpaceEquiv`).

Both directions compare the Riemannian distance with the norm distance of the model space.

* On a compact subset of an extended chart target the inverse chart is Lipschitz for the Riemannian
  distance (`TauCeti.Manifold.locallyLipschitzOn_extChartAt_symm`), so a Hölder bound for the
  Riemannian distance gives one on each piece.
* The charts are locally Lipschitz for the Riemannian distance
  (`TauCeti.Manifold.locallyLipschitzOn_extChartAt`), and the relative interiors of the finitely
  many pieces cover `M`. So every point has a ball whose points have coordinates in one piece, at
  distance at most a constant times the Riemannian one, and Hölder bounds on the pieces give
  Hölder bounds for the Riemannian distance on these balls. As `M` is compact
  (`TauCeti.CompactChartAtlas.compactSpace`), these local bounds combine into a global one
  (`IsCompact.exists_holderOnWith_of_forall_holderOnWith_ball_inter`).

## Main definitions

* `TauCeti.CompactChartAtlas.CkHolderSpace.ofHolderSpaceL`: the continuous linear inclusion
  `HolderSpace α M F → A.CkHolderSpace 0 α F`, with `coe_ofHolderSpaceL`,
  `ofHolderSpaceL_injective` and the operator-norm bound `opNorm_ofHolderSpaceL_le`.
* `TauCeti.CompactChartAtlas.CkHolderSpace.toHolderSpaceL`: the continuous linear inclusion
  `A.CkHolderSpace 0 α F → HolderSpace α M F`.
* `TauCeti.CompactChartAtlas.CkHolderSpace.holderSpaceEquiv`: the two inclusions form a continuous
  linear equivalence.

## Main results

* `TauCeti.CompactChartAtlas.lipschitzOnWith_chartSymmLipschitzConst`: the inverse chart of the
  atlas is Lipschitz on each piece with constant `chartSymmLipschitzConst`.
* `TauCeti.CompactChartAtlas.forall_memChartHolder_iff_memHolder`: a `C⁰` map is `α`-Hölder on the
  pieces of the atlas exactly when it is `α`-Hölder for the Riemannian distance.
-/

public section

open Bundle Manifold Set
open scoped Manifold NNReal Topology

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

namespace CompactChartAtlas

section Lipschitz

variable {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  (A : CompactChartAtlas I M)

private theorem exists_lipschitzOnWith_piece (i : A.ι) :
    ∃ C : ℝ≥0, LipschitzOnWith C (extChartAt I (A.center i)).symm
      (Subtype.val '' (A.piece i : Set (extChartAt I (A.center i)).target)) :=
  ((Manifold.locallyLipschitzOn_extChartAt_symm (A.center i)).mono
    (image_subset_iff.mpr fun z _ ↦ z.property)).exists_lipschitzOnWith_of_compact
      ((A.piece i).isCompact.image continuous_subtypeVal)

/-- A Lipschitz constant of the inverse chart of the atlas `A` on its `i`th piece. -/
def chartSymmLipschitzConst (i : A.ι) : ℝ≥0 :=
  (A.exists_lipschitzOnWith_piece i).choose

/-- The inverse chart of the atlas `A` is Lipschitz on the `i`th piece with constant
`A.chartSymmLipschitzConst i`. -/
theorem lipschitzOnWith_chartSymmLipschitzConst (i : A.ι) :
    LipschitzOnWith (A.chartSymmLipschitzConst i) (extChartAt I (A.center i)).symm
      (Subtype.val '' (A.piece i : Set (extChartAt I (A.center i)).target)) :=
  (A.exists_lipschitzOnWith_piece i).choose_spec

end Lipschitz

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {A : CompactChartAtlas I M} {α : ℝ≥0}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace CkHolderSpace

/-- An element `f` of the Hölder space for the Riemannian distance has, on the `i`th piece, an
order-zero coordinate derivative whose values oscillate by at most `[f]_α L^α |z - w|^α`, where
`L` is the Lipschitz constant of the inverse chart. -/
private theorem norm_chartIteratedFDeriv_ofContinuous_sub_le (f : HolderSpace α M F) (i : A.ι)
    {z w : (extChartAt I (A.center i)).target}
    (hz : z ∈ (A.piece i : Set (extChartAt I (A.center i)).target))
    (hw : w ∈ (A.piece i : Set (extChartAt I (A.center i)).target)) :
    ‖ContMDiffMap.chartIteratedFDeriv (ContMDiffMap.ofContinuous (I := I) (I' := 𝓘(ℝ, F)) f
        f.continuous) (A.center i) 0 le_rfl z -
      ContMDiffMap.chartIteratedFDeriv (ContMDiffMap.ofContinuous (I := I) (I' := 𝓘(ℝ, F)) f
        f.continuous) (A.center i) 0 le_rfl w‖ ≤
      (nnHolderNorm α ⇑f * A.chartSymmLipschitzConst i ^ (α : ℝ) : ℝ≥0) * dist z w ^ (α : ℝ) := by
  rw [ContMDiffMap.norm_chartIteratedFDeriv_zero_sub, ContMDiffMap.coe_ofContinuous,
    ← dist_eq_norm]
  refine (f.holderWith.dist_le _ _).trans ?_
  have hL := (A.lipschitzOnWith_chartSymmLipschitzConst i).dist_le_mul z ⟨z, hz, rfl⟩ w
    ⟨w, hw, rfl⟩
  rw [NNReal.coe_mul, NNReal.coe_rpow, mul_assoc, ← Real.mul_rpow NNReal.zero_le_coe
    dist_nonneg]
  gcongr
  exact hL

variable (A) in
/-- A function that is `α`-Hölder for the Riemannian distance belongs to the atlas Hölder space
`C^{0,α}(M, F)`. -/
def ofHolderSpace (f : HolderSpace α M F) : A.CkHolderSpace 0 α F :=
  mk (ContMDiffMap.ofContinuous f f.continuous) fun i ↦
    ContMDiffMap.MemChartHolder.of_norm_sub_le fun _ hz _ hw ↦
      norm_chartIteratedFDeriv_ofContinuous_sub_le f i hz hw

@[simp]
theorem toContMDiffMap_ofHolderSpace (f : HolderSpace α M F) :
    toContMDiffMap A 0 α F (ofHolderSpace A f) = ContMDiffMap.ofContinuous f f.continuous :=
  toContMDiffMap_mk _ _

@[simp]
theorem coe_ofHolderSpace (f : HolderSpace α M F) : ⇑(ofHolderSpace A f) = f :=
  (coe_mk _ _).trans (ContMDiffMap.coe_ofContinuous _ _)

/-- The norm of the atlas Hölder space is bounded by a multiple of the Hölder norm for the
Riemannian distance. -/
theorem norm_ofHolderSpace_le (f : HolderSpace α M F) :
    ‖ofHolderSpace A f‖ ≤
      (1 + ∑ i, (A.chartSymmLipschitzConst i : ℝ) ^ (α : ℝ)) * ‖f‖ := by
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
  rw [norm_def, add_mul, one_mul, Finset.sum_mul, toContMDiffMap_ofHolderSpace]
  gcongr with i
  · refine (ContMDiffMap.finiteAtlasSeminorm_le_iff _ _ _ _ _ hf0).mpr fun i m hm z _ ↦ ?_
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    rw [ContMDiffMap.norm_chartIteratedFDeriv_zero, ContMDiffMap.coe_ofContinuous]
    exact HolderSpace.norm_apply_le f _
  · have hC := ContMDiffMap.chartHolderNorm_le_of_norm_sub_le fun _ hz _ hw ↦
      norm_chartIteratedFDeriv_ofContinuous_sub_le f i hz hw
    refine (NNReal.coe_le_coe.mpr hC).trans ?_
    rw [NNReal.coe_mul, NNReal.coe_rpow, mul_comm]
    gcongr
    simpa using HolderSpace.nnHolderNorm_le f

variable (A α F)

/-- **Hölder functions for the Riemannian distance are `C^{0,α}` in charts.** On a `C¹`
manifold with a continuous Riemannian metric, the inclusion of the Hölder space of the metric space
`M` into the Hölder space `C^{0,α}(M, F)` of a compact chart atlas, as a continuous linear
map. -/
def ofHolderSpaceL : HolderSpace α M F →L[ℝ] A.CkHolderSpace 0 α F :=
  LinearMap.mkContinuous
    { toFun := ofHolderSpace A
      map_add' f g := CkHolderSpace.ext fun y ↦ by simp
      map_smul' c f := CkHolderSpace.ext fun y ↦ by simp }
    (1 + ∑ i, (A.chartSymmLipschitzConst i : ℝ) ^ (α : ℝ)) norm_ofHolderSpace_le

variable {A α F}

/-- The operator norm of the inclusion of the Hölder space for the Riemannian distance is at most
`1 + ∑ᵢ Lᵢ^α`, where `Lᵢ` is the Lipschitz constant of the inverse chart on the `i`th piece. -/
theorem opNorm_ofHolderSpaceL_le :
    ‖ofHolderSpaceL A α F‖ ≤ 1 + ∑ i, (A.chartSymmLipschitzConst i : ℝ) ^ (α : ℝ) :=
  LinearMap.mkContinuous_norm_le _
    (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity)) _

@[simp]
theorem coe_ofHolderSpaceL (f : HolderSpace α M F) : ⇑(ofHolderSpaceL A α F f) = f :=
  coe_ofHolderSpace f

/-- The inclusion of the Hölder space for the Riemannian distance is injective. -/
theorem ofHolderSpaceL_injective : Function.Injective (ofHolderSpaceL A α F) := fun f g h ↦
  HolderSpace.ext fun y ↦ by simpa using DFunLike.congr_fun h y

/-- The Hölder constant for the Riemannian distance of an element of `C^{0,α}(M, F)` is at most a
constant multiple of its atlas norm. -/
private theorem exists_holderWith_mul_nnnorm (A : CompactChartAtlas I M) (α : ℝ≥0) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ C : ℝ≥0, ∀ f : A.CkHolderSpace 0 α F, HolderWith (C * ‖f‖₊) α f := by
  have := A.compactSpace
  -- Each point has a ball whose points have coordinates in one piece, on which that chart is
  -- Lipschitz.
  have hloc (p : M) : ∃ ρ > 0, ∃ (i : A.ι) (K : ℝ≥0),
      LipschitzOnWith K (extChartAt I (A.center i)) (Metric.ball p ρ) ∧
        ∀ y ∈ Metric.ball p ρ, ∃ hy : y ∈ (extChartAt I (A.center i)).source,
          (⟨extChartAt I (A.center i) y, (extChartAt I (A.center i)).map_source hy⟩ :
            (extChartAt I (A.center i)).target) ∈ A.piece i := by
    obtain ⟨i, hp, hpi⟩ := A.interior_cover p
    obtain ⟨K, t, ht, hK⟩ := Manifold.locallyLipschitzOn_extChartAt (A.center i) hp
    rw [(isOpen_extChartAt_source (A.center i)).nhdsWithin_eq hp] at ht
    obtain ⟨ρ, hρ, hU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht
      ((isOpen_setOf_extChartAt_mem (A.center i) isOpen_interior).mem_nhds ⟨hp, hpi⟩))
    exact ⟨ρ, hρ, i, K, hK.mono fun _ hy ↦ (hU hy).1,
      fun y hy ↦ (hU hy).2.imp fun _ h ↦ interior_subset h⟩
  choose ρ hρ i K hK hU using hloc
  obtain ⟨C, hC⟩ := isCompact_univ.exists_holderOnWith_of_forall_holderOnWith_ball_inter
    (Y := F) (α := α) (fun p _ ↦ hρ p) fun p ↦ K p ^ (α : ℝ)
  refine ⟨C, fun f ↦ holderOnWith_univ.1 (hC (fun x _ ↦ norm_apply_le f x) fun p _ ↦
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_)⟩
  obtain ⟨hxs, hxp⟩ := hU p x hx.1
  obtain ⟨hys, hyp⟩ := hU p y hy.1
  have hf := norm_chartIteratedFDeriv_sub_le f (i p) hxp hyp
  rw [ContMDiffMap.norm_chartIteratedFDeriv_zero_sub, coe_toContMDiffMap,
    (extChartAt I (A.center (i p))).left_inv hxs, (extChartAt I (A.center (i p))).left_inv hys,
    ← dist_eq_norm] at hf
  refine hf.trans ?_
  rw [NNReal.coe_mul, NNReal.coe_rpow, coe_nnNorm, mul_comm ((K p : ℝ) ^ (α : ℝ)) ‖f‖, mul_assoc,
    ← Real.mul_rpow (K p).coe_nonneg dist_nonneg]
  gcongr
  exact (hK p).dist_le_mul x hx.1 y hy.1

/-- An element of the atlas Hölder space `C^{0,α}(M, F)` is `α`-Hölder for the Riemannian
distance. -/
theorem memHolder (f : A.CkHolderSpace 0 α F) : MemHolder α f :=
  ((exists_holderWith_mul_nnnorm A α F).choose_spec f).memHolder

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- A `C⁰` map which is `α`-Hölder for the Riemannian distance, as an element of the Hölder space of
the metric space `M`. -/
private def holderSpaceMk [CompactSpace M] (f : C^(0 : ℕ)⟮I, M; 𝓘(ℝ, F), F⟯) (hf : MemHolder α f) :
    HolderSpace α M F :=
  .ofBoundedContinuousFunction (.mkOfCompact ⟨f, f.contMDiff.continuous⟩) hf

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem coe_holderSpaceMk [CompactSpace M] (f : C^(0 : ℕ)⟮I, M; 𝓘(ℝ, F), F⟯)
    (hf : MemHolder α f) :
    ⇑(holderSpaceMk f hf) = f :=
  funext fun _ ↦ HolderSpace.ofBoundedContinuousFunction_apply _ _ _

variable (A α F) in
/-- **`C^{0,α}` maps in charts are Hölder for the Riemannian distance.** On a compact `C¹` manifold
with a continuous Riemannian metric, the inclusion of the Hölder space `C^{0,α}(M, F)` of a compact
chart atlas into the Hölder space of the metric space `M`, as a continuous linear map. -/
def toHolderSpaceL : A.CkHolderSpace 0 α F →L[ℝ] HolderSpace α M F :=
  have := A.compactSpace
  LinearMap.mkContinuous
    { toFun f := holderSpaceMk (toContMDiffMap A 0 α F f) (by simpa using f.memHolder)
      map_add' _ _ := HolderSpace.ext fun _ ↦ by simp [coe_holderSpaceMk]
      map_smul' _ _ := HolderSpace.ext fun _ ↦ by simp [coe_holderSpaceMk] }
    (1 + (exists_holderWith_mul_nnnorm A α F).choose) fun f ↦ by
      refine (HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg f)
        (fun x ↦ by simpa [coe_holderSpaceMk] using norm_apply_le f x)
        (K := (exists_holderWith_mul_nnnorm A α F).choose * ‖f‖₊)
        (by simpa [coe_holderSpaceMk] using
          (exists_holderWith_mul_nnnorm A α F).choose_spec f)).trans_eq ?_
      push_cast
      ring

@[simp]
theorem toHolderSpaceL_apply (f : A.CkHolderSpace 0 α F) (x : M) :
    toHolderSpaceL A α F f x = f x := by
  simp [toHolderSpaceL, coe_holderSpaceMk]

variable (A α F) in
/-- **The Hölder space of the Riemannian distance.** On a compact `C¹` manifold with a continuous
Riemannian metric, the Hölder space of the metric space `M` and the Hölder space `C^{0,α}(M, F)` of
a compact chart atlas consist of the same maps and have equivalent norms: the identity on underlying
maps is a continuous linear equivalence. -/
def holderSpaceEquiv : HolderSpace α M F ≃L[ℝ] A.CkHolderSpace 0 α F :=
  .ofContinuousLinearMap (ofHolderSpaceL A α F) (toHolderSpaceL A α F)
    (ContinuousLinearMap.ext fun _ ↦ CkHolderSpace.ext fun _ ↦ by simp)
    (ContinuousLinearMap.ext fun _ ↦ HolderSpace.ext fun _ ↦ by simp)

@[simp]
theorem coe_holderSpaceEquiv (f : HolderSpace α M F) : ⇑(holderSpaceEquiv A α F f) = f :=
  coe_ofHolderSpaceL f

@[simp]
theorem holderSpaceEquiv_symm_apply (f : A.CkHolderSpace 0 α F) (x : M) :
    (holderSpaceEquiv A α F).symm f x = f x :=
  toHolderSpaceL_apply f x

end CkHolderSpace

/-- **The atlas Hölder condition is the Hölder condition for the Riemannian distance.** On a compact
`C¹` manifold with a continuous Riemannian metric, a `C⁰` map is `α`-Hölder in the coordinates of
every piece of a compact chart atlas exactly when it is `α`-Hölder for the Riemannian distance. -/
theorem forall_memChartHolder_iff_memHolder (f : C^(0 : ℕ)⟮I, M; 𝓘(ℝ, F), F⟯) :
    (∀ i, ContMDiffMap.MemChartHolder (A.center i) (A.piece i) 0 le_rfl α f) ↔ MemHolder α f := by
  have := A.compactSpace
  refine ⟨fun h ↦ by simpa using (CkHolderSpace.mk f h).memHolder, fun h i ↦ ?_⟩
  let g := CkHolderSpace.ofHolderSpace A (CkHolderSpace.holderSpaceMk f h)
  have hg : CkHolderSpace.toContMDiffMap A 0 α F g = f :=
    ContMDiffMap.ext fun x ↦ by simp [g, CkHolderSpace.coe_holderSpaceMk]
  exact hg ▸ CkHolderSpace.memChartHolder g i

end CompactChartAtlas

end TauCeti
