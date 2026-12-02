/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pullback
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Pulling distributional sections of vector bundles back along smooth maps

Let `f : X → Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, and let `V → Y` be a smooth real vector bundle of finite rank. A
distributional section `T` of `V` (`TauCeti.BundleDistribution`) whose wave front set does not meet
the normal set of `f`, that is no covector `(f x, η)` of `WF(T)` satisfies `η ∘ D f(x) = 0`, has a
pullback `f^* T` (`TauCeti.BundleDistribution.bundlePullback`), a distributional section of the
pullback bundle `f*V` over `X`, whose fibre at `x` is `V (f x)`. This is Hörmander's pullback of
distributions (Hörmander I, Theorem 8.2.4; Brouder–Dang–Hélein, Proposition 5.1, on Euclidean
domains) for distributional sections of a vector bundle. The scalar case is
`TauCeti.BundleDistribution.pullback`.

The pullback is characterized by contraction with covector fields. A smooth section `ε` of the dual
`V* = Hom(V, ℝ)` contracts `T` to the scalar distribution `⟨T, ε⟩`
(`TauCeti.BundleDistribution.mapCLM`), and pulls back to the smooth section
`f^* ε : x ↦ ε (f x)` of the dual of `f*V` (`TauCeti.contMDiff_dual_comp`). Then

`⟨f^* T, f^* ε⟩ = f^* ⟨T, ε⟩`

for every such `ε` (`TauCeti.BundleDistribution.mapCLM_bundlePullback`), and this determines
`f^* T` (`TauCeti.BundleDistribution.eq_bundlePullback_iff`). The pullback is linear
(`TauCeti.BundleDistribution.bundlePullback_add`, `TauCeti.BundleDistribution.bundlePullback_smul`),
extends the pullback `x ↦ u (f x)` of continuous sections
(`TauCeti.BundleDistribution.bundlePullback_ofSection`), and its wave front set lies in the
pullback of that of `T` (`TauCeti.BundleDistribution.waveFrontSet_bundlePullback_subset`):

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`.

## The construction

Near a point of `Y`, take the preferred trivialization `t` of `V` there and a smooth cutoff `ψ`
supported in its base set, and the basis `(bⱼ)` of the model fibre with coordinate functionals
`bⱼ*`. The cut-off frame `eⱼ = ψ t⁻¹ bⱼ` and dual frame `εʲ = ψ bⱼ* ∘ t` satisfy
`∑ⱼ εʲ(v) eⱼ = ψ² v`. Over the open set where `ψ ∘ f = 1` the pullback is

`∑ⱼ (f^* ⟨T, εʲ⟩) f^* eⱼ`,

the scalar pullbacks of the contractions spread along the pulled-back frame, each contraction
satisfying the wave front condition since smooth bundle maps do not enlarge wave front sets
(`TauCeti.BundleDistribution.waveFrontSet_mapCLM_subset`). Contracted with `f^* ε`, this local
pullback is `f^* (∑ⱼ ε(eⱼ) ⟨T, εʲ⟩) = f^* (ψ² ⟨T, ε⟩)`, which is `f^* ⟨T, ε⟩` where `ψ ∘ f = 1`,
because the scalar pullback commutes with multiplication by smooth functions
(`TauCeti.BundleDistribution.pullback_smulLeftDualCLM`). Expanding a test in a second cut-off frame
then shows that the local pullbacks of two cut-off frames agree on their overlap, so they glue
(`TauCeti.BundleTest.glue`) to `f^* T`.

## Implementation notes

The fibres of `f*V` carry Mathlib's module structure over its additive monoid structure on
`V (f x)`, and the additive group structure of `TauCeti.Topology.VectorBundle.Pullback`. Lemmas
about general bundles, such as `TauCeti.BundleTest.precompCLM_apply`, therefore match terms over
`f*V` only after unfolding these instances, and some rewrites below use `erw`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds, with values in vector bundles) and
  Theorem 8.2.4 (the pullback of distributions and its wave front set).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2,
  Proposition 5.1 (the pullback on Euclidean domains).
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology CompactConvergenceCLM

namespace TauCeti

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Y → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]

/-! ### Covector fields along a smooth map -/

omit [I.Boundaryless] [LindelofSpace X] [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y]
  [IsManifold J ∞ Y] [LindelofSpace Y] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] in
/-- **A covector field pulled back along a smooth map.** If `ε` is a smooth section of the dual
`V* = Hom(V, ℝ)` of a vector bundle `V` over `Y` and `f : X → Y` is smooth, then `x ↦ ε (f x)` is a
smooth section of the dual of the pullback bundle `f*V` over `X`. -/
theorem contMDiff_dual_comp (f : C^∞⟮I, X; J, Y⟯) {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y))) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
        (E := fun x ↦ ((f : C(X, Y)) *ᵖ V) x →L[ℝ] Trivial X ℝ x) x (ε (f x))) := by
  refine (Manifold.contMDiff_hom_iff (V := (f : C(X, Y)) *ᵖ V) (W := Trivial X ℝ) _).2
    fun σ hσ ↦ Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
  -- Read in `V`, the section `σ` of `f*V` is a smooth map along `f`.
  have hσ' : ContMDiff I (J.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F (E := V) (f x) (σ x)) :=
    ((Pullback.contMDiff_iff (f : C(X, Y)) f.contMDiff).1 hσ).2
  exact (Bundle.Trivial.contMDiff_mk_iff.1
    ((hε.comp f.contMDiff).clm_bundle_apply hσ')).2

/-! ### Cut-off frames and their duals -/

namespace BundleDistribution

section Frames

variable (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ψ : C^∞⟮J, Y; ℝ⟯)

/-- The coordinate functionals of the basis `Module.finBasis ℝ F` of the model fibre. -/
private def frameCoord (j : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j)

/-- The cut-off dual frame `y ↦ ψ y • ℓ ∘ t_y` of `V*`, for a functional `ℓ` on the model fibre. -/
private def dualFrame (ℓ : F →L[ℝ] ℝ) (y : Y) : V y →L[ℝ] Trivial Y ℝ y :=
  ψ y • ℓ.comp (t.continuousLinearMapAt ℝ y)

omit [J.Boundaryless] [LindelofSpace Y] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] in
/-- The cut-off dual frame of a cutoff supported in the base set of `t` is a smooth section of
`V*`. -/
private theorem contMDiff_dualFrame (hψ : tsupport ψ ⊆ t.baseSet) (ℓ : F →L[ℝ] ℝ) :
    ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y
        (dualFrame t ψ ℓ y)) := by
  refine (Manifold.contMDiff_hom_iff (W := Trivial Y ℝ) _).2 fun s hs ↦
    Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
  have hs' := (Trivialization.contMDiffOn_section_iff t t.open_baseSet subset_rfl).1 hs.contMDiffOn
  have h : ContMDiff J 𝓘(ℝ, ℝ) ∞ fun y ↦ ψ y • ℓ (t.continuousLinearMapAt ℝ y (s y)) :=
    ContMDiffOn.contMDiff_smul_of_tsupport_subset ((ℓ.contMDiff.comp_contMDiffOn hs').congr
      fun y hy ↦ by simp [Trivialization.continuousLinearMapAt_apply_of_mem ℝ t hy]) t.open_baseSet
      ψ.contMDiff.contMDiffOn hψ
  exact h

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
/-- Over the support of a cutoff `ψ`, the cut-off frame and dual frame of `V` reproduce a vector
up to the factor `ψ²`. -/
private theorem sum_dualFrame_smul_cutoffFrameSection (hψ : tsupport ψ ⊆ t.baseSet) (y : Y)
    (v : V y) :
    ∑ j, dualFrame t ψ (frameCoord j) y v • t.cutoffFrameSection ψ hψ (Module.finBasis ℝ F j) y =
      ψ y ^ 2 • v := by
  by_cases hy : y ∈ t.baseSet
  · simp only [dualFrame, frameCoord, Trivialization.cutoffFrameSection_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, smul_eq_mul, smul_smul]
    simp_rw [show ∀ a : ℝ, ψ y * a * ψ y = ψ y ^ 2 * a from fun a ↦ by ring, ← smul_smul,
      ← Finset.smul_sum]
    congr 1
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ t hy]
    conv_rhs => rw [← t.symm_apply_apply_mk hy v, ← (Module.finBasis ℝ F).sum_repr (t ⟨y, v⟩).2]
    simp_rw [← t.symmL_apply (R := ℝ) hy, map_sum, map_smul]
  · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hψ h)
    simp [dualFrame, hψy]

end Frames

section Span

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : X → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

/-- The map `r ↦ r • s x` from the trivial line to the fibre of `W`, for a section `s`. -/
private def spanFrame (s : (x : X) → W x) (x : X) : Trivial X ℝ x →L[ℝ] W x :=
  ContinuousLinearMap.toSpanSingleton ℝ (s x)

omit [I.Boundaryless] [LindelofSpace X] in
/-- For a smooth section `s` of `W`, the maps `r ↦ r • s x` form a smooth section of
`Hom(ℝ, W)`. -/
private theorem contMDiff_spanFrame (s : Cₛ^∞⟮I; G, W⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, ℝ →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] G) (E := fun x ↦ Trivial X ℝ x →L[ℝ] W x) x
        (spanFrame s x)) := by
  refine (Manifold.contMDiff_hom_iff (V := Trivial X ℝ) (W := W) _).2 fun σ hσ ↦ ?_
  have hσ' : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ (σ x : ℝ) := (Bundle.Trivial.contMDiff_mk_iff.1 hσ).2
  exact (hσ'.smul_section s.contMDiff).congr fun x ↦ by simp [spanFrame]

end Span

/-! ### The pullback on the domain of a cut-off frame -/

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  (f : C^∞⟮I, X; J, Y⟯)

/-- The cut-off frame data at a point `y`: a smooth cutoff supported in the base set of the
preferred trivialization of `V` at `y`. -/
private structure FrameCutoff (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Y → Type*) [TopologicalSpace (TotalSpace F V)] [∀ y, TopologicalSpace (V y)]
    [FiberBundle F V] (J : ModelWithCorners ℝ E' H') where
  /-- The point at whose preferred trivialization the frame is taken. -/
  base : Y
  /-- The cutoff. -/
  cutoff : C^∞⟮J, Y; ℝ⟯
  /-- The cutoff is supported in the base set of the trivialization. -/
  tsupport_subset : tsupport cutoff ⊆ (trivializationAt F V base).baseSet

variable {T : BundleDistribution J Y F V}
  (h : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] in
include h in
/-- A smooth section of `V*` contracts `T` to a scalar distribution which satisfies the wave front
condition of the pullback along `f`. -/
private theorem waveFrontSet_mapCLM_cond {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y))) :
    ∀ p ∈ BundleTest.waveFrontSet J (mapCLM hε T), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0 :=
  fun p hp ↦ h p (waveFrontSet_mapCLM_subset hε T hp)

/-- The pullback over the domain of a cut-off frame: `∑ⱼ (f^* ⟨T, εʲ⟩) f^* eⱼ`, for the cut-off
frame `eⱼ` and dual frame `εʲ` of the cutoff `ψ`. -/
private def localPullback (d : FrameCutoff F V J) : BundleDistribution I X F ((f : C(X, Y)) *ᵖ V) :=
  ∑ j, mapCLM (contMDiff_spanFrame
      (((trivializationAt F V d.base).cutoffFrameSection d.cutoff d.tsupport_subset
        (Module.finBasis ℝ F j)).pullback f))
    ((mapCLM (contMDiff_dualFrame _ d.cutoff d.tsupport_subset (frameCoord j)) T).pullback f
      (waveFrontSet_mapCLM_cond f h _))

omit [LindelofSpace X] [LindelofSpace Y] in
/-- The scalar pullback only depends on the distribution, not on the proof of the wave front
condition. -/
private theorem pullback_congr {S S' : BundleDistribution J Y ℝ (Trivial Y ℝ)} (hSS' : S = S')
    (hS : ∀ p ∈ BundleTest.waveFrontSet J S, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)
    (hS' : ∀ p ∈ BundleTest.waveFrontSet J S', ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0) :
    S.pullback f hS = S'.pullback f hS' := by
  subst hSS'
  rfl

/-- The smooth function `y ↦ ε y (s y)` obtained by contracting a section with a covector field. -/
private def contractFun {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y)))
    (s : Cₛ^∞⟮J; F, V⟯) : C^∞⟮J, Y; ℝ⟯ :=
  ⟨fun y ↦ ε y (s y), (Bundle.Trivial.contMDiff_mk_iff.1 (hε.clm_bundle_apply s.contMDiff)).2⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y] in
/-- Contracting a scalar dual-density test with `f^* ε` and then spreading it along `f^* s` is
multiplying it by the function `ε (s) ∘ f`. -/
private theorem precompCLM_spanFrame_precompCLM {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y)))
    (s : Cₛ^∞⟮J; F, V⟯) (φ : DualDensityTest I X ℝ (Trivial X ℝ)) :
    BundleTest.precompCLM (contMDiff_spanFrame (W := (f : C(X, Y)) *ᵖ V) (s.pullback f))
        (BundleTest.precompCLM (V := (f : C(X, Y)) *ᵖ V) (W := Trivial X ℝ)
          (contMDiff_dual_comp f hε) φ) =
      BundleTest.smulLeftCLM ((contractFun hε s).comp f) φ := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun r ↦ ?_
  simp only [BundleTest.precompCLM_apply, BundleTest.smulLeftCLM_apply, spanFrame,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, map_smul,
    _root_.smul_apply]
  erw [BundleTest.precompCLM_apply (V := (f : C(X, Y)) *ᵖ V) (W := Trivial X ℝ)]
  -- A linear map on the real line satisfies `a • L b = b • L a`.
  have key (L : ℝ →L[ℝ] DensityBundle I X x) (a b : ℝ) : a • L b = b • L a := by
    rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  erw [ContMDiffSection.pullback_apply]
  exact key _ r _

omit [MeasurableSpace E'] [BorelSpace E'] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] in
/-- Contracting with the cut-off frame and dual frame of a cutoff `ψ`: summing the contractions
of `T` with the dual frame, weighted by the contractions of a covector field `ε` with the frame,
gives `ψ²` times the contraction of `T` with `ε`. -/
private theorem sum_smulLeftDualCLM_mapCLM_dualFrame (d : FrameCutoff F V J)
    {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y)))
    (T : BundleDistribution J Y F V) :
    ∑ j, BundleTest.smulLeftDualCLM
        (contractFun hε ((trivializationAt F V d.base).cutoffFrameSection d.cutoff d.tsupport_subset
          (Module.finBasis ℝ F j)))
        (mapCLM (contMDiff_dualFrame _ d.cutoff d.tsupport_subset (frameCoord j)) T) =
      BundleTest.smulLeftDualCLM (d.cutoff * d.cutoff) (mapCLM hε T) := by
  have hA : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y
        ((d.cutoff * d.cutoff : C^∞⟮J, Y; ℝ⟯) y • ε y)) :=
    (d.cutoff * d.cutoff).contMDiff.smul_section hε
  rw [← mapCLM_eq_sum_smulLeftDualCLM hA _ _ _ fun y ↦ ?_]
  · rw [mapCLM_eq_sum_smulLeftDualCLM hA (Finset.univ : Finset Unit) (fun _ ↦ d.cutoff * d.cutoff)
      (fun _ ↦ hε) fun y ↦ by simp, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  · -- The frame and the dual frame reproduce `ψ² v`.
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := congrArg (ε y) (sum_dualFrame_smul_cutoffFrameSection _ _ d.tsupport_subset y v)
    simp only [map_sum, map_smul, smul_eq_mul] at hv
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, _root_.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, contractFun, ContMDiffMap.coeFn_mk, smul_eq_mul]
    rw [← sq, ← hv]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

include h in
/-- **The local pullback on contracted tests.** Over the set where the cutoff `ψ` of a cut-off frame
is `1`, the local pullback contracted with the pullback `f^* ε` of a covector field is the scalar
pullback of the contraction of `T` with `ε`. -/
private theorem localPullback_precompCLM (d : FrameCutoff F V J) {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y)))
    (φ : DualDensityTest I X ℝ (Trivial X ℝ)) (hφ : ∀ x, φ x ≠ 0 → d.cutoff (f x) = 1) :
    localPullback f h d (BundleTest.precompCLM (V := (f : C(X, Y)) *ᵖ V) (W := Trivial X ℝ)
        (contMDiff_dual_comp f hε) φ) =
      (mapCLM hε T).pullback f (waveFrontSet_mapCLM_cond f h hε) φ := by
  set t := trivializationAt F V d.base
  set e := fun j ↦ t.cutoffFrameSection d.cutoff d.tsupport_subset (Module.finBasis ℝ F j)
  set S := fun j ↦ BundleTest.smulLeftDualCLM (contractFun hε (e j))
    (mapCLM (contMDiff_dualFrame t d.cutoff d.tsupport_subset (frameCoord j)) T)
  have hS (j) : ∀ p ∈ BundleTest.waveFrontSet J (S j), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0 := fun p hp ↦
    waveFrontSet_mapCLM_cond f h _ p (BundleTest.waveFrontSet_smulLeftDualCLM_subset _ _ hp).1
  have hψ : ∀ p ∈ BundleTest.waveFrontSet J (BundleTest.smulLeftDualCLM (d.cutoff * d.cutoff)
      (mapCLM hε T)), ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0 := fun p hp ↦
    waveFrontSet_mapCLM_cond f h hε p (BundleTest.waveFrontSet_smulLeftDualCLM_subset _ _ hp).1
  calc _ = ∑ j, BundleDistribution.pullback (S j) f (hS j) φ := by
        simp only [localPullback, _root_.sum_apply, mapCLM_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pullback_smulLeftDualCLM, BundleTest.smulLeftDualCLM_apply,
          precompCLM_spanFrame_precompCLM]
    _ = BundleDistribution.pullback (∑ j, S j) f (fun p hp ↦
          (mem_iUnion₂.1 (BundleTest.waveFrontSet_sum_subset _ S hp)).elim fun j ⟨_, hj⟩ ↦
            hS j p hj) φ := by
        rw [pullback_sum _ _ hS, _root_.sum_apply]
    _ = BundleDistribution.pullback
          (BundleTest.smulLeftDualCLM (d.cutoff * d.cutoff) (mapCLM hε T)) f hψ φ := by
        rw [pullback_congr f (sum_smulLeftDualCLM_mapCLM_dualFrame d hε T)]
    _ = _ := by
        rw [pullback_smulLeftDualCLM _ (waveFrontSet_mapCLM_cond f h hε),
          BundleTest.smulLeftDualCLM_apply]
        congr 1
        refine BundleTest.ext fun x ↦ ?_
        rw [BundleTest.smulLeftCLM_apply]
        by_cases hx : φ x = 0
        · simp [hx]
        · simp [hφ x hx]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [LindelofSpace Y] in
/-- **Expansion in a cut-off frame.** Where the cutoff of a cut-off frame is `1` along `f`, a
dual-density test of `f*V` is the sum over the frame of its contractions with the pulled-back
frame, spread back along the pulled-back dual frame. -/
private theorem sum_precompCLM_dual_comp_spanFrame (d : FrameCutoff F V J)
    (τ : DualDensityTest I X F ((f : C(X, Y)) *ᵖ V)) (hτ : ∀ x, τ x ≠ 0 → d.cutoff (f x) = 1) :
    ∑ j, BundleTest.precompCLM (V := (f : C(X, Y)) *ᵖ V) (W := Trivial X ℝ)
        (contMDiff_dual_comp f (contMDiff_dualFrame _ d.cutoff d.tsupport_subset (frameCoord j)))
        (BundleTest.precompCLM (contMDiff_spanFrame (W := (f : C(X, Y)) *ᵖ V)
          (((trivializationAt F V d.base).cutoffFrameSection d.cutoff d.tsupport_subset
            (Module.finBasis ℝ F j)).pullback f)) τ) = τ := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  set t := trivializationAt F V d.base
  rw [BundleTest.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  calc _ = ∑ j, τ x (dualFrame t d.cutoff (frameCoord j) (f x) v •
          t.cutoffFrameSection d.cutoff d.tsupport_subset (Module.finBasis ℝ F j) (f x)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          erw [BundleTest.precompCLM_apply, BundleTest.precompCLM_apply]
          simp only [spanFrame]
          erw [ContMDiffSection.pullback_apply]
          rfl
    _ = τ x (d.cutoff (f x) ^ 2 • v) := by
        erw [← map_sum]
        exact congrArg (τ x)
          (sum_dualFrame_smul_cutoffFrameSection t d.cutoff d.tsupport_subset (f x) v)
    _ = τ x v := by
        by_cases hx : τ x = 0
        · rw [hx]
          rfl
        · rw [hτ x hx, one_pow, one_smul]

include h in
/-- **Compatibility of local pullbacks.** On the tests supported where the cutoffs of two cut-off
frames are both `1` along `f`, their local pullbacks agree. -/
private theorem localPullback_eq_localPullback (d d' : FrameCutoff F V J)
    (τ : DualDensityTest I X F ((f : C(X, Y)) *ᵖ V))
    (hτ : ∀ x, τ x ≠ 0 → d.cutoff (f x) = 1 ∧ d'.cutoff (f x) = 1) :
    localPullback f h d τ = localPullback f h d' τ := by
  conv_lhs => rw [← sum_precompCLM_dual_comp_spanFrame f d' τ fun x hx ↦ (hτ x hx).2]
  rw [map_sum]
  conv_rhs => rw [localPullback, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [localPullback_precompCLM f h d _ _ fun x hx ↦ (hτ x fun h0 ↦ hx ?_).1, mapCLM_apply]
  -- A contraction of `τ` vanishes where `τ` does.
  erw [BundleTest.precompCLM_apply, h0]
  rfl

/-- The open set of points of `X` mapped by `f` into the interior of the set where the cutoff of a
cut-off frame is `1`. -/
private def frameSet (d : FrameCutoff F V J) : Opens X :=
  ⟨f ⁻¹' interior {y | d.cutoff y = 1}, isOpen_interior.preimage f.contMDiff.continuous⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [J.Boundaryless] [LindelofSpace Y] [FiniteDimensional ℝ F] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  [∀ y, Module ℝ (V y)] [∀ y, AddCommGroup (V y)] in
/-- The sets of the cut-off frames cover `X`. -/
private theorem iSup_frameSet : ⨆ d : FrameCutoff F V J, frameSet f d = ⊤ := by
  refine top_le_iff.1 fun x _ ↦ ?_
  have ht : (trivializationAt F V (f x)).baseSet ∈ 𝓝 (f x) :=
    (trivializationAt F V (f x)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (f x))
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := J) (f x)).mem_iff.1 ht
  let ψ : C^∞⟮J, Y; ℝ⟯ := ⟨ρ, ρ.contMDiff⟩
  have hψ : ⇑ψ = ρ := ContMDiffMap.coeFn_mk _ _
  refine Opens.mem_iSup.2 ⟨⟨f x, ψ, hψ ▸ hρ⟩, ?_⟩
  refine mem_interior_iff_mem_nhds.2 (ρ.eventuallyEq_one.mono fun y hy ↦ ?_)
  simpa [hψ] using hy

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  [FiniteDimensional ℝ F] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J] [∀ y, Module ℝ (V y)]
  [∀ y, AddCommGroup (V y)] in
/-- A test supported in the set of a cut-off frame sits where its cutoff is `1` along `f`. -/
private theorem eq_one_of_tsupport_subset {d : FrameCutoff F V J} {W : X → Type*}
    [∀ x, Zero (W x)] {τ : (x : X) → W x} (hτ : closure {x | τ x ≠ 0} ⊆ frameSet f d) {x : X}
    (hx : τ x ≠ 0) :
    d.cutoff (f x) = 1 :=
  interior_subset (hτ (subset_closure hx))

include h in
/-- The local pullbacks agree on the tests supported in the overlaps of the sets of their cut-off
frames. -/
private theorem localPullback_compatible (d d' : FrameCutoff F V J)
    (τ : DualDensityTest I X F ((f : C(X, Y)) *ᵖ V))
    (hτ : closure {x | τ x ≠ 0} ⊆ (frameSet f d : Set X) ∩ frameSet f d') :
    localPullback f h d τ = localPullback f h d' τ :=
  localPullback_eq_localPullback f h d d' τ fun _ hx ↦
    ⟨eq_one_of_tsupport_subset f (hτ.trans inter_subset_left) hx,
      eq_one_of_tsupport_subset f (hτ.trans inter_subset_right) hx⟩

variable (T) in
/-- **The pullback of a distributional section along a smooth map** (Hörmander I, Theorem 8.2.4, for
distributional sections of a vector bundle). Let `T` be a distributional section of a vector bundle
`V` over `Y` such that no covector `(f x, η)` of its wave front set satisfies `η ∘ D f(x) = 0`. Then
`f^* T` is the distributional section of the pullback bundle `f*V` over `X` whose contraction with
the pullback `f^* ε` of every smooth covector field `ε` of `V` is the pullback `f^* ⟨T, ε⟩` of the
contraction of `T` with `ε` (`TauCeti.BundleDistribution.mapCLM_bundlePullback`,
`TauCeti.BundleDistribution.eq_bundlePullback_iff`). Near each point it is `∑ⱼ (f^* ⟨T, εʲ⟩) f^* eⱼ`
for a local frame `eⱼ` of `V` with dual frame `εʲ`. -/
def bundlePullback : BundleDistribution I X F ((f : C(X, Y)) *ᵖ V) :=
  BundleTest.glue (iSup_frameSet f) (localPullback_compatible f h)

/-- **The pullback contracted with a pulled-back covector field.** For a smooth section `ε` of the
dual of `V`, the contraction of `f^* T` with `f^* ε` is the pullback of the contraction of `T` with
`ε`. -/
theorem mapCLM_bundlePullback {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y))) :
    mapCLM (V := (f : C(X, Y)) *ᵖ V) (W := Trivial X ℝ) (contMDiff_dual_comp f hε)
        (T.bundlePullback f h) =
      (mapCLM hε T).pullback f (fun p hp ↦ h p (waveFrontSet_mapCLM_subset hε T hp)) := by
  refine BundleTest.eq_of_forall_tsupport_subset (iSup_frameSet (F := F) (V := V) f) fun d φ hφ ↦ ?_
  erw [mapCLM_apply]
  rw [bundlePullback, BundleTest.glue_apply_of_tsupport_subset _ _ d,
    localPullback_precompCLM f h d hε φ fun x hx ↦ eq_one_of_tsupport_subset f hφ hx]
  refine (closure_mono fun x hx ↦ ?_).trans hφ
  -- A contraction of `φ` vanishes where `φ` does.
  refine fun h0 ↦ hx ?_
  erw [BundleTest.precompCLM_apply, h0]
  rfl

/-- **Characterization of the pullback.** A distributional section `S` of `f*V` is `f^* T` exactly
when, for every smooth section `ε` of the dual of `V`, its contraction with `f^* ε` is the pullback
of the contraction of `T` with `ε`. -/
theorem eq_bundlePullback_iff {S : BundleDistribution I X F ((f : C(X, Y)) *ᵖ V)} :
    S = T.bundlePullback f h ↔ ∀ (ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y)
      (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y))),
      mapCLM (V := (f : C(X, Y)) *ᵖ V) (W := Trivial X ℝ) (contMDiff_dual_comp f hε) S =
        (mapCLM hε T).pullback f (fun p hp ↦ h p (waveFrontSet_mapCLM_subset hε T hp)) := by
  refine ⟨fun hS ε hε ↦ hS ▸ mapCLM_bundlePullback f h hε, fun hS ↦ ?_⟩
  refine BundleTest.eq_of_forall_tsupport_subset (iSup_frameSet (F := F) (V := V) f) fun d τ hτ ↦ ?_
  rw [bundlePullback, BundleTest.glue_apply_of_tsupport_subset _ _ d hτ]
  conv_lhs => rw [← sum_precompCLM_dual_comp_spanFrame f d τ fun x hx ↦
    eq_one_of_tsupport_subset f hτ hx]
  rw [map_sum, localPullback, _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hSj := congrArg (fun L : BundleDistribution I X ℝ (Trivial X ℝ) ↦
    L (BundleTest.precompCLM (contMDiff_spanFrame (W := (f : C(X, Y)) *ᵖ V)
      (((trivializationAt F V d.base).cutoffFrameSection d.cutoff d.tsupport_subset
        (Module.finBasis ℝ F j)).pullback f)) τ))
    (hS _ (contMDiff_dualFrame _ d.cutoff d.tsupport_subset (frameCoord j)))
  erw [mapCLM_apply] at hSj
  erw [hSj, mapCLM_apply]

/-! ### Linearity -/

omit h in
/-- The pullback is additive. -/
theorem bundlePullback_add {S : BundleDistribution J Y F V}
    (hS : ∀ p ∈ BundleTest.waveFrontSet J S, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (S + T).bundlePullback f (fun p hp ↦
      (mem_of_subset_of_mem (BundleTest.waveFrontSet_add_subset S T) hp).elim (hS p) (hT p)) =
      S.bundlePullback f hS + T.bundlePullback f hT := by
  refine ((eq_bundlePullback_iff f _).2 fun ε hε ↦ ?_).symm
  rw [map_add, mapCLM_bundlePullback, mapCLM_bundlePullback,
    pullback_congr f (map_add (mapCLM hε) S T), pullback_add]
  exact fun p hp ↦ (mem_of_subset_of_mem (BundleTest.waveFrontSet_add_subset _ _) hp).elim
    (fun hp ↦ hS p (waveFrontSet_mapCLM_subset hε S hp))
    (fun hp ↦ hT p (waveFrontSet_mapCLM_subset hε T hp))

omit h in
/-- The pullback is homogeneous. -/
theorem bundlePullback_smul (a : ℝ)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (a • T).bundlePullback f (fun p hp ↦
      hT p (mem_of_subset_of_mem (BundleTest.waveFrontSet_smul_subset a T) hp)) =
      a • T.bundlePullback f hT := by
  refine ((eq_bundlePullback_iff f _).2 fun ε hε ↦ ?_).symm
  rw [map_smul, mapCLM_bundlePullback, pullback_congr f (map_smul (mapCLM hε) a T),
    pullback_smul]
  exact fun p hp ↦ hT p (waveFrontSet_mapCLM_subset hε T
    (BundleTest.waveFrontSet_smul_subset a _ hp))

/-! ### Wave front sets -/

include h in
/-- Near a point of the set of a cut-off frame, the pullback is the local pullback of that frame. -/
private theorem smulLeftDualCLM_bundlePullback (d : FrameCutoff F V J) (χ : C^∞⟮I, X; ℝ⟯)
    (hχ : tsupport χ ⊆ frameSet f d) :
    BundleTest.smulLeftDualCLM χ (T.bundlePullback f h) =
      BundleTest.smulLeftDualCLM χ (localPullback f h d) := by
  refine DFunLike.ext _ _ fun τ ↦ ?_
  rw [BundleTest.smulLeftDualCLM_apply, BundleTest.smulLeftDualCLM_apply, bundlePullback,
    BundleTest.glue_apply_of_tsupport_subset _ _ d]
  refine (closure_mono fun x hx ↦ ?_).trans hχ
  rw [mem_ofPred_eq, BundleTest.smulLeftCLM_apply] at hx
  exact left_ne_zero_of_smul hx

include h in
/-- **The wave front set of the pullback, pointwise.** Let `ξ ≠ 0` be a covector at `x ∈ X`. If
`T` is microlocally smooth at every covector `η` at `f x` with `η ∘ D f(x) = ξ`, then `f^* T` is
microlocally smooth at `ξ`. -/
theorem isMicrolocallySmoothAt_bundlePullback {x : X} {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hT : ∀ η : TangentSpace J (f x) →L[ℝ] ℝ, η ∘L mfderiv I J f x = ξ →
      BundleTest.IsMicrolocallySmoothAt T (f x) η) :
    BundleTest.IsMicrolocallySmoothAt (T.bundlePullback f h) x ξ := by
  obtain ⟨d, hd⟩ := Opens.mem_iSup.1
    ((iSup_frameSet (F := F) (V := V) f).symm ▸ Opens.mem_top x : x ∈ ⨆ d, frameSet f d)
  -- A cutoff at `x` supported in the set of the cut-off frame `d`.
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    ((frameSet f d).isOpen.mem_nhds hd)
  let χ : C^∞⟮I, X; ℝ⟯ := ⟨ρ, ρ.contMDiff⟩
  have hχ : ⇑χ = ρ := ContMDiffMap.coeFn_mk _ _
  have hχx : χ x ≠ 0 := by
    rw [hχ, ρ.eventuallyEq_one.self_of_nhds]
    exact one_ne_zero
  rw [← BundleTest.isMicrolocallySmoothAt_smulLeftDualCLM_iff hχx,
    smulLeftDualCLM_bundlePullback f h d χ (hχ ▸ hρ),
    BundleTest.isMicrolocallySmoothAt_smulLeftDualCLM_iff hχx]
  refine BundleTest.IsMicrolocallySmoothAt.sum _ fun j _ ↦ ?_
  rw [mapCLM_eq_precompCompactConvergenceCLM, BundleTest.precompCLM_eq_mapCLM]
  refine BundleTest.IsMicrolocallySmoothAt.precomp_mapCLM _ ?_
  refine isMicrolocallySmoothAt_pullback _ hξ fun η hη ↦ ?_
  rw [mapCLM_eq_precompCompactConvergenceCLM, BundleTest.precompCLM_eq_mapCLM]
  exact (hT η hη).precomp_mapCLM _

include h in
/-- **The wave front set of the pullback** (Hörmander I, Theorem 8.2.4). Every covector in the
wave front set of `f^* T` is `η ∘ D f(x)` for a covector `η` at `f x` in the wave front set of `T`:

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`. -/
theorem waveFrontSet_bundlePullback_subset :
    BundleTest.waveFrontSet I (T.bundlePullback f h) ⊆
      {p | ∃ η : TangentSpace J (f p.proj) →L[ℝ] ℝ,
        TotalSpace.mk (f p.proj) η ∈ BundleTest.waveFrontSet J T ∧
          η ∘L mfderiv I J f p.proj = p.snd} := by
  intro p hp
  obtain ⟨hne, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  by_contra hcon
  refine hns (isMicrolocallySmoothAt_bundlePullback f h hne fun η hη ↦ ?_)
  by_contra hη'
  refine hcon ⟨η, BundleTest.mem_waveFrontSet_iff.2 ⟨fun h0 ↦ hne ?_, hη'⟩, hη⟩
  have h0' : η = 0 := h0
  rw [← hη, h0', ContinuousLinearMap.zero_comp]

/-! ### Agreement with the pullback of sections -/

omit h in
/-- **Agreement with the pullback of sections.** For a continuous section `u` of `V` whose
distribution satisfies the wave front condition of `TauCeti.BundleDistribution.bundlePullback`, for
instance a smooth one, the pullback along `f` of the distribution of `u` is the distribution of the
section `x ↦ u (f x)` of `f*V`. -/
theorem bundlePullback_ofSection [SigmaCompactSpace X] [SigmaCompactSpace Y] {u : (y : Y) → V y}
    (hu : Continuous fun y ↦ TotalSpace.mk' F y (u y))
    (hT : ∀ p ∈ BundleTest.waveFrontSet J (ofSection J F u), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0) :
    (ofSection J F u).bundlePullback f hT =
      ofSection I F (W := (f : C(X, Y)) *ᵖ V) fun x ↦ u (f x) := by
  -- The section `x ↦ u (f x)` of `f*V` is continuous, read through the embedding of `f*V` into
  -- `X × V`.
  have huf : Continuous fun x ↦ TotalSpace.mk' F (E := (f : C(X, Y)) *ᵖ V) x (u (f x)) :=
    (inducing_pullbackTotalSpaceEmbedding F V (f : C(X, Y))).continuous_iff.2
      (continuous_id.prodMk (hu.comp f.contMDiff.continuous))
  refine ((eq_bundlePullback_iff f hT).2 fun ε hε ↦ ?_).symm
  have hεu : Continuous fun y ↦ (ε y (u y) : ℝ) :=
    continuous_snd.comp ((Trivial.homeomorphProd Y ℝ).continuous.comp
      (hε.continuous.clm_bundle_apply hu))
  erw [mapCLM_ofSection _ huf]
  rw [pullback_congr f (mapCLM_ofSection hε hu), pullback_ofSection hεu]
  · rfl
  · intro p hp
    rw [← mapCLM_ofSection hε hu] at hp
    exact hT p (waveFrontSet_mapCLM_subset hε _ hp)

end BundleDistribution

end TauCeti
