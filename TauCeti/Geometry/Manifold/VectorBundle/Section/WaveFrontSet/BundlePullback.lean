/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pullback
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap.CutoffFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Gluing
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
`f^* ε : x ↦ ε (f x)` of the dual of `f*V` (`Bundle.Pullback.contMDiff_dual_comp`). Then

`⟨f^* T, f^* ε⟩ = f^* ⟨T, ε⟩`

for every such `ε` (`TauCeti.BundleDistribution.mapCLM_bundlePullback`), and this determines
`f^* T` (`TauCeti.BundleDistribution.eq_bundlePullback_iff`). The pullback is linear
(`TauCeti.BundleDistribution.bundlePullback_add`, `TauCeti.BundleDistribution.bundlePullback_smul`,
`TauCeti.BundleDistribution.bundlePullback_sum`), extends the pullback `x ↦ u (f x)` of
continuous sections (`TauCeti.BundleDistribution.bundlePullback_ofSection`), and its wave front set
lies in the pullback of that of `T`
(`TauCeti.BundleDistribution.waveFrontSet_bundlePullback_subset`):

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`.

The pullback is natural in the coefficients. It commutes with multiplication by a smooth function
`g` on `Y`, `f^* (g T) = (g ∘ f) f^* T`
(`TauCeti.BundleDistribution.bundlePullback_smulLeftDualCLM`), and with smooth bundle maps
`A : V → V'`, `f^* (A T) = (A ∘ f) f^* T` for the pulled-back bundle map `x ↦ A (f x)` from `f*V`
to `f*V'` (`TauCeti.BundleDistribution.bundlePullback_mapCLM`). Both follow from the
characterization of the pullback, since multiplication by `g` and the bundle map `A` act on the
contractions `⟨T, ε⟩` through `⟨g T, ε⟩ = g ⟨T, ε⟩` and `⟨A T, ε⟩ = ⟨T, ε ∘ A⟩`.

The pullback is functorial. Along the identity it is the identity
(`TauCeti.BundleDistribution.bundlePullback_id`), and for smooth maps `f : X → Y`, `g : Y → Z` and
a distributional section `T` of a vector bundle `W` over `Z`,

`(g ∘ f)^* T = f^* (g^* T)`

whenever `g^* T` and `(g ∘ f)^* T` are defined, which makes `f^* (g^* T)` defined as well
(`TauCeti.BundleDistribution.bundlePullback_comp`). Here the two sides are distributional sections
of the bundles `(g ∘ f)*W` and `f*(g*W)`, whose fibres are both `W (g (f x))`; they are compared
through the smooth identification of these fibres (`Bundle.Pullback.compEquiv`), acting on
distributional sections. Both laws reduce, by the characterization of the pullback, to those of
the scalar pullback
(`TauCeti.BundleDistribution.pullback_id`, `TauCeti.BundleDistribution.pullback_comp`).

## The construction

Near a point of `Y`, take the preferred trivialization `t` of `V` there and a smooth cutoff `ψ`
supported in its base set, and the basis `(bⱼ)` of the model fibre with coordinate functionals
`bⱼ*`. The cut-off frame `eⱼ = ψ t⁻¹ bⱼ` (`Bundle.Trivialization.cutoffFrameSection`) and dual
frame `εʲ = ψ bⱼ* ∘ t` (`Bundle.Trivialization.cutoffDualFrame`) satisfy `∑ⱼ εʲ(v) eⱼ = ψ² v`
(`Bundle.Trivialization.sum_cutoffDualFrame_smul_cutoffFrameSection`). Over the open set where
`ψ ∘ f = 1` the pullback is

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

The fibre `(f*V) x` is `V (f x)` only after unfolding the pullback, so the covector field
`x ↦ ε (f x)` of `f*V` and pulled-back sections do not match the general evaluation lemmas, such as
`TauCeti.BundleTest.precompCLM_apply`, syntactically. Private restatements of these lemmas in the
form in which they occur here are proved first, and the proofs below rewrite with them.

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

namespace BundleDistribution

/-! ### Evaluation over the pullback bundle

The fibre `(f*V) x` is `V (f x)` only after unfolding the pullback, so the type of the covector
field `x ↦ ε (f x)` of `f*V` (`Bundle.Pullback.contMDiff_dual_comp`) and the coercion of a pulled
back section do not match the general evaluation lemmas `TauCeti.BundleTest.precompCLM_apply` and
`ContMDiffSection.pullback_apply` syntactically. The following restate them in the form in which
they occur below. -/

section Eval

variable (f : C^∞⟮I, X; J, Y⟯)

omit [I.Boundaryless] [LindelofSpace X] [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y]
  [IsManifold J ∞ Y] [LindelofSpace Y] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] in
/-- Contracting a scalar dual-density test with `f^* ε` evaluates `ε` at the image point. -/
private theorem precompCLM_dual_comp_apply {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y)))
    (φ : DualDensityTest I X ℝ (Trivial X ℝ)) (x : X) (v : ((ContinuousMap.ofClass f) *ᵖ V) x) :
    BundleTest.precompCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := Trivial X ℝ)
      (Pullback.contMDiff_dual_comp f hε) φ x v = φ x (ε (f x) v) :=
  DFunLike.congr_fun (BundleTest.precompCLM_apply _ φ x) v

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  [FiniteDimensional ℝ F] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [∀ y, Module ℝ (V y)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J] in
/-- A section pulled back along `f` evaluates the section at the image point. -/
private theorem pullback_apply_of_contMDiffMap (s : Cₛ^∞⟮J; F, V⟯) (x : X) :
    s.pullback f x = s (f x) :=
  ContMDiffSection.pullback_apply s f x

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
/-- Contracting a distributional section of `f*V` with `f^* ε` evaluates it on the contracted
test. -/
private theorem mapCLM_dual_comp_apply {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y)))
    (S : BundleDistribution I X F ((ContinuousMap.ofClass f) *ᵖ V))
    (φ : DualDensityTest I X ℝ (Trivial X ℝ)) :
    mapCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := Trivial X ℝ)
        (Pullback.contMDiff_dual_comp f hε) S φ =
      S (BundleTest.precompCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := Trivial X ℝ)
        (Pullback.contMDiff_dual_comp f hε) φ) :=
  mapCLM_apply _ S φ

end Eval

/-! ### The pullback on the domain of a cut-off frame -/

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  (f : C^∞⟮I, X; J, Y⟯)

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
private def localPullback (d : FrameCutoff J F V) :
    BundleDistribution I X F ((ContinuousMap.ofClass f) *ᵖ V) :=
  ∑ j, mapCLM (contMDiff_toSpanSingletonSection ((d.frame j).pullback f))
    ((mapCLM (d.contMDiff_dualFrame j) T).pullback f (waveFrontSet_mapCLM_cond f h _))

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [LindelofSpace X] [MeasurableSpace E']
  [BorelSpace E'] [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y]
  [LindelofSpace Y] in
/-- Contracting a scalar dual-density test with `f^* ε` and then spreading it along `f^* s` is
multiplying it by the function `ε (s) ∘ f`. -/
private theorem precompCLM_toSpanSingletonSection_precompCLM {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y)))
    (s : Cₛ^∞⟮J; F, V⟯) (φ : DualDensityTest I X ℝ (Trivial X ℝ)) :
    BundleTest.precompCLM
        (contMDiff_toSpanSingletonSection (W := (ContinuousMap.ofClass f) *ᵖ V) (s.pullback f))
        (BundleTest.precompCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := Trivial X ℝ)
          (Pullback.contMDiff_dual_comp f hε) φ) =
      BundleTest.smulLeftCLM ((contractSection hε s).comp f) φ := by
  refine (BundleTest.precompCLM_toSpanSingletonSection_precompCLM
    (W := (ContinuousMap.ofClass f) *ᵖ V) (Pullback.contMDiff_dual_comp f hε) (s.pullback f)
    φ).trans (congrArg (fun g ↦ BundleTest.smulLeftCLM g φ) (ContMDiffMap.ext fun x ↦ ?_))
  rw [ContMDiffMap.comp_apply, contractSection_apply hε, ← pullback_apply_of_contMDiffMap f s]
  exact contractSection_apply _ _ x

include h in
/-- **The local pullback on contracted tests.** Over the set where the cutoff `ψ` of a cut-off frame
is `1`, the local pullback contracted with the pullback `f^* ε` of a covector field is the scalar
pullback of the contraction of `T` with `ε`. -/
private theorem localPullback_precompCLM (d : FrameCutoff J F V) {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y)))
    (φ : DualDensityTest I X ℝ (Trivial X ℝ)) (hφ : ∀ x, φ x ≠ 0 → d.cutoff (f x) = 1) :
    localPullback f h d (BundleTest.precompCLM (V := (ContinuousMap.ofClass f) *ᵖ V)
        (W := Trivial X ℝ) (Pullback.contMDiff_dual_comp f hε) φ) =
      (mapCLM hε T).pullback f (waveFrontSet_mapCLM_cond f h hε) φ := by
  set S := fun j ↦ BundleTest.smulLeftDualCLM (contractSection hε (d.frame j))
    (mapCLM (d.contMDiff_dualFrame j) T)
  have hS (j) : ∀ p ∈ BundleTest.waveFrontSet J (S j), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0 := fun p hp ↦
    waveFrontSet_mapCLM_cond f h _ p (BundleTest.waveFrontSet_smulLeftDualCLM_subset _ _ hp).1
  have hψ : ∀ p ∈ BundleTest.waveFrontSet J (BundleTest.smulLeftDualCLM (d.cutoff * d.cutoff)
      (mapCLM hε T)), ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0 := fun p hp ↦
    waveFrontSet_mapCLM_cond f h hε p (BundleTest.waveFrontSet_smulLeftDualCLM_subset _ _ hp).1
  have hsum : ∑ j, S j = BundleTest.smulLeftDualCLM (d.cutoff * d.cutoff) (mapCLM hε T) :=
    d.sum_smulLeftDualCLM_mapCLM_dualFrame hε T
  calc _ = ∑ j, BundleDistribution.pullback (S j) f (hS j) φ := by
        simp only [localPullback, _root_.sum_apply, mapCLM_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pullback_smulLeftDualCLM, BundleTest.smulLeftDualCLM_apply,
          precompCLM_toSpanSingletonSection_precompCLM]
    _ = BundleDistribution.pullback (∑ j, S j) f (fun p hp ↦
          (mem_iUnion₂.1 (BundleTest.waveFrontSet_sum_subset _ S hp)).elim fun j ⟨_, hj⟩ ↦
            hS j p hj) φ := by
        rw [pullback_sum _ _ hS, _root_.sum_apply]
    _ = BundleDistribution.pullback
          (BundleTest.smulLeftDualCLM (d.cutoff * d.cutoff) (mapCLM hε T)) f hψ φ := by
        rw [pullback_congr (f := f) hsum]
    _ = _ := by
        rw [pullback_smulLeftDualCLM _ (waveFrontSet_mapCLM_cond f h hε),
          BundleTest.smulLeftDualCLM_apply]
        congr 1
        refine BundleTest.ext fun x ↦ ?_
        rw [BundleTest.smulLeftCLM_apply]
        by_cases hx : φ x = 0
        · simp [hx]
        · simp [hφ x hx]

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [LindelofSpace X] [MeasurableSpace E']
  [BorelSpace E'] [J.Boundaryless] [LindelofSpace Y] in
/-- **Expansion in a cut-off frame.** Where the cutoff of a cut-off frame is `1` along `f`, a
dual-density test of `f*V` is the sum over the frame of its contractions with the pulled-back
frame, spread back along the pulled-back dual frame. -/
private theorem sum_precompCLM_dual_comp_toSpanSingletonSection (d : FrameCutoff J F V)
    (τ : DualDensityTest I X F ((ContinuousMap.ofClass f) *ᵖ V))
    (hτ : ∀ x, τ x ≠ 0 → d.cutoff (f x) = 1) :
    ∑ j, BundleTest.precompCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := Trivial X ℝ)
        (Pullback.contMDiff_dual_comp f (d.contMDiff_dualFrame j))
        (BundleTest.precompCLM
          (contMDiff_toSpanSingletonSection (W := (ContinuousMap.ofClass f) *ᵖ V)
            ((d.frame j).pullback f)) τ) = τ := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [BundleTest.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  calc _ = ∑ j, τ x (d.dualFrame j (f x) v • d.frame j (f x)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [precompCLM_dual_comp_apply f (d.contMDiff_dualFrame j),
            BundleTest.precompCLM_apply, ContinuousLinearMap.comp_apply,
            toSpanSingletonSection_apply, pullback_apply_of_contMDiffMap]
          -- The two sides differ only in the type of the real scalar: the fibre `Trivial X ℝ x`
          -- of the line bundle over `X` on the left, `Trivial Y ℝ (f x)` on the right. Both are
          -- `ℝ` by the definition of `Bundle.Trivial`.
          rfl
    _ = τ x (∑ j, d.dualFrame j (f x) v • d.frame j (f x)) :=
        (map_sum (τ x) _ _).symm
    _ = τ x (d.cutoff (f x) ^ 2 • v) := congrArg (τ x) (d.sum_dualFrame_smul_frame (f x) v)
    _ = τ x v := by
        by_cases hx : τ x = 0
        · rw [hx, zero_apply, zero_apply]
        · rw [hτ x hx, one_pow, one_smul]

include h in
/-- **Compatibility of local pullbacks.** On the tests supported where the cutoffs of two cut-off
frames are both `1` along `f`, their local pullbacks agree. -/
private theorem localPullback_eq_localPullback (d d' : FrameCutoff J F V)
    (τ : DualDensityTest I X F ((ContinuousMap.ofClass f) *ᵖ V))
    (hτ : ∀ x, τ x ≠ 0 → d.cutoff (f x) = 1 ∧ d'.cutoff (f x) = 1) :
    localPullback f h d τ = localPullback f h d' τ := by
  conv_lhs => rw [← sum_precompCLM_dual_comp_toSpanSingletonSection f d' τ fun x hx ↦ (hτ x hx).2]
  rw [map_sum]
  conv_rhs => rw [localPullback, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [localPullback_precompCLM f h d _ _ fun x hx ↦
    (hτ x fun h0 ↦ hx (BundleTest.precompCLM_apply_eq_zero _ h0)).1, mapCLM_apply]

/-- The open set of points of `X` mapped by `f` into the interior of the set where the cutoff of a
cut-off frame is `1`. -/
private def frameSet (d : FrameCutoff J F V) : Opens X :=
  ⟨f ⁻¹' interior {y | d.cutoff y = 1}, isOpen_interior.preimage f.contMDiff.continuous⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [J.Boundaryless] [LindelofSpace Y] [FiniteDimensional ℝ F] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  [∀ y, Module ℝ (V y)] [∀ y, AddCommGroup (V y)] [NormedSpace ℝ F] in
/-- The sets of the cut-off frames cover `X`. -/
private theorem iSup_frameSet : ⨆ d : FrameCutoff J F V, frameSet f d = ⊤ :=
  top_le_iff.1 fun x _ ↦ Opens.mem_iSup.2 (FrameCutoff.exists_mem_interior F V (f x))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  [FiniteDimensional ℝ F] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J] [∀ y, Module ℝ (V y)]
  [∀ y, AddCommGroup (V y)] [NormedSpace ℝ F] in
/-- A test supported in the set of a cut-off frame sits where its cutoff is `1` along `f`. -/
private theorem eq_one_of_tsupport_subset {d : FrameCutoff J F V} {W : X → Type*}
    [∀ x, Zero (W x)] {τ : (x : X) → W x} (hτ : closure {x | τ x ≠ 0} ⊆ frameSet f d) {x : X}
    (hx : τ x ≠ 0) :
    d.cutoff (f x) = 1 :=
  interior_subset (hτ (subset_closure hx))

include h in
/-- The local pullbacks agree on the tests supported in the overlaps of the sets of their cut-off
frames. -/
private theorem localPullback_compatible (d d' : FrameCutoff J F V)
    (τ : DualDensityTest I X F ((ContinuousMap.ofClass f) *ᵖ V))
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
def bundlePullback : BundleDistribution I X F ((ContinuousMap.ofClass f) *ᵖ V) :=
  BundleTest.glue (iSup_frameSet f) (localPullback_compatible f h)

/-- **The pullback contracted with a pulled-back covector field.** For a smooth section `ε` of the
dual of `V`, the contraction of `f^* T` with `f^* ε` is the pullback of the contraction of `T` with
`ε`. -/
theorem mapCLM_bundlePullback {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y))) :
    mapCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := Trivial X ℝ)
        (Pullback.contMDiff_dual_comp f hε) (T.bundlePullback f h) =
      (mapCLM hε T).pullback f (fun p hp ↦ h p (waveFrontSet_mapCLM_subset hε T hp)) := by
  refine BundleTest.eq_of_forall_tsupport_subset (iSup_frameSet (F := F) (V := V) f) fun d φ hφ ↦ ?_
  rw [mapCLM_dual_comp_apply f hε]
  rw [bundlePullback, BundleTest.glue_apply_of_tsupport_subset _ _ d,
    localPullback_precompCLM f h d hε φ fun x hx ↦ eq_one_of_tsupport_subset f hφ hx]
  refine (closure_mono fun x hx ↦ ?_).trans hφ
  -- A contraction of `φ` vanishes where `φ` does.
  exact fun h0 ↦ hx (BundleTest.precompCLM_apply_eq_zero _ h0)

/-- **Characterization of the pullback.** A distributional section `S` of `f*V` is `f^* T` exactly
when, for every smooth section `ε` of the dual of `V`, its contraction with `f^* ε` is the pullback
of the contraction of `T` with `ε`. -/
theorem eq_bundlePullback_iff {S : BundleDistribution I X F ((ContinuousMap.ofClass f) *ᵖ V)} :
    S = T.bundlePullback f h ↔ ∀ (ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y)
      (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y))),
      mapCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := Trivial X ℝ)
          (Pullback.contMDiff_dual_comp f hε) S =
        (mapCLM hε T).pullback f (fun p hp ↦ h p (waveFrontSet_mapCLM_subset hε T hp)) := by
  refine ⟨fun hS ε hε ↦ hS ▸ mapCLM_bundlePullback f h hε, fun hS ↦ ?_⟩
  refine BundleTest.eq_of_forall_tsupport_subset (iSup_frameSet (F := F) (V := V) f) fun d τ hτ ↦ ?_
  rw [bundlePullback, BundleTest.glue_apply_of_tsupport_subset _ _ d hτ]
  conv_lhs => rw [← sum_precompCLM_dual_comp_toSpanSingletonSection f d τ fun x hx ↦
    eq_one_of_tsupport_subset f hτ hx]
  rw [map_sum, localPullback, _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hε := d.contMDiff_dualFrame j
  have hSj := congrArg (fun L : BundleDistribution I X ℝ (Trivial X ℝ) ↦
    L (BundleTest.precompCLM (contMDiff_toSpanSingletonSection (W := (ContinuousMap.ofClass f) *ᵖ V)
      ((d.frame j).pullback f)) τ)) (hS _ hε)
  rw [mapCLM_dual_comp_apply f hε] at hSj
  rw [hSj, mapCLM_apply]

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
    pullback_congr (f := f) (map_add (mapCLM hε) S T), pullback_add]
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
  rw [map_smul, mapCLM_bundlePullback, pullback_congr (f := f) (map_smul (mapCLM hε) a T),
    pullback_smul]
  exact fun p hp ↦ hT p (waveFrontSet_mapCLM_subset hε T
    (BundleTest.waveFrontSet_smul_subset a _ hp))

omit h in
/-- The pullback of the zero distributional section is zero. -/
@[simp]
theorem bundlePullback_zero :
    (0 : BundleDistribution J Y F V).bundlePullback f
      (fun p hp ↦ absurd (BundleTest.waveFrontSet_zero.subset hp) (notMem_empty p)) = 0 := by
  refine ((eq_bundlePullback_iff f _).2 fun ε hε ↦ ?_).symm
  rw [map_zero, pullback_congr (f := f) (map_zero (mapCLM hε)), pullback_zero]
  exact fun p hp ↦ absurd (BundleTest.waveFrontSet_zero.subset hp) (notMem_empty p)

omit h in
/-- The pullback commutes with negation. -/
@[simp]
theorem bundlePullback_neg
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (-T).bundlePullback f (fun p hp ↦ hT p ((BundleTest.waveFrontSet_neg T).subset hp)) =
      -T.bundlePullback f hT := by
  refine ((eq_bundlePullback_iff f _).2 fun ε hε ↦ ?_).symm
  rw [map_neg, mapCLM_bundlePullback, pullback_congr (f := f) (map_neg (mapCLM hε) T), pullback_neg]
  exact fun p hp ↦
    hT p (waveFrontSet_mapCLM_subset hε T ((BundleTest.waveFrontSet_neg _).subset hp))

omit h in
/-- The pullback commutes with subtraction. -/
theorem bundlePullback_sub {S : BundleDistribution J Y F V}
    (hS : ∀ p ∈ BundleTest.waveFrontSet J S, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (S - T).bundlePullback f (fun p hp ↦
      (mem_of_subset_of_mem (BundleTest.waveFrontSet_sub_subset S T) hp).elim (hS p) (hT p)) =
      S.bundlePullback f hS - T.bundlePullback f hT := by
  refine ((eq_bundlePullback_iff f _).2 fun ε hε ↦ ?_).symm
  rw [map_sub, mapCLM_bundlePullback, mapCLM_bundlePullback,
    pullback_congr (f := f) (map_sub (mapCLM hε) S T), pullback_sub]
  exact fun p hp ↦ (mem_of_subset_of_mem (BundleTest.waveFrontSet_sub_subset _ _) hp).elim
    (fun hp ↦ hS p (waveFrontSet_mapCLM_subset hε S hp))
    (fun hp ↦ hT p (waveFrontSet_mapCLM_subset hε T hp))

omit h in
/-- The pullback commutes with finite sums. -/
theorem bundlePullback_sum {ι : Type*} (s : Finset ι) (S : ι → BundleDistribution J Y F V)
    (hS : ∀ i, ∀ p ∈ BundleTest.waveFrontSet J (S i), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0) :
    (∑ i ∈ s, S i).bundlePullback f (fun p hp ↦
      (mem_iUnion₂.1 (BundleTest.waveFrontSet_sum_subset s S hp)).elim fun i ⟨_, hi⟩ ↦
        hS i p hi) =
      ∑ i ∈ s, (S i).bundlePullback f (hS i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact bundlePullback_zero f
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [bundlePullback_add f (hS i) fun p hp ↦
      (mem_iUnion₂.1 (BundleTest.waveFrontSet_sum_subset s S hp)).elim fun j ⟨_, hj⟩ ↦ hS j p hj,
      ih]

/-! ### Wave front sets -/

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
  -- Near `x`, the pullback is the local pullback of the cut-off frame `d`.
  rw [bundlePullback, BundleTest.isMicrolocallySmoothAt_glue_iff _ _ hd]
  refine BundleTest.IsMicrolocallySmoothAt.sum _ fun j _ ↦ ?_
  rw [mapCLM_eq_localOperatorDualCLM]
  refine BundleTest.IsMicrolocallySmoothAt.localOperatorDualCLM_mapLinearMap _ ?_
  refine isMicrolocallySmoothAt_pullback _ hξ fun η hη ↦ ?_
  rw [mapCLM_eq_localOperatorDualCLM]
  exact (hT η hη).localOperatorDualCLM_mapLinearMap _

include h in
/-- **The wave front set of the pullback** (Hörmander I, Theorem 8.2.4). Every covector in the
wave front set of `f^* T` is `η ∘ D f(x)` for a covector `η` at `f x` in the wave front set of `T`:

`WF(f^* T) ⊆ {(x, η ∘ D f(x)) | (f x, η) ∈ WF(T)}`. -/
theorem waveFrontSet_bundlePullback_subset :
    BundleTest.waveFrontSet I (T.bundlePullback f h) ⊆
      f.covectorPullback (BundleTest.waveFrontSet J T) := fun _ hp ↦
  f.mem_covectorPullback.2 <| BundleTest.waveFrontSet_subset_of_isMicrolocallySmoothAt
    (fun _ _ hξ ↦ isMicrolocallySmoothAt_bundlePullback f h hξ) hp

/-! ### Agreement with the pullback of sections -/

omit h [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] [MeasurableSpace E']
  [BorelSpace E'] in
/-- Contracting the distribution of the section `x ↦ u (f x)` of `f*V` with `f^* ε` gives the
distribution of the function `ε (u) ∘ f`. -/
private theorem mapCLM_dual_comp_ofSection [SigmaCompactSpace X] {ε : ∀ y, V y →L[ℝ] Trivial Y ℝ y}
    (hε : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial Y ℝ y) y (ε y)))
    {u : (y : Y) → V y}
    (hu : Continuous fun x ↦ TotalSpace.mk' F (E := (ContinuousMap.ofClass f) *ᵖ V) x (u (f x))) :
    mapCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := Trivial X ℝ)
        (Pullback.contMDiff_dual_comp f hε)
        (ofSection I F (W := (ContinuousMap.ofClass f) *ᵖ V) fun x ↦ u (f x)) =
      ofSection I ℝ (W := Trivial X ℝ) ((fun y ↦ (ε y (u y) : ℝ)) ∘ f) :=
  mapCLM_ofSection _ hu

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
      ofSection I F (W := (ContinuousMap.ofClass f) *ᵖ V) fun x ↦ u (f x) := by
  -- The section `x ↦ u (f x)` of `f*V` is continuous, read through the embedding of `f*V` into
  -- `X × V`.
  have huf :
      Continuous fun x ↦ TotalSpace.mk' F (E := (ContinuousMap.ofClass f) *ᵖ V) x (u (f x)) :=
    (inducing_pullbackTotalSpaceEmbedding F V (ContinuousMap.ofClass f)).continuous_iff.2
      (continuous_id.prodMk (hu.comp f.contMDiff.continuous))
  refine ((eq_bundlePullback_iff f hT).2 fun ε hε ↦ ?_).symm
  have hεu : Continuous fun y ↦ (ε y (u y) : ℝ) :=
    continuous_snd.comp ((Trivial.homeomorphProd Y ℝ).continuous.comp
      (hε.continuous.clm_bundle_apply hu))
  rw [mapCLM_dual_comp_ofSection f hε huf, pullback_congr (f := f) (mapCLM_ofSection hε hu),
    pullback_ofSection hεu]
  · intro p hp
    rw [← mapCLM_ofSection hε hu] at hp
    exact hT p (waveFrontSet_mapCLM_subset hε _ hp)

/-! ### Naturality -/

section Naturality

omit h in
/-- **The pullback commutes with multiplication by smooth functions.** For a smooth function `g` on
`Y`, `f^* (g T) = (g ∘ f) f^* T`. This is the bundle form of
`TauCeti.BundleDistribution.pullback_smulLeftDualCLM`. -/
theorem bundlePullback_smulLeftDualCLM (g : C^∞⟮J, Y; ℝ⟯)
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    bundlePullback (T := BundleTest.smulLeftDualCLM g T) f (fun p hp ↦
      hT p (BundleTest.waveFrontSet_smulLeftDualCLM_subset g T hp).1) =
      BundleTest.smulLeftDualCLM (g.comp f) (T.bundlePullback f hT) := by
  refine ((eq_bundlePullback_iff f _).2 fun ε hε ↦ ?_).symm
  have hεT : ∀ p ∈ BundleTest.waveFrontSet J (mapCLM hε T), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0 := fun p hp ↦ hT p (waveFrontSet_mapCLM_subset hε T hp)
  refine (mapCLM_smulLeftDualCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := Trivial X ℝ)
    (Pullback.contMDiff_dual_comp f hε) (g.comp f) _).trans ?_
  rw [mapCLM_bundlePullback f hT hε, ← pullback_smulLeftDualCLM g hεT]
  exact pullback_congr (mapCLM_smulLeftDualCLM hε g T).symm _ _

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : Y → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ y, AddCommGroup (V' y)] [∀ y, Module ℝ (V' y)] [∀ y, TopologicalSpace (V' y)]
  [∀ y, IsTopologicalAddGroup (V' y)] [∀ y, ContinuousSMul ℝ (V' y)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' J]

omit h in
/-- **The pullback commutes with bundle maps.** For a smooth section `A` of the Hom bundle
`Hom(V, V')`, `f^* (A T) = (A ∘ f) f^* T`, where `A ∘ f : x ↦ A (f x)` is the pulled-back bundle map
from `f*V` to `f*V'` (`Bundle.Pullback.contMDiff_hom_comp`). -/
theorem bundlePullback_mapCLM {A : ∀ y, V y →L[ℝ] V' y}
    (hA : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] F')) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F') (E := fun y ↦ V y →L[ℝ] V' y) y (A y)))
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0) :
    (mapCLM hA T).bundlePullback f (fun p hp ↦ hT p (waveFrontSet_mapCLM_subset hA T hp)) =
      mapCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := (ContinuousMap.ofClass f) *ᵖ V')
        (Pullback.contMDiff_hom_comp f hA) (T.bundlePullback f hT) := by
  refine ((eq_bundlePullback_iff f _).2 fun ε hε ↦ ?_).symm
  -- Contracting with `f^* ε` after `A ∘ f` is contracting with `f^* (ε ∘ A)`.
  have hεA := hε.clm_bundle_comp hA
  refine (mapCLM_comp _ _ _).trans <| (mapCLM_congr (V := (ContinuousMap.ofClass f) *ᵖ V)
    (W := Trivial X ℝ) _ (Pullback.contMDiff_dual_comp f hεA) (fun _ ↦ rfl) _).trans <|
    (mapCLM_bundlePullback f hT hεA).trans ?_
  exact pullback_congr (mapCLM_comp hA hε T).symm _ _

end Naturality

/-! ### Functoriality -/

section Functoriality

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The pullback along the identity.** Pulling a distributional section `T` of `V` back along the
identity of `Y` gives `T` itself, read in the pullback bundle `id*V` through the identification
`V y ≃ (id*V) y` of the fibres (`Bundle.Pullback.idEquiv`). This is the bundle form of
`TauCeti.BundleDistribution.pullback_id`. -/
theorem bundlePullback_id
    (hT : ∀ p ∈ BundleTest.waveFrontSet J T, ∀ y, (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯) y = p.proj →
      p.snd ∘L mfderiv J J (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯) y ≠ 0) :
    T.bundlePullback ContMDiffMap.id hT =
      mapCLM (V := V) (W := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
        Pullback.contMDiff_idEquiv T := by
  refine ((eq_bundlePullback_iff ContMDiffMap.id hT).2 fun ε hε ↦ ?_).symm
  rw [pullback_id]
  -- Contracting with `id^* ε` after the identity of the fibres is contracting with `ε`.
  refine (mapCLM_comp _ _ T).trans (mapCLM_congr _ hε (fun y ↦ ?_) T)
  ext v
  -- The fibres `(id*V) y` and `V y` are equal by definition, but the goal mixes them, so it is
  -- not type-correct at the transparency `rw` and `simp` use, so they fail; the type ascription
  -- `(_ :)` lets `Pullback.idEquiv_apply` be checked against it up to definitional unfolding.
  exact congrArg (ε y) (Pullback.idEquiv_apply (J := J) y v :)

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E'']
  [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless] [TopologicalSpace Z] [ChartedSpace H'' Z]
  [T2Space Z] [IsManifold K ∞ Z] [LindelofSpace Z]
  {W : Z → Type*} [TopologicalSpace (TotalSpace F W)]
  [∀ z, AddCommGroup (W z)] [∀ z, Module ℝ (W z)] [∀ z, TopologicalSpace (W z)]
  [∀ z, IsTopologicalAddGroup (W z)] [∀ z, ContinuousSMul ℝ (W z)]
  [FiberBundle F W] [VectorBundle ℝ F W] [ContMDiffVectorBundle ∞ F W K]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [MeasurableSpace E] [BorelSpace E] in
/-- If the wave front set of a distributional section `T` of `W` meets neither the normal set of
`g` nor that of `g ∘ f`, then the wave front set of `g^* T` does not meet the normal set of `f`, so
that `f^* (g^* T)` is defined. This is the bundle form of
`TauCeti.BundleDistribution.comp_mfderiv_ne_zero_of_comp_pullback`. -/
theorem comp_mfderiv_ne_zero_of_comp_bundlePullback (g : C^∞⟮J, Y; K, Z⟯)
    {T : BundleDistribution K Z F W}
    (hg : ∀ p ∈ BundleTest.waveFrontSet K T, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0)
    (hgf : ∀ p ∈ BundleTest.waveFrontSet K T, ∀ x, g.comp f x = p.proj →
      p.snd ∘L mfderiv I K (g.comp f) x ≠ 0) :
    ∀ p ∈ BundleTest.waveFrontSet J (T.bundlePullback g hg), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0 :=
  fun p hp ↦ g.comp_mfderiv_ne_zero_of_comp f hgf p (waveFrontSet_bundlePullback_subset g hg hp)

/-- **Composition of pullbacks** (Hörmander I, Theorem 8.2.4, for distributional sections of a
vector bundle). Let `f : X → Y` and `g : Y → Z` be smooth maps and `T` a distributional section of
a vector bundle `W` over `Z`. If the wave front set of `T` meets neither the normal set of `g` nor
that of `g ∘ f`, then the wave front set of `g^* T` does not meet the normal set of `f`
(`TauCeti.BundleDistribution.comp_mfderiv_ne_zero_of_comp_bundlePullback`), so that
`f^* (g^* T)` is defined, and

`(g ∘ f)^* T = f^* (g^* T)`,

the iterated pullback, a distributional section of `f*(g*W)`, being read in `(g ∘ f)*W` through
the identification of the fibres, both equal to `W (g (f x))` (`Bundle.Pullback.compEquiv`). This
is the bundle form of `TauCeti.BundleDistribution.pullback_comp`. -/
theorem bundlePullback_comp (g : C^∞⟮J, Y; K, Z⟯) {T : BundleDistribution K Z F W}
    (hg : ∀ p ∈ BundleTest.waveFrontSet K T, ∀ y, g y = p.proj → p.snd ∘L mfderiv J K g y ≠ 0)
    (hgf : ∀ p ∈ BundleTest.waveFrontSet K T, ∀ x, g.comp f x = p.proj →
      p.snd ∘L mfderiv I K (g.comp f) x ≠ 0) :
    T.bundlePullback (g.comp f) hgf =
      mapCLM (V := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ W))
        (W := (ContinuousMap.ofClass (g.comp f)) *ᵖ W) (Pullback.contMDiff_compEquiv g f)
        ((T.bundlePullback g hg).bundlePullback f
          (comp_mfderiv_ne_zero_of_comp_bundlePullback f g hg hgf)) := by
  have hf := comp_mfderiv_ne_zero_of_comp_bundlePullback f g hg hgf
  refine ((eq_bundlePullback_iff (g.comp f) hgf).2 fun ε hε ↦ ?_).symm
  -- The contraction `⟨T, ε⟩` satisfies the hypotheses of the composition of scalar pullbacks.
  have hg' : ∀ p ∈ BundleTest.waveFrontSet K (mapCLM hε T), ∀ y, g y = p.proj →
      p.snd ∘L mfderiv J K g y ≠ 0 := fun p hp ↦ hg p (waveFrontSet_mapCLM_subset hε T hp)
  have hf₀ : ∀ p ∈ BundleTest.waveFrontSet J
      (mapCLM (V := (ContinuousMap.ofClass g) *ᵖ W) (W := Trivial Y ℝ)
        (Pullback.contMDiff_dual_comp g hε) (T.bundlePullback g hg)), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0 := fun p hp ↦ hf p (waveFrontSet_mapCLM_subset _ _ hp)
  have hf' : ∀ p ∈ BundleTest.waveFrontSet J ((mapCLM hε T).pullback g hg'), ∀ x, f x = p.proj →
      p.snd ∘L mfderiv I J f x ≠ 0 := by
    rwa [← mapCLM_bundlePullback g hg hε]
  -- `(g ∘ f)^* ⟨T, ε⟩ = f^* (g^* ⟨T, ε⟩) = f^* ⟨g^* T, g^* ε⟩ = ⟨f^* (g^* T), f^* (g^* ε)⟩`.
  rw [pullback_comp g f hg' _,
    ← pullback_congr (f := f) (mapCLM_bundlePullback g hg hε) hf₀ hf',
    ← mapCLM_bundlePullback f hf (Pullback.contMDiff_dual_comp g hε)]
  -- Contracting with `(g ∘ f)^* ε` after the identity of the fibres is contracting with
  -- `f^* (g^* ε)`.
  refine (mapCLM_comp _ _ _).trans (mapCLM_congr _ _ (fun x ↦ ?_) _)
  ext v
  -- As in `bundlePullback_id`: the fibres `(f*(g*W)) x` and `((g ∘ f)*W) x` are equal by
  -- definition, so `Pullback.compEquiv_apply` closes the goal up to definitional unfolding.
  exact congrArg (ε (g (f x))) (Pullback.compEquiv_apply g f x v :)

end Functoriality

end BundleDistribution

end TauCeti
