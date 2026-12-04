/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Prod.FirstChernClass
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
public import TauCeti.Topology.VectorBundle.Complex.Structure.Prod
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import TauCeti.Topology.VectorBundle.Section

/-!
# The tangent and normal bundles of a pseudoholomorphic embedding

Let `f : M → N` be a pseudoholomorphic embedding of an almost complex manifold `(M, j)` into an
almost complex manifold `(N, J)`, for instance an embedded `J`-holomorphic curve `C` in an almost
complex four-manifold. Its tangent spaces are `J`-invariant, so `J` descends to a complex structure
`J_N` on the intrinsic normal bundle `N_f = f^* TN / df(TM)`
(`TauCeti.SmoothEmbedding.normalComplexStructure`). This file shows that the restricted tangent
bundle splits as a sum of complex vector bundles,

`f^* (TN, J) ≃ (TM, j) ⊕ (N_f, J_N)`,

and derives the corresponding identity of first Chern classes in `H²(M; ℤ)`.

**The splitting.** For a Riemannian metric on `TN`, every normal class `ν ∈ N_f` has a unique
representative `r(ν)` orthogonal to `df(TM)` (`TauCeti.SmoothEmbedding.normalRepresentative`), and

`(v, ν) ↦ df_x v + r(ν)`

is a real linear isomorphism `T_x M × (N_f)_x ≃ T_(f x) N`
(`TauCeti.SmoothEmbedding.tangentProdNormalEquiv`), the orthogonal splitting of the exact sequence
`0 → TM → f^* TN → N_f → 0`. When `J` is orthogonal for the metric, the orthogonal complement of
the `J`-invariant subspace `df(TM)` is `J`-invariant, so `r ∘ J_N = J ∘ r`, while the
Cauchy–Riemann equation gives `df ∘ j = J ∘ df`. So the splitting intertwines `j × J_N` with `J`
(`TauCeti.SmoothEmbedding.tangentProdNormalEquiv_apply_commute`) and is a complex linear
isomorphism of fibres (`TauCeti.SmoothEmbedding.tangentProdNormalComplexEquiv`). It is continuous
on total spaces (`TauCeti.SmoothEmbedding.continuous_tangentProdNormalComplexEquiv`), because the
tangent map of `f` and the orthogonal representatives are.

**First Chern classes.** Metrics for which `J` is orthogonal exist on a Hausdorff σ-compact `N`
(`TauCeti.SmoothAlmostComplexStructure.exists_contMDiffRiemannianMetric_compatible`). By
naturality of the first Chern class under complex linear bundle maps,

`c₁((TM, j) ⊕ (N_f, J_N)) = f^* c₁(TN, J)`

(`TauCeti.SmoothEmbedding.firstChernClass_prod_normal_eq_singularCohomologyMap`), with no
condition on the dimension of `M`. When `M` is a closed manifold of dimension at most two, such as
a closed Riemann surface, the Whitney sum formula
(`TauCeti.firstChernClass_prod_eq_add_of_finrank_le_two`) splits the left side:

`c₁(TM, j) + c₁(N_f, J_N) = f^* c₁(TN, J)`

(`TauCeti.SmoothEmbedding.firstChernClass_add_firstChernClass_normal_eq_singularCohomologyMap`).
This is the identity of characteristic classes behind the adjunction formula for an embedded
pseudoholomorphic curve `C` of genus `g` in a symplectic four-manifold with canonical class `κ`:
evaluated on the fundamental class of `C`, its left side is `(2 - 2g) + C · C` and its right side
is `-κ · C`. These evaluations are not made here.

## Main definitions

* `TauCeti.SmoothEmbedding.tangentProdNormalEquiv`: the orthogonal splitting
  `T_x M × (N_f)_x ≃ T_(f x) N`.
* `TauCeti.SmoothEmbedding.tangentProdNormalComplexEquiv`: the same splitting as a complex linear
  isomorphism of the fibres of `(TM, j) ⊕ (N_f, J_N)` and `f^* (TN, J)`.

## Main results

* `TauCeti.SmoothEmbedding.tangentProdNormalEquiv_apply_commute`: the splitting intertwines
  `j × J_N` with `J`.
* `TauCeti.SmoothEmbedding.continuous_tangentProdNormalComplexEquiv`: the complex splitting is
  continuous on total spaces.
* `TauCeti.SmoothEmbedding.firstChernClass_prod_normal_eq_singularCohomologyMap`:
  `c₁((TM, j) ⊕ (N_f, J_N)) = f^* c₁(TN, J)`.
* `TauCeti.SmoothEmbedding.firstChernClass_add_firstChernClass_normal_eq_singularCohomologyMap`:
  over a closed surface, `c₁(TM, j) + c₁(N_f, J_N) = f^* c₁(TN, J)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 2.6 (the adjunction formula).
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (naturality and the Whitney sum formula for Chern classes).
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

/-! ### The orthogonal splitting of the ambient tangent space -/

section Splitting

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  (f : SmoothEmbedding I I' n M N) (hn : n ≠ 0)

/-- **The orthogonal splitting of the ambient tangent space along an embedding**: the isomorphism
`T_x M × (N_f)_x ≃ T_(f x) N`, `(v, ν) ↦ df_x v + r(ν)`, where `r(ν)` is the representative of the
normal class `ν` orthogonal to the tangent range `df_x(T_x M)`. -/
def tangentProdNormalEquiv (x : M) :
    (TangentSpace I x × f.isImmersion.NormalSpace x hn) ≃L[ℝ] TangentSpace I' (f x) :=
  haveI : FiniteDimensional ℝ (TangentSpace I' (f x)) := inferInstanceAs (FiniteDimensional ℝ V)
  ((f.isImmersion.tangentSpaceEquivTangentRange x hn).prodCongr
    (f.normalSpaceOrthogonalComplementEquiv x hn)).trans
    (Submodule.prodEquivOfIsTopCompl _ _ (f.isImmersion.tangentRange x hn).isTopCompl_orthogonal)

@[simp]
theorem tangentProdNormalEquiv_apply (x : M)
    (p : TangentSpace I x × f.isImmersion.NormalSpace x hn) :
    f.tangentProdNormalEquiv hn x p = mfderiv I I' f x p.1 + f.normalRepresentative x hn p.2 := by
  simp [tangentProdNormalEquiv, Submodule.prodEquivOfIsTopCompl_apply, normalRepresentative_apply]

/-- The normal component of the inverse splitting of an ambient tangent vector is its normal
class. -/
@[simp]
theorem snd_tangentProdNormalEquiv_symm_apply (x : M) (w : TangentSpace I' (f x)) :
    ((f.tangentProdNormalEquiv hn x).symm w).2 = f.isImmersion.normalClass x hn w := by
  obtain ⟨p, rfl⟩ := (f.tangentProdNormalEquiv hn x).surjective w
  rw [ContinuousLinearEquiv.symm_apply_apply]
  simp

variable [IsManifold I ∞ M] [IsManifold I' ∞ N] {f hn} {j : SmoothAlmostComplexStructure I M}
  {J : SmoothAlmostComplexStructure I' N}

/-- **The splitting is complex linear.** If `f` is pseudoholomorphic at `x` and `J` is orthogonal
at `f x`, the splitting carries `(j v, J_N ν)` to `J (df_x v + r(ν))`. -/
theorem tangentProdNormalEquiv_apply_commute {x : M} (hf : IsPseudoholomorphicAt j J f x)
    (hJg : ∀ v w : TangentSpace I' (f x), inner ℝ (J (f x) v) (J (f x) w) = inner ℝ v w)
    (p : TangentSpace I x × f.isImmersion.NormalSpace x hn) :
    f.tangentProdNormalEquiv hn x (j x p.1, f.normalComplexStructureAt hn J x
        (mapsTo_tangentRange_of_isPseudoholomorphicAt hn hf) p.2) =
      J (f x) (f.tangentProdNormalEquiv hn x p) := by
  simp [hf.mfderiv_apply_commute, normalRepresentative_normalComplexStructureAt _ hJg]

end Splitting

/-! ### The complex splitting -/

section Complex

variable {E V P H G M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N]
  {n : ℕ∞ω} {f : SmoothEmbedding I I' n M N} (hn : n ≠ 0)
  {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' N} {k k' : ℕ∞}
  (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsPseudoholomorphic j J f)

section Metric

variable [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  (hJg : ∀ y (v w : TangentSpace I' y), inner ℝ (J y v) (J y w) = inner ℝ v w)

/-- **The complex splitting of the restricted tangent bundle of a pseudoholomorphic embedding**:
for a metric on `TN` for which `J` is orthogonal, the orthogonal splitting
`(v, ν) ↦ df_x v + r(ν)` as a complex linear isomorphism from the fibre of
`(TM, j) ⊕ (N_f, J_N)` at `x` to the fibre of `(TN, J)` at `f x`. -/
def tangentProdNormalComplexEquiv (x : M) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ((j.toContMDiff k).toContinuousComplexStructure.Fiber x ×
      (f.normalComplexStructure hn J hdim fun x ↦
        mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf.isPseudoholomorphicAt x)).Fiber x) ≃L[ℂ]
      (J.toContMDiff k').toContinuousComplexStructure.Fiber (f x) :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  Bundle.ContinuousComplexStructure.prodFiberEquivOfIntertwines _ _ _
    (f.tangentProdNormalEquiv hn) (fun x v ν ↦ by
      simpa only [ContMDiffAlmostComplexStructure.toContinuousComplexStructure_apply,
        SmoothAlmostComplexStructure.toContMDiff_apply, normalComplexStructure_apply] using
        tangentProdNormalEquiv_apply_commute (hf.isPseudoholomorphicAt x) (hJg (f x)) (v, ν)) x

/-- The complex splitting is `(v, ν) ↦ df_x v + r(ν)` on the underlying tangent vectors. -/
theorem fiberEquiv_tangentProdNormalComplexEquiv (x : M)
    (p : (j.toContMDiff k).toContinuousComplexStructure.Fiber x ×
      (letI := f.normalSpaceFiberBundle hn hdim
       letI := f.normalSpaceVectorBundle hn hdim
       (f.normalComplexStructure hn J hdim fun x ↦
        mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf.isPseudoholomorphicAt x)).Fiber x)) :
    (J.toContMDiff k').toContinuousComplexStructure.fiberEquiv (f x)
        (tangentProdNormalComplexEquiv hn hdim hf hJg x p) =
      mfderiv I I' f x ((j.toContMDiff k).toContinuousComplexStructure.fiberEquiv x p.1) +
        f.normalRepresentative x hn
          (letI := f.normalSpaceFiberBundle hn hdim
           letI := f.normalSpaceVectorBundle hn hdim
           (f.normalComplexStructure hn J hdim fun x ↦
            mapsTo_tangentRange_of_isPseudoholomorphicAt hn
              (hf.isPseudoholomorphicAt x)).fiberEquiv x p.2) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  exact (Bundle.ContinuousComplexStructure.fiberEquiv_prodFiberEquivOfIntertwines _ _ _ _ _ x
    p).trans (f.tangentProdNormalEquiv_apply hn x _)

variable [IsContMDiffRiemannianBundle I' 0 V (fun y : N ↦ TangentSpace I' y)]
  (G₁ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ E = 2 * finrank ℂ G₁)]
  (G₂ : Type*) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ P = 2 * finrank ℂ G₂)]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ V = 2 * finrank ℂ G')]

/-- The complex splitting is continuous on total spaces, from `(TM, j) ⊕ (N_f, J_N)` to
`(TN, J)` over `f`, for a continuous metric on `TN` and any complex model fibres. -/
theorem continuous_tangentProdNormalComplexEquiv :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    Continuous fun p : TotalSpace (G₁ × G₂) ((j.toContMDiff k).toContinuousComplexStructure.Fiber ×ᵇ
        (f.normalComplexStructure hn J hdim fun x ↦
          mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf.isPseudoholomorphicAt x)).Fiber) ↦
      TotalSpace.mk' G' (f p.proj)
        (tangentProdNormalComplexEquiv (k' := k') hn hdim hf hJg p.proj p.snd) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hn₁ : (0 : ℕ∞ω) + 1 ≤ n := by
    rw [zero_add]
    exact ENat.one_le_iff_ne_zero_withTop.2 hn
  refine Bundle.ContinuousComplexStructure.continuous_prodFiberEquivOfIntertwines _ _ _ _ _
    G₁ G₂ G' ?_
  -- On the real bundles the splitting is the sum of the tangent map of `f` and the orthogonal
  -- representatives, read off the two factors of `TM ⊕ N_f`.
  have hd := (FiberBundle.Prod.isInducing_diag E (TangentSpace I : M → Type)
    P (fun x ↦ f.isImmersion.NormalSpace x hn)).continuous
  simp only [tangentProdNormalEquiv_apply]
  refine Continuous.add_totalSpace ℝ ?_ ?_
  · exact (f.contMDiff.continuous_tangentMap (by simpa using hn₁)).comp (continuous_fst.comp hd)
  · exact (f.contMDiff_normalRepresentative (m := 0) hn hn₁ hdim).continuous.comp
      (continuous_snd.comp hd)

end Metric

variable [T2Space N] [SigmaCompactSpace N]
  (G₁ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ E = 2 * finrank ℂ G₁)]
  (G₂ : Type*) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ P = 2 * finrank ℂ G₂)]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ V = 2 * finrank ℂ G')]

/-- **The first Chern class of the restricted tangent bundle of a pseudoholomorphic embedding**:
for a pseudoholomorphic embedding `f : (M, j) → (N, J)` into a Hausdorff σ-compact manifold,
`c₁((TM, j) ⊕ (N_f, J_N)) = f^* c₁(TN, J)` in `H²(M; ℤ)`, for any complex model fibres. -/
theorem firstChernClass_prod_normal_eq_singularCohomologyMap :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    firstChernClass (G₁ × G₂) ((j.toContMDiff k).toContinuousComplexStructure.Fiber ×ᵇ
        (f.normalComplexStructure hn J hdim fun x ↦
          mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf.isPseudoholomorphicAt x)).Fiber) =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2
        (firstChernClass G' (J.toContMDiff k').toContinuousComplexStructure.Fiber) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  -- An auxiliary metric on `TN` for which `J` is orthogonal gives the complex splitting.
  obtain ⟨g, hg⟩ := J.exists_contMDiffRiemannianMetric_compatible (n := 0)
  let : RiemannianBundle (fun y : N ↦ TangentSpace I' y) := ⟨g.toRiemannianMetric⟩
  have := Bundle.instIsContMDiffRiemannianBundle g
  exact firstChernClass_eq_singularCohomologyMap_of_fiberwise
    (continuous_tangentProdNormalComplexEquiv hn hdim hf hg G₁ G₂ G')

end Complex

/-! ### The Whitney sum formula over a surface -/

section Surface

variable {E V P G M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace G] {I' : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N] [T2Space N] [SigmaCompactSpace N]
  {n : ℕ∞ω} {f : SmoothEmbedding 𝓘(ℝ, E) I' n M N} (hn : n ≠ 0)
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {J : SmoothAlmostComplexStructure I' N}
  {k k' : ℕ∞} (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsPseudoholomorphic j J f)
  (G₁ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ E = 2 * finrank ℂ G₁)]
  (G₂ : Type*) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ P = 2 * finrank ℂ G₂)]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ V = 2 * finrank ℂ G')]

/-- **Tangent and normal first Chern classes of an embedded pseudoholomorphic curve.** For a
`C²` pseudoholomorphic embedding `f : (M, j) → (N, J)` of a closed manifold `M` of dimension at
most two, such as a closed Riemann surface, into a Hausdorff σ-compact manifold,
`c₁(TM, j) + c₁(N_f, J_N) = f^* c₁(TN, J)` in `H²(M; ℤ)`. -/
theorem firstChernClass_add_firstChernClass_normal_eq_singularCohomologyMap
    (hE : finrank ℝ E ≤ 2) (hn₂ : 1 + 1 ≤ n) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    firstChernClass G₁ (j.toContMDiff k).toContinuousComplexStructure.Fiber +
        firstChernClass G₂ (f.normalComplexStructure hn J hdim fun x ↦
          mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf.isPseudoholomorphicAt x)).Fiber =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2
        (firstChernClass G' (J.toContMDiff k').toContinuousComplexStructure.Fiber) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  rw [← firstChernClass_prod_normal_eq_singularCohomologyMap (k := k) hn hdim hf G₁ G₂ G']
  -- Both summands are `C¹` as real vector bundles: their complex structures are `C¹` sections of
  -- the endomorphism bundles of the `C¹` bundles `TM` and `N_f`.
  have hj : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x
        ((j.toContMDiff k).toContinuousComplexStructure x)) :=
    (j.toEndomorphism.contMDiff.of_le (by simp)).congr fun x ↦ by
      congr 1
      ext v
      exact (ContMDiffAlmostComplexStructure.toContinuousComplexStructure_apply _ x v).trans
        (SmoothAlmostComplexStructure.toContMDiff_apply j k x v)
  have := TangentBundle.contMDiffVectorBundle (n := 1) (I := 𝓘(ℝ, E)) (M := M)
  have := (j.toContMDiff k).toContinuousComplexStructure.contMDiffVectorBundle_fiber G₁ hj
  have := f.normalSpaceContMDiffVectorBundle (m := 1) hn hn₂ hdim
  have := (f.normalComplexStructure hn J hdim fun x ↦
      mapsTo_tangentRange_of_isPseudoholomorphicAt hn
        (hf.isPseudoholomorphicAt x)).contMDiffVectorBundle_fiber G₂
    ((f.contMDiff_normalComplexStructureAt_hom_bundle (m := 1) hn J hn₂ hdim _).congr fun x ↦ by
      congr 1
      ext ν
      exact normalComplexStructure_apply f hn J hdim _ x ν)
  exact (firstChernClass_prod_eq_add_of_finrank_le_two (n := 1) hE).symm

end Surface

end TauCeti.SmoothEmbedding
