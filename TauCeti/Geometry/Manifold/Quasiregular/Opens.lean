/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Quasiregular.HilbertSchmidtDistortion
public import TauCeti.Geometry.Manifold.Quasiregular.InnerDistortion
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Measure.Opens
import TauCeti.Geometry.Manifold.Quasiregular.ContMDiff
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Orientation
import TauCeti.Geometry.Manifold.Sobolev.Map.Opens
import TauCeti.Topology.Sets.OpenCover

/-!
# Restriction and locality of quasiregular maps

Let `f : M → N` be a map of oriented Riemannian manifolds of dimension `n ≥ 1`, and let `U ⊆ M` be
open, with the restricted metric (`TauCeti.Manifold.instRiemannianBundleOpen`) and the restricted
orientation (`TauCeti.Manifold.Orientation.restrict`). The restriction of `f` to `U` has at most the
distortions of `f`:

    K_O(f|_U) ≤ K_O(f),   K_I(f|_U) ≤ K_I(f),   K(f|_U) ≤ K(f),   K_S(f|_U) ≤ K_S(f).

So the restriction of a `K`-quasiregular map is `K`-quasiregular. At `x ∈ U` the weak differential
of `f|_U` is that of `f`, read through the identification of the tangent spaces of `U` and `M`,
which is an orientation-preserving isometry, so the pointwise distortions agree.

Conversely, `K`-quasiregularity is local: between boundaryless manifolds, for `1 ≤ K`, a map is
`K`-quasiregular when every point has an open neighbourhood on which it is. For an open cover
`(U i)` of `M` the outer distortion is computed on the cover,

    K_O(f) = max(1, sup_i K_O(f|_{U i})),

the maximum mattering only for the empty cover of the empty manifold, and likewise for the inner,
maximal and Hilbert–Schmidt distortions. The cover may be uncountable and `M` need not be second
countable. Quasiregularity without a fixed constant is not local: the shear
`(x, y) ↦ (x, y + x³/3)` of `ℝ²` is quasiregular on every vertical strip `{|x| < R}`, with a
constant growing with `R`, but not on `ℝ²`. It is local for finite covers, and hence on compact
manifolds.

## Main results

* `TauCeti.Manifold.weakMFDerivDistortion_comp_subtypeVal_le`,
  `TauCeti.Manifold.weakMFDerivDistortion_le_iff_of_iSup_eq_top`: restriction and locality for the
  distortion measured by any pointwise quantity that agrees on `U` and on `M`.
* `TauCeti.Manifold.Orientation.outerDistortion_comp_subtypeVal_le`,
  `TauCeti.Manifold.Orientation.innerDistortion_comp_subtypeVal_le`,
  `TauCeti.Manifold.Orientation.maximalDistortion_comp_subtypeVal_le`,
  `TauCeti.Manifold.Orientation.hilbertSchmidtDistortion_comp_subtypeVal_le`: restriction does not
  increase the distortions.
* `ContMDiffOn.outerDistortion_comp_subtypeVal_le_iff`: the outer distortion on `U` of a map that is
  `C¹` on `U` is the least bound, at least one, of its pointwise outer distortions on `U`.
* `ContMDiffOn.innerDistortion_comp_subtypeVal_le_iff`: the same for the inner distortion, when the
  map is quasiregular on `U`.
* `TauCeti.IsKQuasiregularMap.comp_subtypeVal`, `TauCeti.IsQuasiregularMap.comp_subtypeVal`: the
  restriction of a quasiregular map is quasiregular, with the same constant.
* `TauCeti.Manifold.Orientation.outerDistortion_le_iff_of_iSup_eq_top`,
  `TauCeti.Manifold.Orientation.outerDistortion_eq_max_one_iSup_of_iSup_eq_top`: the outer
  distortion is computed on an open cover. The inner, maximal and Hilbert–Schmidt distortions have
  the analogous results.
* `TauCeti.isKQuasiregularMap_iff_of_iSup_eq_top`,
  `TauCeti.isKQuasiregularMap_iff_forall_exists_opens`: `K`-quasiregularity is local.
* `TauCeti.isQuasiregularMap_iff_of_iSup_eq_top`,
  `TauCeti.isQuasiregularMap_iff_forall_exists_opens`: quasiregularity is local for finite covers,
  and on compact manifolds.

## References

* S. Rickman, *Quasiregular Mappings*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 26,
  Springer, 1993, Ch. I.
-/

public section

open Bundle Filter MeasureTheory TopologicalSpace
open scoped ENNReal Manifold TauCeti

namespace TauCeti

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} {oM : Manifold.Orientation I M (Fin n)}
  {oN : Manifold.Orientation J N (Fin n)} {K : ℝ} {f : M → N}

namespace Manifold

/-! ### Distortions measured by a pointwise quantity -/

section WeakMFDerivDistortion

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {q : ∀ x, (TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) → ℝ≥0∞}

omit [FiniteDimensional ℝ F] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] in
/-- **Restriction does not increase a distortion.** Let `q` and `qU` be pointwise quantities of
linear maps on the tangent spaces of `M` and of an open set `U`, which agree under the
identification of the tangent spaces. The distortion of `f|_U` measured by `qU` is at most that of
`f` measured by `q`. -/
theorem weakMFDerivDistortion_comp_subtypeVal_le {U : Opens M}
    {qU : ∀ x : U, (TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) → ℝ≥0∞}
    (hq : ∀ (x : U) (A : TangentSpace I (x : M) →L[ℝ] TangentSpace J (f x)),
      qU x (A.comp (mfderiv I I ((↑) : U → M) x)).toLinearMap = q x A.toLinearMap) :
    weakMFDerivDistortion I J n (f ∘ ((↑) : U → M)) qU ≤ weakMFDerivDistortion I J n f q := by
  by_cases h : IsSobolevMap I J n f ∧ ∃ Df, HasWeakMFDerivMap I J f Df
  swap
  · rw [weakMFDerivDistortion_eq_top h]
    exact le_top
  obtain ⟨hf, Df, hDf⟩ := h
  refine (weakMFDerivDistortion_le_iff (hf.comp_subtypeVal U) (hDf.comp_subtypeVal U)).2
    ⟨one_le_weakMFDerivDistortion, ?_⟩
  filter_upwards [tendsto_subtypeVal_ae U ((weakMFDerivDistortion_le_iff hf hDf).1 le_rfl).2]
    with x hx
  exact (hq x (Df x)).le.trans hx

omit [FiniteDimensional ℝ F] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] in
/-- **A distortion on an open cover.** Between boundaryless manifolds, let the open sets `U i` cover
`M`, and let `q` and `qU i` be pointwise quantities of linear maps on the tangent spaces of `M` and
of `U i`, which agree under the identification of the tangent spaces. The distortion of `f` measured
by `q` is at most `C` exactly when `1 ≤ C` and the distortion of each `f|_{U i}` measured by `qU i`
is at most `C`. -/
theorem weakMFDerivDistortion_le_iff_of_iSup_eq_top [I.Boundaryless] [J.Boundaryless]
    {ι : Type*} {U : ι → Opens M} (hU : iSup U = ⊤)
    {qU : ∀ i, ∀ x : U i, (TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) → ℝ≥0∞}
    (hq : ∀ i, ∀ (x : U i) (A : TangentSpace I (x : M) →L[ℝ] TangentSpace J (f x)),
      qU i x (A.comp (mfderiv I I ((↑) : U i → M) x)).toLinearMap = q x A.toLinearMap)
    {C : ℝ≥0∞} :
    weakMFDerivDistortion I J n f q ≤ C ↔
      1 ≤ C ∧ ∀ i, weakMFDerivDistortion I J n (f ∘ ((↑) : U i → M)) (qU i) ≤ C := by
  refine ⟨fun h ↦ ⟨one_le_weakMFDerivDistortion.trans h,
    fun i ↦ (weakMFDerivDistortion_comp_subtypeVal_le (hq i)).trans h⟩, fun ⟨hC, h⟩ ↦ ?_⟩
  rcases eq_or_ne C ⊤ with rfl | hCtop
  · exact le_top
  -- Each restriction has finite distortion, so it is Sobolev and has a weak differential.
  have hS (i : ι) : IsSobolevMap I J n (f ∘ ((↑) : U i → M)) ∧
      ∃ D, HasWeakMFDerivMap I J (f ∘ ((↑) : U i → M)) D := by
    by_contra hi
    exact hCtop (top_le_iff.1 ((weakMFDerivDistortion_eq_top hi).ge.trans (h i)))
  choose hSi D hD using hS
  have hf : IsSobolevMap I J n f := (isSobolevMap_iff_of_iSup_eq_top hU).2 hSi
  -- The weak differentials of the restrictions glue to one of `f`.
  obtain ⟨Df, hDf, hae⟩ := exists_hasWeakMFDerivMap_of_iSup_eq_top hf.continuous hU hD
  refine (weakMFDerivDistortion_le_iff hf hDf).2 ⟨hC, (ae_iff_of_iSup_eq_top hU).2 fun i ↦ ?_⟩
  filter_upwards [hae i, ((weakMFDerivDistortion_le_iff (hSi i) (hD i)).1 (h i)).2] with x hx hxC
  rw [← hx] at hxC
  exact (hq i x (Df x)).ge.trans hxC

end WeakMFDerivDistortion

end Manifold

namespace Manifold.Orientation

/-! ### Pointwise distortions of the restriction -/

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [FiniteDimensional ℝ F] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] in
/-- The differential of the inclusion of `U` is the identification of the tangent spaces. -/
private theorem toLinearMap_comp_mfderiv_subtypeVal {U : Opens M} (x : U)
    (A : TangentSpace I (x : M) →L[ℝ] TangentSpace J (f x)) :
    (A.comp (mfderiv I I ((↑) : U → M) x)).toLinearMap =
      A.toLinearMap ∘ₗ (Manifold.tangentSpaceOpenLinearIsometryEquiv (I := I) U x :
        TangentSpace I x →ₗ[ℝ] TangentSpace I (x : M)) :=
  LinearMap.ext fun v ↦ by simp [Manifold.tangentSpaceOpenEquiv_apply]

/-- At `x ∈ U`, the pointwise outer distortion of `A` read on `U` is that of `A` on `M`. -/
private theorem outerDistortion_comp_mfderiv_subtypeVal {U : Opens M} (x : U)
    (A : TangentSpace I (x : M) →L[ℝ] TangentSpace J (f x)) :
    letI := (oM.restrict U).fact_finrank_tangentSpace x
    letI := oM.fact_finrank_tangentSpace x
    letI := oN.fact_finrank_tangentSpace (f x)
    ((oM.restrict U).orientationAt x).outerDistortion (oN.orientationAt (f x))
        (A.comp (mfderiv I I ((↑) : U → M) x)).toLinearMap =
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x)) A.toLinearMap := by
  let := (oM.restrict U).fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rw [toLinearMap_comp_mfderiv_subtypeVal]
  exact _root_.Orientation.outerDistortion_comp_linearIsometryEquiv _ _ _ _
    (orientedJacobian_tangentSpaceOpenLinearIsometryEquiv x) _

/-- At `x ∈ U`, the pointwise inner distortion of `A` read on `U` is that of `A` on `M`. -/
private theorem innerDistortion_comp_mfderiv_subtypeVal {U : Opens M} (x : U)
    (A : TangentSpace I (x : M) →L[ℝ] TangentSpace J (f x)) :
    letI := (oM.restrict U).fact_finrank_tangentSpace x
    letI := oM.fact_finrank_tangentSpace x
    letI := oN.fact_finrank_tangentSpace (f x)
    ((oM.restrict U).orientationAt x).innerDistortion (oN.orientationAt (f x))
        (A.comp (mfderiv I I ((↑) : U → M) x)).toLinearMap =
      (oM.orientationAt x).innerDistortion (oN.orientationAt (f x)) A.toLinearMap := by
  let := (oM.restrict U).fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rw [toLinearMap_comp_mfderiv_subtypeVal]
  exact _root_.Orientation.innerDistortion_comp_linearIsometryEquiv _ _ _ _
    (orientedJacobian_tangentSpaceOpenLinearIsometryEquiv x) _

/-- At `x ∈ U`, the pointwise Hilbert–Schmidt distortion of `A` read on `U` is that of `A` on
`M`. -/
private theorem hilbertSchmidtDistortion_comp_mfderiv_subtypeVal {U : Opens M} (x : U)
    (A : TangentSpace I (x : M) →L[ℝ] TangentSpace J (f x)) :
    letI := (oM.restrict U).fact_finrank_tangentSpace x
    letI := oM.fact_finrank_tangentSpace x
    letI := oN.fact_finrank_tangentSpace (f x)
    ((oM.restrict U).orientationAt x).hilbertSchmidtDistortion (oN.orientationAt (f x))
        (A.comp (mfderiv I I ((↑) : U → M) x)).toLinearMap =
      (oM.orientationAt x).hilbertSchmidtDistortion (oN.orientationAt (f x)) A.toLinearMap := by
  let := (oM.restrict U).fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rw [toLinearMap_comp_mfderiv_subtypeVal]
  exact _root_.Orientation.hilbertSchmidtDistortion_comp_linearIsometryEquiv _ _ _ _
    (orientedJacobian_tangentSpaceOpenLinearIsometryEquiv x) _

/-! ### Restriction -/

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [NeZero n]

/-- **Restriction does not increase the outer distortion.** `K_O(f|_U) ≤ K_O(f)` for every open
`U ⊆ M`, with the restricted metric and orientation on `U`. -/
theorem outerDistortion_comp_subtypeVal_le (U : Opens M) :
    (oM.restrict U).outerDistortion oN (f ∘ ((↑) : U → M)) ≤ oM.outerDistortion oN f := by
  rw [outerDistortion_def, outerDistortion_def]
  exact weakMFDerivDistortion_comp_subtypeVal_le outerDistortion_comp_mfderiv_subtypeVal

end Manifold.Orientation

open Manifold.Orientation

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [NeZero n]

/-- **Restriction.** The restriction of a `K`-quasiregular map to an open set `U`, with the
restricted metric and orientation, is `K`-quasiregular. -/
theorem IsKQuasiregularMap.comp_subtypeVal (hf : IsKQuasiregularMap oM oN K f) (U : Opens M) :
    IsKQuasiregularMap (oM.restrict U) oN K (f ∘ ((↑) : U → M)) :=
  isKQuasiregularMap_iff_outerDistortion_le_ofReal.2 <|
    (outerDistortion_comp_subtypeVal_le U).trans
      (isKQuasiregularMap_iff_outerDistortion_le_ofReal.1 hf)

/-- The restriction of a quasiregular map to an open set `U`, with the restricted metric and
orientation, is quasiregular. -/
theorem IsQuasiregularMap.comp_subtypeVal (hf : IsQuasiregularMap oM oN f) (U : Opens M) :
    IsQuasiregularMap (oM.restrict U) oN (f ∘ ((↑) : U → M)) :=
  let ⟨_, h⟩ := isQuasiregularMap_iff.1 hf
  (h.comp_subtypeVal U).isQuasiregularMap

namespace Manifold.Orientation

/-- **Restriction does not increase the inner distortion.** `K_I(f|_U) ≤ K_I(f)` for every open
`U ⊆ M`, with the restricted metric and orientation on `U`. -/
theorem innerDistortion_comp_subtypeVal_le (U : Opens M) :
    (oM.restrict U).innerDistortion oN (f ∘ ((↑) : U → M)) ≤ oM.innerDistortion oN f := by
  by_cases hf : IsQuasiregularMap oM oN f
  swap
  · rw [innerDistortion_eq_top_of_not_isQuasiregularMap hf]
    exact le_top
  rw [hf.innerDistortion_eq_weakMFDerivDistortion,
    (hf.comp_subtypeVal U).innerDistortion_eq_weakMFDerivDistortion]
  exact weakMFDerivDistortion_comp_subtypeVal_le fun x A ↦
    congrArg ENNReal.ofReal (innerDistortion_comp_mfderiv_subtypeVal x A)

/-- **Restriction does not increase the maximal distortion.** `K(f|_U) ≤ K(f)` for every open
`U ⊆ M`, with the restricted metric and orientation on `U`. -/
theorem maximalDistortion_comp_subtypeVal_le (U : Opens M) :
    (oM.restrict U).maximalDistortion oN (f ∘ ((↑) : U → M)) ≤ oM.maximalDistortion oN f := by
  rw [maximalDistortion_def, maximalDistortion_def]
  exact max_le_max (outerDistortion_comp_subtypeVal_le U) (innerDistortion_comp_subtypeVal_le U)

/-- **Restriction does not increase the Hilbert–Schmidt distortion.** `K_S(f|_U) ≤ K_S(f)` for every
open `U ⊆ M`, with the restricted metric and orientation on `U`. -/
theorem hilbertSchmidtDistortion_comp_subtypeVal_le (U : Opens M) :
    (oM.restrict U).hilbertSchmidtDistortion oN (f ∘ ((↑) : U → M)) ≤
      oM.hilbertSchmidtDistortion oN f := by
  rw [hilbertSchmidtDistortion_def, hilbertSchmidtDistortion_def]
  exact weakMFDerivDistortion_comp_subtypeVal_le hilbertSchmidtDistortion_comp_mfderiv_subtypeVal

omit [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- The differential of `f|_U` is that of `f`, read through the differential of the inclusion. -/
private theorem mfderiv_comp_subtypeVal {U : Opens M} (x : U) :
    mfderiv I J (f ∘ ((↑) : U → M)) x =
      (mfderiv I J f x).comp (mfderiv I I ((↑) : U → M) x) :=
  ContinuousLinearMap.ext fun v ↦ (Manifold.mfderiv_comp_subtype_val_apply v).trans
    (congrArg (mfderiv I J f x) (Manifold.mfderiv_subtype_val_apply x v).symm)

/-- For a map `f` that is `C¹` on an open set `U`, the outer distortion of `f|_U` is at most `C`
exactly when `1 ≤ C` and the pointwise outer distortion of `df_x` is at most `C` at every point `x`
of `U`. -/
theorem _root_.ContMDiffOn.outerDistortion_comp_subtypeVal_le_iff
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] {U : Opens M}
    (hf : ContMDiffOn I J 1 f U) {C : ℝ≥0∞} :
    (oM.restrict U).outerDistortion oN (f ∘ ((↑) : U → M)) ≤ C ↔ 1 ≤ C ∧ ∀ x ∈ U,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x))
        (mfderiv I J f x).toLinearMap ≤ C := by
  have hfU : ContMDiff I J 1 (f ∘ ((↑) : U → M)) :=
    hf.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property
  have key (x : U) :=
    outerDistortion_comp_mfderiv_subtypeVal (oM := oM) (oN := oN) x (mfderiv I J f x)
  simp only [← mfderiv_comp_subtypeVal] at key
  rw [hfU.outerDistortion_le_iff]
  exact and_congr_right fun _ ↦ ⟨fun h x hx ↦ (key ⟨x, hx⟩).ge.trans (h ⟨x, hx⟩),
    fun h x ↦ (key x).le.trans (h x x.property)⟩

/-- For a map `f` that is `C¹` on an open set `U` and quasiregular there, the inner distortion of
`f|_U` is at most `C` exactly when `1 ≤ C` and the pointwise inner distortion of `df_x` is at most
`C` at every point `x` of `U`. -/
theorem _root_.ContMDiffOn.innerDistortion_comp_subtypeVal_le_iff
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] {U : Opens M}
    (hf : ContMDiffOn I J 1 f U)
    (hfK : IsQuasiregularMap (oM.restrict U) oN (f ∘ ((↑) : U → M))) {C : ℝ≥0∞} :
    (oM.restrict U).innerDistortion oN (f ∘ ((↑) : U → M)) ≤ C ↔ 1 ≤ C ∧ ∀ x ∈ U,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ENNReal.ofReal ((oM.orientationAt x).innerDistortion (oN.orientationAt (f x))
        (mfderiv I J f x).toLinearMap) ≤ C := by
  have hfU : ContMDiff I J 1 (f ∘ ((↑) : U → M)) :=
    hf.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property
  have key (x : U) := congrArg ENNReal.ofReal
    (innerDistortion_comp_mfderiv_subtypeVal (oM := oM) (oN := oN) x (mfderiv I J f x))
  simp only [← mfderiv_comp_subtypeVal] at key
  rw [hfU.innerDistortion_le_iff hfK]
  exact and_congr_right fun _ ↦ ⟨fun h x hx ↦ (key ⟨x, hx⟩).ge.trans (h ⟨x, hx⟩),
    fun h x ↦ (key x).le.trans (h x x.property)⟩

/-! ### Locality -/

variable [I.Boundaryless] [J.Boundaryless]

/-- **The outer distortion on an open cover.** Between boundaryless manifolds, for open sets `U i`
covering `M`, `K_O(f) ≤ C` exactly when `1 ≤ C` and `K_O(f|_{U i}) ≤ C` for every `i`. -/
theorem outerDistortion_le_iff_of_iSup_eq_top {ι : Type*} {U : ι → Opens M} (hU : iSup U = ⊤)
    {C : ℝ≥0∞} :
    oM.outerDistortion oN f ≤ C ↔
      1 ≤ C ∧ ∀ i, (oM.restrict (U i)).outerDistortion oN (f ∘ ((↑) : U i → M)) ≤ C := by
  simp only [outerDistortion_def]
  exact weakMFDerivDistortion_le_iff_of_iSup_eq_top hU
    fun i ↦ outerDistortion_comp_mfderiv_subtypeVal

/-- **The outer distortion is computed on an open cover.** Between boundaryless manifolds, for open
sets `U i` covering `M`, `K_O(f) = max(1, sup_i K_O(f|_{U i}))`. The maximum with one matters only
when the cover is empty. -/
theorem outerDistortion_eq_max_one_iSup_of_iSup_eq_top {ι : Type*} {U : ι → Opens M}
    (hU : iSup U = ⊤) :
    oM.outerDistortion oN f =
      max 1 (⨆ i, (oM.restrict (U i)).outerDistortion oN (f ∘ ((↑) : U i → M))) :=
  eq_of_forall_ge_iff fun C ↦ by
    rw [outerDistortion_le_iff_of_iSup_eq_top hU, max_le_iff, iSup_le_iff]

/-- **The inner distortion on an open cover.** Between boundaryless manifolds, for open sets `U i`
covering `M`, `K_I(f) ≤ C` exactly when `1 ≤ C` and `K_I(f|_{U i}) ≤ C` for every `i`. -/
theorem innerDistortion_le_iff_of_iSup_eq_top {ι : Type*} {U : ι → Opens M} (hU : iSup U = ⊤)
    {C : ℝ≥0∞} :
    oM.innerDistortion oN f ≤ C ↔
      1 ≤ C ∧ ∀ i, (oM.restrict (U i)).innerDistortion oN (f ∘ ((↑) : U i → M)) ≤ C := by
  refine ⟨fun h ↦ ⟨one_le_innerDistortion.trans h,
    fun i ↦ (innerDistortion_comp_subtypeVal_le (U i)).trans h⟩, fun ⟨hC, h⟩ ↦ ?_⟩
  rcases eq_or_ne C ⊤ with rfl | hCtop
  · exact le_top
  -- The outer distortions of the restrictions are bounded by `C ^ (n - 1)`.
  have hq (i : ι) : IsQuasiregularMap (oM.restrict (U i)) oN (f ∘ ((↑) : U i → M)) :=
    isQuasiregularMap_iff_innerDistortion_lt_top.2 ((h i).trans_lt hCtop.lt_top)
  have hf : IsQuasiregularMap oM oN f :=
    isQuasiregularMap_iff_outerDistortion_lt_top.2 <| lt_of_le_of_lt
      ((outerDistortion_le_iff_of_iSup_eq_top hU).2 ⟨one_le_pow₀ hC, fun i ↦
        (hq i).outerDistortion_le_innerDistortion_pow.trans (pow_le_pow_left (h i) (n - 1))⟩)
      (ENNReal.pow_lt_top hCtop.lt_top)
  rw [hf.innerDistortion_eq_weakMFDerivDistortion]
  refine (weakMFDerivDistortion_le_iff_of_iSup_eq_top hU fun i x A ↦ ?_).2
    ⟨hC, fun i ↦ (hq i).innerDistortion_eq_weakMFDerivDistortion.ge.trans (h i)⟩
  exact congrArg ENNReal.ofReal (innerDistortion_comp_mfderiv_subtypeVal x A)

/-- **The inner distortion is computed on an open cover.** Between boundaryless manifolds, for open
sets `U i` covering `M`, `K_I(f) = max(1, sup_i K_I(f|_{U i}))`. -/
theorem innerDistortion_eq_max_one_iSup_of_iSup_eq_top {ι : Type*} {U : ι → Opens M}
    (hU : iSup U = ⊤) :
    oM.innerDistortion oN f =
      max 1 (⨆ i, (oM.restrict (U i)).innerDistortion oN (f ∘ ((↑) : U i → M))) :=
  eq_of_forall_ge_iff fun C ↦ by
    rw [innerDistortion_le_iff_of_iSup_eq_top hU, max_le_iff, iSup_le_iff]

/-- **The maximal distortion on an open cover.** Between boundaryless manifolds, for open sets `U i`
covering `M`, `K(f) ≤ C` exactly when `1 ≤ C` and `K(f|_{U i}) ≤ C` for every `i`. -/
theorem maximalDistortion_le_iff_of_iSup_eq_top {ι : Type*} {U : ι → Opens M} (hU : iSup U = ⊤)
    {C : ℝ≥0∞} :
    oM.maximalDistortion oN f ≤ C ↔
      1 ≤ C ∧ ∀ i, (oM.restrict (U i)).maximalDistortion oN (f ∘ ((↑) : U i → M)) ≤ C := by
  simp only [maximalDistortion_def, max_le_iff, outerDistortion_le_iff_of_iSup_eq_top hU,
    innerDistortion_le_iff_of_iSup_eq_top hU, forall_and]
  tauto

/-- **The maximal distortion is computed on an open cover.** Between boundaryless manifolds, for
open sets `U i` covering `M`, `K(f) = max(1, sup_i K(f|_{U i}))`. -/
theorem maximalDistortion_eq_max_one_iSup_of_iSup_eq_top {ι : Type*} {U : ι → Opens M}
    (hU : iSup U = ⊤) :
    oM.maximalDistortion oN f =
      max 1 (⨆ i, (oM.restrict (U i)).maximalDistortion oN (f ∘ ((↑) : U i → M))) :=
  eq_of_forall_ge_iff fun C ↦ by
    rw [maximalDistortion_le_iff_of_iSup_eq_top hU, max_le_iff, iSup_le_iff]

/-- **The Hilbert–Schmidt distortion on an open cover.** Between boundaryless manifolds, for open
sets `U i` covering `M`, `K_S(f) ≤ C` exactly when `1 ≤ C` and `K_S(f|_{U i}) ≤ C` for every
`i`. -/
theorem hilbertSchmidtDistortion_le_iff_of_iSup_eq_top {ι : Type*} {U : ι → Opens M}
    (hU : iSup U = ⊤) {C : ℝ≥0∞} :
    oM.hilbertSchmidtDistortion oN f ≤ C ↔
      1 ≤ C ∧ ∀ i, (oM.restrict (U i)).hilbertSchmidtDistortion oN (f ∘ ((↑) : U i → M)) ≤ C := by
  simp only [hilbertSchmidtDistortion_def]
  exact weakMFDerivDistortion_le_iff_of_iSup_eq_top hU
    fun i ↦ hilbertSchmidtDistortion_comp_mfderiv_subtypeVal

/-- **The Hilbert–Schmidt distortion is computed on an open cover.** Between boundaryless manifolds,
for open sets `U i` covering `M`, `K_S(f) = max(1, sup_i K_S(f|_{U i}))`. -/
theorem hilbertSchmidtDistortion_eq_max_one_iSup_of_iSup_eq_top {ι : Type*} {U : ι → Opens M}
    (hU : iSup U = ⊤) :
    oM.hilbertSchmidtDistortion oN f =
      max 1 (⨆ i, (oM.restrict (U i)).hilbertSchmidtDistortion oN (f ∘ ((↑) : U i → M))) :=
  eq_of_forall_ge_iff fun C ↦ by
    rw [hilbertSchmidtDistortion_le_iff_of_iSup_eq_top hU, max_le_iff, iSup_le_iff]

end Manifold.Orientation

variable [I.Boundaryless] [J.Boundaryless]

/-- **Locality on an open cover.** Between boundaryless manifolds, for open sets `U i` covering `M`,
a map is `K`-quasiregular exactly when `1 ≤ K` and each restriction `f|_{U i}`, with the restricted
metric and orientation, is `K`-quasiregular. -/
theorem isKQuasiregularMap_iff_of_iSup_eq_top {ι : Type*} {U : ι → Opens M} (hU : iSup U = ⊤) :
    IsKQuasiregularMap oM oN K f ↔
      1 ≤ K ∧ ∀ i, IsKQuasiregularMap (oM.restrict (U i)) oN K (f ∘ ((↑) : U i → M)) := by
  simp only [isKQuasiregularMap_iff_outerDistortion_le_ofReal,
    outerDistortion_le_iff_of_iSup_eq_top hU, ENNReal.one_le_ofReal]

/-- **Locality.** Between boundaryless manifolds, a map is `K`-quasiregular exactly when `1 ≤ K` and
every point has an open neighbourhood `U` on which its restriction, with the restricted metric and
orientation, is `K`-quasiregular. -/
theorem isKQuasiregularMap_iff_forall_exists_opens :
    IsKQuasiregularMap oM oN K f ↔ 1 ≤ K ∧ ∀ x : M, ∃ U : Opens M, x ∈ U ∧
      IsKQuasiregularMap (oM.restrict U) oN K (f ∘ ((↑) : U → M)) := by
  refine ⟨fun hf ↦ ⟨hf.one_le, fun x ↦ ⟨⊤, Opens.mem_top x, hf.comp_subtypeVal ⊤⟩⟩,
    fun ⟨hK, h⟩ ↦ ?_⟩
  choose U hxU hU using h
  exact (isKQuasiregularMap_iff_of_iSup_eq_top
    (IsOpenCover.of_forall_exists_mem fun x ↦ ⟨x, hxU x⟩).iSup_eq_top).2 ⟨hK, hU⟩

/-- **Quasiregularity on a finite open cover.** Between boundaryless manifolds, for finitely many
open sets `U i` covering `M`, a map is quasiregular exactly when each restriction `f|_{U i}`, with
the restricted metric and orientation, is quasiregular. -/
theorem isQuasiregularMap_iff_of_iSup_eq_top {ι : Type*} [Finite ι] {U : ι → Opens M}
    (hU : iSup U = ⊤) :
    IsQuasiregularMap oM oN f ↔
      ∀ i, IsQuasiregularMap (oM.restrict (U i)) oN (f ∘ ((↑) : U i → M)) := by
  refine ⟨fun hf i ↦ hf.comp_subtypeVal (U i), fun h ↦ ?_⟩
  simp only [isQuasiregularMap_iff_outerDistortion_lt_top] at h
  rw [isQuasiregularMap_iff_outerDistortion_lt_top,
    outerDistortion_eq_max_one_iSup_of_iSup_eq_top hU, max_lt_iff]
  exact ⟨ENNReal.one_lt_top, (iSup_ne_top fun i ↦ (h i).ne).lt_top⟩

/-- **Local quasiregularity on a compact manifold.** Between boundaryless manifolds, a map from a
compact manifold is quasiregular exactly when every point has an open neighbourhood `U` on which its
restriction, with the restricted metric and orientation, is quasiregular. -/
theorem isQuasiregularMap_iff_forall_exists_opens [CompactSpace M] :
    IsQuasiregularMap oM oN f ↔ ∀ x : M, ∃ U : Opens M, x ∈ U ∧
      IsQuasiregularMap (oM.restrict U) oN (f ∘ ((↑) : U → M)) := by
  refine ⟨fun hf x ↦ ⟨⊤, Opens.mem_top x, hf.comp_subtypeVal ⊤⟩, fun h ↦ ?_⟩
  choose U hxU hU using h
  obtain ⟨t, ht⟩ :=
    (IsOpenCover.of_forall_exists_mem fun x ↦ ⟨x, hxU x⟩).exists_finite_of_compactSpace
  exact (isQuasiregularMap_iff_of_iSup_eq_top ht.iSup_eq_top).2 fun x ↦ hU x

end TauCeti
