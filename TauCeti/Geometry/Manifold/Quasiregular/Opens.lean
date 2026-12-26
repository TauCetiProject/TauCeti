/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Quasiregular.InnerDistortion
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Measure.Opens
import TauCeti.Geometry.Manifold.Sobolev.Map.Opens

/-!
# Restriction and locality of quasiregular maps

Let `f : M → N` be a map of oriented Riemannian manifolds of dimension `n ≥ 1`, and let `U ⊆ M` be
open, with the restricted metric (`TauCeti.Manifold.instRiemannianBundleOpen`) and the restricted
orientation (`TauCeti.Manifold.Orientation.restrict`). The restriction of `f` to `U` has at most the
distortions of `f`:

    K_O(f|_U) ≤ K_O(f),   K_I(f|_U) ≤ K_I(f),   K(f|_U) ≤ K(f).

So the restriction of a `K`-quasiregular map is `K`-quasiregular. At `x ∈ U` the weak differential
of `f|_U` is that of `f`, read through the identification of the tangent spaces of `U` and `M`,
which is an orientation-preserving isometry, so the pointwise distortions agree.

Conversely, `K`-quasiregularity is local: between boundaryless manifolds, for `1 ≤ K`, a map is
`K`-quasiregular when every point has an open neighbourhood on which it is. For an open cover
`(U i)` of `M` the outer distortion is computed on the cover,

    K_O(f) = max(1, sup_i K_O(f|_{U i})),

the maximum mattering only for the empty cover of the empty manifold. The cover may be
uncountable and `M` need not be second countable. Quasiregularity without a fixed constant is not
local: the shear `(x, y) ↦ (x, y + x³/3)` of `ℝ²` is quasiregular on every vertical strip
`{|x| < R}`, with a constant growing with `R`, but not on `ℝ²`.

## Main results

* `TauCeti.Manifold.Orientation.outerDistortion_comp_subtypeVal_le`,
  `TauCeti.Manifold.Orientation.innerDistortion_comp_subtypeVal_le`,
  `TauCeti.Manifold.Orientation.maximalDistortion_comp_subtypeVal_le`: restriction does not increase
  the distortions.
* `TauCeti.IsKQuasiregularMap.comp_subtypeVal`, `TauCeti.IsQuasiregularMap.comp_subtypeVal`: the
  restriction of a quasiregular map is quasiregular, with the same constant.
* `TauCeti.Manifold.Orientation.outerDistortion_le_iff_of_iSup_eq_top`,
  `TauCeti.Manifold.Orientation.outerDistortion_eq_max_one_iSup_of_iSup_eq_top`: the outer
  distortion is computed on an open cover.
* `TauCeti.isKQuasiregularMap_iff_of_iSup_eq_top`,
  `TauCeti.isKQuasiregularMap_of_forall_exists_opens`: `K`-quasiregularity is local.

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

namespace Manifold.Orientation

/-! ### Pointwise distortions of the restriction -/

/-- The identification of the tangent spaces of `U` and of `M` at `x ∈ U` is an isometry for the
restricted metric which carries the restricted orientation to that of `M`, so its Jacobian is
one. -/
private theorem orientedJacobian_tangentSpaceOpenLinearIsometryEquiv {U : Opens M} (x : U) :
    letI := (oM.restrict U).fact_finrank_tangentSpace x
    letI := oM.fact_finrank_tangentSpace x
    ((oM.restrict U).orientationAt x).orientedJacobian (oM.orientationAt x)
      (Manifold.tangentSpaceOpenLinearIsometryEquiv (I := I) U x).toLinearMap = 1 := by
  let := (oM.restrict U).fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace x
  have he : (Manifold.tangentSpaceOpenLinearIsometryEquiv (I := I) U x).toLinearEquiv =
      (Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearEquiv :=
    LinearEquiv.ext fun v ↦ congrFun (Manifold.coe_tangentSpaceOpenLinearIsometryEquiv U x) v
  refine _root_.Orientation.orientedJacobian_linearIsometryEquiv_of_map_eq _ _ _ ?_
  rw [he]
  exact map_orientationAt_restrict oM U x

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

/-! ### Restriction -/

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [NeZero n]

/-- **Restriction does not increase the outer distortion.** `K_O(f|_U) ≤ K_O(f)` for every open
`U ⊆ M`, with the restricted metric and orientation on `U`. -/
theorem outerDistortion_comp_subtypeVal_le (U : Opens M) :
    (oM.restrict U).outerDistortion oN (f ∘ ((↑) : U → M)) ≤ oM.outerDistortion oN f := by
  by_cases h : IsSobolevMap I J n f ∧ ∃ Df, HasWeakMFDerivMap I J f Df
  swap
  · rw [outerDistortion_eq_top_of_not_isSobolevMap_and_exists_hasWeakMFDerivMap h]
    exact le_top
  obtain ⟨hf, Df, hDf⟩ := h
  refine (outerDistortion_le_iff (hf.comp_subtypeVal U) (hDf.comp_subtypeVal U)).2
    ⟨one_le_outerDistortion, ?_⟩
  filter_upwards [Manifold.tendsto_subtypeVal_ae U ((outerDistortion_le_iff hf hDf).1 le_rfl).2]
    with x hx
  exact (outerDistortion_comp_mfderiv_subtypeVal x (Df x)).le.trans hx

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
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
  refine ((hf.comp_subtypeVal U).innerDistortion_le_iff (hDf.comp_subtypeVal U)).2
    ⟨one_le_innerDistortion, ?_⟩
  filter_upwards [Manifold.tendsto_subtypeVal_ae U ((hf.innerDistortion_le_iff hDf).1 le_rfl).2]
    with x hx
  exact (ENNReal.ofReal_le_ofReal (innerDistortion_comp_mfderiv_subtypeVal x (Df x)).le).trans hx

/-- **Restriction does not increase the maximal distortion.** `K(f|_U) ≤ K(f)` for every open
`U ⊆ M`, with the restricted metric and orientation on `U`. -/
theorem maximalDistortion_comp_subtypeVal_le (U : Opens M) :
    (oM.restrict U).maximalDistortion oN (f ∘ ((↑) : U → M)) ≤ oM.maximalDistortion oN f := by
  rw [maximalDistortion_def, maximalDistortion_def]
  exact max_le_max (outerDistortion_comp_subtypeVal_le U) (innerDistortion_comp_subtypeVal_le U)

/-! ### Locality -/

variable [I.Boundaryless] [J.Boundaryless]

/-- **The outer distortion on an open cover.** Between boundaryless manifolds, for open sets `U i`
covering `M`, `K_O(f) ≤ C` exactly when `1 ≤ C` and `K_O(f|_{U i}) ≤ C` for every `i`. -/
theorem outerDistortion_le_iff_of_iSup_eq_top {ι : Type*} {U : ι → Opens M} (hU : iSup U = ⊤)
    {C : ℝ≥0∞} :
    oM.outerDistortion oN f ≤ C ↔
      1 ≤ C ∧ ∀ i, (oM.restrict (U i)).outerDistortion oN (f ∘ ((↑) : U i → M)) ≤ C := by
  refine ⟨fun h ↦ ⟨one_le_outerDistortion.trans h,
    fun i ↦ (outerDistortion_comp_subtypeVal_le (U i)).trans h⟩, fun ⟨hC, h⟩ ↦ ?_⟩
  rcases eq_or_ne C ⊤ with rfl | hCtop
  · exact le_top
  -- Each restriction has finite outer distortion, so it is Sobolev and has a weak differential.
  have hS (i : ι) : IsSobolevMap I J n (f ∘ ((↑) : U i → M)) ∧
      ∃ D, HasWeakMFDerivMap I J (f ∘ ((↑) : U i → M)) D := by
    by_contra hi
    refine hCtop (top_le_iff.1 ?_)
    rw [← outerDistortion_eq_top_of_not_isSobolevMap_and_exists_hasWeakMFDerivMap
      (oM := oM.restrict (U i)) (oN := oN) hi]
    exact h i
  choose hSi D hD using hS
  have hf : IsSobolevMap I J n f := (isSobolevMap_iff_of_iSup_eq_top hU).2 hSi
  -- The weak differentials of the restrictions glue to one of `f`.
  obtain ⟨Df, hDf, hae⟩ := exists_hasWeakMFDerivMap_of_iSup_eq_top hf.continuous hU hD
  refine (outerDistortion_le_iff hf hDf).2 ⟨hC, (Manifold.ae_iff_of_iSup_eq_top hU).2 fun i ↦ ?_⟩
  filter_upwards [hae i, ((outerDistortion_le_iff (hSi i) (hD i)).1 (h i)).2] with x hx hxC
  rw [← hx] at hxC
  exact (outerDistortion_comp_mfderiv_subtypeVal x (Df x)).symm.le.trans hxC

/-- **The outer distortion is computed on an open cover.** Between boundaryless manifolds, for open
sets `U i` covering `M`, `K_O(f) = max(1, sup_i K_O(f|_{U i}))`. The maximum with one matters only
when the cover is empty. -/
theorem outerDistortion_eq_max_one_iSup_of_iSup_eq_top {ι : Type*} {U : ι → Opens M}
    (hU : iSup U = ⊤) :
    oM.outerDistortion oN f =
      max 1 (⨆ i, (oM.restrict (U i)).outerDistortion oN (f ∘ ((↑) : U i → M))) :=
  eq_of_forall_ge_iff fun C ↦ by
    rw [outerDistortion_le_iff_of_iSup_eq_top hU, max_le_iff, iSup_le_iff]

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

/-- **Locality.** Between boundaryless manifolds, for `1 ≤ K`, a map is `K`-quasiregular when every
point has an open neighbourhood `U` on which its restriction, with the restricted metric and
orientation, is `K`-quasiregular. -/
theorem isKQuasiregularMap_of_forall_exists_opens (hK : 1 ≤ K)
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧
      IsKQuasiregularMap (oM.restrict U) oN K (f ∘ ((↑) : U → M))) :
    IsKQuasiregularMap oM oN K f := by
  choose U hxU hU using h
  refine (isKQuasiregularMap_iff_of_iSup_eq_top (U := U) ?_).2 ⟨hK, hU⟩
  exact top_le_iff.1 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxU x⟩

end TauCeti
