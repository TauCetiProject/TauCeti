/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.HilbertSchmidtDistortion
public import TauCeti.Geometry.Manifold.Quasiregular.InnerDistortion
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Comparison
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.HilbertSchmidt.Composition
import TauCeti.Geometry.Manifold.Quasiregular.ContMDiff
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule

/-!
# Postcomposition of quasiregular maps with `C¹` maps

Let `M`, `N` and `P` be oriented Riemannian manifolds of dimension `n ≥ 1`, let `f : M → N` and let
`g : N → P` be `C¹`. If `f` is `K`-quasiregular and `g` is `K'`-quasiregular, then `g ∘ f` is
`K' K`-quasiregular, and the outer, inner and maximal distortions are submultiplicative:

    K_O(g ∘ f) ≤ K_O(g) K_O(f),   K_I(g ∘ f) ≤ K_I(g) K_I(f),   K(g ∘ f) ≤ K(g) K(f).

The models of the three manifolds are boundaryless and the metrics of `N` and `P` are continuous.
The three inequalities then hold for every `f` and every `C¹` map `g`, since a map that is not
quasiregular has infinite distortions and all distortions are at least one. The Hilbert–Schmidt
distortion satisfies `K_S(g ∘ f) ≤ K_O(g) K_S(f)`.

By the chain rule the weak differential of `g ∘ f` at `x` is `dg_{f x} ∘ Df x`. The map `f` is not
assumed to pull null sets back to null sets, so the distortion bound for `dg` is needed at every
point of `N`. It holds there because `g` is `C¹` and the metrics are continuous
(`ContMDiff.outerDistortion_le_iff`). No bound on `dg` is assumed.

If `g` is a local diffeomorphism with `K_O(g) = 1`, for instance an orientation-preserving isometry,
and `f` is quasiregular, then `f` and `g ∘ f` have the same distortions. For the outer distortion it
is enough that `f` is a continuous Sobolev map with a weak differential.

## Main results

* `TauCeti.Manifold.weakMFDerivDistortion_contMDiff_comp_le`: the bound for the distortion of
  `g ∘ f` measured by a pointwise quantity of linear maps.
* `TauCeti.IsKQuasiregularMap.contMDiff_comp`: the composition `g ∘ f` is `K' K`-quasiregular.
* `TauCeti.Manifold.Orientation.outerDistortion_contMDiff_comp_le`,
  `TauCeti.Manifold.Orientation.innerDistortion_contMDiff_comp_le`,
  `TauCeti.Manifold.Orientation.maximalDistortion_contMDiff_comp_le`: submultiplicativity of the
  distortions.
* `TauCeti.Manifold.Orientation.hilbertSchmidtDistortion_contMDiff_comp_le`:
  `K_S(g ∘ f) ≤ K_O(g) K_S(f)`.
* `TauCeti.Manifold.Orientation.outerDistortion_isLocalDiffeomorph_comp_eq`,
  `TauCeti.IsQuasiregularMap.innerDistortion_isLocalDiffeomorph_comp_eq`,
  `TauCeti.IsQuasiregularMap.maximalDistortion_isLocalDiffeomorph_comp_eq`: postcomposing a
  quasiregular map with a local diffeomorphism of outer distortion one changes none of the three
  distortions. The first needs only a continuous Sobolev map with a weak differential.

## References

* S. Rickman, *Quasiregular Mappings*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 26,
  Springer, 1993, Ch. I.
-/

public section

open Bundle Filter MeasureTheory
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E H M F G N F' G' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace G'] {L : ModelWithCorners ℝ F' G'} [L.Boundaryless]
  [TopologicalSpace P] [ChartedSpace G' P] [IsManifold L 1 P]
  [RiemannianBundle (fun z : P ↦ TangentSpace L z)]
  [IsContinuousRiemannianBundle F' (fun z : P ↦ TangentSpace L z)]
  {n : ℕ} [NeZero n] {oM : Manifold.Orientation I M (Fin n)}
  {oN : Manifold.Orientation J N (Fin n)} {oP : Manifold.Orientation L P (Fin n)}
  {m : ℕ∞ω} {K K' : ℝ} {f : M → N} {g : N → P}

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun z : P ↦ TangentSpace L z)]
  [IsContinuousRiemannianBundle F' (fun z : P ↦ TangentSpace L z)] [NeZero n] in
/-- **Postcomposition for a distortion measured by a pointwise quantity.** Let `q` and `q'` be
pointwise quantities of linear maps into the tangent spaces of `N` and of `P`, and let `g` be `C¹`.
If composing with the differentials of `g` multiplies the quantity by at most `C ≥ 1`, then the
distortion of `g ∘ f` measured by `q'` is at most `C` times that of `f` measured by `q`. -/
theorem Manifold.weakMFDerivDistortion_contMDiff_comp_le
    {q : ∀ x, (TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) → ℝ≥0∞}
    {q' : ∀ x, (TangentSpace I x →ₗ[ℝ] TangentSpace L (g (f x))) → ℝ≥0∞} {C : ℝ≥0∞} (hC : 1 ≤ C)
    (hg : ContMDiff J L 1 g)
    (hq : ∀ (x : M) (A : TangentSpace I x →L[ℝ] TangentSpace J (f x)),
      q' x ((mfderiv J L g (f x)).comp A).toLinearMap ≤ C * q x A.toLinearMap) :
    weakMFDerivDistortion I L n (g ∘ f) q' ≤ C * weakMFDerivDistortion I J n f q := by
  by_cases h : IsSobolevMap I J n f ∧ ∃ Df, HasWeakMFDerivMap I J f Df
  swap
  · rw [weakMFDerivDistortion_eq_top h, ENNReal.mul_top (zero_lt_one.trans_le hC).ne']
    exact le_top
  obtain ⟨hf, Df, hDf⟩ := h
  have := FiniteDimensional.completeSpace ℝ F'
  rw [Function.comp_def]
  refine (weakMFDerivDistortion_le_iff (hf.contMDiff_comp hg le_rfl)
    (hDf.contMDiff_comp hf.continuous hg le_rfl)).mpr
      ⟨one_le_mul hC one_le_weakMFDerivDistortion, ?_⟩
  filter_upwards [((weakMFDerivDistortion_le_iff (q := q) hf hDf).mp le_rfl).2] with x hx
  exact (hq x (Df x)).trans (mul_le_mul_right hx C)

namespace Manifold.Orientation

/-- **Submultiplicativity of the outer distortion.** `K_O(g ∘ f) ≤ K_O(g) K_O(f)` for a `C¹` map
`g` and every map `f`. -/
theorem outerDistortion_contMDiff_comp_le (hg : ContMDiff J L 1 g) :
    oM.outerDistortion oP (g ∘ f) ≤ oN.outerDistortion oP g * oM.outerDistortion oN f := by
  rw [outerDistortion_def (oM := oM) (oN := oP), outerDistortion_def (oM := oM) (oN := oN)]
  refine weakMFDerivDistortion_contMDiff_comp_le one_le_outerDistortion hg fun x A ↦ ?_
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  let := oP.fact_finrank_tangentSpace (g (f x))
  rw [ContinuousLinearMap.toLinearMap_comp]
  exact (_root_.Orientation.outerDistortion_comp_le _ (oN.orientationAt (f x)) _ (NeZero.pos n)
    A.toLinearMap (mfderiv J L g (f x)).toLinearMap).trans
      (mul_le_mul_left ((hg.outerDistortion_le_iff.mp le_rfl).2 (f x)) _)

end Manifold.Orientation

open Manifold.Orientation

/-- **Postcomposition with a `C¹` quasiregular map.** If `f` is `K`-quasiregular and the `C¹` map
`g` is `K'`-quasiregular, then `g ∘ f` is `K' K`-quasiregular. -/
theorem IsKQuasiregularMap.contMDiff_comp (hf : IsKQuasiregularMap oM oN K f)
    (hgK : IsKQuasiregularMap oN oP K' g) (hg : ContMDiff J L 1 g) :
    IsKQuasiregularMap oM oP (K' * K) (g ∘ f) := by
  rw [isKQuasiregularMap_iff_outerDistortion_le_ofReal,
    ENNReal.ofReal_mul (zero_le_one.trans hgK.one_le)]
  exact (outerDistortion_contMDiff_comp_le hg).trans
    (mul_le_mul' (isKQuasiregularMap_iff_outerDistortion_le_ofReal.mp hgK)
      (isKQuasiregularMap_iff_outerDistortion_le_ofReal.mp hf))

/-- Postcomposing a quasiregular map with a `C¹` quasiregular map gives a quasiregular map. -/
theorem IsQuasiregularMap.contMDiff_comp (hf : IsQuasiregularMap oM oN f)
    (hgK : IsQuasiregularMap oN oP g) (hg : ContMDiff J L 1 g) :
    IsQuasiregularMap oM oP (g ∘ f) := by
  obtain ⟨K, hf⟩ := isQuasiregularMap_iff.mp hf
  obtain ⟨K', hgK⟩ := isQuasiregularMap_iff.mp hgK
  exact (hf.contMDiff_comp hgK hg).isQuasiregularMap

namespace Manifold.Orientation

/-- **Submultiplicativity of the inner distortion.** `K_I(g ∘ f) ≤ K_I(g) K_I(f)` for a `C¹` map
`g` and every map `f`. -/
theorem innerDistortion_contMDiff_comp_le (hg : ContMDiff J L 1 g) :
    oM.innerDistortion oP (g ∘ f) ≤ oN.innerDistortion oP g * oM.innerDistortion oN f := by
  by_cases hf : IsQuasiregularMap oM oN f
  swap
  · rw [innerDistortion_eq_top_of_not_isQuasiregularMap hf,
      ENNReal.mul_top (zero_lt_one.trans_le one_le_innerDistortion).ne']
    exact le_top
  by_cases hgK : IsQuasiregularMap oN oP g
  swap
  · rw [innerDistortion_eq_top_of_not_isQuasiregularMap hgK,
      ENNReal.top_mul (zero_lt_one.trans_le one_le_innerDistortion).ne']
    exact le_top
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
  obtain ⟨K, hK⟩ := isQuasiregularMap_iff.mp hf
  have := FiniteDimensional.completeSpace ℝ F'
  have hgf := hf.contMDiff_comp hgK hg
  rw [Function.comp_def] at hgf ⊢
  refine (hgf.innerDistortion_le_iff
    (hDf.contMDiff_comp hf.continuous hg le_rfl)).mpr
      ⟨one_le_mul one_le_innerDistortion one_le_innerDistortion, ?_⟩
  filter_upwards [((hf.innerDistortion_le_iff hDf).mp le_rfl).2,
    hK.ae_orientedJacobian_nonneg hDf] with x hx hJ
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  let := oP.fact_finrank_tangentSpace (g (f x))
  rw [ContinuousLinearMap.toLinearMap_comp]
  refine (ENNReal.ofReal_le_ofReal (_root_.Orientation.innerDistortion_comp_le _
    (oN.orientationAt (f x)) _ (B := (mfderiv J L g (f x)).toLinearMap) hJ)).trans ?_
  rw [ENNReal.ofReal_mul (_root_.Orientation.innerDistortion_nonneg _ _ _)]
  exact mul_le_mul' (((hg.innerDistortion_le_iff hgK).mp le_rfl).2 (f x)) hx

/-- **Submultiplicativity of the maximal distortion.** `K(g ∘ f) ≤ K(g) K(f)` for a `C¹` map `g`
and every map `f`. -/
theorem maximalDistortion_contMDiff_comp_le (hg : ContMDiff J L 1 g) :
    oM.maximalDistortion oP (g ∘ f) ≤ oN.maximalDistortion oP g * oM.maximalDistortion oN f := by
  rw [maximalDistortion_def]
  exact max_le
    ((outerDistortion_contMDiff_comp_le hg).trans
      (mul_le_mul' outerDistortion_le_maximalDistortion outerDistortion_le_maximalDistortion))
    ((innerDistortion_contMDiff_comp_le hg).trans
      (mul_le_mul' innerDistortion_le_maximalDistortion innerDistortion_le_maximalDistortion))

/-- **The Hilbert–Schmidt distortion of a composition.** `K_S(g ∘ f) ≤ K_O(g) K_S(f)` for a `C¹` map
`g` and every map `f`. -/
theorem hilbertSchmidtDistortion_contMDiff_comp_le (hg : ContMDiff J L 1 g) :
    oM.hilbertSchmidtDistortion oP (g ∘ f) ≤
      oN.outerDistortion oP g * oM.hilbertSchmidtDistortion oN f := by
  rw [hilbertSchmidtDistortion_def, hilbertSchmidtDistortion_def]
  refine weakMFDerivDistortion_contMDiff_comp_le one_le_outerDistortion hg fun x A ↦ ?_
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  let := oP.fact_finrank_tangentSpace (g (f x))
  rw [ContinuousLinearMap.toLinearMap_comp]
  exact (_root_.Orientation.hilbertSchmidtDistortion_comp_le_outerDistortion_mul _
    (oN.orientationAt (f x)) _ (NeZero.pos n) A.toLinearMap (mfderiv J L g (f x)).toLinearMap).trans
      (mul_le_mul_left ((hg.outerDistortion_le_iff.mp le_rfl).2 (f x)) _)

/-! ### Local diffeomorphisms of outer distortion one -/

omit [J.Boundaryless] [L.Boundaryless] in
/-- Each differential of a `C¹` local diffeomorphism of outer distortion one is a positive multiple
of a linear isometry of oriented Jacobian one. -/
private theorem exists_mfderiv_eq_smul_linearIsometry (hg : IsLocalDiffeomorph J L m g)
    (hm : 1 ≤ m) (hg₁ : oN.outerDistortion oP g = 1) (y : N) :
    letI := oN.fact_finrank_tangentSpace y
    letI := oP.fact_finrank_tangentSpace (g y)
    ∃ c : ℝ, 0 < c ∧ ∃ U : TangentSpace J y →ₗᵢ[ℝ] TangentSpace L (g y),
      (oN.orientationAt y).orientedJacobian (oP.orientationAt (g y)) U.toLinearMap = 1 ∧
        (mfderiv J L g y).toLinearMap = c • U.toLinearMap := by
  let := oN.fact_finrank_tangentSpace y
  let := oP.fact_finrank_tangentSpace (g y)
  refine ((_root_.Orientation.outerDistortion_le_one_iff _ _).mp
    (((hg.contMDiff.of_le hm).outerDistortion_le_iff.mp hg₁.le).2 y)).resolve_left ?_
  exact _root_.Orientation.ne_zero_of_orientedJacobian_ne_zero (oN.orientationAt y)
    (oP.orientationAt (g y)) (NeZero.pos n)
    ((_root_.Orientation.orientedJacobian_ne_zero_iff _ _).mpr
      (hg.isInvertible_mfderiv (zero_lt_one.trans_le hm).ne' y).bijective)

omit [I.Boundaryless] [J.Boundaryless] [L.Boundaryless] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] in
/-- Postcomposing a linear map with a differential of a `C¹` local diffeomorphism of outer
distortion one changes neither its outer nor its inner distortion. -/
private theorem distortion_mfderiv_comp_eq (hg : IsLocalDiffeomorph J L m g) (hm : 1 ≤ m)
    (hg₁ : oN.outerDistortion oP g = 1) (x : M) (y : N)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace J y) :
    letI := oM.fact_finrank_tangentSpace x
    letI := oN.fact_finrank_tangentSpace y
    letI := oP.fact_finrank_tangentSpace (g y)
    (oM.orientationAt x).outerDistortion (oP.orientationAt (g y))
        ((mfderiv J L g y).toLinearMap ∘ₗ A) =
      (oM.orientationAt x).outerDistortion (oN.orientationAt y) A ∧
    (oM.orientationAt x).innerDistortion (oP.orientationAt (g y))
        ((mfderiv J L g y).toLinearMap ∘ₗ A) =
      (oM.orientationAt x).innerDistortion (oN.orientationAt y) A := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace y
  let := oP.fact_finrank_tangentSpace (g y)
  obtain ⟨c, hc, U, hU, hgU⟩ := exists_mfderiv_eq_smul_linearIsometry hg hm hg₁ y
  rw [hgU, LinearMap.smul_comp, _root_.Orientation.outerDistortion_smul _ _ (pow_pos hc n),
    _root_.Orientation.innerDistortion_smul _ _ (pow_pos hc n)]
  exact ⟨_root_.Orientation.outerDistortion_linearIsometry_comp _ _ _ U hU _,
    _root_.Orientation.innerDistortion_linearIsometry_comp _ _ _ U hU _⟩

/-- Postcomposing a continuous Sobolev map `f` that has a weak differential with a `C¹` local
diffeomorphism `g` of outer distortion one, such as an orientation-preserving isometry, does not
change the outer distortion. -/
theorem outerDistortion_isLocalDiffeomorph_comp_eq (hf : IsSobolevMap I J n f)
    {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} (hDf : HasWeakMFDerivMap I J f Df)
    (hg : IsLocalDiffeomorph J L m g) (hm : 1 ≤ m) (hg₁ : oN.outerDistortion oP g = 1) :
    oM.outerDistortion oP (g ∘ f) = oM.outerDistortion oN f := by
  have := FiniteDimensional.completeSpace ℝ F'
  have hgf := hf.contMDiff_comp hg.contMDiff hm
  have hDgf := hDf.contMDiff_comp hf.continuous hg.contMDiff hm
  rw [Function.comp_def] at hgf hDgf ⊢
  refine eq_of_forall_ge_iff fun C ↦ ?_
  rw [outerDistortion_le_iff hgf hDgf, outerDistortion_le_iff hf hDf]
  refine and_congr_right fun _ ↦ eventually_congr (Eventually.of_forall fun x ↦ ?_)
  rw [ContinuousLinearMap.toLinearMap_comp,
    (distortion_mfderiv_comp_eq hg hm hg₁ x (f x) (Df x).toLinearMap).1]

end Manifold.Orientation

/-- Postcomposing a quasiregular map with a `C¹` local diffeomorphism of outer distortion one, such
as an orientation-preserving isometry, does not change the inner distortion. -/
theorem IsQuasiregularMap.innerDistortion_isLocalDiffeomorph_comp_eq
    (hf : IsQuasiregularMap oM oN f) (hg : IsLocalDiffeomorph J L m g) (hm : 1 ≤ m)
    (hg₁ : oN.outerDistortion oP g = 1) :
    oM.innerDistortion oP (g ∘ f) = oM.innerDistortion oN f := by
  have := FiniteDimensional.completeSpace ℝ F'
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
  have hgK : IsQuasiregularMap oN oP g :=
    isQuasiregularMap_iff_outerDistortion_lt_top.mpr (hg₁ ▸ ENNReal.one_lt_top)
  refine eq_of_forall_ge_iff fun C ↦ ?_
  have hgf := hf.contMDiff_comp hgK (hg.contMDiff.of_le hm)
  rw [Function.comp_def] at hgf ⊢
  rw [hgf.innerDistortion_le_iff
      (hDf.contMDiff_comp hf.continuous hg.contMDiff hm), hf.innerDistortion_le_iff hDf]
  refine and_congr_right fun _ ↦ eventually_congr (Eventually.of_forall fun x ↦ ?_)
  rw [ContinuousLinearMap.toLinearMap_comp,
    (distortion_mfderiv_comp_eq hg hm hg₁ x (f x) (Df x).toLinearMap).2]

/-- Postcomposing a quasiregular map with a `C¹` local diffeomorphism of outer distortion one, such
as an orientation-preserving isometry, does not change the maximal distortion. -/
theorem IsQuasiregularMap.maximalDistortion_isLocalDiffeomorph_comp_eq
    (hf : IsQuasiregularMap oM oN f) (hg : IsLocalDiffeomorph J L m g) (hm : 1 ≤ m)
    (hg₁ : oN.outerDistortion oP g = 1) :
    oM.maximalDistortion oP (g ∘ f) = oM.maximalDistortion oN f := by
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
  rw [maximalDistortion_def, maximalDistortion_def,
    outerDistortion_isLocalDiffeomorph_comp_eq hf.isSobolevMap hDf hg hm hg₁,
    hf.innerDistortion_isLocalDiffeomorph_comp_eq hg hm hg₁]

end TauCeti
