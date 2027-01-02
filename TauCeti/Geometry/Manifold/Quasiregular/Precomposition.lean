/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
public import TauCeti.Geometry.Manifold.Quasiregular.HilbertSchmidtDistortion
public import TauCeti.Geometry.Manifold.Quasiregular.InnerDistortion
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Comparison
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.HilbertSchmidt.Composition
import TauCeti.Geometry.Manifold.ContMDiff.Holder.Comp.Basic
import TauCeti.Geometry.Manifold.Measure.Submersion
import TauCeti.Geometry.Manifold.Quasiregular.Lipschitz
import TauCeti.Geometry.Manifold.Sobolev.Map.Submersion

/-!
# Precomposition of quasiregular maps with local diffeomorphisms

Let `M'`, `M` and `N` be oriented Riemannian manifolds of dimension `n ≥ 1`, with `M'` and `N`
boundaryless, let `θ : M' → M` be a `C¹` local diffeomorphism and let `f : M → N`. If `θ` is
`K'`-quasiregular and `f` is `K`-quasiregular, then `f ∘ θ` is `K' K`-quasiregular, and the outer,
inner and maximal distortions are submultiplicative:

    K_O(f ∘ θ) ≤ K_O(θ) K_O(f),   K_I(f ∘ θ) ≤ K_I(θ) K_I(f),   K(f ∘ θ) ≤ K(θ) K(f).

The Hilbert–Schmidt distortion satisfies `K_S(f ∘ θ) ≤ K_O(θ) K_S(f)`.

These inequalities need no hypothesis of quasiregularity: a map that is not quasiregular has
infinite distortions, and all distortions are at least one. In particular `θ` is not assumed to
preserve orientations. If it does not, its distortions are infinite, and a reflection of `ℝⁿ` shows
that `f ∘ θ` need not be quasiregular. Quasiregularity of `θ` is a uniform bound on the distortion
of its differentials, which a smooth orientation-preserving diffeomorphism need not satisfy.

If `θ` is surjective and `K_O(θ) = 1`, then a quasiregular map `f` and `f ∘ θ` have the same
distortions; for the outer distortion it is enough that `f` is a continuous Sobolev map with a weak
differential. This covers orientation-preserving isometries and orientation-preserving Riemannian
coverings, such as the projection of `ℝⁿ` onto a flat torus. Surjectivity is needed: the
restriction of `f` to an open set can have smaller distortion than `f`.

By the chain rule the weak differential of `f ∘ θ` at `x` is `Df (θ x) ∘ dθ_x`, and `θ` pulls null
sets back to null sets, so the bounds are those for linear maps.

## Main results

* `TauCeti.Manifold.weakMFDerivDistortion_comp_isLocalDiffeomorph_le`: the bound for the distortion
  of `f ∘ θ` measured by a pointwise quantity of linear maps.
* `TauCeti.IsKQuasiregularMap.comp_isLocalDiffeomorph`: the composition `f ∘ θ` is
  `K' K`-quasiregular.
* `TauCeti.IsKQuasiregularMap.comp_isLocalDiffeomorph_of_contMDiffHolder`: the same bound for
  maps locally Lipschitz in charts, allowing the target to have boundary or corners.
* `TauCeti.Manifold.Orientation.outerDistortion_comp_isLocalDiffeomorph_le`,
  `TauCeti.Manifold.Orientation.innerDistortion_comp_isLocalDiffeomorph_le`,
  `TauCeti.Manifold.Orientation.maximalDistortion_comp_isLocalDiffeomorph_le`: submultiplicativity
  of the distortions.
* `TauCeti.Manifold.Orientation.hilbertSchmidtDistortion_comp_isLocalDiffeomorph_le`:
  `K_S(f ∘ θ) ≤ K_O(θ) K_S(f)`.
* `TauCeti.Manifold.Orientation.outerDistortion_comp_isLocalDiffeomorph_eq`,
  `TauCeti.IsQuasiregularMap.innerDistortion_comp_isLocalDiffeomorph_eq`,
  `TauCeti.IsQuasiregularMap.maximalDistortion_comp_isLocalDiffeomorph_eq`: precomposing with a
  surjective `θ` of outer distortion one does not change the outer distortion of a continuous
  Sobolev map `f` that has a weak differential, nor the inner and maximal distortions of a
  quasiregular map `f`.

## References

* S. Rickman, *Quasiregular Mappings*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 26,
  Springer, 1993, Ch. I.
-/

public section

open Bundle Filter Function MeasureTheory
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E' H' M' E H M F G N : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasureSpace E'] [BorelSpace E'] [(volume : Measure E').IsAddHaarMeasure]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} [NeZero n] {oM' : Manifold.Orientation I' M' (Fin n)}
  {oM : Manifold.Orientation I M (Fin n)} {oN : Manifold.Orientation J N (Fin n)}
  {m : ℕ∞ω} {K K' : ℝ} {f : M → N} {θ : M' → M}

omit [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [NeZero n] in
/-- **Precomposition for a distortion measured by a pointwise quantity.** Let `q` and `q'` be
pointwise quantities of linear maps on the tangent spaces of `M` and of `M'`, and let `θ` be a `C¹`
local diffeomorphism. If composing with the differential of `θ` at almost every point multiplies the
quantity by at most `C ≥ 1`, then the distortion of `f ∘ θ` measured by `q'` is at most `C` times
that of `f` measured by `q`. -/
theorem Manifold.weakMFDerivDistortion_comp_isLocalDiffeomorph_le
    {q : ∀ x, (TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) → ℝ≥0∞}
    {q' : ∀ x, (TangentSpace I' x →ₗ[ℝ] TangentSpace J (f (θ x))) → ℝ≥0∞} {C : ℝ≥0∞} (hC : 1 ≤ C)
    (hθ : IsLocalDiffeomorph I' I m θ) (hm : 1 ≤ m)
    (hq : ∀ᶠ x in Manifold.ae I' M', ∀ A : TangentSpace I (θ x) →L[ℝ] TangentSpace J (f (θ x)),
      q' x (A.comp (mfderiv I' I θ x)).toLinearMap ≤ C * q (θ x) A.toLinearMap) :
    weakMFDerivDistortion I' J n (f ∘ θ) q' ≤ C * weakMFDerivDistortion I J n f q := by
  by_cases h : IsSobolevMap I J n f ∧ ∃ Df, HasWeakMFDerivMap I J f Df
  swap
  · rw [weakMFDerivDistortion_eq_top h, ENNReal.mul_top (zero_lt_one.trans_le hC).ne']
    exact le_top
  obtain ⟨hf, Df, hDf⟩ := h
  refine (weakMFDerivDistortion_le_iff (hf.comp_isLocalDiffeomorph hθ hm)
    (hDf.comp_isLocalDiffeomorph hf.continuous hθ hm)).mpr
      ⟨one_le_mul hC one_le_weakMFDerivDistortion, ?_⟩
  filter_upwards [hq, (hθ.tendsto_ae hm).eventually
    ((weakMFDerivDistortion_le_iff (q := q) hf hDf).mp le_rfl).2] with x hx hfx
  exact (hx (Df (θ x))).trans (mul_le_mul_right hfx C)

namespace Manifold.Orientation

/-- **Submultiplicativity of the outer distortion.** `K_O(f ∘ θ) ≤ K_O(θ) K_O(f)` for a `C¹` local
diffeomorphism `θ` and every map `f`. -/
theorem outerDistortion_comp_isLocalDiffeomorph_le (hθ : IsLocalDiffeomorph I' I m θ)
    (hm : 1 ≤ m) :
    oM'.outerDistortion oN (f ∘ θ) ≤ oM'.outerDistortion oM θ * oM.outerDistortion oN f := by
  have hθ₁ := hθ.contMDiff.of_le hm
  have := FiniteDimensional.completeSpace ℝ E
  rw [outerDistortion_def (oM := oM') (oN := oN), outerDistortion_def (oM := oM) (oN := oN)]
  refine weakMFDerivDistortion_comp_isLocalDiffeomorph_le one_le_outerDistortion hθ hm ?_
  filter_upwards [((outerDistortion_le_iff (oM := oM') (oN := oM) hθ₁.isSobolevMap
    hθ₁.hasWeakMFDerivMap_mfderiv).mp le_rfl).2] with x hx A
  let := oM'.fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace (θ x)
  let := oN.fact_finrank_tangentSpace (f (θ x))
  exact (_root_.Orientation.outerDistortion_comp_le _ (oM.orientationAt (θ x)) _
    (NeZero.pos n) (mfderiv I' I θ x).toLinearMap A.toLinearMap).trans
      ((mul_le_mul_right hx _).trans_eq (mul_comm _ _))

end Manifold.Orientation

open Manifold.Orientation

/-- **Precomposition with a local diffeomorphism.** If `f` is `K`-quasiregular and the `C¹` local
diffeomorphism `θ` is `K'`-quasiregular, then `f ∘ θ` is `K' K`-quasiregular. -/
theorem IsKQuasiregularMap.comp_isLocalDiffeomorph (hf : IsKQuasiregularMap oM oN K f)
    (hθK : IsKQuasiregularMap oM' oM K' θ) (hθ : IsLocalDiffeomorph I' I m θ) (hm : 1 ≤ m) :
    IsKQuasiregularMap oM' oN (K' * K) (f ∘ θ) := by
  rw [isKQuasiregularMap_iff_outerDistortion_le_ofReal,
    ENNReal.ofReal_mul (zero_le_one.trans hθK.one_le)]
  exact (outerDistortion_comp_isLocalDiffeomorph_le hθ hm).trans
    (mul_le_mul' (isKQuasiregularMap_iff_outerDistortion_le_ofReal.mp hθK)
      (isKQuasiregularMap_iff_outerDistortion_le_ofReal.mp hf))

omit [J.Boundaryless] in
/-- Precomposing a `K`-quasiregular map locally Lipschitz in charts with a `K'`-quasiregular
local diffeomorphism gives a `K' K`-quasiregular map, also for targets with boundary or corners. -/
theorem IsKQuasiregularMap.comp_isLocalDiffeomorph_of_contMDiffHolder
    (hfK : IsKQuasiregularMap oM oN K f) (hf : ContMDiffHolder I J 0 1 f)
    (hθK : IsKQuasiregularMap oM' oM K' θ) (hθ : IsLocalDiffeomorph I' I m θ)
    (hm : 1 ≤ m) : IsKQuasiregularMap oM' oN (K' * K) (f ∘ θ) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hθC := hθ.contMDiff.of_le hm
  have hLip := hf.comp_of_order_zero_of_contMDiff_right hθC
  have hfD := ((isKQuasiregularMap_iff_ae_outerDistortion_le
    hf.hasWeakMFDerivMap_mfderiv).mp hfK).2.2
  have hθD := ((isKQuasiregularMap_iff_ae_outerDistortion_le
    hθC.hasWeakMFDerivMap_mfderiv).mp hθK).2.2
  refine (isKQuasiregularMap_iff_ae_outerDistortion_le hLip.hasWeakMFDerivMap_mfderiv).mpr
    ⟨one_le_mul_of_one_le_of_one_le hθK.one_le hfK.one_le, hLip.isSobolevMap, ?_⟩
  filter_upwards [hθD, (hθ.tendsto_ae hm).eventually hfD,
    (hθ.tendsto_ae hm).eventually hf.ae_mdifferentiableAt] with x hθx hfx hfd
  have hcomp := mfderiv_comp x hfd (hθC.mdifferentiableAt one_ne_zero)
  let := oM'.fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace (θ x)
  let := oN.fact_finrank_tangentSpace (f (θ x))
  rw [hcomp, ContinuousLinearMap.toLinearMap_comp,
    ENNReal.ofReal_mul (zero_le_one.trans hθK.one_le)]
  exact (_root_.Orientation.outerDistortion_comp_le _ (oM.orientationAt (θ x)) _
    (NeZero.pos n) (mfderiv I' I θ x).toLinearMap (mfderiv I J f (θ x)).toLinearMap).trans
      ((mul_le_mul' hfx hθx).trans_eq (mul_comm _ _))

/-- Precomposing a quasiregular map with a quasiregular `C¹` local diffeomorphism gives a
quasiregular map. -/
theorem IsQuasiregularMap.comp_isLocalDiffeomorph (hf : IsQuasiregularMap oM oN f)
    (hθK : IsQuasiregularMap oM' oM θ) (hθ : IsLocalDiffeomorph I' I m θ) (hm : 1 ≤ m) :
    IsQuasiregularMap oM' oN (f ∘ θ) := by
  obtain ⟨K, hf⟩ := isQuasiregularMap_iff.mp hf
  obtain ⟨K', hθK⟩ := isQuasiregularMap_iff.mp hθK
  exact (hf.comp_isLocalDiffeomorph hθK hθ hm).isQuasiregularMap

namespace Manifold.Orientation

/-- **Submultiplicativity of the inner distortion.** `K_I(f ∘ θ) ≤ K_I(θ) K_I(f)` for a `C¹` local
diffeomorphism `θ` and every map `f`. -/
theorem innerDistortion_comp_isLocalDiffeomorph_le (hθ : IsLocalDiffeomorph I' I m θ)
    (hm : 1 ≤ m) :
    oM'.innerDistortion oN (f ∘ θ) ≤ oM'.innerDistortion oM θ * oM.innerDistortion oN f := by
  by_cases hf : IsQuasiregularMap oM oN f
  swap
  · rw [innerDistortion_eq_top_of_not_isQuasiregularMap hf,
      ENNReal.mul_top (zero_lt_one.trans_le one_le_innerDistortion).ne']
    exact le_top
  by_cases hθK : IsQuasiregularMap oM' oM θ
  swap
  · rw [innerDistortion_eq_top_of_not_isQuasiregularMap hθK,
      ENNReal.top_mul (zero_lt_one.trans_le one_le_innerDistortion).ne']
    exact le_top
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
  obtain ⟨K', hK'⟩ := isQuasiregularMap_iff.mp hθK
  have := FiniteDimensional.completeSpace ℝ E
  have hDθ := (hθ.contMDiff.of_le hm).hasWeakMFDerivMap_mfderiv
  refine ((hf.comp_isLocalDiffeomorph hθK hθ hm).innerDistortion_le_iff
    (hDf.comp_isLocalDiffeomorph hf.continuous hθ hm)).mpr
      ⟨one_le_mul one_le_innerDistortion one_le_innerDistortion, ?_⟩
  filter_upwards [((hθK.innerDistortion_le_iff hDθ).mp le_rfl).2,
    hK'.ae_orientedJacobian_nonneg hDθ,
    (hθ.tendsto_ae hm).eventually ((hf.innerDistortion_le_iff hDf).mp le_rfl).2] with x hx hJ hfx
  let := oM'.fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace (θ x)
  let := oN.fact_finrank_tangentSpace (f (θ x))
  refine (ENNReal.ofReal_le_ofReal (_root_.Orientation.innerDistortion_comp_le _
    (oM.orientationAt (θ x)) _ (B := (Df (θ x)).toLinearMap) hJ)).trans ?_
  rw [ENNReal.ofReal_mul (_root_.Orientation.innerDistortion_nonneg _ _ _), mul_comm]
  exact mul_le_mul' hx hfx

/-- **Submultiplicativity of the maximal distortion.** `K(f ∘ θ) ≤ K(θ) K(f)` for a `C¹` local
diffeomorphism `θ` and every map `f`. -/
theorem maximalDistortion_comp_isLocalDiffeomorph_le (hθ : IsLocalDiffeomorph I' I m θ)
    (hm : 1 ≤ m) :
    oM'.maximalDistortion oN (f ∘ θ) ≤ oM'.maximalDistortion oM θ * oM.maximalDistortion oN f := by
  rw [maximalDistortion_def]
  exact max_le
    ((outerDistortion_comp_isLocalDiffeomorph_le hθ hm).trans
      (mul_le_mul' outerDistortion_le_maximalDistortion outerDistortion_le_maximalDistortion))
    ((innerDistortion_comp_isLocalDiffeomorph_le hθ hm).trans
      (mul_le_mul' innerDistortion_le_maximalDistortion innerDistortion_le_maximalDistortion))

/-- **The Hilbert–Schmidt distortion of a composition.** `K_S(f ∘ θ) ≤ K_O(θ) K_S(f)` for a `C¹`
local diffeomorphism `θ` and every map `f`. -/
theorem hilbertSchmidtDistortion_comp_isLocalDiffeomorph_le (hθ : IsLocalDiffeomorph I' I m θ)
    (hm : 1 ≤ m) :
    oM'.hilbertSchmidtDistortion oN (f ∘ θ) ≤
      oM'.outerDistortion oM θ * oM.hilbertSchmidtDistortion oN f := by
  have hθ₁ := hθ.contMDiff.of_le hm
  have := FiniteDimensional.completeSpace ℝ E
  rw [hilbertSchmidtDistortion_def, hilbertSchmidtDistortion_def]
  refine weakMFDerivDistortion_comp_isLocalDiffeomorph_le one_le_outerDistortion hθ hm ?_
  filter_upwards [((outerDistortion_le_iff (oM := oM') (oN := oM) hθ₁.isSobolevMap
    hθ₁.hasWeakMFDerivMap_mfderiv).mp le_rfl).2] with x hx A
  let := oM'.fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace (θ x)
  let := oN.fact_finrank_tangentSpace (f (θ x))
  exact (_root_.Orientation.hilbertSchmidtDistortion_comp_le_mul_outerDistortion _
    (oM.orientationAt (θ x)) _ (NeZero.pos n) (mfderiv I' I θ x).toLinearMap A.toLinearMap).trans
      ((mul_le_mul_right hx _).trans_eq (mul_comm _ _))

/-! ### Local diffeomorphisms of outer distortion one -/

omit [I'.Boundaryless] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The differentials of a `C¹` local diffeomorphism of outer distortion one have pointwise outer
distortion one almost everywhere. -/
private theorem ae_outerDistortion_mfderiv_eq_one (hθ : IsLocalDiffeomorph I' I m θ) (hm : 1 ≤ m)
    (hθ₁ : oM'.outerDistortion oM θ = 1) :
    ∀ᶠ x in Manifold.ae I' M',
      letI := oM'.fact_finrank_tangentSpace x
      letI := oM.fact_finrank_tangentSpace (θ x)
      (oM'.orientationAt x).outerDistortion (oM.orientationAt (θ x))
        (mfderiv I' I θ x).toLinearMap = 1 := by
  have := FiniteDimensional.completeSpace ℝ E
  have hθC := hθ.contMDiff.of_le hm
  have hm₀ : m ≠ 0 := (zero_lt_one.trans_le hm).ne'
  filter_upwards [((outerDistortion_le_iff hθC.isSobolevMap
    hθC.hasWeakMFDerivMap_mfderiv).mp hθ₁.le).2] with x hx
  let := oM'.fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace (θ x)
  refine le_antisymm hx (_root_.Orientation.one_le_outerDistortion _ _ ?_)
  -- The differential is invertible, so it is not zero, and its outer distortion is finite.
  have hne : (mfderiv I' I θ x).toLinearMap ≠ 0 := by
    have hJ := (_root_.Orientation.orientedJacobian_ne_zero_iff (oM'.orientationAt x)
      (oM.orientationAt (θ x))).mpr ((hθ.isInvertible_mfderiv hm₀ x).bijective)
    exact _root_.Orientation.ne_zero_of_orientedJacobian_ne_zero _ _ (NeZero.pos n) hJ
  exact _root_.Orientation.orientedJacobian_pos_of_outerDistortion_ne_zero_of_ne_top _ _
    (_root_.Orientation.outerDistortion_ne_zero _ _ hne) (hx.trans_lt ENNReal.one_lt_top).ne

/-- Precomposing a continuous Sobolev map `f` that has a weak differential with a surjective `C¹`
local diffeomorphism `θ` of outer distortion one, such as an orientation-preserving isometry, does
not change the outer distortion. -/
theorem outerDistortion_comp_isLocalDiffeomorph_eq (hf : IsSobolevMap I J n f)
    {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} (hDf : HasWeakMFDerivMap I J f Df)
    (hθ : IsLocalDiffeomorph I' I m θ) (hm : 1 ≤ m) (hsurj : Surjective θ)
    (hθ₁ : oM'.outerDistortion oM θ = 1) :
    oM'.outerDistortion oN (f ∘ θ) = oM.outerDistortion oN f := by
  refine eq_of_forall_ge_iff fun C ↦ ?_
  rw [outerDistortion_le_iff (hf.comp_isLocalDiffeomorph hθ hm)
      (hDf.comp_isLocalDiffeomorph hf.continuous hθ hm),
    outerDistortion_le_iff hf hDf, ← hθ.map_ae hm hsurj, eventually_map]
  refine and_congr_right fun _ ↦ eventually_congr ?_
  filter_upwards [ae_outerDistortion_mfderiv_eq_one hθ hm hθ₁] with x hx
  let := oM'.fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace (θ x)
  let := oN.fact_finrank_tangentSpace (f (θ x))
  exact iff_of_eq (congrArg (· ≤ C)
    (_root_.Orientation.outerDistortion_comp_of_outerDistortion_eq_one
      _ _ (oN.orientationAt (f (θ x))) hx (Df (θ x)).toLinearMap))

end Manifold.Orientation

/-- Precomposing a quasiregular map with a surjective `C¹` local diffeomorphism of outer distortion
one, such as an orientation-preserving isometry, does not change the inner distortion. -/
theorem IsQuasiregularMap.innerDistortion_comp_isLocalDiffeomorph_eq
    (hf : IsQuasiregularMap oM oN f) (hθ : IsLocalDiffeomorph I' I m θ) (hm : 1 ≤ m)
    (hsurj : Surjective θ) (hθ₁ : oM'.outerDistortion oM θ = 1) :
    oM'.innerDistortion oN (f ∘ θ) = oM.innerDistortion oN f := by
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
  have hθK : IsQuasiregularMap oM' oM θ :=
    isQuasiregularMap_iff_outerDistortion_lt_top.mpr (hθ₁ ▸ ENNReal.one_lt_top)
  refine eq_of_forall_ge_iff fun C ↦ ?_
  rw [(hf.comp_isLocalDiffeomorph hθK hθ hm).innerDistortion_le_iff
      (hDf.comp_isLocalDiffeomorph hf.continuous hθ hm),
    hf.innerDistortion_le_iff hDf, ← hθ.map_ae hm hsurj, eventually_map]
  refine and_congr_right fun _ ↦ eventually_congr ?_
  filter_upwards [ae_outerDistortion_mfderiv_eq_one hθ hm hθ₁] with x hx
  let := oM'.fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace (θ x)
  let := oN.fact_finrank_tangentSpace (f (θ x))
  exact iff_of_eq (congrArg (ENNReal.ofReal · ≤ C)
    (Orientation.innerDistortion_comp_of_outerDistortion_eq_one
      _ _ (oN.orientationAt (f (θ x))) hx (Df (θ x)).toLinearMap))

/-- Precomposing a quasiregular map with a surjective `C¹` local diffeomorphism of outer distortion
one, such as an orientation-preserving isometry, does not change the maximal distortion. -/
theorem IsQuasiregularMap.maximalDistortion_comp_isLocalDiffeomorph_eq
    (hf : IsQuasiregularMap oM oN f) (hθ : IsLocalDiffeomorph I' I m θ) (hm : 1 ≤ m)
    (hsurj : Surjective θ) (hθ₁ : oM'.outerDistortion oM θ = 1) :
    oM'.maximalDistortion oN (f ∘ θ) = oM.maximalDistortion oN f := by
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
  rw [maximalDistortion_def, maximalDistortion_def,
    outerDistortion_comp_isLocalDiffeomorph_eq hf.isSobolevMap hDf hθ hm hsurj hθ₁,
    hf.innerDistortion_comp_isLocalDiffeomorph_eq hθ hm hsurj hθ₁]

end TauCeti
