/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Quasiregular.InnerDistortion
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Comparison
import TauCeti.Geometry.Manifold.MFDeriv.Norm
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.NormDet
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Quasiregular `C¹` maps

Let `f : M → N` be a `C¹` map between oriented manifolds of dimension `n ≥ 1` with continuous
Riemannian metrics. The bounds defining quasiregularity and the distortions of `f`, which are
imposed almost everywhere, then hold at every point: `f` is `K`-quasiregular exactly when `K ≥ 1`
and `‖df_x‖ⁿ ≤ K J(df_x)` for every `x`. This matters for compositions `f ∘ g`, where `g` need not
pull null sets back to null sets.

The operator norm and the unsigned volume factor of `df_x` depend continuously on `x`, so
`‖df_x‖ⁿ ≤ K |J(df_x)|` holds everywhere if it holds almost everywhere. If `df_x ≠ 0`, it follows
that `df_x` is invertible, and `f` preserves orientations at `x` because it does so at points
arbitrarily close to `x`.

A `C¹` map that preserves orientations at every point satisfies the bound locally, hence is
quasiregular if `M` is compact. Without compactness, `(x, y) ↦ (x, exp x * y)` on `ℝ²` shows that
it need not be.

## Main results

* `ContMDiff.isKQuasiregularMap_iff`, `ContMDiff.outerDistortion_le_iff`,
  `ContMDiff.outerDistortion_eq_max_one_iSup`: quasiregularity and the outer distortion of a `C¹`
  map are determined by its differentials at all points.
* `ContMDiff.innerDistortion_le_iff`, `ContMDiff.innerDistortion_eq_max_one_iSup`: the same for
  the inner distortion of a quasiregular `C¹` map.
* `ContMDiff.isKQuasiregularMap_one_iff`: a `C¹` map is `1`-quasiregular exactly when each
  differential is zero or a positive multiple of an orientation-preserving linear isometry.
* `ContMDiff.isKQuasiregularMap_of_isOrientationPreservingAt`: if `f` preserves orientations and
  `α ‖v‖ ≤ ‖df v‖ ≤ β ‖v‖`, then `f` is `(β / α)ⁿ`-quasiregular.
* `ContMDiff.isQuasiregularMap_of_isOrientationPreservingAt`: a `C¹` map of a compact manifold
  that preserves orientations at every point is quasiregular.
* `TauCeti.IsLocalRiemannianIsometry.isKQuasiregularMap_one`: a local Riemannian isometry that
  preserves orientations at every point is `1`-quasiregular, and
  `TauCeti.IsLocalRiemannianIsometry.outerDistortion_eq_one` gives its outer distortion.
* `LinearIsometryEquiv.isKQuasiregularMap_one_neg_right`: a reflection of a Euclidean space is
  `1`-quasiregular from any orientation to the opposite one.

## References

* S. Rickman, *Quasiregular Mappings*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 26,
  Springer, 1993, Ch. I.
-/

public section

open Bundle Filter MeasureTheory TauCeti TauCeti.Manifold.Orientation
open scoped ENNReal Manifold

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} [NeZero n] {oM : TauCeti.Manifold.Orientation I M (Fin n)}
  {oN : TauCeti.Manifold.Orientation J N (Fin n)} {K α β : ℝ} {f : M → N}

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Quasiregularity of `C¹` maps.** A `C¹` map `f` is `K`-quasiregular exactly when `1 ≤ K` and
`‖df_x‖ⁿ ≤ K J(df_x)` at every point `x`. -/
theorem ContMDiff.isKQuasiregularMap_iff (hf : ContMDiff I J 1 f) :
    IsKQuasiregularMap oM oN K f ↔ 1 ≤ K ∧ ∀ x,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ‖mfderiv I J f x‖ ^ n ≤ K * (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x))
        (mfderiv I J f x).toLinearMap := by
  have := FiniteDimensional.completeSpace ℝ F
  rw [TauCeti.isKQuasiregularMap_iff hf.hasWeakMFDerivMap_mfderiv]
  refine ⟨fun ⟨hK, _, h⟩ ↦ ⟨hK, fun x ↦ ?_⟩, fun ⟨hK, h⟩ ↦
    ⟨hK, hf.isSobolevMap, Eventually.of_forall h⟩⟩
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hdense := Manifold.dense_of_mem_ae h
  have hnorm := hf.continuous_norm_mfderiv
  -- The inequality with the unsigned volume factor is a closed condition.
  have habs : ‖mfderiv I J f x‖ ^ n ≤ K * (mfderiv I J f x).toLinearMap.normDet := by
    refine closure_minimal (fun y hy ↦ ?_) (isClosed_le (hnorm.pow n)
      (continuous_const.mul hf.continuous_normDet_mfderiv)) (hdense x)
    let := oM.fact_finrank_tangentSpace y
    let := oN.fact_finrank_tangentSpace (f y)
    rw [Set.mem_ofPred_eq] at hy
    exact hy.trans (mul_le_mul_of_nonneg_left
      (_root_.Orientation.orientedJacobian_le_normDet _ _ _) hK₀.le)
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  by_cases hx : mfderiv I J f x = 0
  · simp [hx, _root_.Orientation.orientedJacobian_zero_of_pos _ _ (NeZero.pos n),
      ContinuousLinearMap.opNorm_zero, zero_pow (NeZero.ne n)]
  have hx' : 0 < ‖mfderiv I J f x‖ := (norm_pos_iff (a := mfderiv I J f x)).mpr hx
  -- Where `df ≠ 0` it is invertible, and orientations are preserved at nearby points.
  have hdet : (mfderiv I J f x).toLinearMap.normDet ≠ 0 := by
    intro h₀
    rw [h₀, mul_zero] at habs
    exact (pow_pos hx' n).not_ge habs
  have hbij : Function.Bijective (mfderiv I J f x).toLinearMap := by
    rwa [← _root_.Orientation.orientedJacobian_ne_zero_iff (oM.orientationAt x)
      (oN.orientationAt (f x)), ← abs_ne_zero, _root_.Orientation.abs_orientedJacobian]
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ (TangentSpace J (f x)) :=
    (Fact.out : _ = n).trans (Fact.out : _ = n).symm
  have hinv : (mfderiv I J f x).IsInvertible :=
    (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim).mpr hbij.injective
  have hopen : IsOpen {y | ‖mfderiv I J f y‖ ≠ 0} := isOpen_ne_fun hnorm continuous_const
  have hpres : IsOrientationPreservingAt oM oN f x := by
    refine isOrientationPreservingAt_of_mem_closure
      (hdense.open_subset_closure_inter hopen hx'.ne') (hf x) hinv ?_
    rintro y ⟨hy, hy'⟩
    rw [isOrientationPreservingAt_iff_orientedJacobian_pos]
    have hy₀ : 0 < ‖mfderiv I J f y‖ := (mfderiv I J f y).opNorm_nonneg.lt_of_ne' hy
    exact pos_of_mul_pos_right ((pow_pos hy₀ n).trans_le hy') hK₀.le
  rwa [hpres.orientedJacobian_eq_normDet]

/-- The outer distortion of a `C¹` map is at most `C` exactly when `1 ≤ C` and the pointwise outer
distortion of `df_x` is at most `C` at every point `x`. -/
theorem ContMDiff.outerDistortion_le_iff (hf : ContMDiff I J 1 f) {C : ℝ≥0∞} :
    oM.outerDistortion oN f ≤ C ↔ 1 ≤ C ∧ ∀ x,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x))
        (mfderiv I J f x).toLinearMap ≤ C := by
  induction C with
  | top => simp
  | coe C =>
    rw [← ENNReal.ofReal_coe_nnreal, ← isKQuasiregularMap_iff_outerDistortion_le_ofReal,
      hf.isKQuasiregularMap_iff, ENNReal.one_le_ofReal]
    refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
    let := oM.fact_finrank_tangentSpace x
    let := oN.fact_finrank_tangentSpace (f x)
    simpa only [LinearMap.toContinuousLinearMap_coe] using
      ((oM.orientationAt x).outerDistortion_le_ofReal_iff (oN.orientationAt (f x))
        (NeZero.pos n) C.coe_nonneg (A := (mfderiv I J f x).toLinearMap)).symm

/-- The outer distortion of a `C¹` map is the maximum of one and the supremum of the pointwise outer
distortions of its differentials. -/
theorem ContMDiff.outerDistortion_eq_max_one_iSup (hf : ContMDiff I J 1 f) :
    oM.outerDistortion oN f = max 1 (⨆ x,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x))
        (mfderiv I J f x).toLinearMap) :=
  eq_of_forall_ge_iff fun C ↦ by rw [hf.outerDistortion_le_iff, max_le_iff, iSup_le_iff]

/-- The Jacobian of a quasiregular `C¹` map is, at every point, the unsigned volume factor of its
differential. In particular it is nonnegative. -/
theorem ContMDiff.orientedJacobian_eq_normDet (hf : ContMDiff I J 1 f)
    (hfK : IsQuasiregularMap oM oN f) (x : M) :
    letI := oM.fact_finrank_tangentSpace x
    letI := oN.fact_finrank_tangentSpace (f x)
    (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x))
      (mfderiv I J f x).toLinearMap = (mfderiv I J f x).toLinearMap.normDet := by
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  obtain ⟨K, hK⟩ := isQuasiregularMap_iff.mp hfK
  exact _root_.Orientation.orientedJacobian_eq_normDet_of_nonneg _ _
    (nonneg_of_mul_nonneg_right ((pow_nonneg (mfderiv I J f x).opNorm_nonneg n).trans
      ((hf.isKQuasiregularMap_iff.mp hK).2 x)) (zero_lt_one.trans_le hK.one_le))

/-- The inner distortion of a quasiregular `C¹` map is at most `C` exactly when `1 ≤ C` and the
pointwise inner distortion of `df_x` is at most `C` at every point `x`. -/
theorem ContMDiff.innerDistortion_le_iff (hf : ContMDiff I J 1 f)
    (hfK : IsQuasiregularMap oM oN f) {C : ℝ≥0∞} :
    oM.innerDistortion oN f ≤ C ↔ 1 ≤ C ∧ ∀ x,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ENNReal.ofReal ((oM.orientationAt x).innerDistortion (oN.orientationAt (f x))
        (mfderiv I J f x).toLinearMap) ≤ C := by
  have := FiniteDimensional.completeSpace ℝ F
  rw [hfK.innerDistortion_le_iff hf.hasWeakMFDerivMap_mfderiv]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, Eventually.of_forall⟩
  induction C with
  | top => exact le_top
  | coe C =>
    -- The inequality `J(df) ‖v‖ⁿ ≤ C ‖df v‖ⁿ` is a closed condition on tangent vectors.
    have hclosed : IsClosed {p : TangentBundle I M |
        (mfderiv I J f p.proj).toLinearMap.normDet * ‖p.snd‖ ^ n ≤
          C * ‖(tangentMap I J f p).snd‖ ^ n} :=
      isClosed_le
        ((hf.continuous_normDet_mfderiv.comp (FiberBundle.continuous_proj E _)).mul
          ((continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).pow n))
        (continuous_const.mul (((continuous_norm_bundle F (fun y : N ↦ TangentSpace J y)).comp
          (hf.continuous_tangentMap le_rfl)).pow n))
    have hall (v : TangentSpace I x) :
        (mfderiv I J f x).toLinearMap.normDet * ‖v‖ ^ n ≤ C * ‖mfderiv I J f x v‖ ^ n := by
      refine closure_minimal (fun p hp ↦ ?_) hclosed
        (((Manifold.dense_of_mem_ae h).preimage (FiberBundle.isOpenMap_proj E _))
          (⟨x, v⟩ : TangentBundle I M))
      let := oM.fact_finrank_tangentSpace p.proj
      let := oN.fact_finrank_tangentSpace (f p.proj)
      rw [Set.mem_preimage, Set.mem_ofPred_eq] at hp
      have hp' := (_root_.Orientation.innerDistortion_le_iff_forall_mul_norm_pow_le _ _
        C.coe_nonneg).mp (ENNReal.ofReal_le_coe.mp hp) p.snd
      rw [hf.orientedJacobian_eq_normDet hfK p.proj] at hp'
      exact hp'
    let := oM.fact_finrank_tangentSpace x
    let := oN.fact_finrank_tangentSpace (f x)
    rw [ENNReal.ofReal_le_coe,
      _root_.Orientation.innerDistortion_le_iff_forall_mul_norm_pow_le _ _ C.coe_nonneg,
      hf.orientedJacobian_eq_normDet hfK x]
    exact hall

/-- The inner distortion of a quasiregular `C¹` map is the maximum of one and the supremum of the
pointwise inner distortions of its differentials. -/
theorem ContMDiff.innerDistortion_eq_max_one_iSup (hf : ContMDiff I J 1 f)
    (hfK : IsQuasiregularMap oM oN f) :
    oM.innerDistortion oN f = max 1 (⨆ x,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ENNReal.ofReal ((oM.orientationAt x).innerDistortion (oN.orientationAt (f x))
        (mfderiv I J f x).toLinearMap)) :=
  eq_of_forall_ge_iff fun C ↦ by rw [hf.innerDistortion_le_iff hfK, max_le_iff, iSup_le_iff]

/-- A `C¹` map is `1`-quasiregular exactly when each of its differentials is zero or a positive
multiple of a linear isometry of oriented Jacobian one. -/
theorem ContMDiff.isKQuasiregularMap_one_iff (hf : ContMDiff I J 1 f) :
    IsKQuasiregularMap oM oN 1 f ↔ ∀ x,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (mfderiv I J f x).toLinearMap = 0 ∨ ∃ c : ℝ, 0 < c ∧
        ∃ U : TangentSpace I x →ₗᵢ[ℝ] TangentSpace J (f x),
          (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) U.toLinearMap = 1 ∧
            (mfderiv I J f x).toLinearMap = c • U.toLinearMap := by
  rw [isKQuasiregularMap_iff_outerDistortion_le_ofReal, ENNReal.ofReal_one,
    hf.outerDistortion_le_iff]
  refine (and_iff_right le_rfl).trans (forall_congr' fun x ↦ ?_)
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  exact _root_.Orientation.outerDistortion_le_one_iff _ _

/-- If a `C¹` map preserves orientations at every point and its differentials satisfy
`α ‖v‖ ≤ ‖df v‖ ≤ β ‖v‖` with `0 < α ≤ β`, then it is `(β / α)ⁿ`-quasiregular. -/
theorem ContMDiff.isKQuasiregularMap_of_isOrientationPreservingAt (hf : ContMDiff I J 1 f)
    (hpres : ∀ x, IsOrientationPreservingAt oM oN f x) (hα : 0 < α) (hαβ : α ≤ β)
    (hlower : ∀ x (v : TangentSpace I x), α * ‖v‖ ≤ ‖mfderiv I J f x v‖)
    (hupper : ∀ x (v : TangentSpace I x), ‖mfderiv I J f x v‖ ≤ β * ‖v‖) :
    IsKQuasiregularMap oM oN ((β / α) ^ n) f := by
  have hβ : 0 ≤ β := hα.le.trans hαβ
  refine hf.isKQuasiregularMap_iff.mpr ⟨one_le_pow₀ ((one_le_div hα).mpr hαβ), fun x ↦ ?_⟩
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  have hfin : Module.finrank ℝ (TangentSpace I x) = n := Fact.out
  rw [(hpres x).orientedJacobian_eq_normDet]
  have hdet := (mfderiv I J f x).toLinearMap.pow_finrank_le_normDet_of_mul_norm_le hα.le (hlower x)
  rw [hfin] at hdet
  calc ‖mfderiv I J f x‖ ^ n ≤ β ^ n :=
        pow_le_pow_left₀ (mfderiv I J f x).opNorm_nonneg
          ((mfderiv I J f x).opNorm_le_bound hβ (hupper x)) n
    _ = (β / α) ^ n * α ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hα.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hdet (pow_nonneg (div_nonneg hβ hα.le) n)

/-- A local Riemannian isometry that preserves orientations at every point is `1`-quasiregular. -/
theorem TauCeti.IsLocalRiemannianIsometry.isKQuasiregularMap_one
    (hf : IsLocalRiemannianIsometry I J f) (hpres : ∀ x, IsOrientationPreservingAt oM oN f x) :
    IsKQuasiregularMap oM oN 1 f := by
  simpa using (hf.contMDiff.of_le (by simp)).isKQuasiregularMap_of_isOrientationPreservingAt hpres
    one_pos le_rfl (fun x v ↦ by rw [one_mul, hf.norm_mfderiv])
    (fun x v ↦ by rw [one_mul, hf.norm_mfderiv])

/-- A local Riemannian isometry that preserves orientations at every point has outer distortion
one. -/
theorem TauCeti.IsLocalRiemannianIsometry.outerDistortion_eq_one
    (hf : IsLocalRiemannianIsometry I J f) (hpres : ∀ x, IsOrientationPreservingAt oM oN f x) :
    oM.outerDistortion oN f = 1 :=
  le_antisymm (by simpa using
    isKQuasiregularMap_iff_outerDistortion_le_ofReal.1 (hf.isKQuasiregularMap_one hpres))
    one_le_outerDistortion

/-- A `C¹` map of a compact manifold that preserves orientations at every point is quasiregular. -/
theorem ContMDiff.isQuasiregularMap_of_isOrientationPreservingAt [CompactSpace M]
    (hf : ContMDiff I J 1 f) (hpres : ∀ x, IsOrientationPreservingAt oM oN f x) :
    IsQuasiregularMap oM oN f := by
  have hJ (x : M) : 0 < (mfderiv I J f x).toLinearMap.normDet := by
    let := oM.fact_finrank_tangentSpace x
    let := oN.fact_finrank_tangentSpace (f x)
    rw [← (hpres x).orientedJacobian_eq_normDet]
    exact isOrientationPreservingAt_iff_orientedJacobian_pos.mp (hpres x)
  obtain ⟨K, hK⟩ := (isCompact_range ((hf.continuous_norm_mfderiv.pow n).div
    hf.continuous_normDet_mfderiv fun x ↦ (hJ x).ne')).bddAbove
  refine isQuasiregularMap_iff.mpr ⟨max 1 K, hf.isKQuasiregularMap_iff.mpr
    ⟨le_max_left _ _, fun x ↦ ?_⟩⟩
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rw [(hpres x).orientedJacobian_eq_normDet]
  exact (div_le_iff₀ (hJ x)).mp ((hK ⟨x, rfl⟩).trans (le_max_right _ _))

/-- **Reflections are quasiregular for opposite orientations.** A linear isometric automorphism of
negative determinant of a Euclidean space, such as the reflection in a hyperplane, is
`1`-quasiregular from any orientation of the space to the opposite one. -/
theorem LinearIsometryEquiv.isKQuasiregularMap_one_neg_right {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : V ≃ₗᵢ[ℝ] V) (hL : LinearMap.det (L.toContinuousLinearEquiv : V →ₗ[ℝ] V) < 0)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, V) V (Fin n)) :
    IsKQuasiregularMap o (-o) 1 L := by
  have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, V) 𝓘(ℝ, V) L := by
    have h := L.toAffineIsometryEquiv.toRiemannianIsometry.isLocalRiemannianIsometry
    rwa [AffineIsometryEquiv.coe_toRiemannianIsometry,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv] at h
  have hrev (x : V) : IsOrientationReversingAt o o L x := by
    simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      isOrientationReversingAt_of_det_neg o L.toContinuousLinearEquiv hL x
  exact hiso.isKQuasiregularMap_one fun x ↦
    (isOrientationPreservingAt_neg_right o o L x).mpr (hrev x)
