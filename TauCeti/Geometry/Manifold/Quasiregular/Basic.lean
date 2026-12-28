/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearDistortion
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Comparison
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Quasiregular maps of oriented Riemannian manifolds

A continuous Sobolev map of exponent `n` between oriented manifolds of dimension `n ≥ 1` is
`K`-quasiregular if `K ≥ 1` and the operator norm of its weak differential satisfies
`‖Df‖ⁿ ≤ K J(Df)` almost everywhere. The Jacobian is signed, so reversing the target
orientation can destroy quasiregularity even for the identity. Reversing the orientations of both
manifolds changes nothing (`TauCeti.isKQuasiregularMap_neg_neg_iff`).

`TauCeti.isKQuasiregularMap_iff` tests any given weak differential. When `0 < n`, the
equivalent pointwise outer distortion bound uses the chartwise almost-everywhere filter,
which agrees with that of Riemannian volume on a Lindelöf source with a continuous metric
and the Borel measurable structure. The inequality makes sense without continuity of the
metrics. As for `TauCeti.IsSobolevMap`, the weak derivatives use the supplied model volume.
We require additive Haar volume so that weak differentials agree almost everywhere.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1, (1.1).
* O. Martio, S. Rickman and J. Väisälä, *Definitions for quasiregular mappings*, §2.20,
  (2.21).
-/

public section

open Bundle MeasureTheory Filter
open scoped ENNReal Manifold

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
  {n : ℕ} {oM : Manifold.Orientation I M (Fin n)} {oN : Manifold.Orientation J N (Fin n)}
  {K K' : ℝ} {f : M → N} {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

section Subunit

variable [MeasurableSpace E] [BorelSpace E]

/-- A nonnegative distortion factor strictly below one forces the differential to vanish
almost everywhere, even without assuming that the field is a weak differential. -/
theorem ae_eq_zero_of_norm_pow_le_mul_orientedJacobian (hK : 0 ≤ K) (hK' : K < 1)
    (h : ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ‖Df x‖ ^ n ≤ K * (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x))
        (Df x).toLinearMap) :
    ∀ᶠ x in Manifold.ae I M, Df x = 0 := by
  filter_upwards [h] with x hx
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  have hJ := (oM.orientationAt x).abs_orientedJacobian_toLinearMap_le
    (oN.orientationAt (f x)) (Df x)
  by_contra hne
  have hpos := (norm_pos_iff (a := Df x)).mpr hne
  exact (mul_lt_of_lt_one_left (pow_pos hpos n) hK').not_ge
    (hx.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hJ) hK))

end Subunit

variable [MeasureSpace E] [BorelSpace E]

/-- A continuous Sobolev map is `K`-quasiregular if `1 ≤ K` and a weak differential
satisfies the signed Jacobian inequality `‖Df‖ⁿ ≤ K J(Df)` almost everywhere.
Positive dimension excludes the sign-only test in dimension zero, and additive Haar volume
ensures independence of the weak differential. -/
def IsKQuasiregularMap [_hn : NeZero n]
    [_haar : (volume : Measure E).IsAddHaarMeasure]
    (oM : Manifold.Orientation I M (Fin n))
    (oN : Manifold.Orientation J N (Fin n)) (K : ℝ) (f : M → N) : Prop :=
  1 ≤ K ∧ IsSobolevMap I J n f ∧
    ∃ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
      HasWeakMFDerivMap I J f Df ∧ ∀ᶠ x in Manifold.ae I M,
        letI := oM.fact_finrank_tangentSpace x
        letI := oN.fact_finrank_tangentSpace (f x)
        ‖Df x‖ ^ n ≤ K * (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x))
          (Df x).toLinearMap

variable [NeZero n] [(volume : Measure E).IsAddHaarMeasure]

/-- The witness formulation of the signed Jacobian inequality. -/
theorem isKQuasiregularMap_iff_exists :
    IsKQuasiregularMap oM oN K f ↔ 1 ≤ K ∧ IsSobolevMap I J n f ∧
      ∃ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
        HasWeakMFDerivMap I J f Df ∧ ∀ᶠ x in Manifold.ae I M,
          letI := oM.fact_finrank_tangentSpace x
          letI := oN.fact_finrank_tangentSpace (f x)
          ‖Df x‖ ^ n ≤ K * (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x))
            (Df x).toLinearMap :=
  Iff.rfl

/-- A map is quasiregular if it is `K`-quasiregular for some real `K`. -/
def IsQuasiregularMap (oM : Manifold.Orientation I M (Fin n))
    (oN : Manifold.Orientation J N (Fin n)) (f : M → N) : Prop :=
  ∃ K, IsKQuasiregularMap oM oN K f

theorem isQuasiregularMap_iff :
    IsQuasiregularMap oM oN f ↔ ∃ K, IsKQuasiregularMap oM oN K f :=
  Iff.rfl

theorem IsKQuasiregularMap.isQuasiregularMap (hf : IsKQuasiregularMap oM oN K f) :
    IsQuasiregularMap oM oN f := ⟨K, hf⟩

theorem IsKQuasiregularMap.one_le (hf : IsKQuasiregularMap oM oN K f) : 1 ≤ K := hf.1

theorem IsKQuasiregularMap.isSobolevMap (hf : IsKQuasiregularMap oM oN K f) :
    IsSobolevMap I J n f := hf.2.1

theorem IsKQuasiregularMap.continuous (hf : IsKQuasiregularMap oM oN K f) :
    Continuous f := hf.isSobolevMap.continuous

theorem IsKQuasiregularMap.exists_hasWeakMFDerivMap (hf : IsKQuasiregularMap oM oN K f) :
    ∃ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
      HasWeakMFDerivMap I J f Df :=
  hf.2.2.imp fun _ h ↦ h.1

theorem IsQuasiregularMap.isSobolevMap (hf : IsQuasiregularMap oM oN f) :
    IsSobolevMap I J n f :=
  let ⟨_, h⟩ := hf
  h.isSobolevMap

theorem IsQuasiregularMap.continuous (hf : IsQuasiregularMap oM oN f) : Continuous f :=
  hf.isSobolevMap.continuous

theorem IsQuasiregularMap.exists_hasWeakMFDerivMap (hf : IsQuasiregularMap oM oN f) :
    ∃ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x), HasWeakMFDerivMap I J f Df :=
  let ⟨_, h⟩ := hf
  h.exists_hasWeakMFDerivMap

/-- Increasing the distortion bound preserves quasiregularity. -/
theorem IsKQuasiregularMap.weaken (hf : IsKQuasiregularMap oM oN K f) (hKK' : K ≤ K') :
    IsKQuasiregularMap oM oN K' f := by
  obtain ⟨hK, hs, Df, hDf, h⟩ := hf
  refine ⟨hK.trans hKK', hs, Df, hDf, ?_⟩
  filter_upwards [h] with x hx
  have hJ := nonneg_of_mul_nonneg_right ((pow_nonneg (Df x).opNorm_nonneg n).trans hx)
    (zero_lt_one.trans_le hK)
  exact hx.trans (mul_le_mul_of_nonneg_right hKK' hJ)

/-- Every map out of an empty manifold satisfies every admissible bound. -/
@[simp]
theorem isKQuasiregularMap_iff_of_isEmpty [IsEmpty M] :
    IsKQuasiregularMap oM oN K f ↔ 1 ≤ K := by
  refine ⟨IsKQuasiregularMap.one_le, fun hK ↦ ?_⟩
  exact ⟨hK, isSobolevMap_iff.mpr ⟨continuous_of_discreteTopology, isEmptyElim⟩,
    0, hasWeakMFDerivMap_iff.mpr isEmptyElim, Eventually.of_forall isEmptyElim⟩

/-- Test quasiregularity with any weak differential of the map. -/
theorem isKQuasiregularMap_iff (hDf : HasWeakMFDerivMap I J f Df) :
    IsKQuasiregularMap oM oN K f ↔ 1 ≤ K ∧ IsSobolevMap I J n f ∧
      ∀ᶠ x in Manifold.ae I M,
        letI := oM.fact_finrank_tangentSpace x
        letI := oN.fact_finrank_tangentSpace (f x)
        ‖Df x‖ ^ n ≤ K * (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x))
          (Df x).toLinearMap := by
  refine ⟨fun ⟨hK, hf, D, hD, h⟩ ↦ ⟨hK, hf, ?_⟩, fun ⟨hK, hf, h⟩ ↦
    ⟨hK, hf, Df, hDf, h⟩⟩
  filter_upwards [h, hD.ae_eq hf.continuous hDf] with x hx heq
  rwa [← heq]

/-- The pointwise outer distortion bound, including at the zero differential. -/
theorem isKQuasiregularMap_iff_ae_outerDistortion_le
    (hDf : HasWeakMFDerivMap I J f Df) :
    IsKQuasiregularMap oM oN K f ↔ 1 ≤ K ∧ IsSobolevMap I J n f ∧
      ∀ᶠ x in Manifold.ae I M,
        letI := oM.fact_finrank_tangentSpace x
        letI := oN.fact_finrank_tangentSpace (f x)
        (oM.orientationAt x).outerDistortion (oN.orientationAt (f x)) (Df x).toLinearMap ≤
          ENNReal.ofReal K := by
  rw [isKQuasiregularMap_iff hDf]
  refine and_congr_right fun hK ↦ and_congr_right fun _ ↦ eventually_congr
    (Eventually.of_forall fun x ↦ ?_)
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  simpa only [LinearMap.toContinuousLinearMap_coe] using
    ((oM.orientationAt x).outerDistortion_le_ofReal_iff (oN.orientationAt (f x))
      (NeZero.pos n) (zero_le_one.trans hK) (A := (Df x).toLinearMap)).symm

/-- Every weak differential of a quasiregular map satisfies the signed distortion bound. -/
theorem IsKQuasiregularMap.ae_norm_pow_le_mul_orientedJacobian
    (hf : IsKQuasiregularMap oM oN K f) (hDf : HasWeakMFDerivMap I J f Df) :
    ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ‖Df x‖ ^ n ≤ K * (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x))
        (Df x).toLinearMap :=
  ((isKQuasiregularMap_iff hDf).mp hf).2.2

/-- The signed Jacobian is nonnegative almost everywhere for every weak differential. -/
theorem IsKQuasiregularMap.ae_orientedJacobian_nonneg (hf : IsKQuasiregularMap oM oN K f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      0 ≤ (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap := by
  filter_upwards [hf.ae_norm_pow_le_mul_orientedJacobian hDf] with x hx
  exact nonneg_of_mul_nonneg_right ((pow_nonneg (Df x).opNorm_nonneg n).trans hx)
    (zero_lt_one.trans_le hf.one_le)

/-- The Jacobian of a quasiregular map is, almost everywhere, the unsigned volume factor of its
weak differential. -/
theorem IsKQuasiregularMap.ae_orientedJacobian_eq_normDet (hf : IsKQuasiregularMap oM oN K f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap =
        (Df x).toLinearMap.normDet := by
  filter_upwards [hf.ae_orientedJacobian_nonneg hDf] with x hx
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  exact Orientation.orientedJacobian_eq_normDet_of_nonneg _ _ hx

/-- The weak differential vanishes almost everywhere on the zero set of the Jacobian. -/
theorem IsKQuasiregularMap.ae_eq_zero_of_orientedJacobian_eq_zero
    (hf : IsKQuasiregularMap oM oN K f) (hDf : HasWeakMFDerivMap I J f Df) :
    ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap = 0 →
        Df x = 0 := by
  filter_upwards [hf.ae_norm_pow_le_mul_orientedJacobian hDf] with x hx hzero
  by_contra hne
  have hpos := (norm_pos_iff (a := Df x)).mpr hne
  rw [hzero, mul_zero] at hx
  exact (pow_pos hpos n).not_ge hx

/-- A locally constant map is `K`-quasiregular exactly when `1 ≤ K`, whatever the orientations. -/
theorem _root_.IsLocallyConstant.isKQuasiregularMap_iff (hf : IsLocallyConstant f) :
    IsKQuasiregularMap oM oN K f ↔ 1 ≤ K := by
  have := FiniteDimensional.completeSpace ℝ F
  have hsm : ContMDiff I J 1 f := hf.contMDiff
  refine ⟨IsKQuasiregularMap.one_le, fun hK ↦
    (TauCeti.isKQuasiregularMap_iff hsm.hasWeakMFDerivMap_mfderiv).mpr
      ⟨hK, hsm.isSobolevMap, Eventually.of_forall fun x ↦ ?_⟩⟩
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  have h0 : mfderiv I J f x = 0 :=
    ((hasMFDerivAt_const (f x) x).congr_of_eventuallyEq (hf.eventually_eq x)).mfderiv
  simp [h0, ContinuousLinearMap.opNorm_zero, zero_pow (NeZero.ne n),
    Orientation.orientedJacobian_zero_of_pos _ _ (NeZero.pos n)]

/-- Constant maps satisfy every admissible bound in positive dimension. -/
@[simp]
theorem isKQuasiregularMap_const_iff (c : N) :
    IsKQuasiregularMap oM oN K (fun _ : M ↦ c) ↔ 1 ≤ K :=
  (IsLocallyConstant.const c).isKQuasiregularMap_iff

/-- The identity with the same orientation on both sides satisfies every admissible bound. -/
@[simp]
theorem isKQuasiregularMap_id_iff (oM : Manifold.Orientation I M (Fin n)) :
    IsKQuasiregularMap oM oM K id ↔ 1 ≤ K := by
  refine ⟨IsKQuasiregularMap.one_le, fun hK ↦ IsKQuasiregularMap.weaken ?_ hK⟩
  refine (isKQuasiregularMap_iff hasWeakMFDerivMap_id).mpr
    ⟨le_rfl, isSobolevMap_id, Eventually.of_forall fun x ↦ ?_⟩
  let := oM.fact_finrank_tangentSpace x
  simp only [id_eq, ContinuousLinearMap.coe_id, Orientation.orientedJacobian_id,
    one_mul]
  exact pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg _) ContinuousLinearMap.norm_id_le

/-- Reversing the orientations of both manifolds does not change `K`-quasiregularity. -/
@[simp]
theorem isKQuasiregularMap_neg_neg_iff :
    IsKQuasiregularMap (-oM) (-oN) K f ↔ IsKQuasiregularMap oM oN K f := by
  simp only [isKQuasiregularMap_iff_exists, Manifold.Orientation.orientationAt_neg,
    Orientation.orientedJacobian_neg_left, Orientation.orientedJacobian_neg_right, neg_neg]

/-- Reversing the source orientation has the same effect on `K`-quasiregularity as reversing the
target orientation. -/
theorem isKQuasiregularMap_neg_left_iff :
    IsKQuasiregularMap (-oM) oN K f ↔ IsKQuasiregularMap oM (-oN) K f := by
  rw [← isKQuasiregularMap_neg_neg_iff, neg_neg]

/-- Reversing the orientations of both manifolds does not change quasiregularity. -/
@[simp]
theorem isQuasiregularMap_neg_neg_iff :
    IsQuasiregularMap (-oM) (-oN) f ↔ IsQuasiregularMap oM oN f := by
  simp only [isQuasiregularMap_iff, isKQuasiregularMap_neg_neg_iff]

/-- Reversing the source orientation has the same effect on quasiregularity as reversing the
target orientation. -/
theorem isQuasiregularMap_neg_left_iff :
    IsQuasiregularMap (-oM) oN f ↔ IsQuasiregularMap oM (-oN) f := by
  simp only [isQuasiregularMap_iff, isKQuasiregularMap_neg_left_iff]

/-- Reversing the target orientation rules out every finite bound for the identity
of a nonempty manifold. -/
@[simp]
theorem not_isQuasiregularMap_neg_right_id [Nonempty M] (oM : Manifold.Orientation I M (Fin n)) :
    ¬ IsQuasiregularMap oM (-oM) id := by
  rintro ⟨K, hf⟩
  obtain ⟨x, hx⟩ := (hf.ae_orientedJacobian_nonneg
    hasWeakMFDerivMap_id).exists
  simp only [id_eq, ContinuousLinearMap.coe_id, Manifold.Orientation.orientationAt_neg,
    Orientation.orientedJacobian_neg_right, Orientation.orientedJacobian_id,
    Right.nonneg_neg_iff] at hx
  exact one_pos.not_ge hx

end TauCeti
