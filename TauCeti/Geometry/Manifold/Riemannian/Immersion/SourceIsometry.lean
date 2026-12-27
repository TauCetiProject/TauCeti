/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Rescale
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Bilinear

/-!
# Precomposition with a local diffeomorphism or local isometry of the source

Let `f : M → N` be a map into a manifold with a covariant derivative `∇` on `TN`, and let
`ψ : M' → M` be `C²` at `x'` with invertible differential near `x'`. If `f` is `C²` at `ψ x'`, then
the second fundamental form of `f ∘ ψ` at `x'` is that of `f` at `ψ x'`, read through the
differential of `ψ`: `B^{f ∘ ψ}_{x'}(v, w) = B^f_{ψ x'}(dψ v, dψ w)`; this involves no metric on
`M` or `M'`. When `ψ` is a local Riemannian isometry and `f` is `C²` at `ψ x'`, the shape operators
are conjugate, `dψ ∘ S^{f ∘ ψ}_ν = S^f_ν ∘ dψ`, and the mean curvature vectors agree:
`H^{f ∘ ψ}(x') = H^f(ψ x')`.

When `ψ` is a local diffeomorphism at `x'`, the identity for `B` holds for every map `f`, as `B` is
zero by convention where `f` is not `C²`. So does the identity for `H` if moreover `dψ_{x'}`
preserves inner products. The case of the inclusion `U → M` of an open subset says that the second
fundamental form and, with the restricted metric, the mean curvature vector are local: restricting
`f` to `U` does not change them.

## Main results

* `TauCeti.immersionSecondFundamentalFormAt_comp`:
  `B^{f ∘ ψ}_{x'}(v, w) = B^f_{ψ x'}(dψ v, dψ w)` for `f` of class `C²` at `ψ x'`.
* `IsLocalDiffeomorphAt.immersionSecondFundamentalFormAt_comp`: the same for a local diffeomorphism
  `ψ` and an arbitrary map `f`.
* `TauCeti.IsLocalRiemannianIsometry.immersionSecondFundamentalFormAt_comp`: the same for a local
  Riemannian isometry `ψ` and `f` of class `C²` at `ψ x'`.
* `TauCeti.IsLocalRiemannianIsometry.mfderiv_immersionShapeOperatorAt_comp`:
  `dψ (S^{f ∘ ψ}_ν v) = S^f_ν (dψ v)` for `f` of class `C²` at `ψ x'`.
* `TauCeti.IsLocalRiemannianIsometry.immersionMeanCurvatureVector_comp`:
  `H^{f ∘ ψ}(x') = H^f(ψ x')` for `f` of class `C²` at `ψ x'`.
* `IsLocalDiffeomorphAt.immersionMeanCurvatureVector_comp`: the same for an arbitrary map `f`, when
  `ψ` is a local diffeomorphism at `x'` whose differential there preserves inner products.
* `TauCeti.immersionSecondFundamentalFormAt_comp_subtypeVal`,
  `TauCeti.immersionMeanCurvatureVector_comp_subtypeVal`: restriction to an open subset preserves
  `B` and `H`.
* `TauCeti.immersionSecondFundamentalFormAt_comp_ofWithMetric`: the second fundamental form of `f`
  on the copy of `M` carrying a metric is that of `f`.
* `TauCeti.exists_orthonormalBasis_rescale_immersionSecondFundamentalFormAt`: the values of the
  second fundamental form on an orthonormal basis for `g` and on its rescaling for `u g`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8
  (the second fundamental form and the mean curvature of a Riemannian submanifold).
-/

public section

open Bundle Manifold Module VectorField
open scoped InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable
  {E H M F G N E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J 2 N]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']
  {cov : CovariantDerivative J F (TangentSpace J : N → Type _)} {f : M → N} {ψ : M' → M}
  {x' : M'}

/-- **The second fundamental form under precomposition with a local diffeomorphism**: if `f` is `C²`
at `ψ x'`, `ψ` is `C²` at `x'` and the differential of `ψ` is invertible near `x'`, then
`B^{f ∘ ψ}_{x'}(v, w) = B^f_{ψ x'}(dψ v, dψ w)`. No metric on the source is involved. -/
theorem immersionSecondFundamentalFormAt_comp (hf : ContMDiffAt I J 2 f (ψ x'))
    (hψ : ContMDiffAt I' I 2 ψ x') (hψ' : ∀ᶠ y in 𝓝 x', (mfderiv I' I ψ y).IsInvertible)
    (v w : TangentSpace I' x') :
    immersionSecondFundamentalFormAt cov (f ∘ ψ) x' v w =
      immersionSecondFundamentalFormAt cov f (ψ x') (mfderiv I' I ψ x' v)
        (mfderiv I' I ψ x' w) := by
  have hf1 : MDifferentiableAt I J f (ψ x') := hf.mdifferentiableAt (by norm_num)
  have hψx := hψ'.self_of_nhds
  have hfψ : ContMDiffAt I' J 2 (f ∘ ψ) x' := hf.comp x' hψ
  let V : Π y : M, TangentSpace I y := FiberBundle.extend E (mfderiv I' I ψ x' v)
  let W : Π y : M, TangentSpace I y := FiberBundle.extend E (mfderiv I' I ψ x' w)
  have hV : MDiffAt (T% V) (ψ x') := FiberBundle.mdifferentiableAt_extend I E _
  have hW : MDiffAt (T% W) (ψ x') := FiberBundle.mdifferentiableAt_extend I E _
  have hVψ : V (ψ x') = mfderiv I' I ψ x' v := FiberBundle.extend_apply_self E _
  have hWψ : W (ψ x') = mfderiv I' I ψ x' w := FiberBundle.extend_apply_self E _
  have hVx : mpullback I' I ψ V x' = v := by
    rw [mpullback_apply, hVψ, hψx.inverse_apply_self]
  have hWx : mpullback I' I ψ W x' = w := by
    rw [mpullback_apply, hWψ, hψx.inverse_apply_self]
  let U : Π y : M, TangentSpace J (f y) := fun y ↦ mfderiv I J f y (W y)
  have hU : MDifferentiableAt I 𝓘(ℝ, F) (sectionCoord ℝ (F := F) f U (f (ψ x'))) (ψ x') := by
    have h := hf.contMDiffAt_tangentMap (X := (W (ψ x') : TangentBundle I M)) (m := 1)
      (by norm_num)
    exact mdifferentiableAt_sectionCoord f _ ((h.mdifferentiableAt one_ne_zero).comp (ψ x') hW)
      (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f (ψ x')))
  have hfn := (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 hf
  have hψn := (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 hψ
  have heq : ∀ᶠ p in 𝓝 x', mfderiv I' J (f ∘ ψ) p (mpullback I' I ψ W p) = U (ψ p) := by
    filter_upwards [hψ.continuousAt.tendsto hfn, hψn, hψ'] with p hp hψp hψp'
    rw [mfderiv_comp p (hp.mdifferentiableAt (by norm_num)) (hψp.mdifferentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, mpullback_apply, hψp'.self_apply_inverse]
  have hR : immersionSecondFundamentalFormAt cov f (ψ x') (mfderiv I' I ψ x' v)
      (mfderiv I' I ψ x' w) = (orthogonalNormalSpace I J f (ψ x')).starProjection
        (cov.alongMap I f U (ψ x') (V (ψ x'))) := by
    rw [← hVψ, ← hWψ, immersionSecondFundamentalFormAt_apply (cov := cov) hf hV hW,
      immersionSecondFundamentalForm_def]
  have hL : immersionSecondFundamentalFormAt cov (f ∘ ψ) x' v w =
      (orthogonalNormalSpace I' J (f ∘ ψ) x').starProjection
        (cov.alongMap I f U (ψ x') (V (ψ x'))) := by
    have hB := immersionSecondFundamentalFormAt_apply (cov := cov) hfψ
      (hV.mpullback_vectorField hψ hψx (by simp)) (hW.mpullback_vectorField hψ hψx (by simp))
    rw [hVx, hWx] at hB
    rw [hB, immersionSecondFundamentalForm_def, cov.alongMap_congr _ _ heq,
      CovariantDerivative.alongMap_comp cov f U (hψ.mdifferentiableAt (by norm_num)) hf1 hU,
      ContinuousLinearMap.comp_apply, mpullback_apply, hψx.self_apply_inverse]
  have hN := orthogonalNormalSpace_comp hf1 (hψ.mdifferentiableAt (by norm_num)) hψx.bijective.2
  simp only [hL, hR, hN]

/-- The second fundamental form under precomposition with a local diffeomorphism `ψ`, for an
arbitrary map `f`: where `f` is not `C²`, neither is `f ∘ ψ`, and both forms are zero. -/
theorem _root_.IsLocalDiffeomorphAt.immersionSecondFundamentalFormAt_comp
    (hψ : IsLocalDiffeomorphAt I' I 2 ψ x') (v w : TangentSpace I' x') :
    immersionSecondFundamentalFormAt cov (f ∘ ψ) x' v w =
      immersionSecondFundamentalFormAt cov f (ψ x') (mfderiv I' I ψ x' v)
        (mfderiv I' I ψ x' w) := by
  by_cases hf : ContMDiffAt I J 2 f (ψ x')
  · exact TauCeti.immersionSecondFundamentalFormAt_comp hf hψ.contMDiffAt
      (hψ.eventually.mono fun _ hy ↦ hy.isInvertible_mfderiv two_ne_zero) v w
  · rw [immersionSecondFundamentalFormAt_of_not_contMDiffAt hf,
      immersionSecondFundamentalFormAt_of_not_contMDiffAt (f := f ∘ ψ)
        ((hψ.contMDiffAt_comp_iff le_rfl).not.2 hf)]
    simp only [zero_apply]

/-! ### Restriction of the second fundamental form to an open subset -/

/-- **The second fundamental form is local**: restricting `f` to an open subset `U` does not
change it. -/
theorem immersionSecondFundamentalFormAt_comp_subtypeVal (U : TopologicalSpace.Opens M) {x : U}
    (v w : TangentSpace I x) :
    immersionSecondFundamentalFormAt cov (f ∘ Subtype.val) x v w =
      immersionSecondFundamentalFormAt (I := I) cov f (x : M) v w := by
  have h := IsLocalDiffeomorphAt.immersionSecondFundamentalFormAt_comp (cov := cov) (f := f)
    (isLocalDiffeomorph_subtype_val (I := I) (n := 2) x) v w
  simpa only [mfderiv_subtype_val_apply] using h

/-! ### The second fundamental form on the copy carrying a metric -/

section WithMetric

open WithMetric
open scoped ContDiff

variable {k : ℕ∞ω} {g : ContMDiffRiemannianMetric I k E (fun y : M ↦ TangentSpace I y)}

/-- The second fundamental form of `f` on the copy of `M` carrying a metric `g` is that of `f`, for
the same tangent vectors. -/
theorem immersionSecondFundamentalFormAt_comp_ofWithMetric (f : M → N) (x : M)
    (v w : TangentSpace I (toWithMetric g x)) :
    immersionSecondFundamentalFormAt cov (f ∘ ofWithMetric) (toWithMetric g x) v w =
      immersionSecondFundamentalFormAt cov f x (mfderiv I I ofWithMetric (toWithMetric g x) v)
        (mfderiv I I ofWithMetric (toWithMetric g x) w) := by
  have hψ : IsLocalDiffeomorphAt I I 2 (ofWithMetric : WithMetric g → M) (toWithMetric g x) := by
    simpa only [coe_diffeomorph] using (diffeomorph g 2).isLocalDiffeomorph (toWithMetric g x)
  exact hψ.immersionSecondFundamentalFormAt_comp v w

/-- For an orthonormal basis `b` of `T_x M` for `g`, there is an orthonormal basis `b'` for `u g`
with `B(b'ᵢ, b'ⱼ) = (u x)⁻¹ B(bᵢ, bⱼ)`, namely `(√(u x))⁻¹` times `b`. The two sides are formed on
the copies of `M` carrying `u g` and `g`. -/
theorem exists_orthonormalBasis_rescale_immersionSecondFundamentalFormAt {u : M → ℝ}
    {hu : ContMDiff I 𝓘(ℝ) k u} {hu_pos : ∀ y, 0 < u y} (f : M → N) {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I (toWithMetric g x))) :
    ∃ b' : OrthonormalBasis ι ℝ (TangentSpace I (toWithMetric (g.rescale u hu hu_pos) x)),
      ∀ i j, immersionSecondFundamentalFormAt cov (f ∘ ofWithMetric)
          (toWithMetric (g.rescale u hu hu_pos) x) (b' i) (b' j) =
        (u x)⁻¹ • immersionSecondFundamentalFormAt cov (f ∘ ofWithMetric) (toWithMetric g x)
          (b i) (b j) := by
  obtain ⟨b', hb'⟩ := exists_orthonormalBasis_rescale (hf := hu) (hf_pos := hu_pos) b
  refine ⟨b', fun i j ↦ ?_⟩
  have hs : (√(u x))⁻¹ * (√(u x))⁻¹ = (u x)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hu_pos x).le]
  simp only [immersionSecondFundamentalFormAt_comp_ofWithMetric, hb', map_smul, smul_apply,
    smul_smul, hs]

end WithMetric

/-! ### Precomposition with a local diffeomorphism or local isometry of the source -/

variable [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [RiemannianBundle (fun y : M' ↦ TangentSpace I' y)]

/-- If `dψ_{x'}` is invertible and preserves inner products, and the second fundamental form of
`f ∘ ψ` at `x'` is that of `f` at `ψ x'` read through `dψ_{x'}`, then the mean curvature vectors
agree. -/
private theorem immersionMeanCurvatureVector_comp_of_forall
    (hψ : (mfderiv I' I ψ x').IsInvertible)
    (hinner : ∀ v w : TangentSpace I' x', ⟪mfderiv I' I ψ x' v, mfderiv I' I ψ x' w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hB : ∀ v w : TangentSpace I' x', immersionSecondFundamentalFormAt cov (f ∘ ψ) x' v w =
      immersionSecondFundamentalFormAt cov f (ψ x') (mfderiv I' I ψ x' v)
        (mfderiv I' I ψ x' w)) :
    immersionMeanCurvatureVector (I := I') cov (f ∘ ψ) x' =
      immersionMeanCurvatureVector (I := I) cov f (ψ x') := by
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_eq_mfderiv_of_isInvertible hψ hinner
  set b := stdOrthonormalBasis ℝ (TangentSpace I' x')
  have hdim : finrank ℝ E' = finrank ℝ E := e.toLinearEquiv.finrank_eq
  rw [immersionMeanCurvatureVector_eq_sum b, immersionMeanCurvatureVector_eq_sum (b.map e), hdim]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB, OrthonormalBasis.map_apply, he]

/-- **The mean curvature vector under precomposition with a local diffeomorphism of the source**:
if `ψ` is a local diffeomorphism at `x'` whose differential there preserves inner products, then
`H^{f ∘ ψ}(x') = H^f(ψ x')` for every map `f`. -/
theorem _root_.IsLocalDiffeomorphAt.immersionMeanCurvatureVector_comp
    (hψ : IsLocalDiffeomorphAt I' I 2 ψ x')
    (hinner : ∀ v w : TangentSpace I' x',
      ⟪mfderiv I' I ψ x' v, mfderiv I' I ψ x' w⟫_ℝ = ⟪v, w⟫_ℝ) :
    immersionMeanCurvatureVector (I := I') cov (f ∘ ψ) x' =
      immersionMeanCurvatureVector (I := I) cov f (ψ x') :=
  immersionMeanCurvatureVector_comp_of_forall (hψ.isInvertible_mfderiv two_ne_zero) hinner
    hψ.immersionSecondFundamentalFormAt_comp

namespace IsLocalRiemannianIsometry

/-- The case of `TauCeti.immersionSecondFundamentalFormAt_comp` where `ψ` is a local Riemannian
isometry: if `f` is `C²` at `ψ x'`, then `B^{f ∘ ψ}_{x'}(v, w) = B^f_{ψ x'}(dψ v, dψ w)`. -/
theorem immersionSecondFundamentalFormAt_comp (hψ : IsLocalRiemannianIsometry I' I ψ)
    (hf : ContMDiffAt I J 2 f (ψ x')) (v w : TangentSpace I' x') :
    immersionSecondFundamentalFormAt cov (f ∘ ψ) x' v w =
      immersionSecondFundamentalFormAt cov f (ψ x') (mfderiv I' I ψ x' v)
        (mfderiv I' I ψ x' w) :=
  TauCeti.immersionSecondFundamentalFormAt_comp hf (hψ.contMDiff.contMDiffAt.of_le (by simp))
    (.of_forall hψ.isInvertible_mfderiv) v w

/-- If `f` is `C²` at `ψ x'`, precomposing with a local isometry `ψ` of the source preserves the
squared norm of the second fundamental form at the corresponding point. -/
theorem immersionSecondFundamentalFormNormSq_comp_source (hψ : IsLocalRiemannianIsometry I' I ψ)
    (hf : ContMDiffAt I J 2 f (ψ x')) :
    immersionSecondFundamentalFormNormSq (I := I') cov (f ∘ ψ) x' =
      immersionSecondFundamentalFormNormSq (I := I) cov f (ψ x') := by
  obtain ⟨e, he⟩ := hψ.exists_linearIsometryEquiv_eq_mfderiv x'
  simp only [immersionSecondFundamentalFormNormSq_def]
  refine ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_of_linearIsometryEquiv_of_norm_eq
    _ _ e e fun v w ↦ ?_
  rw [hψ.immersionSecondFundamentalFormAt_comp hf]
  simp only [← he]

/-- **The shape operator under precomposition with a local isometry of the source**: if `f` is `C²`
at `ψ x'`, the differential of `ψ` intertwines the shape operators,
`dψ (S^{f ∘ ψ}_ν v) = S^f_ν (dψ v)`. -/
theorem mfderiv_immersionShapeOperatorAt_comp (hψ : IsLocalRiemannianIsometry I' I ψ)
    (hf : ContMDiffAt I J 2 f (ψ x')) (ν : TangentSpace J (f (ψ x'))) (v : TangentSpace I' x') :
    mfderiv I' I ψ x' (immersionShapeOperatorAt (I := I') cov (f ∘ ψ) x' ν v) =
      immersionShapeOperatorAt (I := I) cov f (ψ x') ν (mfderiv I' I ψ x' v) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  obtain ⟨w, rfl⟩ := hψ.mfderiv_surjective x' u
  rw [hψ.inner_mfderiv, inner_immersionShapeOperatorAt, inner_immersionShapeOperatorAt,
    hψ.immersionSecondFundamentalFormAt_comp hf]

/-- **The mean curvature vector under precomposition with a local isometry of the source**: if `f`
is `C²` at `ψ x'`, then `H^{f ∘ ψ}(x') = H^f(ψ x')`. -/
theorem immersionMeanCurvatureVector_comp (hψ : IsLocalRiemannianIsometry I' I ψ)
    (hf : ContMDiffAt I J 2 f (ψ x')) :
    immersionMeanCurvatureVector (I := I') cov (f ∘ ψ) x' =
      immersionMeanCurvatureVector (I := I) cov f (ψ x') :=
  immersionMeanCurvatureVector_comp_of_forall (hψ.isInvertible_mfderiv x') (hψ.inner_mfderiv x')
    (hψ.immersionSecondFundamentalFormAt_comp hf)

end IsLocalRiemannianIsometry

/-! ### Restriction of the mean curvature vector to an open subset -/

section Restriction

open scoped TauCeti

/-- **The mean curvature vector is local**: restricting `f` to an open subset `U`, with the
restricted metric, does not change it. -/
@[simp]
theorem immersionMeanCurvatureVector_comp_subtypeVal (U : TopologicalSpace.Opens M) (x : U) :
    immersionMeanCurvatureVector (I := I) cov (f ∘ Subtype.val) x =
      immersionMeanCurvatureVector (I := I) cov f (x : M) :=
  (isLocalDiffeomorph_subtype_val x).immersionMeanCurvatureVector_comp
    ((IsLocalRiemannianIsometry.subtype_val (I := I) U).inner_mfderiv x)

end Restriction

end TauCeti
