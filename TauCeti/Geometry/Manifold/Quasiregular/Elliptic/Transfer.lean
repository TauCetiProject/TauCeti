/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.Elliptic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Orientation
import TauCeti.Geometry.Manifold.Quasiregular.ContMDiff
import TauCeti.Geometry.Manifold.Quasiregular.Postcomposition

/-!
# Quasiregular ellipticity under local diffeomorphisms and changes of metric

Let `N` and `P` be oriented Riemannian manifolds of dimension `n ≥ 1` with continuous metrics and
boundaryless models. If `N` is `K`-quasiregularly elliptic and `q : N → P` is a `C¹` local
diffeomorphism that is `K'`-quasiregular, then `P` is `K' K`-quasiregularly elliptic: compose a
non-constant quasiregular map `ℝⁿ → N` with `q`. The composition is not constant because a map from
a connected space with values in a fibre of `q`, which is discrete, is constant. If `N` is compact,
every `C¹` local diffeomorphism that preserves orientations at every point is quasiregular.

Applied to the identity between the copies of one manifold carrying two metrics, this shows that
quasiregular ellipticity of a closed oriented manifold does not depend on the metric. Compactness is
used to compare the two metrics. For a general manifold, a comparison `α |v| ≤ |v|' ≤ β |v|` of the
norms turns `K`-quasiregular ellipticity into `(β / α)ⁿ K`-quasiregular ellipticity.

## Main results

* `TauCeti.IsKQuasiregularlyElliptic.of_isLocalDiffeomorph`: transfer along a quasiregular local
  diffeomorphism.
* `TauCeti.IsQuasiregularlyElliptic.of_isLocalDiffeomorph`: transfer from a compact manifold along
  an orientation-preserving local diffeomorphism, such as a covering.
* `Diffeomorph.isQuasiregularlyElliptic_iff`: invariance of quasiregular ellipticity of compact
  manifolds under orientation-preserving diffeomorphisms.
* `TauCeti.IsKQuasiregularlyElliptic.withMetric`: the constant after a change of metric.
* `TauCeti.isQuasiregularlyElliptic_withMetric_iff`: quasiregular ellipticity of a compact manifold
  does not depend on the metric.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1, p. 1, and §1.1, p. 2.
-/

public section

open Bundle MeasureTheory TauCeti.Manifold.Orientation
open scoped ContDiff Manifold

namespace TauCeti

variable {F G N F' G' P : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {n : ℕ} [NeZero n] {k k' : ℕ∞ω} {K K' α β : ℝ}

section Transfer

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace G'] {L : ModelWithCorners ℝ F' G'} [L.Boundaryless]
  [TopologicalSpace P] [ChartedSpace G' P] [IsManifold L 1 P]
  [RiemannianBundle (fun z : P ↦ TangentSpace L z)]
  [IsContinuousRiemannianBundle F' (fun z : P ↦ TangentSpace L z)]
  {oN : Manifold.Orientation J N (Fin n)} {oP : Manifold.Orientation L P (Fin n)} {q : N → P}

/-- **Transfer of quasiregular ellipticity.** If `N` is `K`-quasiregularly elliptic and the `C¹`
local diffeomorphism `q : N → P` is `K'`-quasiregular, then `P` is `K' K`-quasiregularly
elliptic. -/
theorem IsKQuasiregularlyElliptic.of_isLocalDiffeomorph [MeasureSpace F] [BorelSpace F]
    [(volume : Measure F).IsAddHaarMeasure] (h : IsKQuasiregularlyElliptic oN K)
    (hq : IsLocalDiffeomorph J L 1 q) (hqK : IsKQuasiregularMap oN oP K' q) :
    IsKQuasiregularlyElliptic oP (K' * K) := by
  obtain ⟨f, hf, x, y, hxy⟩ := isKQuasiregularlyElliptic_iff.mp h
  refine isKQuasiregularlyElliptic_iff.mpr
    ⟨q ∘ f, hf.contMDiff_comp hqK hq.contMDiff, ?_⟩
  by_contra! hconst
  -- `q` is injective near `f z`, so a map `f` with `q ∘ f` constant is locally constant.
  refine hxy (IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq f).mpr fun z ↦ ?_) x y)
  obtain ⟨e, he, hqe⟩ := hq.isLocalHomeomorph (f z)
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)]
    with w hw
  exact e.injOn hw he (hqe ▸ hconst w z)

/-- If the compact manifold `N` is quasiregularly elliptic and `q : N → P` is a `C¹` local
diffeomorphism that preserves orientations at every point, for instance a covering, then `P` is
quasiregularly elliptic. -/
theorem IsQuasiregularlyElliptic.of_isLocalDiffeomorph [CompactSpace N]
    (h : IsQuasiregularlyElliptic oN) (hq : IsLocalDiffeomorph J L 1 q)
    (hpres : ∀ y, IsOrientationPreservingAt oN oP q y) : IsQuasiregularlyElliptic oP := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : MeasureSpace F := ⟨Measure.addHaar⟩
  have : (volume : Measure F).IsAddHaarMeasure := inferInstanceAs (Measure.addHaar).IsAddHaarMeasure
  obtain ⟨K, hK⟩ := isQuasiregularlyElliptic_iff_exists_isKQuasiregularlyElliptic.mp h
  obtain ⟨K', hK'⟩ := isQuasiregularMap_iff.mp
    (hq.contMDiff.isQuasiregularMap_of_isOrientationPreservingAt hpres)
  exact (hK.of_isLocalDiffeomorph hq hK').isQuasiregularlyElliptic

/-- Quasiregular ellipticity of compact manifolds is invariant under orientation-preserving `C¹`
diffeomorphisms. -/
theorem _root_.Diffeomorph.isQuasiregularlyElliptic_iff [CompactSpace N] (Φ : N ≃ₘ^1⟮J, L⟯ P)
    (hΦ : ∀ y, IsOrientationPreservingAt oN oP Φ y) :
    IsQuasiregularlyElliptic oN ↔ IsQuasiregularlyElliptic oP := by
  have : CompactSpace P := Φ.toHomeomorph.compactSpace
  exact ⟨fun h ↦ h.of_isLocalDiffeomorph Φ.isLocalDiffeomorph hΦ, fun h ↦
    h.of_isLocalDiffeomorph Φ.symm.isLocalDiffeomorph fun z ↦ (hΦ _).diffeomorph_symm one_ne_zero⟩

end Transfer

section Metric

variable (o : Manifold.Orientation J N (Fin n))
  (g : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y))
  (g' : ContMDiffRiemannianMetric J k' F (fun y : N ↦ TangentSpace J y))

omit [FiniteDimensional ℝ F] [J.Boundaryless] in
/-- The identity map between the copies of `N` carrying two metrics is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_toWithMetric_comp_ofWithMetric :
    IsLocalDiffeomorph J J 1
      (WithMetric.toWithMetric g' ∘ (WithMetric.ofWithMetric : WithMetric g → N)) := by
  simpa only [Diffeomorph.coe_trans, WithMetric.coe_diffeomorph,
    WithMetric.coe_diffeomorph_symm] using
    ((WithMetric.diffeomorph g 1).trans (WithMetric.diffeomorph g' 1).symm).isLocalDiffeomorph

variable {o g g'}

/-- **Quasiregular ellipticity under a change of metric.** If the norms of the metrics `g` and
`g'` satisfy `α |v| ≤ |v|' ≤ β |v|` with `0 < α ≤ β` and `N` is `K`-quasiregularly elliptic for
`g`, then it is `(β / α)ⁿ K`-quasiregularly elliptic for `g'`. The comparison is stated for the
squares of the norms. -/
theorem IsKQuasiregularlyElliptic.withMetric (h : IsKQuasiregularlyElliptic (o.withMetric g) K)
    (hα : 0 < α) (hαβ : α ≤ β)
    (hlower : ∀ y (v : TangentSpace J y), α ^ 2 * g.inner y v v ≤ g'.inner y v v)
    (hupper : ∀ y (v : TangentSpace J y), g'.inner y v v ≤ β ^ 2 * g.inner y v v) :
    IsKQuasiregularlyElliptic (o.withMetric g') ((β / α) ^ n * K) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : MeasureSpace F := ⟨Measure.addHaar⟩
  have : (volume : Measure F).IsAddHaarMeasure := inferInstanceAs (Measure.addHaar).IsAddHaarMeasure
  have hq := isLocalDiffeomorph_toWithMetric_comp_ofWithMetric g g'
  -- The squared norms of a tangent vector for the two metrics.
  have hg (x : WithMetric g) (v : TangentSpace J x) : ‖v‖ ^ 2 =
      g.inner x.ofWithMetric (mfderiv J J WithMetric.ofWithMetric x v)
        (mfderiv J J WithMetric.ofWithMetric x v) := by
    rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def]
  have hg' (x : WithMetric g) (v : TangentSpace J x) :
      ‖mfderiv J J (WithMetric.toWithMetric g' ∘ WithMetric.ofWithMetric) x v‖ ^ 2 =
        g'.inner x.ofWithMetric (mfderiv J J WithMetric.ofWithMetric x v)
          (mfderiv J J WithMetric.ofWithMetric x v) := by
    rw [mfderiv_comp x (WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
      (WithMetric.hasMFDerivAt_ofWithMetric x).mdifferentiableAt, ContinuousLinearMap.comp_apply]
    exact (real_inner_self_eq_norm_sq _).symm.trans ((WithMetric.inner_def _ _ _).trans
      (by rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]))
  refine h.of_isLocalDiffeomorph hq (hq.contMDiff.isKQuasiregularMap_of_isOrientationPreservingAt
    (o.isOrientationPreservingAt_toWithMetric_comp_ofWithMetric g g') hα hαβ (fun x v ↦ ?_)
    fun x v ↦ ?_)
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, hg, hg']
    exact hlower _ _
  · refine le_of_sq_le_sq ?_ (mul_nonneg (hα.le.trans hαβ) (norm_nonneg _))
    rw [mul_pow, hg, hg']
    exact hupper _ _

variable [CompactSpace N]

variable (o g g') in
/-- **Quasiregular ellipticity does not depend on the metric.** A compact oriented manifold is
quasiregularly elliptic for one continuous Riemannian metric exactly when it is for any other. -/
theorem isQuasiregularlyElliptic_withMetric_iff :
    IsQuasiregularlyElliptic (o.withMetric g) ↔ IsQuasiregularlyElliptic (o.withMetric g') :=
  ⟨fun h ↦ h.of_isLocalDiffeomorph (isLocalDiffeomorph_toWithMetric_comp_ofWithMetric g g')
      (o.isOrientationPreservingAt_toWithMetric_comp_ofWithMetric g g'),
    fun h ↦ h.of_isLocalDiffeomorph (isLocalDiffeomorph_toWithMetric_comp_ofWithMetric g' g)
      (o.isOrientationPreservingAt_toWithMetric_comp_ofWithMetric g' g)⟩

variable (o g) in
/-- For a compact manifold that already carries a continuous Riemannian metric, any other metric `g`
gives the same notion of quasiregular ellipticity. -/
theorem isQuasiregularlyElliptic_withMetric_iff_self
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] :
    IsQuasiregularlyElliptic (o.withMetric g) ↔ IsQuasiregularlyElliptic o :=
  (WithMetric.diffeomorph g 1).isQuasiregularlyElliptic_iff fun x ↦ by
    simpa only [WithMetric.coe_diffeomorph] using o.isOrientationPreservingAt_ofWithMetric g x

end Metric

end TauCeti
