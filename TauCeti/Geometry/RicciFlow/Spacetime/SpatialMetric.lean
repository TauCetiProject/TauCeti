/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RicciFlow.Spacetime.Slice
public import TauCeti.Geometry.RicciFlow.Spacetime.ClockRescale
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight

/-!
# The spatial metric of a spacetime

A Ricci flow spacetime `(𝓜, t, ∂ₜ, g)` carries, besides its clock `(t, ∂ₜ)`, a smooth inner
product `g` on the spatial distribution `ker dt`. Following Kleiner and Lott, such a tensor is
extended to the whole tangent bundle through the splitting `T𝓜 = ker dt ⊕ ⟨∂ₜ⟩`
(`TauCeti.SpacetimeClock.isCompl_ker_mvfderiv_time_span_timeVector`), by declaring `∂ₜ` to be
null. `TauCeti.SpacetimeClock.SpatialMetric` bundles exactly this: a smooth field of symmetric
bilinear forms on `T𝓜` that annihilates `∂ₜ` and is positive definite on `ker dt`. Its value is
determined by its restriction to `ker dt` (`TauCeti.SpacetimeClock.SpatialMetric.ext_of_mem_ker`);
the vectors of length zero are exactly the multiples of `∂ₜ`
(`TauCeti.SpacetimeClock.SpatialMetric.inner_self_eq_zero_iff`).

From a spatial metric we build:

* `TauCeti.SpacetimeClock.SpatialMetric.spacetimeMetric`: the Riemannian metric `g + dt²` on the
  spacetime, for which `∂ₜ` is a unit vector orthogonal to `ker dt`.
* `TauCeti.SpacetimeClock.SpatialMetric.sliceMetric`: the Riemannian metric `g_s` of the time slice
  `𝓜ₛ = t⁻¹(s)` at a positive time `s`, for the slice atlas
  `TauCeti.SpacetimeClock.sliceChartedSpace`. It is the pullback of the spacetime metric along the
  inclusion of the slice
  (`TauCeti.SpacetimeClock.SpatialMetric.spacetimeMetric_inner_mfderiv_coe_slice`), and equally of
  `g`, because the tangent space of the slice is `ker dt`
  (`TauCeti.SpacetimeClock.SpatialMetric.sliceMetric_inner`).
* `TauCeti.SpacetimeClock.SpatialMetric.parabolicRescale`: the spatial metric `Q g` for the
  parabolically rescaled clock `TauCeti.SpacetimeClock.parabolicRescale`, which multiplies time by
  `Q` and `∂ₜ` by `Q⁻¹`.
* `TauCeti.SpacetimeClock.SpatialMetric.IsMetricPreserving` and
  `TauCeti.SpacetimeClock.SpatialMetric.isometrySubgroup`: maps pulling one spatial metric back to
  another, and the isometry group of a spacetime, the time-, `∂ₜ`- and metric-preserving
  self-diffeomorphisms. It is a subgroup of the automorphism group of the clock, unchanged by
  parabolic rescaling, and its elements also preserve the spacetime metric `g + dt²`.

The spatial metric is the remaining datum of a Ricci flow spacetime `(𝓜, t, ∂ₜ, g)`. The Ricci
flow equation `L_{∂ₜ} g = -2 Ric(g)`, which relates it to the Ricci tensors of the slice metrics
`g_s`, is a condition on it and is not part of this structure.

## References

* B. Kleiner and J. Lott, *Singular Ricci flows I*, Acta Math. 219 (2017), Definitions 1.2
  and 1.9, and Appendix A.1 (parabolic rescaling).
* R. H. Bamler and B. Kleiner, *Uniqueness and stability of Ricci flow through singularities*,
  Acta Math. 228 (2022), Definition 5.1.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SpacetimeClock

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- A **spatial metric** on a spacetime with clock `C`: a smooth inner product on the spatial
distribution `ker dt`, extended to the whole tangent bundle by declaring the time vector `∂ₜ`
null. It is a smooth field of symmetric bilinear forms on the tangent spaces which annihilates
`∂ₜ` and is positive definite on `ker dt`; it is determined by its values on `ker dt`.

The structure follows Mathlib's `Bundle.ContMDiffRiemannianMetric`, with positivity restricted to
`ker dt` and the field `inner_timeVector_left` added. -/
@[ext]
structure SpatialMetric (C : SpacetimeClock n M) where
  /-- The bilinear form at each point, on the full tangent space. -/
  inner (x : M) :
    TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ
  /-- The bilinear form is symmetric. -/
  symm (x : M) (v w : TangentSpace (𝓡∂ (n + 1)) x) : inner x v w = inner x w v
  /-- The time vector is null: the form is extended from `ker dt` by `g(∂ₜ, ·) = 0`. -/
  inner_timeVector_left (x : M) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    inner x (C.timeVector x) v = 0
  /-- The form is positive definite on the spatial tangent space `ker dt`. -/
  pos (x : M) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    mvfderiv (𝓡∂ (n + 1)) C.time x v = 0 → v ≠ 0 → 0 < inner x v v
  /-- The bilinear forms depend smoothly on the point, up to the initial slice. -/
  contMDiff : ContMDiff (𝓡∂ (n + 1))
    ((𝓡∂ (n + 1)).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk'
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
      (E := fun x : M ↦
        TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ) x (inner x))

namespace SpatialMetric

variable {C : SpacetimeClock n M} (g : C.SpatialMetric) {x : M} {s Q : ℝ}

attribute [simp] inner_timeVector_left

/-- The time vector is null on the right as well. -/
@[simp]
theorem inner_timeVector_right (v : TangentSpace (𝓡∂ (n + 1)) x) :
    g.inner x v (C.timeVector x) = 0 := by
  rw [g.symm, g.inner_timeVector_left]

/-- Adding multiples of `∂ₜ` to the arguments does not change the spatial metric: it only sees
the spatial components of tangent vectors. -/
theorem inner_add_smul_timeVector (v w : TangentSpace (𝓡∂ (n + 1)) x) (a b : ℝ) :
    g.inner x (v + a • C.timeVector x) (w + b • C.timeVector x) = g.inner x v w := by
  simp

/-- The spatial metric pairs differentiable vector fields to a differentiable function. -/
theorem mdifferentiableAt_inner {Y Z : Π x : M, TangentSpace (𝓡∂ (n + 1)) x}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ g.inner y (Y y) (Z y)) x :=
  MDifferentiableAt.clm_bundle_apply₂_trivial (b := id)
    ((g.contMDiff x).mdifferentiableAt (by simp)) hY hZ

/-- The spatial metric of two tangent vectors is that of their spatial components
`v - dt(v) ∂ₜ`, which lie in `ker dt`. -/
theorem inner_sub_smul_timeVector (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    g.inner x (v - mvfderiv (𝓡∂ (n + 1)) C.time x v • C.timeVector x)
      (w - mvfderiv (𝓡∂ (n + 1)) C.time x w • C.timeVector x) = g.inner x v w := by
  simpa only [sub_eq_add_neg, ← neg_smul] using g.inner_add_smul_timeVector v w _ _

/-- The spatial metric is positive semidefinite on the whole tangent space. -/
theorem inner_self_nonneg (v : TangentSpace (𝓡∂ (n + 1)) x) : 0 ≤ g.inner x v v := by
  rw [← g.inner_sub_smul_timeVector]
  set w := v - mvfderiv (𝓡∂ (n + 1)) C.time x v • C.timeVector x
  rcases eq_or_ne w 0 with hw | hw
  · simp [hw]
  · exact (g.pos x w (C.mvfderiv_time_sub_smul_timeVector v) hw).le

/-- **The null directions of the spatial metric are the time direction.** A tangent vector has
length zero for the spatial metric exactly when it is the multiple `dt(v) ∂ₜ` of the time vector,
that is, when its spatial component vanishes. -/
theorem inner_self_eq_zero_iff (v : TangentSpace (𝓡∂ (n + 1)) x) :
    g.inner x v v = 0 ↔ v = mvfderiv (𝓡∂ (n + 1)) C.time x v • C.timeVector x := by
  rw [← g.inner_sub_smul_timeVector, ← sub_eq_zero (a := v)]
  set w := v - mvfderiv (𝓡∂ (n + 1)) C.time x v • C.timeVector x
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hw
  exact (g.pos x w (C.mvfderiv_time_sub_smul_timeVector v) hw).ne' h

/-- **A spatial metric is determined by its values on `ker dt`.** -/
theorem ext_of_mem_ker {g g' : C.SpatialMetric}
    (h : ∀ x (v w : TangentSpace (𝓡∂ (n + 1)) x), mvfderiv (𝓡∂ (n + 1)) C.time x v = 0 →
      mvfderiv (𝓡∂ (n + 1)) C.time x w = 0 → g.inner x v w = g'.inner x v w) :
    g = g' := by
  ext x v w
  rw [← g.inner_sub_smul_timeVector, ← g'.inner_sub_smul_timeVector]
  exact h x _ _ (C.mvfderiv_time_sub_smul_timeVector v) (C.mvfderiv_time_sub_smul_timeVector w)

/-! ## The spacetime metric -/

/-- Adding the square of the differential of time to the spatial metric gives a symmetric form. -/
private theorem inner_add_smulRight_mvfderiv_time_comm (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    (g.inner x +
      (mvfderiv (𝓡∂ (n + 1)) C.time x).smulRight (mvfderiv (𝓡∂ (n + 1)) C.time x)) v w =
    (g.inner x +
      (mvfderiv (𝓡∂ (n + 1)) C.time x).smulRight (mvfderiv (𝓡∂ (n + 1)) C.time x)) w v := by
  simp [g.symm x v w, mul_comm]

/-- Adding the square of the differential of time to the spatial metric gives a positive definite
form: the spatial metric controls the spatial component of a tangent vector, `dt` its time
component. -/
private theorem inner_add_smulRight_mvfderiv_time_self_pos {v : TangentSpace (𝓡∂ (n + 1)) x}
    (hv : v ≠ 0) :
    0 < (g.inner x +
      (mvfderiv (𝓡∂ (n + 1)) C.time x).smulRight (mvfderiv (𝓡∂ (n + 1)) C.time x)) v v := by
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rcases eq_or_ne (mvfderiv (𝓡∂ (n + 1)) C.time x v) 0 with ht | ht
  · simpa [ht] using g.pos x v ht hv
  · exact add_pos_of_nonneg_of_pos (g.inner_self_nonneg v) (mul_self_pos.2 ht)

/-- The **spacetime metric** `g + dt²` of a spacetime with spatial metric `g`: the Riemannian
metric on the spacetime, smooth up to the initial slice, which agrees with `g` on `ker dt`, makes
the time vector `∂ₜ` a unit vector and makes `∂ₜ` orthogonal to `ker dt`. -/
def spacetimeMetric :
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
  .ofPositiveDefiniteSection
    ⟨fun x ↦ g.inner x +
      (mvfderiv (𝓡∂ (n + 1)) C.time x).smulRight (mvfderiv (𝓡∂ (n + 1)) C.time x), fun x ↦ by
      have hdt := (C.contMDiff_time.of_le (by simp)).contMDiff_totalSpaceMk_mvfderiv (n := ∞) x
      exact (g.contMDiff x).add_section (hdt.clm_bundle_smulRight hdt)⟩
    ((Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(Manifold.mem_symmetricBilinearSections _).2 fun _ ↦
          g.inner_add_smulRight_mvfderiv_time_comm,
        fun _ _ hv ↦ g.inner_add_smulRight_mvfderiv_time_self_pos hv⟩)

/-- The spacetime metric is the spatial metric plus the product of the time components. -/
@[simp]
theorem spacetimeMetric_inner (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    g.spacetimeMetric.inner x v w =
      g.inner x v w + mvfderiv (𝓡∂ (n + 1)) C.time x v * mvfderiv (𝓡∂ (n + 1)) C.time x w :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ x v w

/-- For the spacetime metric, the inner product with the time vector is the time component. In
particular `∂ₜ` is a unit vector orthogonal to `ker dt`. -/
theorem spacetimeMetric_inner_timeVector_left (v : TangentSpace (𝓡∂ (n + 1)) x) :
    g.spacetimeMetric.inner x (C.timeVector x) v = mvfderiv (𝓡∂ (n + 1)) C.time x v := by
  simp

/-! ## The metrics of the time slices -/

/-- The **metric of a time slice**: at a positive time `s`, the Riemannian metric `g_s` on the
slice `𝓜ₛ = {x // C.time x = s}`, for its atlas `TauCeti.SpacetimeClock.sliceChartedSpace`,
obtained by pulling the spacetime metric `g + dt²` back along the inclusion. Since the tangent
space of the slice is `ker dt`, this is the pullback of the spatial metric `g`
(`TauCeti.SpacetimeClock.SpatialMetric.sliceMetric_inner`). -/
def sliceMetric (hs : 0 < s) :
    letI := C.sliceChartedSpace hs
    haveI := C.isManifold_slice hs
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ)
      (TangentSpace 𝓘(ℝ, Fin n → ℝ) : {x : M // C.time x = s} → Type) :=
  letI := C.sliceChartedSpace hs
  haveI := C.isManifold_slice hs
  g.spacetimeMetric.pullback Subtype.val ((C.contMDiff_coe_slice hs).of_le (by simp))
    (C.injective_mfderiv_coe_slice hs)

/-- **The spacetime metric restricts to the slice metrics.** On a time slice at a positive time,
the spacetime metric of the images of two tangent vectors of the slice is their inner product for
the metric `g_s` of the slice. -/
theorem spacetimeMetric_inner_mfderiv_coe_slice (hs : 0 < s) (z : {x : M // C.time x = s}) :
    letI := C.sliceChartedSpace hs
    haveI := C.isManifold_slice hs
    ∀ v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) z,
      g.spacetimeMetric.inner z (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z v)
        (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z w) =
      (g.sliceMetric hs).inner z v w := by
  let := C.sliceChartedSpace hs
  have := C.isManifold_slice hs
  intro v w
  rw [sliceMetric, ContMDiffRiemannianMetric.pullback_inner]

/-- The metric of a time slice is the spatial metric of the images of its tangent vectors. -/
@[simp]
theorem sliceMetric_inner (hs : 0 < s) (z : {x : M // C.time x = s}) :
    letI := C.sliceChartedSpace hs
    haveI := C.isManifold_slice hs
    ∀ v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) z, (g.sliceMetric hs).inner z v w =
      g.inner z (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z v)
        (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z w) := by
  intro v w
  rw [← g.spacetimeMetric_inner_mfderiv_coe_slice hs z, spacetimeMetric_inner,
    C.mvfderiv_time_mfderiv_coe_slice hs z, zero_mul, add_zero]

/-! ## Parabolic rescaling -/

/-- The **parabolic rescaling** of a spatial metric by a time factor `Q > 0`: the spatial metric
`Q g` for the clock `TauCeti.SpacetimeClock.parabolicRescale`, which multiplies time by `Q` and
`∂ₜ` by `Q⁻¹`. Rescaling a Ricci flow spacetime by `λ > 0` rescales its metric in this way with
`Q = λ²`. This is the rescaled spacetime `(𝓜, t/s, s ∂ₜ, g/s)` of Kleiner and Lott, Appendix A.1,
with `Q = s⁻¹`. -/
def parabolicRescale (hQ : 0 < Q) : (C.parabolicRescale hQ).SpatialMetric where
  inner x := Q • g.inner x
  symm x v w := by simp [g.symm x v w]
  inner_timeVector_left x v := by simp
  pos x v ht hv := by
    rw [mvfderiv_parabolicRescale_time, smul_apply, smul_eq_zero, or_iff_right hQ.ne'] at ht
    simp only [smul_apply, smul_eq_mul]
    exact mul_pos hQ (g.pos x v ht hv)
  contMDiff := g.contMDiff.const_smul_section

/-- The rescaled spatial metric is `Q` times the original one. -/
@[simp]
theorem parabolicRescale_inner (hQ : 0 < Q) (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    (g.parabolicRescale hQ).inner x v w = Q * g.inner x v w :=
  (rfl)

/-! ## Isometries -/

section Isometry

variable {n' n'' : ℕ}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n' + 1)) M']
  [IsManifold (𝓡∂ (n' + 1)) ∞ M']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace (EuclideanHalfSpace (n'' + 1)) M'']
  [IsManifold (𝓡∂ (n'' + 1)) ∞ M'']
  {C' : SpacetimeClock n' M'} {C'' : SpacetimeClock n'' M''} (g' : C'.SpatialMetric)
  (g'' : C''.SpatialMetric) {f : M → M'} {φ : M' → M''}

/-- A map `f` between spacetimes with spatial metrics `g` and `g'` *preserves the spatial
metrics* when its differential pulls `g'` back to `g`, `f^* g' = g`. An isometry of Ricci flow
spacetimes is a time- and `∂ₜ`-preserving diffeomorphism with this property. -/
@[mk_iff]
structure IsMetricPreserving (f : M → M') : Prop where
  /-- The differential carries `g` at `x` to `g'` at `f x`. -/
  inner_mfderiv (x : M) (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    g'.inner (f x) (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) f x v)
      (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) f x w) = g.inner x v w

/-- The identity preserves the spatial metric. -/
theorem isMetricPreserving_id : g.IsMetricPreserving g id :=
  ⟨fun x v w ↦ by rw [mfderiv_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    id_eq]⟩

variable {g g' g''}

/-- A composition of differentiable maps preserving the spatial metrics preserves them. -/
theorem IsMetricPreserving.comp (hφ : g'.IsMetricPreserving g'' φ)
    (hf : g.IsMetricPreserving g' f)
    (hφd : ∀ x, MDifferentiableAt (𝓡∂ (n' + 1)) (𝓡∂ (n'' + 1)) φ (f x))
    (hfd : MDifferentiable (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) f) :
    g.IsMetricPreserving g'' (φ ∘ f) :=
  ⟨fun x v w ↦ by
    rw [mfderiv_comp_apply x (hφd x) (hfd x), mfderiv_comp_apply x (hφd x) (hfd x),
      Function.comp_apply, hφ.inner_mfderiv, hf.inner_mfderiv]⟩

/-- The inverse of a diffeomorphism preserving the spatial metrics preserves them. -/
theorem IsMetricPreserving.symm {Φ : M ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n' + 1)⟯ M'}
    (hΦ : g.IsMetricPreserving g' Φ) : g'.IsMetricPreserving g Φ.symm :=
  ⟨fun y v w ↦ by
    have hinv := Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y
    rw [Φ.symm_symm] at hinv
    rw [← hΦ.inner_mfderiv, hinv, hinv, Φ.apply_symm_apply]⟩

/-- Along a diffeomorphism preserving the spatial metrics, the pairing of two pulled-back vector
fields is the pairing of the original fields at the image point. -/
theorem IsMetricPreserving.inner_mpullback {Φ : M ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n' + 1)⟯ M'}
    (hΦ : g.IsMetricPreserving g' Φ) (Y' Z' : Π y : M', TangentSpace (𝓡∂ (n' + 1)) y) (x : M) :
    g.inner x (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ Y' x)
        (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ Z' x) =
      g'.inner (Φ x) (Y' (Φ x)) (Z' (Φ x)) := by
  rw [← hΦ.inner_mfderiv, Φ.mfderiv_apply_mpullback (by simp),
    Φ.mfderiv_apply_mpullback (by simp)]

/-- A differentiable time-preserving map that preserves the spatial metrics also preserves the
spacetime metrics `g + dt²`. -/
theorem IsMetricPreserving.spacetimeMetric_inner_mfderiv (hf : g.IsMetricPreserving g' f)
    (hft : C.IsTimePreserving C' f) (hfx : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) f x)
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    g'.spacetimeMetric.inner (f x) (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) f x v)
      (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) f x w) = g.spacetimeMetric.inner x v w := by
  rw [spacetimeMetric_inner, spacetimeMetric_inner, hf.inner_mfderiv,
    hft.mvfderiv_time_mfderiv hfx, hft.mvfderiv_time_mfderiv hfx]

/-- A map preserves the rescaled spatial metrics exactly when it preserves the original ones. -/
@[simp]
theorem isMetricPreserving_parabolicRescale_iff (hQ : 0 < Q) :
    (g.parabolicRescale hQ).IsMetricPreserving (g'.parabolicRescale hQ) f ↔
      g.IsMetricPreserving g' f := by
  simp only [isMetricPreserving_iff, parabolicRescale_inner, mul_right_inj' hQ.ne']

variable (g) in
/-- The **isometry group** of a spacetime with spatial metric `g`: the self-diffeomorphisms which
preserve time, the time vector field and the spatial metric. It is a subgroup of the automorphism
group `TauCeti.SpacetimeClock.autSubgroup` of the clock. -/
def isometrySubgroup : Subgroup (M ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M) where
  carrier := {Φ | Φ ∈ C.autSubgroup ∧ g.IsMetricPreserving g Φ}
  one_mem' := ⟨C.autSubgroup.one_mem, g.isMetricPreserving_id⟩
  mul_mem' hΦ hΨ := ⟨C.autSubgroup.mul_mem hΦ.1 hΨ.1,
    hΦ.2.comp hΨ.2 (fun _ ↦ Diffeomorph.mdifferentiable _ (by simp) _)
      (Diffeomorph.mdifferentiable _ (by simp))⟩
  inv_mem' hΦ := ⟨C.autSubgroup.inv_mem hΦ.1, hΦ.2.symm⟩

/-- Membership in the isometry group. -/
@[simp]
theorem mem_isometrySubgroup_iff {Φ : M ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M} :
    Φ ∈ g.isometrySubgroup ↔
      (C.IsTimePreserving C Φ ∧ C.IsTimeVectorPreserving C Φ) ∧ g.IsMetricPreserving g Φ := by
  rw [← mem_autSubgroup_iff]
  exact Iff.rfl

variable (g) in
/-- Every isometry is an automorphism of the clock. -/
theorem isometrySubgroup_le_autSubgroup : g.isometrySubgroup ≤ C.autSubgroup :=
  fun _ hΦ ↦ hΦ.1

variable (g) in
/-- **Parabolic rescaling does not change the isometry group.** -/
@[simp]
theorem isometrySubgroup_parabolicRescale (hQ : 0 < Q) :
    (g.parabolicRescale hQ).isometrySubgroup = g.isometrySubgroup := by
  ext
  simp

end Isometry

end SpatialMetric

end SpacetimeClock

end TauCeti
