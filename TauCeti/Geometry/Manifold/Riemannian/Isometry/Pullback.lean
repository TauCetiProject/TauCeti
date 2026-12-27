/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Immersion
public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

/-!
# Metrics induced along diffeomorphisms and local isometries, and naturality of curvature

Let `Φ : M → N` be a diffeomorphism and `g` a Riemannian metric on `N`. The metric `Φ^* g` it
induces on `M` (`TauCeti.immersionMetric`, which for a smooth `g` is the smooth pullback
`Bundle.ContMDiffRiemannianMetric.pullback` by
`Bundle.ContMDiffRiemannianMetric.immersionMetric_eq_pullback`) is the metric for which `Φ`
becomes a Riemannian isometry `(M, Φ^* g) → (N, g)`. Conversely a Riemannian isometry, or a local
Riemannian isometry, induces the metric its source already has. These statements need no
regularity of `g`.

Now let `g` be smooth, so that `Φ^* g` is the smooth pullback. Every curvature quantity is
natural under Riemannian isometries, so the curvature of `Φ^* g` at `x` is the curvature of `g` at
`Φ x`. In particular the scalar curvature satisfies `Scal(Φ^* g) = Scal(g) ∘ Φ`; this is the
diffeomorphism-invariance used for positive scalar curvature metrics, and the sectional curvature
of `Φ^* g` on a plane is that of `g` on its image plane. Since curvature is natural under local
Riemannian isometries, the same formula holds along any smooth map whose differential
is invertible at every point, such as a reparametrisation of the `ℝ` factor of `M × ℝ`.

## Main definitions and results

* `Diffeomorph.immersionMetricRiemannianIsometry`: a diffeomorphism `Φ` as a Riemannian isometry
  from the metric `Φ^* g` it induces to `g`. No regularity of `g` is needed.
* `Diffeomorph.withMetricPullbackRiemannianIsometry`: the same isometry between the copies
  `TauCeti.WithMetric` of `M` carrying the smooth pullback `Φ^* g` and of `N` carrying `g`.
* `TauCeti.RiemannianIsometry.immersionMetric_eq`,
  `TauCeti.IsLocalRiemannianIsometry.immersionMetric_eq`: a Riemannian isometry, or a local
  Riemannian isometry, induces the metric its source already has.
* `Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_pullback_of_isInvertible`: a
  smooth map `f` whose differential is invertible at every point is a local Riemannian isometry
  from `f^* g` to `g`.
* `mfderiv_leviCivitaConnection_difference_pullback_of_isInvertible`: the differential
  transports the difference of the Levi-Civita connections of two metrics.
* `Bundle.ContMDiffRiemannianMetric.sectionalCurvature_pullback_of_isInvertible`: the sectional
  curvature of `f^* g` on the plane spanned by `u, v` at `x` is that of `g` on the plane spanned by
  `df_x u, df_x v` at `f x`.
* `Bundle.ContMDiffRiemannianMetric.ricciTensor_pullback_of_isInvertible`: the Ricci tensor of
  `f^* g` on `u, v` at `x` is that of `g` on `df_x u, df_x v` at `f x`.
* `ricciTensor_pullback_ofIsContMDiffRiemannianBundle_of_isInvertible`: the same for the
  installed metric of `N`.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_pullback_of_isInvertible`: the scalar
  curvature of `f^* g` at `x` is the scalar curvature of `g` at `f x`, for any smooth map `f` whose
  differential is invertible at every point.
* `Bundle.ContMDiffRiemannianMetric.isConstantCurvatureTensor_pullback_iff_of_isInvertible`:
  along a surjective map with invertible differential, the pullback metric has constant curvature
  exactly when the original metric does, with the same curvature value.
* `Bundle.ContMDiffRiemannianMetric.riemannCurvatureNorm_pullback_of_isInvertible`: the same
  preservation law for the full curvature norm.
* `Bundle.ContMDiffRiemannianMetric.scalarCurvature_pullback`: in particular, along a
  diffeomorphism `Φ`, `Scal(Φ^* g) = Scal(g) ∘ Φ`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (pullback metrics) and Proposition 7.6 (naturality of curvature).
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

section Isometry

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

namespace Diffeomorph

/-- A diffeomorphism `Φ : M → N` is a Riemannian isometry from the metric it induces on `M` to the
metric of `N`. No regularity of the metric of `N` is needed; for a smooth metric `g`, the source
metric is the smooth pullback `g.pullback Φ` by
`Bundle.ContMDiffRiemannianMetric.immersionMetric_eq_pullback`. -/
def immersionMetricRiemannianIsometry (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    letI := TauCeti.immersionMetric Φ fun x ↦ (Φ.isInvertible_mfderiv (by simp) (x := x)).injective
    TauCeti.RiemannianIsometry I J M N :=
  letI := TauCeti.immersionMetric Φ fun x ↦ (Φ.isInvertible_mfderiv (by simp) (x := x)).injective
  { toDiffeomorph := Φ
    inner_mfderiv' := fun x v w ↦ (TauCeti.immersionMetric_inner Φ _ x v w).symm }

/-- The underlying diffeomorphism of `Φ.immersionMetricRiemannianIsometry` is `Φ`. -/
@[simp]
theorem toDiffeomorph_immersionMetricRiemannianIsometry (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    letI := TauCeti.immersionMetric Φ fun x ↦ (Φ.isInvertible_mfderiv (by simp) (x := x)).injective
    Φ.immersionMetricRiemannianIsometry.toDiffeomorph = Φ :=
  (rfl)

/-- As a function, `Φ.immersionMetricRiemannianIsometry` is `Φ`. -/
@[simp]
theorem coe_immersionMetricRiemannianIsometry (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    letI := TauCeti.immersionMetric Φ fun x ↦ (Φ.isInvertible_mfderiv (by simp) (x := x)).injective
    ⇑Φ.immersionMetricRiemannianIsometry = Φ :=
  (rfl)

end Diffeomorph

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A Riemannian isometry `Φ : M → N` induces the metric `M` already has. -/
theorem TauCeti.RiemannianIsometry.immersionMetric_eq (Φ : TauCeti.RiemannianIsometry I J M N) :
    TauCeti.immersionMetric Φ
        (fun x ↦ TauCeti.injective_mfderiv_of_inner_mfderiv fun v ↦ Φ.inner_mfderiv x v v) =
      ‹RiemannianBundle (fun x : M ↦ TangentSpace I x)› :=
  TauCeti.immersionMetric_eq_of_inner_mfderiv Φ.inner_mfderiv

/-- A local Riemannian isometry `f : M → N` induces the metric `M` already has. -/
theorem TauCeti.IsLocalRiemannianIsometry.immersionMetric_eq {f : M → N}
    (hf : TauCeti.IsLocalRiemannianIsometry I J f) :
    TauCeti.immersionMetric f (fun x ↦ (hf.isInvertible_mfderiv x).injective) =
      ‹RiemannianBundle (fun x : M ↦ TangentSpace I x)› :=
  TauCeti.immersionMetric_eq_of_inner_mfderiv hf.inner_mfderiv

end Isometry

namespace Diffeomorph

open TauCeti TauCeti.WithMetric

variable [FiniteDimensional ℝ F] [IsManifold I 1 M] [IsManifold J 1 N] {n : ℕ∞ω}

/-- A diffeomorphism `Φ : M → N` is a Riemannian isometry from the copy of `M` carrying the
pulled-back metric `Φ^* g` to the copy of `N` carrying `g`. It is
`Diffeomorph.immersionMetricRiemannianIsometry` read on the `TauCeti.WithMetric` copies. -/
def withMetricPullbackRiemannianIsometry (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (hΦ : ContMDiff I J (n + 1) Φ) (hinj : ∀ x, Function.Injective (mfderiv I J Φ x)) :
    RiemannianIsometry I J (WithMetric (g.pullback Φ hΦ hinj)) (WithMetric g) :=
  letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  letI := immersionMetric Φ fun x ↦ (Φ.isInvertible_mfderiv (by simp) (x := x)).injective
  (riemannianIsometryOfInner (g.pullback Φ hΦ hinj) fun x v w ↦ by
      rw [immersionMetric_inner, g.inner_riemannianBundle,
        ContMDiffRiemannianMetric.pullback_inner]).trans
    (Φ.immersionMetricRiemannianIsometry.trans (riemannianIsometry g).symm)

/-- As a function, `Φ.withMetricPullbackRiemannianIsometry g hΦ hinj` is `Φ` read on the copies of
`M` and `N`. -/
@[simp]
theorem withMetricPullbackRiemannianIsometry_apply (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (hΦ : ContMDiff I J (n + 1) Φ) (hinj : ∀ x, Function.Injective (mfderiv I J Φ x))
    (x : WithMetric (g.pullback Φ hΦ hinj)) :
    Φ.withMetricPullbackRiemannianIsometry g hΦ hinj x = toWithMetric g (Φ x.ofWithMetric) := by
  simp [withMetricPullbackRiemannianIsometry]

end Diffeomorph

namespace Bundle.ContMDiffRiemannianMetric

variable [FiniteDimensional ℝ F]

section Connection

variable {k : ℕ∞ω}

variable [IsManifold I 1 M] [IsManifold J 1 N] in
omit [FiniteDimensional ℝ F] in
/-- A smooth map whose differential is invertible at every point is a local Riemannian isometry
from the pullback of a `C^k` metric `g` to `g`. -/
theorem isLocalRiemannianIsometry_pullback_of_isInvertible
    (g : ContMDiffRiemannianMetric J k F (fun y : N ↦ TangentSpace J y)) {f : M → N}
    (hf : ContMDiff I J (∞ + 1) f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible)
    (hk : k ≤ ∞ := by simp) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(g.pullback f (hf.of_le (add_le_add_left hk 1)) fun x ↦
        (hinv x).injective).toRiemannianMetric⟩
    letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I J f :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(g.pullback f (hf.of_le (add_le_add_left hk 1)) fun x ↦
      (hinv x).injective).toRiemannianMetric⟩
  letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  { contMDiff := hf.of_le le_self_add
    isInvertible_mfderiv := hinv
    inner_mfderiv := fun x v w ↦
      (g.pullback_inner f (hf.of_le (add_le_add_left hk 1)) _ x v w).symm }

open CovariantDerivative FiberBundle VectorField

variable [IsManifold I 2 M] [IsManifold J 2 N]

variable {kbar : ℕ∞ω}
  (g : ContMDiffRiemannianMetric J k F (TangentSpace J : N → Type _))
  (gbar : ContMDiffRiemannianMetric J kbar F (TangentSpace J : N → Type _))
  {f : M → N} (hf : ContMDiff I J (∞ + 1) f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible)
  (hk : k ≤ ∞) (hkbar : kbar ≤ ∞)

local notation "P[" h ", " hle "]" => ContMDiffRiemannianMetric.pullback h f
  (hf.of_le (add_le_add_left hle 1))
  (fun x ↦ ContinuousLinearMap.IsInvertible.injective (hinv x))

/-- The differential transports the difference of the two pulled-back Levi-Civita connections
to the difference of the original connections on the images of the tangent arguments. -/
theorem mfderiv_leviCivitaConnection_difference_pullback_of_isInvertible
    (h1 : 1 ≤ k) (h1bar : 1 ≤ kbar) (x : M) (u v : TangentSpace I x) :
    mfderiv I J f x ((P[g, hk].leviCivitaConnection h1).difference
      (P[gbar, hkbar].leviCivitaConnection h1bar) x u v) =
      (g.leviCivitaConnection h1).difference (gbar.leviCivitaConnection h1bar)
        (f x) (mfderiv I J f x u) (mfderiv I J f x v) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨P[g, hk].toRiemannianMetric⟩
  let _ : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
  let hIso := g.isLocalRiemannianIsometry_pullback_of_isInvertible hf hinv hk
  let Y := extend F (mfderiv I J f x u)
  have hY : MDiffAt (T% Y) (f x) := mdifferentiableAt_extend J F _
  have hYx : Y (f x) = mfderiv I J f x u := extend_apply_self F _
  have hpY : mpullback I J f Y x = u := (hIso.mpullback_apply_eq_iff Y u).2 hYx
  have hbar :=
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨P[gbar, hkbar].toRiemannianMetric⟩
    letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨gbar.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le h1bar
    letI : IsContMDiffRiemannianBundle J 1 F (TangentSpace J : N → Type _) :=
      IsContMDiffRiemannianBundle.of_le h1bar
    (gbar.isLocalRiemannianIsometry_pullback_of_isInvertible hf hinv hkbar)
      |>.mfderiv_apply_mpullback_of_isLeviCivitaConnection
        (P[gbar, hkbar].isLeviCivitaConnection_leviCivitaConnection h1bar)
        (gbar.isLeviCivitaConnection_leviCivitaConnection h1bar) hY v
  let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le h1
  let : IsContMDiffRiemannianBundle J 1 F (TangentSpace J : N → Type _) :=
    IsContMDiffRiemannianBundle.of_le h1
  nth_rw 1 [← hpY]
  rw [CovariantDerivative.difference_apply _ _ (hIso.mdifferentiableAt_mpullback hY),
    sub_apply, map_sub,
    hIso.mfderiv_apply_mpullback_of_isLeviCivitaConnection
      (P[g, hk].isLeviCivitaConnection_leviCivitaConnection h1)
      (g.isLeviCivitaConnection_leviCivitaConnection h1) hY v, hbar,
    ← sub_apply, ← CovariantDerivative.difference_apply _ _ hY, hYx]

end Connection

variable [T2Space M] [T2Space N] [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- **Scalar curvature of a pullback along a local diffeomorphism.** If the differential of a
smooth map `f` is invertible at every point, the scalar curvature of `f^* g` at `x` is the scalar
curvature of `g` at `f x`. -/
theorem scalarCurvature_pullback_of_isInvertible
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) {f : M → N}
    (hf : ContMDiff I J (∞ + 1) f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible) (x : M) :
    (g.pullback f hf fun x ↦ (hinv x).injective).scalarCurvature x = g.scalarCurvature (f x) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(g.pullback f hf fun x ↦ (hinv x).injective).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  rw [scalarCurvature_def, scalarCurvature_def,
    (isLocalRiemannianIsometry_pullback_of_isInvertible g hf hinv).scalarCurvature_map x]

/-- Pulling a metric back along a surjective map with invertible differential preserves and
reflects the constant-curvature tensor condition. -/
theorem isConstantCurvatureTensor_pullback_iff_of_isInvertible
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) {f : M → N}
    (hf : ContMDiff I J (∞ + 1) f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible)
    (hsurj : Function.Surjective f) (κ : ℝ) :
    (g.pullback f hf (fun x ↦ (hinv x).injective)).IsConstantCurvatureTensor κ ↔
      g.IsConstantCurvatureTensor κ := by
  let g' := g.pullback f hf (fun x ↦ (hinv x).injective)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  have hiso : TauCeti.IsLocalRiemannianIsometry I J f :=
    g.isLocalRiemannianIsometry_pullback_of_isInvertible hf hinv
  exact (isConstantCurvatureTensor_iff_of_riemannianBundle_eq (g := g') rfl κ).trans
    ((hiso.isConstantCurvatureTensor_iff_of_surjective hsurj κ).symm.trans
      (isConstantCurvatureTensor_iff_of_riemannianBundle_eq (g := g) rfl κ).symm)

/-- The full curvature norm of a pulled-back metric agrees with the original norm at the
image point when the differential is invertible. -/
theorem riemannCurvatureNorm_pullback_of_isInvertible
    (g : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)) {f : M → N}
    (hf : ContMDiff I J (∞ + 1) f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible) (x : M) :
    (g.pullback f hf fun y ↦ (hinv y).injective).riemannCurvatureNorm x =
      g.riemannCurvatureNorm (f x) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(g.pullback f hf fun y ↦ (hinv y).injective).toRiemannianMetric⟩
  let _ : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
  rw [riemannCurvatureNorm_def, riemannCurvatureNorm_def,
    (g.isLocalRiemannianIsometry_pullback_of_isInvertible hf hinv).riemannCurvatureNorm_map x]

/-- **Sectional curvature of a pullback along a local diffeomorphism.** If the differential of a
smooth map `f` is invertible at every point, the sectional curvature of `f^* g` on the plane
spanned by `u, v` at `x` is the sectional curvature of `g` on the plane spanned by `df_x u, df_x v`
at `f x`. -/
theorem sectionalCurvature_pullback_of_isInvertible
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) {f : M → N}
    (hf : ContMDiff I J (∞ + 1) f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible)
    (x : M) (u v : TangentSpace I x) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(g.pullback f hf fun x ↦ (hinv x).injective).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v) =
    (letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection J N).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection J) (f x)
        (mfderiv I J f x u) (mfderiv I J f x v)) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(g.pullback f hf fun x ↦ (hinv x).injective).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  exact ((isLocalRiemannianIsometry_pullback_of_isInvertible g hf hinv).sectionalCurvature_mfderiv
    x u v).symm

/-- **Ricci tensor of a pullback along a local diffeomorphism.** If the differential of a smooth
map `f` is invertible at every point, the Ricci tensor of `f^* g` on `u, v` at `x` is the Ricci
tensor of `g` on `df_x u, df_x v` at `f x`. -/
theorem ricciTensor_pullback_of_isInvertible
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) {f : M → N}
    (hf : ContMDiff I J (∞ + 1) f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible)
    (x : M) (u v : TangentSpace I x) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(g.pullback f hf fun x ↦ (hinv x).injective).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) =
    (letI : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection J N).ricciTensor (f x)
        (mfderiv I J f x u) (mfderiv I J f x v)) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(g.pullback f hf fun x ↦ (hinv x).injective).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  exact ((isLocalRiemannianIsometry_pullback_of_isInvertible g hf hinv).ricciTensor_mfderiv
    x u v).symm

/-- **Ricci tensor of a pullback of the installed metric.** If the differential of a smooth map
`f` is invertible at every point, the Ricci tensor of the pullback of the installed metric of `N`
along `f` on `u, v` at `x` is the Ricci tensor of `N` on `df_x u, df_x v` at `f x`. -/
theorem ricciTensor_pullback_ofIsContMDiffRiemannianBundle_of_isInvertible
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] {f : M → N}
    (hf : ContMDiff I J (∞ + 1) f) (hinv : ∀ x, (mfderiv I J f x).IsInvertible)
    (x : M) (u v : TangentSpace I x) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨((ofIsContMDiffRiemannianBundle (IB := J) (n := ∞) (F := F)
        (V := fun y : N ↦ TangentSpace J y)).pullback f hf
          fun x ↦ (hinv x).injective).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) =
    (CovariantDerivative.leviCivitaConnection J N).ricciTensor (f x)
      (mfderiv I J f x u) (mfderiv I J f x v) := by
  let g := ofIsContMDiffRiemannianBundle (IB := J) (n := ∞) (F := F)
    (V := fun y : N ↦ TangentSpace J y)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(g.pullback f hf fun x ↦ (hinv x).injective).toRiemannianMetric⟩
  -- `isLocalRiemannianIsometry_pullback_of_isInvertible` installs the bundle
  -- `⟨g.toRiemannianMetric⟩` on `N`. Since `ofIsContMDiffRiemannianBundle` is not exposed to this
  -- module, that bundle is only propositionally the installed instance: instance synthesis
  -- rejects the direct term, and `rw` cannot reach the dependent instance arguments of the
  -- Levi-Civita connection. This also blocks transporting `ricciTensor_pullback_of_isInvertible`
  -- along `hg`, so we transport the isometry predicate, which has no such dependent arguments.
  have hg : (⟨g.toRiemannianMetric⟩ : RiemannianBundle (fun y : N ↦ TangentSpace J y)) =
      ‹RiemannianBundle (fun y : N ↦ TangentSpace J y)› :=
    congrArg RiemannianBundle.mk (toRiemannianMetric_ofIsContMDiffRiemannianBundle (IB := J))
  exact ((hg ▸ g.isLocalRiemannianIsometry_pullback_of_isInvertible hf hinv :
    TauCeti.IsLocalRiemannianIsometry I J f).ricciTensor_mfderiv x u v).symm

/-- **Diffeomorphism invariance of scalar curvature.** The scalar curvature of the metric
`Φ^* g` pulled back along a diffeomorphism `Φ` is the scalar curvature of `g` composed with `Φ`. -/
@[simp]
theorem scalarCurvature_pullback
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (hf : ContMDiff I J (∞ + 1) Φ)
    (hinj : ∀ x, Function.Injective (mfderiv I J Φ x)) (x : M) :
    (g.pullback Φ hf hinj).scalarCurvature x = g.scalarCurvature (Φ x) :=
  scalarCurvature_pullback_of_isInvertible g hf (fun _ ↦ Φ.isInvertible_mfderiv (by simp)) x

end Bundle.ContMDiffRiemannianMetric
