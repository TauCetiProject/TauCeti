/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RicciFlow.Spacetime.SpatialMetric
public import TauCeti.Geometry.Manifold.Riemannian.LieDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Ricci flow equation of a spacetime

A Ricci flow spacetime `(𝓜, t, ∂ₜ, g)` is a spacetime clock `(t, ∂ₜ)` with a spatial metric `g`,
a smooth inner product on `ker dt` extended to the tangent bundle by declaring `∂ₜ` null, which
satisfies the **intrinsic Ricci flow equation** `L_{∂ₜ} g = -2 Ric(g)`: the Lie derivative of `g`
along the time vector field restricts on each time slice `𝓜ₛ` to minus twice the Ricci tensor of
the slice metric `g_s`.

## The Lie derivative along `∂ₜ`

The spatial metric `g` is degenerate, so it has no Levi-Civita connection of its own. We define
its Lie derivative `TauCeti.SpacetimeClock.SpatialMetric.lieDerivativeTimeVector` as the Lie
derivative along `∂ₜ` of the Riemannian spacetime metric `g + dt²`
(`TauCeti.SpacetimeClock.SpatialMetric.spacetimeMetric`), which is a smooth symmetric bilinear
field. The correction `dt²` does not contribute, because `L_{∂ₜ} dt = d (dt (∂ₜ)) = 0`
(`TauCeti.SpacetimeClock.mvfderiv_time_mlieBracket_timeVector`). This is the content of
`TauCeti.SpacetimeClock.SpatialMetric.lieDerivativeTimeVector_apply_fields`: on differentiable
vector fields `Y` and `Z` the tensor is given by the classical formula

`(L_{∂ₜ} g)(Y, Z) = ∂ₜ (g (Y, Z)) - g ([∂ₜ, Y], Z) - g (Y, [∂ₜ, Z])`,

written with `g` alone. Consequently `L_{∂ₜ} g` is again a spatial tensor: it annihilates `∂ₜ`
(`TauCeti.SpacetimeClock.SpatialMetric.lieDerivativeTimeVector_timeVector_left`), so it is
determined by its values on `ker dt`. It is unchanged by parabolic rescaling
(`TauCeti.SpacetimeClock.SpatialMetric.lieDerivativeTimeVector_parabolicRescale`), and it is
natural: a diffeomorphism carrying `∂ₜ` to `∂'ₜ` and pulling `g'` back to `g` pulls `L_{∂'ₜ} g'`
back to `L_{∂ₜ} g`
(`TauCeti.SpacetimeClock.SpatialMetric.IsMetricPreserving.lieDerivativeTimeVector_mfderiv`).

## The Ricci flow equation

`TauCeti.SpacetimeClock.SpatialMetric.IsRicciFlow` asks that at every positive time `s` the
pullback of `L_{∂ₜ} g` to the slice `𝓜ₛ` be `-2` times the Ricci tensor of `g_s`
(`TauCeti.SpacetimeClock.SpatialMetric.sliceMetric`). Since the tangent space of the slice is
`ker dt` and `L_{∂ₜ} g` annihilates `∂ₜ`, this is the equation `L_{∂ₜ} g = -2 Ric(g)` of spatial
tensors at every point of positive time, with `Ric(g)` extended to `T𝓜` through the splitting
`T𝓜 = ker dt ⊕ ⟨∂ₜ⟩`. The equation is imposed at positive times, where the slices carry their
atlas `TauCeti.SpacetimeClock.sliceChartedSpace`. Kleiner–Lott and Bamler–Kleiner also state it on
the initial slice `𝓜₀`, the boundary of `𝓜`; there it is the limit of the equation at positive
times, as both sides are smooth up to the boundary.

In terms of vector fields, `TauCeti.SpacetimeClock.SpatialMetric.isRicciFlow_iff_fields` states
the equation through the classical formula for the Lie derivative, and
`TauCeti.SpacetimeClock.SpatialMetric.IsRicciFlow.mvfderiv_inner_timeVector` reads it along vector
fields commuting with `∂ₜ`, such as the coordinate fields of charts transported along worldlines:
there the time derivative of `g (Y, Z)` is `-2 Ric (Y, Z)`, the classical equation
`∂ₜ g_{ij} = -2 R_{ij}`.

## References

* B. Kleiner and J. Lott, *Singular Ricci flows I*, Acta Math. 219 (2017), Definition 1.2.
* R. H. Bamler and B. Kleiner, *Uniqueness and stability of Ricci flow through singularities*,
  Acta Math. 228 (2022), Definition 5.1.
-/

public section

noncomputable section

open Bundle Set VectorField
open scoped ContDiff Manifold

namespace TauCeti

namespace SpacetimeClock

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] (C : SpacetimeClock n M) {x : M}

/-! ## The time vector field -/

/-- The time vector field is differentiable. -/
theorem mdifferentiableAt_timeVector (x : M) : MDiffAt (T% C.timeVector) x :=
  C.contMDiff_timeVector.contMDiffAt.mdifferentiableAt (by simp)

/-- **The time component of a Lie bracket with `∂ₜ`.** Since `dt (∂ₜ) = 1` is constant, the time
component of `[∂ₜ, Y]` is the derivative along `∂ₜ` of the time component of `Y`; this is
`L_{∂ₜ} dt = 0`. -/
theorem mvfderiv_time_mlieBracket_timeVector {Y : Π x : M, TangentSpace (𝓡∂ (n + 1)) x}
    (hY : MDiffAt (T% Y) x) :
    mvfderiv (𝓡∂ (n + 1)) C.time x (mlieBracket (𝓡∂ (n + 1)) C.timeVector Y x) =
      mvfderiv (𝓡∂ (n + 1)) (fun y ↦ mvfderiv (𝓡∂ (n + 1)) C.time y (Y y)) x
        (C.timeVector x) := by
  have : IsManifold (𝓡∂ (n + 1)) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [mvfderiv_mlieBracket C.contMDiff_time.contMDiffAt (by simp)
    (C.mdifferentiableAt_timeVector x) hY]
  simp [mvfderiv_const]

namespace SpatialMetric

variable {C : SpacetimeClock n M} (g : C.SpatialMetric) {s Q : ℝ}

/-! ## The Lie derivative of the spatial metric along `∂ₜ` -/

/-- The **Lie derivative `L_{∂ₜ} g` of the spatial metric along the time vector field**, as a
smooth bilinear field on the tangent bundle of the spacetime. It is defined as the Lie derivative
along `∂ₜ` of the spacetime metric `g + dt²`, whose `dt²` part has vanishing Lie derivative; on
differentiable vector fields it is given by the classical formula
`∂ₜ (g (Y, Z)) - g ([∂ₜ, Y], Z) - g (Y, [∂ₜ, Z])`
(`TauCeti.SpacetimeClock.SpatialMetric.lieDerivativeTimeVector_apply_fields`). -/
def lieDerivativeTimeVector :
    TauCeti.Manifold.BilinearSection (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1)) : M → Type _) ℝ ∞ :=
  g.spacetimeMetric.lieDerivative ⟨C.timeVector, C.contMDiff_timeVector⟩

/-- The Lie derivative of the spatial metric is symmetric. -/
theorem lieDerivativeTimeVector_comm (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    g.lieDerivativeTimeVector x v w = g.lieDerivativeTimeVector x w v :=
  g.spacetimeMetric.lieDerivative_comm _ x v w

/-- The spatial metric pairs differentiable vector fields to a differentiable function. -/
private theorem mdifferentiableAt_inner_apply {Y Z : Π x : M, TangentSpace (𝓡∂ (n + 1)) x}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ g.inner y (Y y) (Z y)) x :=
  MDifferentiableAt.clm_bundle_apply₂_trivial (b := id)
    ((g.contMDiff x).mdifferentiableAt (by simp)) hY hZ

/-- **The Lie derivative of the spatial metric on vector fields.** For vector fields `Y` and `Z`
differentiable at `x`,
`(L_{∂ₜ} g)(Y, Z) = ∂ₜ (g (Y, Z)) - g ([∂ₜ, Y], Z) - g (Y, [∂ₜ, Z])` at `x`. -/
theorem lieDerivativeTimeVector_apply_fields {Y Z : Π x : M, TangentSpace (𝓡∂ (n + 1)) x}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    g.lieDerivativeTimeVector x (Y x) (Z x) =
      mvfderiv (𝓡∂ (n + 1)) (fun y ↦ g.inner y (Y y) (Z y)) x (C.timeVector x) -
        g.inner x (mlieBracket (𝓡∂ (n + 1)) C.timeVector Y x) (Z x) -
        g.inner x (Y x) (mlieBracket (𝓡∂ (n + 1)) C.timeVector Z x) := by
  have hdY := mdifferentiableAt_mvfderiv_apply C.contMDiff_time.contMDiffAt (by simp) hY
  have hdZ := mdifferentiableAt_mvfderiv_apply C.contMDiff_time.contMDiffAt (by simp) hZ
  rw [lieDerivativeTimeVector, ContMDiffRiemannianMetric.lieDerivative_apply_fields _ _ hY hZ]
  simp only [ContMDiffSection.coeFn_mk, spacetimeMetric_inner]
  rw [mvfderiv_fun_add (g' := fun y ↦ mvfderiv (𝓡∂ (n + 1)) C.time y (Y y) *
      mvfderiv (𝓡∂ (n + 1)) C.time y (Z y)) (g.mdifferentiableAt_inner_apply hY hZ) (hdY.mul hdZ),
    mvfderiv_fun_mul hdY hdZ, C.mvfderiv_time_mlieBracket_timeVector hY,
    C.mvfderiv_time_mlieBracket_timeVector hZ]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- **`L_{∂ₜ} g` annihilates `∂ₜ`.** The Lie derivative of the spatial metric is again a spatial
tensor. -/
@[simp]
theorem lieDerivativeTimeVector_timeVector_left (w : TangentSpace (𝓡∂ (n + 1)) x) :
    g.lieDerivativeTimeVector x (C.timeVector x) w = 0 := by
  have hZ := FiberBundle.mdifferentiableAt_extend (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))
    (V := (TangentSpace (𝓡∂ (n + 1)) : M → Type _)) w
  have h := g.lieDerivativeTimeVector_apply_fields (Y := C.timeVector)
    (C.mdifferentiableAt_timeVector x) hZ
  simpa [mvfderiv_const] using h

/-- **`L_{∂ₜ} g` annihilates `∂ₜ`**, in the second argument. -/
@[simp]
theorem lieDerivativeTimeVector_timeVector_right (v : TangentSpace (𝓡∂ (n + 1)) x) :
    g.lieDerivativeTimeVector x v (C.timeVector x) = 0 := by
  rw [lieDerivativeTimeVector_comm, lieDerivativeTimeVector_timeVector_left]

/-- Adding multiples of `∂ₜ` to the arguments does not change `L_{∂ₜ} g`: it only sees the
spatial components of tangent vectors. -/
theorem lieDerivativeTimeVector_add_smul_timeVector (v w : TangentSpace (𝓡∂ (n + 1)) x)
    (a b : ℝ) :
    g.lieDerivativeTimeVector x (v + a • C.timeVector x) (w + b • C.timeVector x) =
      g.lieDerivativeTimeVector x v w := by
  simp [map_add, map_smul]

/-- **The Lie derivative of a rescaled spatial metric.** Parabolic rescaling multiplies the
spatial metric by `Q` and `∂ₜ` by `Q⁻¹`, so it leaves `L_{∂ₜ} g` unchanged. -/
@[simp]
theorem lieDerivativeTimeVector_parabolicRescale (hQ : 0 < Q) :
    (g.parabolicRescale hQ).lieDerivativeTimeVector = g.lieDerivativeTimeVector := by
  ext x v w
  have hY := FiberBundle.mdifferentiableAt_extend (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))
    (V := (TangentSpace (𝓡∂ (n + 1)) : M → Type _)) v
  have hZ := FiberBundle.mdifferentiableAt_extend (𝓡∂ (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))
    (V := (TangentSpace (𝓡∂ (n + 1)) : M → Type _)) w
  have h' := (g.parabolicRescale hQ).lieDerivativeTimeVector_apply_fields hY hZ
  have h := g.lieDerivativeTimeVector_apply_fields hY hZ
  simp only [FiberBundle.extend_apply_self] at h h'
  have htv : (C.parabolicRescale hQ).timeVector = Q⁻¹ • C.timeVector :=
    funext fun y ↦ parabolicRescale_timeVector hQ y
  have hinner : (fun y ↦ (g.parabolicRescale hQ).inner y
      (FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) v y)
      (FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) w y)) =
      fun y ↦ Q • g.inner y (FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) v y)
        (FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) w y) := by
    ext y
    simp
  rw [h', h, hinner, htv, mlieBracket_const_smul_left (C.mdifferentiableAt_timeVector x),
    mlieBracket_const_smul_left (C.mdifferentiableAt_timeVector x), mvfderiv_const_smul]
  · simp only [parabolicRescale_inner, Pi.smul_apply, smul_apply, map_smul, smul_eq_mul]
    field_simp
  · exact g.mdifferentiableAt_inner_apply hY hZ

/-! ## Naturality -/

section Isometry

variable {n' : ℕ} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace (n' + 1)) M'] [IsManifold (𝓡∂ (n' + 1)) ∞ M']
  {C' : SpacetimeClock n' M'} {g' : C'.SpatialMetric}
  {Φ : M ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n' + 1)⟯ M'}

variable {g}

/-- Along a diffeomorphism preserving the spatial metrics, the pairing of two pulled-back vector
fields is the pairing of the original fields at the image point. -/
private theorem IsMetricPreserving.inner_mpullback (hΦg : g.IsMetricPreserving g' Φ)
    (Y' Z' : Π y : M', TangentSpace (𝓡∂ (n' + 1)) y) (x : M) :
    g.inner x (mpullback (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ Y' x)
        (mpullback (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ Z' x) =
      g'.inner (Φ x) (Y' (Φ x)) (Z' (Φ x)) := by
  rw [← hΦg.inner_mfderiv, Φ.mfderiv_apply_mpullback (by simp),
    Φ.mfderiv_apply_mpullback (by simp)]

/-- **Naturality of `L_{∂ₜ} g`.** A diffeomorphism which carries `∂ₜ` to `∂'ₜ` and pulls the
spatial metric `g'` back to `g` pulls `L_{∂'ₜ} g'` back to `L_{∂ₜ} g`. In particular the
isometries of a spacetime (`TauCeti.SpacetimeClock.SpatialMetric.isometrySubgroup`) preserve
`L_{∂ₜ} g`. -/
theorem IsMetricPreserving.lieDerivativeTimeVector_mfderiv (hΦg : g.IsMetricPreserving g' Φ)
    (hΦt : C.IsTimeVectorPreserving C' Φ) (x : M) (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    g'.lieDerivativeTimeVector (Φ x) (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ x v)
        (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ x w) =
      g.lieDerivativeTimeVector x v w := by
  have : IsManifold (𝓡∂ (n + 1)) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ (n' + 1)) (minSmoothness ℝ 2) M' := IsManifold.of_le (n := ∞) (by simp)
  -- Extend the image vectors to vector fields on `M'` and pull these back to `M`.
  set Y' := FiberBundle.extend (EuclideanSpace ℝ (Fin (n' + 1)))
    (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ x v)
  set Z' := FiberBundle.extend (EuclideanSpace ℝ (Fin (n' + 1)))
    (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ x w)
  have hY' : MDiffAt (T% Y') (Φ x) := FiberBundle.mdifferentiableAt_extend _ _ _
  have hZ' : MDiffAt (T% Z') (Φ x) := FiberBundle.mdifferentiableAt_extend _ _ _
  have hY'x : Y' (Φ x) = mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ x v :=
    FiberBundle.extend_apply_self _ _
  have hZ'x : Z' (Φ x) = mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ x w :=
    FiberBundle.extend_apply_self _ _
  have hinv := Φ.isInvertible_mfderiv (x := x) (by simp)
  have hΦ : CMDiffAt ∞ Φ x := Φ.contMDiff.contMDiffAt
  have hY := hY'.mpullback_vectorField hΦ hinv (by simp)
  have hZ := hZ'.mpullback_vectorField hΦ hinv (by simp)
  have hYx : mpullback (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ Y' x = v := by
    rw [mpullback_apply, hY'x, hinv.inverse_apply_self]
  have hZx : mpullback (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ Z' x = w := by
    rw [mpullback_apply, hZ'x, hinv.inverse_apply_self]
  -- The time vector field is the pullback of the time vector field of `M'`.
  have htv : mpullback (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ C'.timeVector = C.timeVector := by
    ext y
    rw [mpullback_apply, ← hΦt.mfderiv_timeVector y,
      (Φ.isInvertible_mfderiv (x := y) (by simp)).inverse_apply_self]
  have hbracket (W' : Π y : M', TangentSpace (𝓡∂ (n' + 1)) y) (hW' : MDiffAt (T% W') (Φ x)) :
      mlieBracket (𝓡∂ (n + 1)) C.timeVector (mpullback (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ W') x =
        mpullback (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ (mlieBracket (𝓡∂ (n' + 1)) C'.timeVector W') x := by
    rw [← htv, mpullback_mlieBracket (C'.mdifferentiableAt_timeVector (Φ x)) hW' hΦ (by simp)]
  -- The pairing of the pulled-back fields is the pairing on `M'` composed with `Φ`.
  have hfun : (fun y ↦ g.inner y (mpullback (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ Y' y)
      (mpullback (𝓡∂ (n + 1)) (𝓡∂ (n' + 1)) Φ Z' y)) =
      (fun y' ↦ g'.inner y' (Y' y') (Z' y')) ∘ Φ :=
    funext (hΦg.inner_mpullback Y' Z')
  have h := g.lieDerivativeTimeVector_apply_fields hY hZ
  rw [hYx, hZx, hfun, mvfderiv_comp_apply x (g'.mdifferentiableAt_inner_apply hY' hZ')
    (Φ.contMDiff.mdifferentiableAt (by simp)), hΦt.mfderiv_timeVector, hbracket Y' hY',
    hbracket Z' hZ', ← hYx, ← hZx, hΦg.inner_mpullback, hΦg.inner_mpullback, hYx, hZx] at h
  rw [h, ← hY'x, ← hZ'x, g'.lieDerivativeTimeVector_apply_fields hY' hZ']

end Isometry

/-! ## The Ricci flow equation -/

section RicciFlow

variable [T2Space M]

/-- **The intrinsic Ricci flow equation** `L_{∂ₜ} g = -2 Ric(g)` of a spacetime (Kleiner–Lott,
Definition 1.2; Bamler–Kleiner, Definition 5.1): at every positive time `s`, the pullback of the
Lie derivative `L_{∂ₜ} g` to the time slice `𝓜ₛ` is `-2` times the Ricci tensor of the slice
metric `g_s`. A spacetime clock with a spatial metric satisfying it is a **Ricci flow spacetime**.

Since the tangent space of the slice is `ker dt` and `L_{∂ₜ} g` annihilates `∂ₜ`, this determines
`L_{∂ₜ} g` at every point of positive time. -/
def IsRicciFlow : Prop :=
  ∀ ⦃s : ℝ⦄ (hs : 0 < s) (z : {x : M // C.time x = s}),
    letI := C.sliceChartedSpace hs
    haveI := C.isManifold_slice hs
    ∀ u v : TangentSpace 𝓘(ℝ, Fin n → ℝ) z,
      g.lieDerivativeTimeVector z (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z u)
          (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z v) =
        -2 * (g.sliceMetric hs).ricciTensor z u v

/-- The Ricci flow equation on each slice, as a statement about tangent vectors. -/
theorem isRicciFlow_iff :
    g.IsRicciFlow ↔ ∀ ⦃s : ℝ⦄ (hs : 0 < s) (z : {x : M // C.time x = s}),
      letI := C.sliceChartedSpace hs
      haveI := C.isManifold_slice hs
      ∀ u v : TangentSpace 𝓘(ℝ, Fin n → ℝ) z,
        g.lieDerivativeTimeVector z (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z u)
            (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z v) =
          -2 * (g.sliceMetric hs).ricciTensor z u v :=
  Iff.rfl

/-- **The Ricci flow equation through vector fields.** The spatial metric satisfies the Ricci
flow equation exactly when, for all vector fields `Y` and `Z` differentiable at a point `z` of a
slice at a positive time and tangent there to the slice,
`∂ₜ (g (Y, Z)) - g ([∂ₜ, Y], Z) - g (Y, [∂ₜ, Z]) = -2 Ric (Y, Z)` at `z`. -/
theorem isRicciFlow_iff_fields :
    g.IsRicciFlow ↔ ∀ ⦃s : ℝ⦄ (hs : 0 < s) (z : {x : M // C.time x = s}),
      letI := C.sliceChartedSpace hs
      haveI := C.isManifold_slice hs
      ∀ (u v : TangentSpace 𝓘(ℝ, Fin n → ℝ) z) (Y Z : Π x : M, TangentSpace (𝓡∂ (n + 1)) x),
        MDiffAt (T% Y) (z : M) → MDiffAt (T% Z) (z : M) →
        Y z = mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z u →
        Z z = mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z v →
        mvfderiv (𝓡∂ (n + 1)) (fun y ↦ g.inner y (Y y) (Z y)) z (C.timeVector z) -
            g.inner z (mlieBracket (𝓡∂ (n + 1)) C.timeVector Y z) (Z z) -
            g.inner z (Y z) (mlieBracket (𝓡∂ (n + 1)) C.timeVector Z z) =
          -2 * (g.sliceMetric hs).ricciTensor z u v := by
  constructor
  · intro hg s hs z u v Y Z hY hZ hYu hZv
    rw [← g.lieDerivativeTimeVector_apply_fields hY hZ, hYu, hZv]
    exact hg hs z u v
  · intro h s hs z u v
    let := C.sliceChartedSpace hs
    have hY := FiberBundle.mdifferentiableAt_extend (𝓡∂ (n + 1))
      (EuclideanSpace ℝ (Fin (n + 1))) (V := (TangentSpace (𝓡∂ (n + 1)) : M → Type _))
      (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z u)
    have hZ := FiberBundle.mdifferentiableAt_extend (𝓡∂ (n + 1))
      (EuclideanSpace ℝ (Fin (n + 1))) (V := (TangentSpace (𝓡∂ (n + 1)) : M → Type _))
      (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z v)
    have := h hs z u v _ _ hY hZ (FiberBundle.extend_apply_self _ _)
      (FiberBundle.extend_apply_self _ _)
    rwa [← g.lieDerivativeTimeVector_apply_fields hY hZ, FiberBundle.extend_apply_self,
      FiberBundle.extend_apply_self] at this

variable {g}

/-- **The classical Ricci flow equation along fields commuting with `∂ₜ`.** On a Ricci flow
spacetime, let `Y` and `Z` be vector fields differentiable at a point `z` of a slice at a positive
time, tangent there to the slice, and commuting there with `∂ₜ`, such as coordinate fields
transported along worldlines. Then the derivative along `∂ₜ` of `g (Y, Z)` at `z` is `-2` times
the Ricci tensor of the slice metric: `∂ₜ g_{ij} = -2 R_{ij}`. -/
theorem IsRicciFlow.mvfderiv_inner_timeVector (hg : g.IsRicciFlow) (hs : 0 < s)
    (z : {x : M // C.time x = s}) :
    letI := C.sliceChartedSpace hs
    haveI := C.isManifold_slice hs
    ∀ (u v : TangentSpace 𝓘(ℝ, Fin n → ℝ) z) {Y Z : Π x : M, TangentSpace (𝓡∂ (n + 1)) x},
      MDiffAt (T% Y) (z : M) → MDiffAt (T% Z) (z : M) →
      Y z = mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z u →
      Z z = mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡∂ (n + 1)) Subtype.val z v →
      mlieBracket (𝓡∂ (n + 1)) C.timeVector Y z = 0 →
      mlieBracket (𝓡∂ (n + 1)) C.timeVector Z z = 0 →
      mvfderiv (𝓡∂ (n + 1)) (fun y ↦ g.inner y (Y y) (Z y)) z (C.timeVector z) =
        -2 * (g.sliceMetric hs).ricciTensor z u v := by
  intro u v Y Z hY hZ hYu hZv hY₀ hZ₀
  have h := (g.isRicciFlow_iff_fields).1 hg hs z u v Y Z hY hZ hYu hZv
  simpa [hY₀, hZ₀] using h

end RicciFlow

end SpatialMetric

end SpacetimeClock

end TauCeti
