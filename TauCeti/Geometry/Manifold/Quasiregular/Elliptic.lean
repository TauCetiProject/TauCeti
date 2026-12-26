/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Euclidean.Basic
public import TauCeti.Geometry.Manifold.Quasiregular.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Quasiregular.Constant
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace

/-!
# Quasiregularly elliptic manifolds

An oriented Riemannian manifold `N` of dimension `n ≥ 1` is `K`-quasiregularly elliptic if there is
a non-constant `K`-quasiregular map `ℝⁿ → N`, where `ℝⁿ` carries the flat metric and its standard
orientation (`TauCeti.Manifold.Orientation.euclideanSpace`). It is quasiregularly elliptic if it is
`K`-quasiregularly elliptic for some `K`.

Constant maps are `K`-quasiregular for every `K ≥ 1`, so the maps in the definition have to be
non-constant: otherwise every nonempty `N` would be elliptic. `ℝⁿ` itself is `K`-quasiregularly
elliptic exactly when `K ≥ 1`, through the identity.

## Main definitions

* `TauCeti.IsKQuasiregularlyElliptic oN K`: there is a non-constant `K`-quasiregular map
  from `ℝⁿ` to `N`.
* `TauCeti.IsQuasiregularlyElliptic oN`: there is a non-constant quasiregular map from `ℝⁿ` to `N`.

## Main results

* `TauCeti.isQuasiregularlyElliptic_iff_exists_isKQuasiregularlyElliptic`: `N` is quasiregularly
  elliptic exactly when it is `K`-quasiregularly elliptic for some `K`.
* `TauCeti.isKQuasiregularlyElliptic_iff_exists_volume_orientedJacobian_pos`: `N` is
  `K`-quasiregularly elliptic exactly when some `K`-quasiregular map `ℝⁿ → N` has positive Jacobian
  on a set of positive measure.
* `TauCeti.isKQuasiregularlyElliptic_euclideanSpace_iff`: `ℝⁿ` is `K`-quasiregularly elliptic
  exactly when `1 ≤ K`.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1, p. 1, and §2, p. 6.
-/

public section

open Bundle MeasureTheory
open scoped Manifold

namespace TauCeti

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} [NeZero n] {oN : Manifold.Orientation J N (Fin n)} {K K' : ℝ}

/-- An oriented Riemannian manifold `N` of dimension `n ≥ 1` is `K`-quasiregularly elliptic if there
is a non-constant `K`-quasiregular map from `ℝⁿ`, with the flat metric and the standard orientation,
to `N`. -/
def IsKQuasiregularlyElliptic (oN : Manifold.Orientation J N (Fin n)) (K : ℝ) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin n) → N,
    IsKQuasiregularMap (Manifold.Orientation.euclideanSpace n) oN K f ∧ ∃ x y, f x ≠ f y

/-- An oriented Riemannian manifold `N` of dimension `n ≥ 1` is quasiregularly elliptic if there
is a non-constant quasiregular map from `ℝⁿ`, with the flat metric and the standard orientation,
to `N`. -/
def IsQuasiregularlyElliptic (oN : Manifold.Orientation J N (Fin n)) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin n) → N,
    IsQuasiregularMap (Manifold.Orientation.euclideanSpace n) oN f ∧ ∃ x y, f x ≠ f y

theorem isKQuasiregularlyElliptic_iff :
    IsKQuasiregularlyElliptic oN K ↔ ∃ f : EuclideanSpace ℝ (Fin n) → N,
      IsKQuasiregularMap (Manifold.Orientation.euclideanSpace n) oN K f ∧ ∃ x y, f x ≠ f y :=
  Iff.rfl

theorem isQuasiregularlyElliptic_iff :
    IsQuasiregularlyElliptic oN ↔ ∃ f : EuclideanSpace ℝ (Fin n) → N,
      IsQuasiregularMap (Manifold.Orientation.euclideanSpace n) oN f ∧ ∃ x y, f x ≠ f y :=
  Iff.rfl

/-- A manifold is quasiregularly elliptic exactly when it is `K`-quasiregularly elliptic for
some `K`. -/
theorem isQuasiregularlyElliptic_iff_exists_isKQuasiregularlyElliptic :
    IsQuasiregularlyElliptic oN ↔ ∃ K, IsKQuasiregularlyElliptic oN K := by
  simp only [isQuasiregularlyElliptic_iff, isKQuasiregularlyElliptic_iff, isQuasiregularMap_iff]
  exact ⟨fun ⟨f, ⟨K, hf⟩, h⟩ ↦ ⟨K, f, hf, h⟩, fun ⟨K, f, hf, h⟩ ↦ ⟨f, ⟨K, hf⟩, h⟩⟩

theorem IsKQuasiregularlyElliptic.isQuasiregularlyElliptic (h : IsKQuasiregularlyElliptic oN K) :
    IsQuasiregularlyElliptic oN :=
  isQuasiregularlyElliptic_iff_exists_isKQuasiregularlyElliptic.mpr ⟨K, h⟩

theorem IsKQuasiregularlyElliptic.one_le (h : IsKQuasiregularlyElliptic oN K) : 1 ≤ K :=
  let ⟨_, hf, _⟩ := h
  hf.one_le

/-- Increasing the distortion bound preserves quasiregular ellipticity. -/
theorem IsKQuasiregularlyElliptic.weaken (h : IsKQuasiregularlyElliptic oN K) (hKK' : K ≤ K') :
    IsKQuasiregularlyElliptic oN K' :=
  let ⟨f, hf, hne⟩ := h
  ⟨f, hf.weaken hKK', hne⟩

/-- A quasiregularly elliptic manifold is `K`-quasiregularly elliptic for all sufficiently
large `K`. -/
theorem IsQuasiregularlyElliptic.eventually_isKQuasiregularlyElliptic
    (h : IsQuasiregularlyElliptic oN) : ∀ᶠ K in Filter.atTop, IsKQuasiregularlyElliptic oN K := by
  obtain ⟨K, hK⟩ := isQuasiregularlyElliptic_iff_exists_isKQuasiregularlyElliptic.mp h
  exact Filter.eventually_atTop.mpr ⟨K, fun _ ↦ hK.weaken⟩

/-- A quasiregular map from `ℝⁿ` is non-constant exactly when its Jacobian is positive on a set of
positive measure. -/
private theorem IsQuasiregularMap.volume_orientedJacobian_pos_iff
    {f : EuclideanSpace ℝ (Fin n) → N}
    {Df : (x : EuclideanSpace ℝ (Fin n)) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] TangentSpace J (f x)}
    (hf : IsQuasiregularMap (Manifold.Orientation.euclideanSpace n) oN f)
    (hDf : HasWeakMFDerivMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J f Df) :
    0 < volume {x |
      letI := (Manifold.Orientation.euclideanSpace n).fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      0 < ((Manifold.Orientation.euclideanSpace n).orientationAt x).orientedJacobian
        (oN.orientationAt (f x)) (Df x).toLinearMap} ↔ ∃ x y, f x ≠ f y := by
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := 1)
  rw [← hf.riemannianVolume_orientedJacobian_pos_iff hDf, riemannianVolume_eq_volume]

/-- **Ellipticity through the Jacobian.** A manifold is `K`-quasiregularly elliptic exactly when
some `K`-quasiregular map from `ℝⁿ` has positive Jacobian on a set of positive measure. -/
theorem isKQuasiregularlyElliptic_iff_exists_volume_orientedJacobian_pos :
    IsKQuasiregularlyElliptic oN K ↔ ∃ (f : EuclideanSpace ℝ (Fin n) → N)
      (Df : (x : EuclideanSpace ℝ (Fin n)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] TangentSpace J (f x)),
      IsKQuasiregularMap (Manifold.Orientation.euclideanSpace n) oN K f ∧
      HasWeakMFDerivMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J f Df ∧
      0 < volume {x |
        letI := (Manifold.Orientation.euclideanSpace n).fact_finrank_tangentSpace x
        letI := oN.fact_finrank_tangentSpace (f x)
        0 < ((Manifold.Orientation.euclideanSpace n).orientationAt x).orientedJacobian
          (oN.orientationAt (f x)) (Df x).toLinearMap} := by
  refine isKQuasiregularlyElliptic_iff.trans (exists_congr fun f ↦ ⟨fun ⟨hf, hne⟩ ↦ ?_,
    fun ⟨Df, hf, hDf, h⟩ ↦
      ⟨hf, (hf.isQuasiregularMap.volume_orientedJacobian_pos_iff hDf).mp h⟩⟩)
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
  exact ⟨Df, hf, hDf, (hf.isQuasiregularMap.volume_orientedJacobian_pos_iff hDf).mpr hne⟩

/-- `ℝⁿ` with its standard orientation is `K`-quasiregularly elliptic exactly when `1 ≤ K`. -/
@[simp]
theorem isKQuasiregularlyElliptic_euclideanSpace_iff :
    IsKQuasiregularlyElliptic (Manifold.Orientation.euclideanSpace n) K ↔ 1 ≤ K := by
  refine ⟨IsKQuasiregularlyElliptic.one_le, fun hK ↦ ⟨id, ?_, exists_pair_ne _⟩⟩
  exact (isKQuasiregularMap_id_iff _).mpr hK

/-- `ℝⁿ` with its standard orientation is quasiregularly elliptic. -/
theorem isQuasiregularlyElliptic_euclideanSpace :
    IsQuasiregularlyElliptic (Manifold.Orientation.euclideanSpace n) :=
  (isKQuasiregularlyElliptic_euclideanSpace_iff.mpr le_rfl).isQuasiregularlyElliptic

end TauCeti
