/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Riemannian isometries preserve distance

A native local Riemannian isometry, with source possibly having boundary or corners, preserves
the length of each curve, so it does not increase the Riemannian extended distance
(`TauCeti.IsLocalRiemannianIsometry.riemannianEDist_le`). Applying this to a smooth Riemannian
isometry and to its inverse shows that the isometry preserves the infimum of curve lengths, even
when that infimum is infinite because the points lie in different components. When the ambient
extended distances are the Riemannian distances, the smooth isometry is also an isometry of
extended metric spaces, and coercing `Isom I M` to `M ≃ᵢ M` preserves the group operations.

The geometric fact is the invariance of Riemannian distance under isometries; see J. M. Lee,
*Introduction to Riemannian Manifolds*, 2nd ed., Chapter 2.
-/

public section

open Bundle Manifold
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace TauCeti.RiemannianIsometry

section Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A native local Riemannian isometry does not increase the Riemannian extended distance: every
`C¹` curve joining `x` to `y` is carried to a curve of the same length joining `f x` to `f y`. -/
theorem _root_.TauCeti.IsLocalRiemannianIsometry.riemannianEDist_le
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) (x y : M) :
    Manifold.riemannianEDist J (f x) (f y) ≤ Manifold.riemannianEDist I x y := by
  simpa using Manifold.riemannianEDist_le_mul (hf.contMDiff.of_le (by simp)) one_ne_zero
    (fun x v ↦ by simp [hf.norm_mfderiv]) x y

/-- A smooth Riemannian isometry preserves Riemannian extended distance, including between
points in distinct connected components. -/
@[simp]
theorem riemannianEDist_eq (Φ : RiemannianIsometry I J M N) (x y : M) :
    Manifold.riemannianEDist J (Φ x) (Φ y) = Manifold.riemannianEDist I x y := by
  apply le_antisymm (Φ.isLocalRiemannianIsometry.riemannianEDist_le x y)
  simpa using Φ.symm.isLocalRiemannianIsometry.riemannianEDist_le (Φ x) (Φ y)

end Intrinsic

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hM : IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [PseudoEMetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [hN : IsRiemannianManifold J N]

/-- A local Riemannian isometry maps each metric ball into the ball of the same radius
centered at the image point. -/
theorem _root_.TauCeti.IsLocalRiemannianIsometry.mapsTo_eball
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) (x : M) (r : ℝ≥0∞) :
    Set.MapsTo f (Metric.eball x r) (Metric.eball (f x) r) := by
  intro y hy
  simpa only [Metric.mem_eball, IsRiemannianManifold.out (I := J)] using
    (hf.riemannianEDist_le y x).trans_lt
      (by simpa only [Metric.mem_eball, IsRiemannianManifold.out (I := I)] using hy)

/-- A smooth Riemannian isometry between spaces equipped with their Riemannian extended distances
is an isometry of extended metric spaces; in particular it coerces to `M ≃ᵢ N`. -/
instance : IsometryClass (RiemannianIsometry I J M N) M N where
  isometry Φ := by
    intro x y
    rw [IsRiemannianManifold.out (I := J), IsRiemannianManifold.out (I := I),
      Φ.riemannianEDist_eq]

/-- The metric equivalence of the inverse is the inverse metric equivalence. -/
@[simp]
theorem toIsometryEquiv_symm (Φ : RiemannianIsometry I J M N) :
    ((Φ.symm : RiemannianIsometry J I N M) : N ≃ᵢ M) = (Φ : M ≃ᵢ N).symm := by
  ext x
  apply (Φ : M ≃ᵢ N).injective
  simp

/-- Evaluating the inverse of `(Φ : M ≃ᵢ N)` agrees with `Φ.symm`. -/
@[simp]
theorem coe_toIsometryEquiv_symm (Φ : RiemannianIsometry I J M N) :
    ⇑(Φ : M ≃ᵢ N).symm = ⇑Φ.symm := by
  rw [← toIsometryEquiv_symm, IsometryClass.coe_coe]

/-- The identity Riemannian isometry induces the identity metric equivalence. -/
@[simp]
theorem toIsometryEquiv_refl :
    ((RiemannianIsometry.refl I M : RiemannianIsometry I I M M) : M ≃ᵢ M) =
      IsometryEquiv.refl M := by
  ext x
  rw [IsometryClass.coe_coe, RiemannianIsometry.refl_apply]
  simp only [IsometryEquiv.coe_eq_toEquiv, IsometryEquiv.refl, Equiv.refl_apply]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
  {P : Type*} [PseudoEMetricSpace P] [ChartedSpace H'' P]
  [RiemannianBundle (fun z : P ↦ TangentSpace K z)] [hP : IsRiemannianManifold K P]

/-- The metric equivalence of a composite is the composite metric equivalence. -/
@[simp]
theorem toIsometryEquiv_trans (Φ : RiemannianIsometry I J M N)
    (Ψ : RiemannianIsometry J K N P) :
    ((Φ.trans Ψ : RiemannianIsometry I K M P) : M ≃ᵢ P) =
      (Φ : M ≃ᵢ N).trans (Ψ : N ≃ᵢ P) := by
  ext x
  simp

/-- The unit of `Isom I M` coerces to the unit of `M ≃ᵢ M`. -/
@[simp]
theorem toIsometryEquiv_one : ((1 : Isom I M) : M ≃ᵢ M) = 1 := by
  ext x
  simp

/-- Coercing `Isom I M` to `M ≃ᵢ M` preserves multiplication. -/
@[simp]
theorem toIsometryEquiv_mul (Φ Ψ : Isom I M) :
    ((Φ * Ψ : Isom I M) : M ≃ᵢ M) = (Φ : M ≃ᵢ M) * (Ψ : M ≃ᵢ M) := by
  ext x
  simp

/-- Coercing `Isom I M` to `M ≃ᵢ M` preserves inversion. -/
@[simp]
theorem toIsometryEquiv_inv (Φ : Isom I M) :
    ((Φ⁻¹ : Isom I M) : M ≃ᵢ M) = (Φ : M ≃ᵢ M)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← toIsometryEquiv_mul, inv_mul_cancel, toIsometryEquiv_one])

/-- Coercing `Isom I M` to `M ≃ᵢ M` preserves division. -/
@[simp]
theorem toIsometryEquiv_div (Φ Ψ : Isom I M) :
    ((Φ / Ψ : Isom I M) : M ≃ᵢ M) = (Φ : M ≃ᵢ M) / (Ψ : M ≃ᵢ M) := by
  simp [div_eq_mul_inv]

/-- Coercing `Isom I M` to `M ≃ᵢ M` preserves natural powers. -/
@[simp]
theorem toIsometryEquiv_pow (Φ : Isom I M) (n : ℕ) :
    ((Φ ^ n : Isom I M) : M ≃ᵢ M) = (Φ : M ≃ᵢ M) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

/-- Coercing `Isom I M` to `M ≃ᵢ M` preserves integer powers. -/
@[simp]
theorem toIsometryEquiv_zpow (Φ : Isom I M) (n : ℤ) :
    ((Φ ^ n : Isom I M) : M ≃ᵢ M) = (Φ : M ≃ᵢ M) ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp

end Ambient

end TauCeti.RiemannianIsometry

end
