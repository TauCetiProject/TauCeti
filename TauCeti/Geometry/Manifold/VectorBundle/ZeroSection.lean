/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv

/-!
# Tangent spaces along the zero section

The tangent space of a vector bundle at its zero vector splits canonically into the tangent
space of the base and the fibre. The horizontal summand is the differential of the zero
section; the vertical summand is the velocity of scalar multiplication through zero.
Neither a connection nor a norm on the individual fibres is needed.

This decomposition lets one compute the total differential of a map out of a vector bundle
from its restriction to the zero section and its derivatives along the fibres. In particular,
these are the two parts of the differential of the normal exponential in the tubular
neighbourhood theorem.

The horizontal computation generalizes Mathlib's
`TangentBundle.tangentMap_tangentBundle_pure`, by Sébastien Gouëzel and Floris van Doorn,
from tangent bundles to vector bundles. The vertical computation uses the scalar-curve case
`Bundle.TotalSpace.hasMFDerivAt_smul_curve` of the total-space curve criterion.

For a map of total spaces which preserves the zero section and is linear, `v ↦ L v`, on the fibre
over `b`, such as the map of a family of linear maps over the identity of the base, the two
computations give its differential at `0_b` in these splittings: `(u, v) ↦ (u, L v)`
(`TauCeti.Bundle.zeroSectionTangentEquiv_mfderiv_zeroSectionTangentEquiv_symm`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24.
-/

public noncomputable section

open Bundle Filter Set
open scoped Manifold Topology

namespace TauCeti.Bundle

variable {𝕜 B E H F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module 𝕜 (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- The tangent space at a zero vector, identified with the base tangent space times the fibre.
The intrinsic characterization is given by `zeroSectionTangentEquiv_mfderiv_zeroSection` and
`zeroSectionTangentEquiv_symm_inr`. -/
def zeroSectionTangentEquiv (b : B) :
    TangentSpace (I.prod 𝓘(𝕜, F)) (zeroSection F V b) ≃L[𝕜] TangentSpace I b × V b :=
  -- Tangent spaces use the model spaces in the preferred charts. The first factor is thus
  -- already the preferred tangent coordinate at `b`; convert only the fibre coordinate.
  (ContinuousLinearEquiv.refl 𝕜 (TangentSpace I b)).prodCongr
    ((trivializationAt F V b).continuousLinearEquivAt 𝕜 b
      (mem_baseSet_trivializationAt F V b)).symm

/-- The splitting retains the base tangent coordinate and converts the preferred fibre
coordinate back to an intrinsic fibre vector. -/
theorem zeroSectionTangentEquiv_apply (b : B)
    (w : TangentSpace (I.prod 𝓘(𝕜, F)) (zeroSection F V b)) :
    zeroSectionTangentEquiv (I := I) b w =
      (w.1, (trivializationAt F V b).symmL 𝕜 b w.2) := by
  -- The product equivalence acts on the model underlying the dependent tangent space.
  change (w.1, ((trivializationAt F V b).continuousLinearEquivAt 𝕜 b
    (mem_baseSet_trivializationAt F V b)).symm w.2) = _
  rw [Trivialization.symm_continuousLinearEquivAt_eq]

/-- The inverse splitting reads the fibre vector in the preferred trivialization. -/
theorem zeroSectionTangentEquiv_symm_apply (b : B) (w : TangentSpace I b × V b) :
    (zeroSectionTangentEquiv (I := I) b).symm w =
      (w.1, (trivializationAt F V b).continuousLinearMapAt 𝕜 b w.2) := by
  -- The inverse product equivalence acts on the model underlying the dependent tangent space.
  change (w.1, (trivializationAt F V b).continuousLinearEquivAt 𝕜 b
    (mem_baseSet_trivializationAt F V b) w.2) = _
  rw [Trivialization.coe_continuousLinearEquivAt_eq]

/-- A fibre vector gives the vertical tangent vector via the velocity of its scalar line
through zero. -/
theorem zeroSectionTangentEquiv_symm_inr (b : B) (v : V b) :
    (zeroSectionTangentEquiv (I := I) b).symm (0, v) =
      mfderiv 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
        (fun t : 𝕜 ↦ (⟨b, t • v⟩ : TotalSpace F V)) 0 (1 : 𝕜) := by
  -- The scalar line through `v` has velocity `(0, ξ)` at `0`, with `ξ` the fibre
  -- coordinate of `v`.
  have hd : HasMFDerivAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun t : 𝕜 ↦ (⟨b, t • v⟩ : TotalSpace F V)) 0
      ((1 : 𝕜 →L[𝕜] 𝕜).smulRight
        ((0 : E), (trivializationAt F V b (⟨b, v⟩ : TotalSpace F V)).2)) := by
    simpa only [one_smul] using TotalSpace.hasMFDerivAt_smul_curve
      (⟨b, v⟩ : TotalSpace F V) (hasDerivAt_id' (0 : 𝕜))
  rw [hd.mfderiv, zeroSectionTangentEquiv_symm_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _
      (mem_baseSet_trivializationAt F V b)]
  exact (one_smul 𝕜 _).symm

/-- In preferred tangent coordinates, the differential of the zero section is the first
summand inclusion. -/
theorem mfderiv_zeroSection (b : B) :
    mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b =
      ContinuousLinearMap.inl 𝕜 (TangentSpace I b) F := by
  -- In the preferred charts the zero section is the first summand inclusion.
  have key : ∀ y ∈ (extChartAt I b).target,
      (extChartAt I b).symm y ∈ (trivializationAt F V b).baseSet →
      writtenInExtChartAt I (I.prod 𝓘(𝕜, F)) b (zeroSection F V) y =
        ContinuousLinearMap.inl 𝕜 E F y := by
    intro y hy hs
    have h0 := (trivializationAt F V b).zeroSection 𝕜 hs
    simp only [writtenInExtChartAt, Function.comp_apply, FiberBundle.extChartAt,
      PartialEquiv.trans_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq]
    -- The partial equivalence and the trivialization have the same underlying function.
    change (extChartAt I b ((trivializationAt F V b) (zeroSection F V _)).1,
      ((trivializationAt F V b) (zeroSection F V _)).2) = _
    rw [h0]
    exact Prod.ext ((extChartAt I b).right_inv hy) rfl
  have hb : (extChartAt I b).symm (extChartAt I b b) ∈ (trivializationAt F V b).baseSet := by
    rw [extChartAt_to_inv]
    exact mem_baseSet_trivializationAt F V b
  refine HasMFDerivAt.mfderiv ⟨(Trivialization.continuous_zeroSection 𝕜 (E := V)).continuousAt, ?_⟩
  refine (ContinuousLinearMap.inl 𝕜 E F).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
    ?_ (key _ (mem_extChartAt_target b) hb)
  filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem (I := I) (mem_extChartAt_target b),
    nhdsWithin_le_nhds ((continuousAt_extChartAt_symm b).eventually
      ((trivializationAt F V b).open_baseSet.mem_nhds hb))] with y hy hs using key y hy hs

/-- In the preferred chart at `0_b`, the tangent space of the zero section is the axis `E × 0`. -/
theorem range_mfderiv_zeroSection (b : B) :
    LinearMap.range (mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b).toLinearMap =
      LinearMap.range (LinearMap.inl 𝕜 (TangentSpace I b) F) := by
  rw [mfderiv_zeroSection]
  exact congrArg LinearMap.range (ContinuousLinearMap.coe_inl ..)

/-- The differential of the zero section is the horizontal summand of the canonical
splitting. -/
@[simp]
theorem zeroSectionTangentEquiv_mfderiv_zeroSection (b : B) (u : TangentSpace I b) :
    zeroSectionTangentEquiv (I := I) b
      (mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b u) = (u, 0) := by
  rw [zeroSectionTangentEquiv_apply]
  -- The differential lands in a dependent tangent space represented by the model product.
  erw [mfderiv_zeroSection]
  exact Prod.ext rfl (map_zero _)

/-- The inverse splitting is the sum of the differential of the zero section and the
velocity of the scalar line through the given fibre vector. This characterizes the splitting
without reference to a trivialization. -/
theorem zeroSectionTangentEquiv_symm_eq (b : B) (u : TangentSpace I b) (v : V b) :
    (zeroSectionTangentEquiv (I := I) b).symm (u, v) =
      mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b u +
        (zeroSectionTangentEquiv (I := I) b).symm (0, v) := by
  apply (zeroSectionTangentEquiv (I := I) b).injective
  simp

section BundleMap

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : B → Type*} [∀ b, AddCommMonoid (W b)] [∀ b, Module 𝕜 (W b)]
  [∀ b, TopologicalSpace (W b)] [TopologicalSpace (TotalSpace F' W)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- **The differential of a fibrewise linear map along the zero section.** Let `f` be a map of
total spaces which sends the zero section to the zero section, and the fibre over `b` to the fibre
over `b` by a linear map `L : V b →ₗ W b`, and let `f` be differentiable at the zero vector over
`b`. In the canonical splittings of the tangent spaces along the zero sections, the differential
of `f` at `0_b` keeps the base component and applies `L` to the fibre component:
`(u, v) ↦ (u, L v)`. This applies to the map of total spaces of a family of linear maps over the
identity of the base. -/
theorem zeroSectionTangentEquiv_mfderiv_zeroSectionTangentEquiv_symm
    {f : TotalSpace F V → TotalSpace F' W} (h0 : ∀ b', f (zeroSection F V b') = zeroSection F' W b')
    {b : B} {L : V b →ₗ[𝕜] W b} (hfL : ∀ v : V b, f ⟨b, v⟩ = ⟨b, L v⟩)
    (hf : MDifferentiableAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) f (zeroSection F V b))
    (u : TangentSpace I b) (v : V b) :
    zeroSectionTangentEquiv (I := I) b
        (mfderiv (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) f (zeroSection F V b)
          ((zeroSectionTangentEquiv (I := I) b).symm (u, v))) =
      (u, L v) := by
  -- `f` maps the scalar line through `v` to the scalar line through `L v`.
  have hline : f ∘ (fun t : 𝕜 ↦ (⟨b, t • v⟩ : TotalSpace F V)) =
      fun t : 𝕜 ↦ (⟨b, t • L v⟩ : TotalSpace F' W) := by
    funext t
    rw [Function.comp_apply, hfL, map_smul]
  have hcurve : MDifferentiableAt 𝓘(𝕜) (I.prod 𝓘(𝕜, F))
      (fun t : 𝕜 ↦ (⟨b, t • v⟩ : TotalSpace F V)) 0 := by
    simpa only [one_smul] using (TotalSpace.hasMFDerivAt_smul_curve (IB := I)
      (⟨b, v⟩ : TotalSpace F V) (hasDerivAt_id' (0 : 𝕜))).mdifferentiableAt
  have hc0 : (⟨b, (0 : 𝕜) • v⟩ : TotalSpace F V) = zeroSection F V b := by
    rw [zero_smul]
    rfl
  -- The horizontal part is the differential of `f ∘ 0 = 0`, the vertical part the velocity of the
  -- image of the scalar line.
  have hhor : mfderiv (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) f (zeroSection F V b)
      (mfderiv I (I.prod 𝓘(𝕜, F)) (zeroSection F V) b u) =
        mfderiv I (I.prod 𝓘(𝕜, F')) (zeroSection F' W) b u := by
    have hf0 : f ∘ zeroSection F V = zeroSection F' W := funext h0
    rw [← mfderiv_comp_apply b hf (mdifferentiableAt_zeroSection 𝕜 V), hf0]
  have hver : mfderiv (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) f (zeroSection F V b)
      ((zeroSectionTangentEquiv (I := I) b).symm (0, v)) =
        (zeroSectionTangentEquiv (I := I) (V := W) b).symm (0, L v) := by
    have hcomp := mfderiv_comp_apply (0 : 𝕜) (hc0 ▸ hf) hcurve (1 : 𝕜)
    rw [hline, hc0] at hcomp
    rw [zeroSectionTangentEquiv_symm_inr, zeroSectionTangentEquiv_symm_inr]
    exact hcomp.symm
  rw [zeroSectionTangentEquiv_symm_eq, map_add, hhor, hver]
  exact (congrArg (zeroSectionTangentEquiv (I := I) b)
    (zeroSectionTangentEquiv_symm_eq (V := W) b u (L v)).symm).trans
      (ContinuousLinearEquiv.apply_symm_apply _ _)

end BundleMap

end TauCeti.Bundle
