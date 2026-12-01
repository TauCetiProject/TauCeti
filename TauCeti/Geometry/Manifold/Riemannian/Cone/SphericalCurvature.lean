/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.PointwiseCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Gauss
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

/-!
# Spherical link curvature of cones

A normal vector to the cone lies in the tangent hyperplane of the unit sphere
at the link point. Under the sphere inclusion the cone normal space coincides
with the spherical normal space of the link.
-/

public noncomputable section

open Bundle CovariantDerivative Metric Module TauCeti
open scoped Bundle Manifold Topology

namespace TauCeti.Manifold.Cone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {n : ℕ} [Fact (finrank ℝ F = n + 1)]
  {f : M → sphere (0 : F) 1} {p : radiusDomain × M}

local notation "incl" => (((↑) : sphere (0 : F) 1 → F))

/-- The spherical tangent vector maps to a cone normal precisely when it is a normal
to the link in the sphere. -/
theorem mem_orthogonalNormalSpace_parametrization_sphere_iff
    (hf : MDifferentiableAt I (𝓡 n) f p.2) (u : TangentSpace (𝓡 n) (f p.2)) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (parametrization (incl ∘ f) p)).symm
        (mvfderiv (𝓡 n) incl (f p.2) u) ∈
      orthogonalNormalSpace (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization (incl ∘ f)) p ↔
      u ∈ orthogonalNormalSpace I (𝓡 n) f p.2 := by
  have hi : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) incl (f p.2) :=
    (contMDiff_coe_sphere (m := 1) (n := n)).mdifferentiableAt one_ne_zero
  rw [mem_orthogonalNormalSpace_parametrization_iff (hi.comp p.2 hf),
    mem_orthogonalNormalSpace_iff]
  simp only [ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply,
    inner_coe_mvfderiv_subtypeVal_sphere, true_and]
  rw [mvfderiv_comp p.2 hi hf]
  simp only [ContinuousLinearMap.comp_apply, ← inner_tangentSpace_sphere]

/-- Every cone normal is the image of a link normal tangent to the sphere. -/
theorem exists_mvfderiv_sphere_eq_of_mem_orthogonalNormalSpace_parametrization
    (hf : MDifferentiableAt I (𝓡 n) f p.2)
    {u : TangentSpace 𝓘(ℝ, F) (parametrization (incl ∘ f) p)}
    (hu : u ∈ orthogonalNormalSpace (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization (incl ∘ f)) p) :
    ∃ w ∈ orthogonalNormalSpace I (𝓡 n) f p.2,
      mvfderiv (𝓡 n) incl (f p.2) w =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (parametrization (incl ∘ f) p) u := by
  have hi : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) incl (f p.2) :=
    (contMDiff_coe_sphere (m := 1) (n := n)).mdifferentiableAt one_ne_zero
  have hrad := ((mem_orthogonalNormalSpace_parametrization_iff (hi.comp p.2 hf)).mp hu).1
  have hrange : NormedSpace.fromTangentSpace (𝕜 := ℝ) (parametrization (incl ∘ f) p) u ∈
      (mvfderiv (𝓡 n) incl (f p.2)).range := by
    rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hrad
  obtain ⟨w, hw⟩ := hrange
  have h_w : mvfderiv (𝓡 n) incl (f p.2) w =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (parametrization (incl ∘ f) p) u := hw
  refine ⟨w, (mem_orthogonalNormalSpace_parametrization_sphere_iff hf w).mp ?_, h_w⟩
  rw [h_w, ContinuousLinearEquiv.symm_apply_apply]
  exact hu

variable [FiniteDimensional ℝ F]

/-- The cone-normal part of the ambient derivative of a spherical tangent field along the link
agrees with the spherical normal part of its covariant derivative. -/
theorem starProjection_orthogonalNormalSpace_parametrization_mvfderiv_sphere
    (hf : MDifferentiableAt I (𝓡 n) f p.2)
    {S : Π x : M, TangentSpace (𝓡 n) (f x)}
    (hS : MDifferentiableAt I ((𝓡 n).tangent)
      (fun x ↦ (⟨f x, S x⟩ : TangentBundle (𝓡 n) (sphere (0 : F) 1))) p.2)
    (v : TangentSpace I p.2) :
    (orthogonalNormalSpace (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization (incl ∘ f)) p).starProjection
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (parametrization (incl ∘ f) p)).symm
        (mvfderiv I (fun x ↦ mvfderiv (𝓡 n) incl (f x) (S x)) p.2 v)) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (parametrization (incl ∘ f) p)).symm
        (mvfderiv (𝓡 n) incl (f p.2)
          ((orthogonalNormalSpace I (𝓡 n) f p.2).starProjection
            ((leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)).alongMap I f S p.2 v))) := by
  let Q := orthogonalNormalSpace I (𝓡 n) f p.2
  let C := (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)).alongMap I f S p.2 v
  let D := mvfderiv I (fun x ↦ mvfderiv (𝓡 n) incl (f x) (S x)) p.2 v
  let L := mvfderiv (𝓡 n) incl (f p.2)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((mem_orthogonalNormalSpace_parametrization_sphere_iff hf _).mpr
      (Q.starProjection_apply_mem C)) ?_
  intro u hu
  obtain ⟨w, hw, hwu⟩ :=
    exists_mvfderiv_sphere_eq_of_mem_orthogonalNormalSpace_parametrization hf hu
  -- Both Euclidean tangent vectors are identified with ambient vectors.
  change inner ℝ (D - L (Q.starProjection C))
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (parametrization (incl ∘ f) p) u) = 0
  have hi : ContMDiffAt (𝓡 n) 𝓘(ℝ, F) 2 incl (f p.2) :=
    (contMDiff_coe_sphere (m := 2) (n := n)).contMDiffAt
  have h_gauss : inner ℝ C w = inner ℝ D (L w) :=
    (isLeviCivitaConnection_leviCivitaConnection (𝓡 n)).inner_alongMap_eq_inner_mvfderiv
      hi inner_tangentSpace_sphere hf hS v w
  rw [← hwu, inner_sub_left, ← h_gauss, ← inner_tangentSpace_sphere, ← inner_sub_left]
  exact Q.starProjection_inner_eq_zero C w hw

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]

/-- On link tangent vectors rescaled to preserve their lengths, the cone second fundamental
form is `r⁻¹` times the ambient image of the spherical second fundamental form. -/
theorem immersionSecondFundamentalFormAt_parametrization_sphere_inv_smul_link
    (hf : ContMDiffAt I (𝓡 n) 2 f p.2) (u v : TangentSpace I p.2) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization (incl ∘ f)) p
      ((p.1 : ℝ)⁻¹ • (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p).symm (0, u))
      ((p.1 : ℝ)⁻¹ • (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p).symm (0, v)) =
      (p.1 : ℝ)⁻¹ •
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (parametrization (incl ∘ f) p)).symm
          (mvfderiv (𝓡 n) incl (f p.2)
            (immersionSecondFundamentalFormAt (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1))
              f p.2 u v)) := by
  let X := FiberBundle.extend E u
  let Y := FiberBundle.extend E v
  have hX : MDiffAt (T% X) p.2 := FiberBundle.mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% Y) p.2 := FiberBundle.mdifferentiableAt_extend I E v
  have h_X : prodVectorField (I := 𝓘(ℝ)) 0 X p =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p).symm (0, u) := by
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]
    simp only [Pi.zero_apply, X, FiberBundle.extend_apply_self]
  have h_Y : prodVectorField (I := 𝓘(ℝ)) 0 Y p =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p).symm (0, v) := by
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p).injective
    rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]
    simp only [Pi.zero_apply, Y, FiberBundle.extend_apply_self]
  have hi : ContMDiff (𝓡 n) 𝓘(ℝ, F) 2 incl := contMDiff_coe_sphere
  have h_comp :
      (fun y ↦ mvfderiv I (incl ∘ f) y (Y y)) =ᶠ[𝓝 p.2]
        fun y ↦ mvfderiv (𝓡 n) incl (f y) (mfderiv I (𝓡 n) f y (Y y)) := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hf.of_le (by norm_num))] with y hy
    rw [mvfderiv_comp y (hi.mdifferentiable two_ne_zero _) (hy.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply]
  have hS : MDifferentiableAt I (𝓡 n).tangent
      (fun y ↦ (⟨f y, mfderiv I (𝓡 n) f y (Y y)⟩ :
        TangentBundle (𝓡 n) (sphere (0 : F) 1))) p.2 :=
    ((hf.contMDiffAt_tangentMap (m := 1) le_rfl).mdifferentiableAt one_ne_zero).comp p.2 hY
  rw [← h_X, ← h_Y, immersionSecondFundamentalFormAt_parametrization_inv_smul_link
    (hi.contMDiffAt.comp p.2 hf) X hY, h_comp.mvfderiv_eq,
    starProjection_orthogonalNormalSpace_parametrization_mvfderiv_sphere
      (hf.mdifferentiableAt two_ne_zero) hS]
  rw [← FiberBundle.extend_apply_self E u, ← FiberBundle.extend_apply_self E v,
    immersionSecondFundamentalFormAt_apply hf hX hY, immersionSecondFundamentalForm_def]

end TauCeti.Manifold.Cone
