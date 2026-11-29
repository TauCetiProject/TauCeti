/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Geometry.Manifold.Riemannian.Cone
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Orthonormal coordinates on the cone tangent space

A cone tangent vector is determined isometrically by its radial velocity
and its link component multiplied by the radius. An orthonormal frame on
the link therefore gives a cone frame by scaling the lifts by the inverse
radius and adjoining the unit radial vector.
-/

public noncomputable section

open Bundle Module
open scoped Bundle ContDiff Manifold

namespace TauCeti.Manifold.Cone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {k : ℕ∞ω}

/-- Orthogonal coordinates for a regular cone tangent vector, with its link component
multiplied by the radius. -/
def tangentSpaceConeEquiv
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : radiusDomain × M) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      ⟨g.cone.toRiemannianMetric⟩
    TangentSpace (𝓘(ℝ).prod I) p ≃ₗᵢ[ℝ] WithLp 2 (ℝ × TangentSpace I p.2) := by
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    ⟨g.cone.toRiemannianMetric⟩
  let e := (tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.1).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.1 : ℝ))
  let s := LinearEquiv.smulOfNeZero ℝ (TangentSpace I p.2) (p.1 : ℝ)
    (coe_radiusDomain_pos p.1).ne'
  let L := (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p).toLinearEquiv.trans
    ((e.toLinearEquiv.prodCongr s).trans (WithLp.linearEquiv 2 ℝ _).symm)
  apply L.isometryOfInner
  intro v w
  have he (u : TangentSpace 𝓘(ℝ) p.1) :
      e u = mvfderiv 𝓘(ℝ) (Subtype.val : radiusDomain → ℝ) p.1 u := by
    simp only [e, ContinuousLinearEquiv.trans_apply, mvfderiv,
      ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
  -- Unpack the product coordinates and apply the defining cone inner-product formula.
  change inner ℝ (WithLp.toLp 2
      (e (tangentSpaceProdEquiv p v).1, (p.1 : ℝ) • (tangentSpaceProdEquiv p v).2))
    (WithLp.toLp 2
      (e (tangentSpaceProdEquiv p w).1, (p.1 : ℝ) • (tangentSpaceProdEquiv p w).2)) = _
  rw [WithLp.prod_inner_apply]
  simp only [Real.inner_apply, real_inner_smul_left, real_inner_smul_right, he]
  rw [g.cone.inner_riemannianBundle, g.cone_inner_eq_mvfderiv, g.inner_riemannianBundle]
  ring

/-- The cone tangent isometry reads the radial velocity and scales the link component. -/
theorem tangentSpaceConeEquiv_apply
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : radiusDomain × M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    tangentSpaceConeEquiv g p v = WithLp.toLp 2
      (mvfderiv 𝓘(ℝ) (Subtype.val : radiusDomain → ℝ) p.1 (tangentSpaceProdEquiv p v).1,
        (p.1 : ℝ) • (tangentSpaceProdEquiv p v).2) := by
  simp only [mvfderiv, ContinuousLinearMap.comp_apply, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe]
  -- The remaining expression is the composed linear equivalence.
  rfl

/-- The inverse tangent isometry divides the link coordinate by the radius. -/
theorem tangentSpaceConeEquiv_symm_apply
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : radiusDomain × M) (a : ℝ) (v : TangentSpace I p.2) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      ⟨g.cone.toRiemannianMetric⟩
    (tangentSpaceConeEquiv g p).symm (WithLp.toLp 2 (a, v)) =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p).symm
        (a • radialVector p.1, (p.1 : ℝ)⁻¹ • v) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    ⟨g.cone.toRiemannianMetric⟩
  apply (tangentSpaceConeEquiv g p).injective
  rw [LinearIsometryEquiv.apply_symm_apply, tangentSpaceConeEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  apply congrArg (WithLp.toLp 2)
  apply Prod.ext
  · simp only [map_smul, mvfderiv_subtype_val_radialVector, smul_eq_mul, mul_one]
  · simp only [smul_smul, mul_inv_cancel₀ (coe_radiusDomain_pos p.1).ne', one_smul]

/-- An orthonormal link basis lifts to an orthonormal cone basis after dividing the
link vectors by the radius and adjoining the outward radial unit vector. -/
theorem exists_orthonormalBasis_cone {ι : Type*} [Fintype ι]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (p : radiusDomain × M) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      ⟨g.cone.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis ι ℝ (TangentSpace I p.2),
      ∃ c : OrthonormalBasis (Fin 1 ⊕ ι) ℝ (TangentSpace (𝓘(ℝ).prod I) p),
        (∀ i : Fin 1, c (Sum.inl i) = prodVectorField radialVector 0 p) ∧
        (∀ i : ι, c (Sum.inr i) = (p.1 : ℝ)⁻¹ •
          (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p).symm (0, b i)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    ⟨g.cone.toRiemannianMetric⟩
  intro b
  let a := FiniteDimensional.orthonormalBasisSingleton (Fin 1) ℝ
    (E := ℝ) (by simp) 1 (by simp)
  let c := (a.prod b).map (tangentSpaceConeEquiv g p).symm
  refine ⟨c, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [c, a, OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply, Sum.elim_inl,
      Function.comp_apply, LinearMap.inl_apply, FiniteDimensional.orthonormalBasisSingleton_apply,
      tangentSpaceConeEquiv_symm_apply, one_smul, smul_zero]
    have h_eval :=
      tangentSpaceProdEquiv_prodVectorField radialVector (0 : Π x : M, TangentSpace I x) p
    simp only [Pi.zero_apply] at h_eval
    rw [← h_eval, ContinuousLinearEquiv.symm_apply_apply]
  · simp only [c, OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply, tangentSpaceConeEquiv_symm_apply, zero_smul,
      ← map_smul]
    rw [Prod.smul_mk, smul_zero]

end TauCeti.Manifold.Cone
