/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.SecondFundamentalForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Pointwise second fundamental forms of cone parametrizations

Under the radial and link decomposition of the tangent space, the pointwise
second fundamental form is determined by its values on link tangent vectors.
-/

public noncomputable section

open Bundle CovariantDerivative TauCeti
open scoped Topology Bundle Manifold

namespace TauCeti.Manifold.Cone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : M → F} {p : radiusDomain × M}

/-- A radial tangent vector in the second slot gives zero pointwise. -/
theorem immersionSecondFundamentalFormAt_parametrization_radial
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f p.2) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization f) p
      v (prodVectorField radialVector 0 p) = 0 := by
  let X := FiberBundle.extend (ℝ × E) v
  have hX : MDiffAt (T% X) p := FiberBundle.mdifferentiableAt_extend _ _ _
  have hR : MDiffAt
      (T% (prodVectorField radialVector (0 : Π x : M, TangentSpace I x))) p :=
    mdifferentiableAt_prodVectorField
      ((contMDiff_radialVector (k := 1)).mdifferentiableAt one_ne_zero)
      ((contMDiff_zeroSection ℝ (TangentSpace I)).mdifferentiableAt one_ne_zero)
  rw [← FiberBundle.extend_apply_self (F := ℝ × E) v,
    immersionSecondFundamentalFormAt_apply (contMDiffAt_parametrization hf) hX hR]
  exact immersionSecondFundamentalForm_parametrization_radial_of_eventually
    (((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hf.of_le (by norm_num))).mono fun _ h ↦ h.mdifferentiableAt one_ne_zero)

/-- A radial tangent vector in the first slot also gives zero. -/
theorem immersionSecondFundamentalFormAt_parametrization_radial_left
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f p.2) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization f) p
      (prodVectorField radialVector 0 p) v = 0 := by
  have ht := (leviCivitaConnection 𝓘(ℝ, F) F).isTorsionFree_iff_torsion_eq_zero.mpr
    (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, F)).torsion
  rw [immersionSecondFundamentalFormAt_comm ht]
  exact immersionSecondFundamentalFormAt_parametrization_radial hf v

/-- The link-slot formula of the pointwise cone second fundamental form. -/
theorem immersionSecondFundamentalFormAt_parametrization_link
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f p.2) (v : TangentSpace (𝓘(ℝ).prod I) p)
    {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) p.2) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization f) p
      v (prodVectorField 0 Y p) =
      (p.1 : ℝ) • (orthogonalNormalSpace (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) p).starProjection
        ((NormedSpace.fromTangentSpace (parametrization f p)).symm
          (mvfderiv I (fun x ↦ mvfderiv I f x (Y x)) p.2 (tangentSpaceProdEquiv p v).2)) := by
  let X := FiberBundle.extend (ℝ × E) v
  have hX : MDiffAt (T% X) p := FiberBundle.mdifferentiableAt_extend _ _ _
  have hV : MDiffAt
      (T% (prodVectorField (0 : Π r : radiusDomain, TangentSpace 𝓘(ℝ) r) Y)) p :=
    mdifferentiableAt_prodVectorField
      ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt one_ne_zero) hY
  rw [← FiberBundle.extend_apply_self (F := ℝ × E) v,
    immersionSecondFundamentalFormAt_apply (contMDiffAt_parametrization hf) hX hV]
  exact immersionSecondFundamentalForm_parametrization_link_of_contMDiffAt hf hY

/-- Link directions divided by the radius give the inverse-radius curvature scaling.
These are the link directions with lengths preserved by the cone metric. -/
theorem immersionSecondFundamentalFormAt_parametrization_inv_smul_link
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f p.2) (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) p.2) :
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization f) p
      ((p.1 : ℝ)⁻¹ • prodVectorField (I := 𝓘(ℝ)) 0 X p)
      ((p.1 : ℝ)⁻¹ • prodVectorField (I := 𝓘(ℝ)) 0 Y p) =
      (p.1 : ℝ)⁻¹ •
        (orthogonalNormalSpace (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) p).starProjection
          ((NormedSpace.fromTangentSpace (parametrization f p)).symm
            (mvfderiv I (fun x ↦ mvfderiv I f x (Y x)) p.2 (X p.2))) := by
  simp only [map_smul, smul_apply]
  rw [immersionSecondFundamentalFormAt_parametrization_link hf _ hY,
    tangentSpaceProdEquiv_prodVectorField]
  congr 1
  rw [smul_smul, inv_mul_cancel₀ (coe_radiusDomain_pos p.1).ne', one_smul]

end TauCeti.Manifold.Cone
