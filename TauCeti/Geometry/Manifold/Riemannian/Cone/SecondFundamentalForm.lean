/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.Normal
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Second fundamental forms of cone parametrizations

The second fundamental form in Euclidean space vanishes on radial directions.
The link-direction formula differentiates the link differential and projects
it to the cone normal space, with one factor of the radius for lifted fields.
-/

public noncomputable section

open Filter Bundle ContinuousLinearMap CovariantDerivative TauCeti
open scoped Topology Bundle Manifold

namespace TauCeti.Manifold.Cone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {f : M → F} {p : radiusDomain × M}
  {X : Π q : radiusDomain × M, TangentSpace (𝓘(ℝ).prod I) q}

/-- The radial field in the second slot of the cone second fundamental form gives zero. -/
theorem immersionSecondFundamentalForm_parametrization_radial_of_eventually
    (hf : ∀ᶠ x in 𝓝 p.2, MDifferentiableAt I 𝓘(ℝ, F) f x) :
    immersionSecondFundamentalForm (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization f) X
      (prodVectorField radialVector 0) p = 0 := by
  have h_field :
      (fun q : radiusDomain × M ↦
        (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) q
          (prodVectorField radialVector 0 q) : F)) =ᶠ[𝓝 p] f ∘ Prod.snd := by
    filter_upwards [continuousAt_snd.tendsto.eventually hf] with q hq
    have h_radial := mvfderiv_parametrization_radial hq
    have ht := tangentSpaceProdEquiv_prodVectorField radialVector
      (0 : Π x : M, TangentSpace I x) q
    simp only [Pi.zero_apply] at ht
    rw [← ht, ContinuousLinearEquiv.symm_apply_apply] at h_radial
    exact (mvfderiv_apply_eq_mfderiv_apply (parametrization f) q
      (prodVectorField radialVector 0 q)).symm.trans h_radial
  have h_snd : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ, F) (f ∘ Prod.snd) p :=
    hf.self_of_nhds.comp p mdifferentiableAt_snd
  have h_deriv := mvfderiv_comp_snd_apply f p (X p)
  rw [mvfderiv_apply_eq_mfderiv_apply] at h_deriv
  have h_project :
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ, F) (f ∘ Prod.snd) p (X p)) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (parametrization f p)).symm
          (mvfderiv I f p.2 (tangentSpaceProdEquiv p (X p)).2) := by
    rw [tangentSpaceProdEquiv_apply, NormedSpace.fromTangentSpace_symm_apply]
    exact h_deriv
  have h_change := congrArg (fun D ↦ (D (X p) : F))
    (h_field.mfderiv_eq (I := 𝓘(ℝ).prod I) (I' := 𝓘(ℝ, F)))
  let P := (orthogonalNormalSpace (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) p).starProjection
  exact (immersionSecondFundamentalForm_model_space
    (mdifferentiableAt_parametrization hf.self_of_nhds)
    (h_snd.congr_of_eventuallyEq h_field)).trans
      ((congrArg P (h_change.trans h_project)).trans
        (starProjection_orthogonalNormalSpace_parametrization_link hf.self_of_nhds _))

/-- The radial field in the second slot gives zero for a differentiable link. -/
@[simp]
theorem immersionSecondFundamentalForm_parametrization_radial
    (hf : MDifferentiable I 𝓘(ℝ, F) f) :
    immersionSecondFundamentalForm (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization f) X
      (prodVectorField radialVector 0) p = 0 :=
  immersionSecondFundamentalForm_parametrization_radial_of_eventually (Eventually.of_forall hf)

variable [IsManifold I 1 M]

/-- On a vertically lifted link field, the cone second fundamental form is the radius
times the derivative of the link differential in the link direction, projected onto
the cone normal space. -/
theorem immersionSecondFundamentalForm_parametrization_link_of_contMDiffAt
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f p.2)
    {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) p.2) :
    immersionSecondFundamentalForm (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization f) X
      (prodVectorField 0 Y) p =
      (p.1 : ℝ) • (orthogonalNormalSpace (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) p).starProjection
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (parametrization f p)).symm
          (mvfderiv I (fun x ↦ mvfderiv I f x (Y x)) p.2 (tangentSpaceProdEquiv p (X p)).2)) := by
  let g : M → F := fun x ↦ mvfderiv I f x (Y x)
  have hf_nhds := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hf.of_le (by norm_num))
  have h_field :
      (fun q : radiusDomain × M ↦
        (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) q (prodVectorField 0 Y q) : F)) =ᶠ[𝓝 p]
      parametrization g := by
    filter_upwards [continuousAt_snd.tendsto.eventually hf_nhds] with q hq
    have hl := mvfderiv_parametrization_link (hq.mdifferentiableAt one_ne_zero) (Y q.2)
    have ht := tangentSpaceProdEquiv_prodVectorField
      (0 : Π r : radiusDomain, TangentSpace 𝓘(ℝ) r) Y q
    simp only [Pi.zero_apply] at ht
    rw [← ht, ContinuousLinearEquiv.symm_apply_apply] at hl
    exact (mvfderiv_apply_eq_mfderiv_apply (parametrization f) q
      (prodVectorField 0 Y q)).symm.trans (hl.trans (parametrization_def g q).symm)
  have hg : MDifferentiableAt I 𝓘(ℝ, F) g p.2 :=
    mdifferentiableAt_mvfderiv_apply hf le_rfl hY
  have h_deriv := mvfderiv_parametrization_apply hg (X p)
  rw [mvfderiv_apply_eq_mfderiv_apply] at h_deriv
  have h_project :
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization g) p (X p)) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (parametrization f p)).symm
          ((p.1 : ℝ) • mvfderiv I g p.2 (tangentSpaceProdEquiv p (X p)).2 +
            mvfderiv 𝓘(ℝ) (Subtype.val : radiusDomain → ℝ) p.1
              (tangentSpaceProdEquiv p (X p)).1 • g p.2) := by
    rw [NormedSpace.fromTangentSpace_symm_apply]
    exact h_deriv
  have h_change := congrArg (fun D ↦ (D (X p) : F))
    (h_field.mfderiv_eq (I := 𝓘(ℝ).prod I) (I' := 𝓘(ℝ, F)))
  let P := (orthogonalNormalSpace (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) p).starProjection
  refine (immersionSecondFundamentalForm_model_space
    (mdifferentiableAt_parametrization (hf.mdifferentiableAt two_ne_zero))
    ((mdifferentiableAt_parametrization hg).congr_of_eventuallyEq h_field)).trans
    ((congrArg P (h_change.trans h_project)).trans ?_)
  dsimp only [P]
  simp only [map_add, map_smul]
  have h_zero : P ((NormedSpace.fromTangentSpace (parametrization f p)).symm (g p.2)) = 0 :=
    starProjection_orthogonalNormalSpace_parametrization_link
      (hf.mdifferentiableAt two_ne_zero) (Y p.2)
  rw [h_zero, smul_zero, add_zero]

/-- The link-field formula for a globally `C²` link. -/
theorem immersionSecondFundamentalForm_parametrization_link
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) p.2) :
    immersionSecondFundamentalForm (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization f) X
      (prodVectorField 0 Y) p =
      (p.1 : ℝ) • (orthogonalNormalSpace (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) p).starProjection
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (parametrization f p)).symm
          (mvfderiv I (fun x ↦ mvfderiv I f x (Y x)) p.2 (tangentSpaceProdEquiv p (X p)).2)) :=
  immersionSecondFundamentalForm_parametrization_link_of_contMDiffAt (hf p.2) hY

/-- The radial and link lifts have zero mixed second fundamental form. -/
@[simp]
theorem immersionSecondFundamentalForm_parametrization_radial_link
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    {Y : Π x : M, TangentSpace I x} (hY : MDiffAt (T% Y) p.2) :
    immersionSecondFundamentalForm (leviCivitaConnection 𝓘(ℝ, F) F) (parametrization f)
      (prodVectorField radialVector 0) (prodVectorField 0 Y) p = 0 := by
  rw [immersionSecondFundamentalForm_parametrization_link hf hY,
    tangentSpaceProdEquiv_prodVectorField]
  simp only [Pi.zero_apply, map_zero, smul_zero]

end TauCeti.Manifold.Cone
