/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Schrodinger.Form
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2.RiemannianBundle
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.MetricAdjoint

/-!
# Weak solutions of Schrödinger equations on a vector bundle are smooth

Let `V` be a smooth real vector bundle of finite rank with a smooth fibre metric over a closed
Riemannian manifold `M` modelled on `ℝⁿ`, let `∇` be a metric connection on `V` and `K` a smooth
field of endomorphisms, with fibrewise adjoint `K'`. If `u ∈ L²(V)` is a weak solution of
`(∇*∇ + K) u = μ u + f` with `f` a smooth section, that is `⟪u, ∇*∇ φ + K' φ⟫ = ⟪μ u + f, φ⟫` for
all smooth sections `φ`, then `u` is the class of a smooth section, which solves the equation
(`SobolevH1.exists_toLp_ofSmooth_eq_and_smoothSchrodinger_eq_of_forall_inner_eq`, in the namespace
`CovariantDerivative`). The operator `∇*∇ + K - μ` is of Laplace type, with formal adjoint
`∇*∇ + K' - μ`, so this is elliptic regularity
(`TauCeti.exists_ofCompactlySupported_eq_of_forall_inner_eq`). By Green's identity it applies to the
weak solutions `w ∈ H¹(V)` for the form of `∇*∇ + K`
(`SobolevH1.exists_ofSmooth_eq_and_smoothSchrodinger_eq_of_forall_eq_mul_inner_add`).

For symmetric `K` it follows that the inclusion of the smooth sections in `H¹(V)` identifies the
eigenspaces of `∇*∇ + K` on smooth sections with the variational eigenspaces of its compact form
pair
(`CovariantDerivative.eigenspaceSmoothSchrodingerEquiv`).

## References

* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8.
-/

public section

noncomputable section

open Bundle MeasureTheory Module TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {cov : CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V} [ContMDiffCovariantDerivative cov ∞]
  {K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- A smooth metric on the tangent bundle is continuous.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

open SobolevH1

open scoped TauCeti.Complexification in
/-- **`L²` weak solutions are smooth.** Let `∇` be a metric connection on a bundle over a closed
manifold, and let `K` and `K'` be smooth fields of endomorphisms, fibrewise adjoint to each other.
If `u ∈ L²(V)` satisfies `∫ ⟪u, ∇*∇ φ + K' φ⟫ dV = μ ∫ ⟪u, φ⟫ dV + ∫ ⟪f, φ⟫ dV` for all smooth
sections `φ`, with `f` a smooth section, then `u` is the class of a smooth section `σ` with
`∇*∇ σ + K σ = μ σ + f`. -/
theorem SobolevH1.exists_toLp_ofSmooth_eq_and_smoothSchrodinger_eq_of_forall_inner_eq
    {K' : Cₛ^∞⟮I₀; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯} (hcov : cov.IsMetricCompatible)
    (hK : ∀ x v w, ⟪K x v, w⟫_ℝ = ⟪v, K' x w⟫_ℝ)
    {u : LpSection ℝ F V 2 (riemannianVolume I₀ M)} {μ : ℝ} {f : Cₛ^∞⟮I₀; F, V⟯}
    (hu : ∀ φ : Cₛ^∞⟮I₀; F, V⟯, ⟪u, toLp cov (ofSmooth cov (cov.smoothSchrodinger K' φ))⟫_ℝ =
      μ * ⟪u, toLp cov (ofSmooth cov φ)⟫_ℝ +
        ⟪toLp cov (ofSmooth cov f), toLp cov (ofSmooth cov φ)⟫_ℝ) :
    ∃ σ, toLp cov (ofSmooth cov σ) = u ∧ cov.smoothSchrodinger K σ = μ • σ + f := by
  have hμ : (-(μ • LinearMap.id) : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯) ∈
      differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ 0 :=
    mem_differentialOperators_zero_iff.2 fun a s ↦ by simp [smul_comm μ a]
  have hL := (cov.isSectionLaplaceType_smoothSchrodinger K).add_of_mem_differentialOperators_one
    (Q := ⟨_, differentialOperators_mono (Nat.zero_le 2) hμ⟩)
    (differentialOperators_mono (Nat.zero_le 1) hμ)
  have hL₂ := add_mem (cov.smoothSchrodinger_mem_differentialOperators_two K)
    (differentialOperators_mono (Nat.zero_le 2) hμ)
  have hsL (K) := tsupport_differentialOperators_section_apply_subset
    (cov.smoothSchrodinger_mem_differentialOperators_two K)
  have hsμ := tsupport_differentialOperators_section_apply_subset hμ
  have hLL := (hcov.isFormalAdjoint_smoothSchrodinger hK).symm.add
    (LinearMap.IsFormalAdjoint.id.smul μ).neg (hsL K') hsμ (hsL K) hsμ
  obtain ⟨σ, hσ, hσu⟩ := exists_ofCompactlySupported_eq_of_forall_inner_eq
    hasSmoothPositiveDensity_riemannianVolume zero_le_two
    (by simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hL₂)
    hL.isSectionClassicalElliptic_complexifyLinearMap hLL (u := u) (f := f) fun φ ↦ by
      simp only [← toLp_ofSmooth (cov := cov)]
      simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_add, map_neg, map_smul, inner_add_right, inner_neg_right,
        inner_smul_right]
      linarith [hu φ]
  refine ⟨σ, (toLp_ofSmooth σ).trans hσu, ?_⟩
  simp only [← hσ, Submodule.coe_add, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.id_apply]
  abel

/-- **Weak solutions are smooth.** For a metric connection `∇` and a smooth field `K` of
endomorphisms on a bundle over a closed manifold, let `w ∈ H¹(V)` satisfy
`∫ ⟪∇w, ∇φ⟫ + ⟪K w, φ⟫ dV = μ ∫ ⟪w, φ⟫ dV + ∫ ⟪f, φ⟫ dV` for all smooth sections `φ`, with `f` a
smooth section. Then `w` is a smooth section `σ` with `∇*∇ σ + K σ = μ σ + f`. -/
theorem SobolevH1.exists_ofSmooth_eq_and_smoothSchrodinger_eq_of_forall_eq_mul_inner_add
    (hcov : cov.IsMetricCompatible) {w : cov.SobolevH1} {μ : ℝ} {f : Cₛ^∞⟮I₀; F, V⟯}
    (hw : ∀ φ : Cₛ^∞⟮I₀; F, V⟯,
      energyForm w (ofSmooth cov φ) + endomorphismForm cov K w (ofSmooth cov φ) =
        μ * ⟪toLp cov w, toLp cov (ofSmooth cov φ)⟫_ℝ +
          ⟪toLp cov (ofSmooth cov f), toLp cov (ofSmooth cov φ)⟫_ℝ) :
    ∃ σ, ofSmooth cov σ = w ∧ cov.smoothSchrodinger K σ = μ • σ + f := by
  obtain ⟨K', hK⟩ := K.exists_forall_inner_apply_eq
  obtain ⟨σ, hσw, hσ⟩ :=
    exists_toLp_ofSmooth_eq_and_smoothSchrodinger_eq_of_forall_inner_eq hcov hK (u := toLp cov w)
      (μ := μ) (f := f) fun φ ↦ by
        rw [← hw φ, energyForm_comm, endomorphismForm_eq_of_forall_inner_eq hK,
          energyForm_add_endomorphismForm_ofSmooth_left hcov, real_inner_comm]
  exact ⟨σ, toLp_injective hcov hσw, hσ⟩

variable (K) in
/-- **Weak eigensections are smooth.** The inclusion `Γ(V) → H¹(V)` restricts to a linear
equivalence from the `μ`-eigenspace of `∇*∇ + K` on smooth sections onto the variational eigenspace
of its compact form pair. -/
def eigenspaceSmoothSchrodingerEquiv (hcov : cov.IsMetricCompatible)
    (hK : ∀ x, (K x).toLinearMap.IsSymmetric) (μ : ℝ) :
    End.eigenspace (cov.smoothSchrodinger K) μ ≃ₗ[ℝ]
      (schrodingerFormPair K hcov hK).formEigenspace μ :=
  .ofBijective
    ((ofSmooth cov).restrict fun _ hσ ↦
      ofSmooth_mem_formEigenspace_schrodingerFormPair K hcov hK (End.mem_eigenspace_iff.1 hσ))
    ⟨fun _ _ h ↦ Subtype.ext (ofSmooth_injective (congrArg Subtype.val h)), fun w ↦ by
      obtain ⟨σ, hσw, hσ⟩ :=
        exists_ofSmooth_eq_and_smoothSchrodinger_eq_of_forall_eq_mul_inner_add hcov (f := 0)
          (w := w) (μ := μ) fun φ ↦ by
          simpa using mem_formEigenspace_schrodingerFormPair_iff.1 w.property (ofSmooth cov φ)
      exact ⟨⟨σ, End.mem_eigenspace_iff.2 (by simpa using hσ)⟩, Subtype.ext hσw⟩⟩

@[simp]
theorem coe_eigenspaceSmoothSchrodingerEquiv_apply (hcov : cov.IsMetricCompatible)
    (hK : ∀ x, (K x).toLinearMap.IsSymmetric) (μ : ℝ)
    (σ : End.eigenspace (cov.smoothSchrodinger K) μ) :
    (eigenspaceSmoothSchrodingerEquiv K hcov hK μ σ : cov.SobolevH1) =
      ofSmooth cov (σ : Cₛ^∞⟮I₀; F, V⟯) :=
  (rfl)

@[simp]
theorem ofSmooth_eigenspaceSmoothSchrodingerEquiv_symm_apply (hcov : cov.IsMetricCompatible)
    (hK : ∀ x, (K x).toLinearMap.IsSymmetric) (μ : ℝ)
    (w : (schrodingerFormPair K hcov hK).formEigenspace μ) :
    ofSmooth cov ((eigenspaceSmoothSchrodingerEquiv K hcov hK μ).symm w : Cₛ^∞⟮I₀; F, V⟯) = w := by
  rw [← coe_eigenspaceSmoothSchrodingerEquiv_apply hcov hK, LinearEquiv.apply_symm_apply]

end CovariantDerivative
