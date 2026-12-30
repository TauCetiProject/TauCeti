/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCanonicalSpinor
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.UnitSection

/-!
# Taubes's canonical connection of the canonical spinor

Let `s` be the canonical `Spinᶜ` structure of a rank-four bundle with an orthogonal complex
structure, whose principal `Spinᶜ(4)`-bundle `P` is smooth, with half-spinor bundles
`W^ε = P ×_{Spinᶜ(4)} S^ε` (`TauCeti.SpinCStructure.halfSpinorBundle`), and let `A` be a connection
form on `P`. On an almost Hermitian four-manifold, Taubes's canonical connection `A₀` is the
connection for which the covariant derivative of the canonical spinor `u₀`
(`TauCeti.OrthonormalFrameBundle.canonicalSpinor`), the unit section spanning the trivial summand
of `W⁺ = ℂ ⊕ K⁻¹`, is Hermitian orthogonal to `u₀`:

`⟪∇^{A₀}_v u₀, u₀⟫ = 0` for every tangent vector `v`.

This file constructs `A₀` as a connection form on the principal bundle of the canonical `Spinᶜ`
structure, induced by any reference connection form `A` and translated by a central one-form, and
proves that it has this property
(`TauCeti.OrthonormalFrameBundle.`
`exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection_canonicalSpinor`); by the
uniqueness result recalled below, it is the only central translate of `A` with this property.

The half-spinor bundles are associated to `P` through the model `Orientation.HalfSpinModel`, on
which the central circle of `Spinᶜ(4)` acts with weight one
(`Orientation.HalfSpinModel.ofCircle_smul`). So the results on the connection adapted to a unit
section of such a bundle apply
(`TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.UnitSection`): for a smooth section `u`,
the phase form `θ` of `u` for `A` is a smooth one-form, `A₀ = A + π^* (-2 θ)~` is a connection form
inducing the connection adapted to `u`
(`TauCeti.AssociatedBundle.exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection`),
and for a unit section it is the only central translate of `A` making `∇u` Hermitian orthogonal to
`u` (`TauCeti.AssociatedBundle.`
`inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff`). The canonical spinor
of a unit model spinor on Taubes's canonical line is a smooth unit section
(`TauCeti.OrthonormalFrameBundle.contMDiff_canonicalSpinor`,
`TauCeti.OrthonormalFrameBundle.norm_canonicalSpinor`), which gives `A₀`.

Taubes's identity `D_{A₀} u₀ = 0` where the Kähler form is closed is proved pointwise for the
connection adapted to `u₀` in
`TauCeti.SeibergWitten.diracOperator_unitSectionConnection_self_eq_zero`, and for the chiral Dirac
operator of the `Spinᶜ` connection of a metric connection on the tangent bundle and a circle
connection on the determinant line (`TauCeti.SpinCStructure.halfSpinorDiracOperator`) in
`TauCeti.OrthonormalFrameBundle.`
`halfSpinorDiracOperator_canonicalSpinor_eq_zero_of_phaseForm_eq_zero`.

## Main results

* `TauCeti.OrthonormalFrameBundle.`
  `exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection_canonicalSpinor`:
  Taubes's canonical connection `A₀` of the canonical spinor.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c) (the canonical connection `A₀`).
* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.CliffordAlgebra CliffordAlgebra CovariantDerivative Module
open scoped Manifold ContDiff InnerProductSpace

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors. It is declared on the model only,
so that the half-spinor fibres inherit it through `TauCeti.AssociatedBundle.instInnerProductSpace`
together with their own real module structure. -/
local instance instInnerProductSpaceRealHalfSpinModel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
    {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) :=
  InnerProductSpace.complexToReal

/-! ### The canonical spinor -/

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ F = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalCanonicalConnectionModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (Orientation.HalfSpinModel.toPositiveHalfSpinors
    o hQ b ρ hρ u) = Orientation.HalfSpinModel.toPositiveHalfSpinors o hQ b ρ hρ u)
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X] [IsManifold IB ∞ X]
  [ContMDiffFiberBundle ∞ SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P IB IC]
  {A : SmoothForm (IB.prod IC)
    (ManifoldTotalSpace SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P)
    (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1}
  {JW : Π x, (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ]
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).halfSpinorBundle o hQ b ρ hρ 1 x}
  (hJW : ∀ x ψ, JW x ψ = Complex.I • ψ)

include hJV hu hJW in
/-- **Taubes's canonical connection.** Let `u₀` be the canonical spinor of the canonical `Spinᶜ`
structure of a rank-four bundle with an orthogonal complex structure, for a unit model spinor on
Taubes's canonical line, and let `A` be a connection form on the principal `Spinᶜ(4)`-bundle of
that structure, assumed smooth (which holds when the vector bundle, its metric and the complex
structure are smooth, by
`TauCeti.OrthonormalFrameBundle.contMDiffFiberBundle_canonicalSpinCStructure`). Then the
phase form of `u₀` for `A` is a smooth one-form `θ`, and `A₀ = A + π^* (-2 θ)~` is a connection
form whose connection on `W⁺` is the connection adapted to `u₀`, for which `∇u₀` is Hermitian
orthogonal to `u₀`. By `TauCeti.AssociatedBundle.`
`inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff` it is the only central
translate of `A` with this property. -/
theorem exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection_canonicalSpinor
    [FiniteDimensional ℝ EB] (hu₁ : ‖u‖ = 1) (hA : PrincipalBundle.IsConnectionForm A) :
    ∃ θ : SmoothForm IB X ℝ 1,
      (∀ x (v : TangentSpace IB x), θ.val x ![v] =
        (AssociatedBundle.covariantDerivative A).phaseForm JW
          (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x v) ∧
      PrincipalBundle.IsConnectionForm (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ _ IB IC)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ))) ∧
      AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ _ IB IC)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ))) =
        (AssociatedBundle.covariantDerivative A).unitSectionConnection JW
          (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) ∧
      ∀ x (v : TangentSpace IB x),
        ⟪AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
            (ManifoldTotalSpace.proj SpinC (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P)
            (ManifoldTotalSpace.contMDiff_proj ∞ _ _ IB IC)
            (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • θ)))
            (canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u) x v,
          canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ u x⟫_ℂ = 0 := by
  have hsmooth := contMDiff_canonicalSpinor (IB := IB) (n := ∞) hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ
    hJV hu
  obtain ⟨θ, hθ, hA₀, hcov⟩ :=
    AssociatedBundle.exists_isConnectionForm_covariantDerivative_eq_unitSectionConnection
      Orientation.HalfSpinModel.ofCircle_smul A hJW _ hA hsmooth
  refine ⟨θ, hθ, hA₀, hcov, ?_⟩
  exact (AssociatedBundle.inner_covariantDerivative_add_mpullback_proj_realDetLiftForm_eq_zero_iff
    Orientation.HalfSpinModel.ofCircle_smul A hJW _ hA (hsmooth.mdifferentiable (by simp))
    (fun x ↦ (norm_canonicalSpinor hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b ρ hρ x).trans hu₁) θ hθ _).2 rfl

end TauCeti.OrthonormalFrameBundle
