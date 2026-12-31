/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.Equiv
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Equiv
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.HomotopySection

/-!
# Equivalences of `Spinᶜ` structures and the gauge-fixed linearization

Let `φ : s ≃ t` be a smooth equivalence of `Spinᶜ` structures on a Riemannian four-manifold, with
induced isomorphisms `Φ` of the half-spinor bundles and of the bundles of self-dual two-forms. It
acts on the variations of Seiberg–Witten configurations by `(θ, χ) ↦ (θ, Φ χ)` and on the values of
the gauge-fixed linearization by `(f, ω, χ) ↦ (f, Φ ω, Φ χ)`. These isomorphisms intertwine the
gauge-fixed linearization

`ℒ(θ, χ) = (2 div θ♯ + Re⟪i ψ, χ⟫, d⁺θ - q'(ψ, χ), D_A⁺ χ + (i / 2) c(θ♯) ψ)`

at `(A, ψ)` for `s` with the one at `(φ_* A, Φ ψ)` for `t`
(`TauCeti.OrthonormalFrameLift.Equiv.gaugeFixedLinearizationSection_variationEquiv`). In contrast
to charge conjugation they are complex linear on spinors, so on an almost Hermitian four-manifold
they carry the complex structures of the variations and of the values for `s` to those for `t`.

## Main definitions

* `TauCeti.OrthonormalFrameLift.Equiv.variationEquiv`: the action `(θ, χ) ↦ (θ, Φ χ)`.
* `TauCeti.OrthonormalFrameLift.Equiv.gaugeFixedTargetEquiv`: the action
  `(f, ω, χ) ↦ (f, Φ ω, Φ χ)`.

## Main results

* `TauCeti.OrthonormalFrameLift.Equiv.gaugeFixedLinearizationSection_variationEquiv`: the
  gauge-fixed linearizations correspond.
* `TauCeti.OrthonormalFrameLift.Equiv.variationEquiv_variationComplexStructure`,
  `TauCeti.OrthonormalFrameLift.Equiv.gaugeFixedTargetEquiv_gaugeFixedTargetComplexStructure`: the
  complex structures correspond.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.OrthonormalFrameLift.Equiv

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  {s t : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4} (φ : s.Equiv t)
  (hφ : ContMDiff (IB.prod IC) (IB.prod IC) ∞
    (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ φ.toEquiv x))

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_linearizationEquivModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "S⁻" => o.HalfSpinModel hQ b ρ hρ (-1)
local notation "Λ⁺" => SpinCStructure.TwoFormModel.selfDual o hQ b

/-- The bundle of one-forms `Λ¹ T*B`. -/
local notation "Λ¹B" => fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x

/-- The smooth variations `(θ, χ)`, as sections of `Λ¹ T*B ⊕ W⁺`. -/
local notation "Γ(Λ¹⊕W⁺)[" s "]" => Cₛ^∞⟮IB; (EB [⋀^Fin 1]→L[ℝ] ℝ) × S⁺,
  Λ¹B ×ᵇ SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The smooth sections of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`. -/
local notation "Γ(ℝ⊕Λ⁺⊕W⁻)[" s "]" => Cₛ^∞⟮IB; (ℝ × Λ⁺) × S⁻,
  SpinCStructure.gaugeFixedTargetBundle o hQ b ρ hρ s⟯

/-! ### The isomorphisms of sections -/

variable (o hQ b ρ hρ) in
/-- **The action of a smooth equivalence of `Spinᶜ` structures on variations**
`(θ, χ) ↦ (θ, Φ χ)`, where `θ` is the variation of the coordinate of the connections `A + i θ`. -/
def variationEquiv : Γ(Λ¹⊕W⁺)[s] ≃ₗ[C^∞⟮IB, B; ℝ⟯] Γ(Λ¹⊕W⁺)[t] :=
  ContMDiffSection.prodCongr (.refl _ _) (φ.associatedSectionEquiv S⁺ hφ)

/-- The action on variations is the direct sum of the identity on one-forms and of the action on
positive spinors. -/
theorem variationEquiv_def :
    φ.variationEquiv o hQ b ρ hρ hφ =
      ContMDiffSection.prodCongr (.refl _ _) (φ.associatedSectionEquiv S⁺ hφ) :=
  (rfl)

/-- The value of `(θ, χ) ↦ (θ, Φ χ)` at a point. -/
@[simp]
theorem variationEquiv_apply (σ : Γ(Λ¹⊕W⁺)[s]) (x : B) :
    φ.variationEquiv o hQ b ρ hρ hφ σ x =
      ((σ x).1, φ.associatedContinuousLinearEquiv ℝ S⁺ x (σ x).2) := by
  simp [variationEquiv]

variable (o hQ b ρ hρ) in
/-- **The action of a smooth equivalence of `Spinᶜ` structures on the values of the gauge-fixed
linearization**: `(f, ω, χ) ↦ (f, Φ ω, Φ χ)`. -/
def gaugeFixedTargetEquiv : Γ(ℝ⊕Λ⁺⊕W⁻)[s] ≃ₗ[C^∞⟮IB, B; ℝ⟯] Γ(ℝ⊕Λ⁺⊕W⁻)[t] :=
  ContMDiffSection.prodCongr (φ.abelianDeformationTargetEquiv o hQ b hφ)
    (φ.associatedSectionEquiv S⁻ hφ)

/-- The action on the values of the gauge-fixed linearization is the direct sum of
`(f, ω) ↦ (f, Φ ω)` and of the action on negative spinors. -/
theorem gaugeFixedTargetEquiv_def :
    φ.gaugeFixedTargetEquiv o hQ b ρ hρ hφ =
      ContMDiffSection.prodCongr (φ.abelianDeformationTargetEquiv o hQ b hφ)
        (φ.associatedSectionEquiv S⁻ hφ) :=
  (rfl)

/-- The value of `(f, ω, χ) ↦ (f, Φ ω, Φ χ)` at a point. -/
@[simp]
theorem gaugeFixedTargetEquiv_apply (w : Γ(ℝ⊕Λ⁺⊕W⁻)[s]) (x : B) :
    φ.gaugeFixedTargetEquiv o hQ b ρ hρ hφ w x =
      (((w x).1.1, φ.associatedContinuousLinearEquiv ℝ Λ⁺ x (w x).1.2),
        φ.associatedContinuousLinearEquiv ℝ S⁻ x (w x).2) := by
  simp [gaugeFixedTargetEquiv]

/-! ### The intertwining relations -/

variable [FiniteDimensional ℝ EB] [T2Space B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] [ContMDiffFiberBundle ∞ SpinC t.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (ht : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) t.frameFiber))

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceLinearizationEquiv (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
      finrank_euclideanSpace_fin)⟩

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceLinearizationEquiv :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- **The zeroth-order parts of the gauge-fixed linearizations correspond.** -/
theorem gaugeFixedPotentialSection_variationEquiv
    (ψ : Cₛ^∞⟮IB; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯) (σ : Γ(Λ¹⊕W⁺)[s]) :
    t.gaugeFixedPotentialSection ht (φ.associatedSectionEquiv S⁺ hφ ψ)
        (φ.variationEquiv o hQ b ρ hρ hφ σ) =
      φ.gaugeFixedTargetEquiv o hQ b ρ hρ hφ (s.gaugeFixedPotentialSection hs ψ σ) := by
  ext x : 1
  rw [SpinCStructure.gaugeFixedPotentialSection_apply, gaugeFixedTargetEquiv_apply,
    SpinCStructure.gaugeFixedPotentialSection_apply, variationEquiv_apply,
    PrincipalBundle.Equiv.associatedSectionEquiv_apply]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · -- `Φ` is unitary and complex linear.
    dsimp only
    rw [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_apply_eq ℝ ℂ,
      PrincipalBundle.Equiv.associatedContinuousLinearEquiv_apply_eq ℝ ℂ, ← _root_.map_smul,
      PrincipalBundle.Equiv.inner_associatedContinuousLinearEquiv]
  · simp
  · simp [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_apply_eq ℝ ℂ]

variable [SigmaCompactSpace B]

/-- **The gauge-fixed linearizations correspond.** The gauge-fixed linearization of the
Seiberg–Witten equations of `t` at `(φ_* A, Φ ψ)`, applied to `(θ, Φ χ)`, is the image
`(f, Φ ω, Φ χ')` of the value `(f, ω, χ')` of that of `s` at `(A, ψ)` on `(θ, χ)`. -/
theorem gaugeFixedLinearizationSection_variationEquiv (A : s.DetConnection IB)
    (ψ : Cₛ^∞⟮IB; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯) (σ : Γ(Λ¹⊕W⁺)[s]) :
    t.gaugeFixedLinearizationSection ht (φ.detConnectionEquiv hφ A).isConnectionForm
        (φ.associatedSectionEquiv S⁺ hφ ψ) (φ.variationEquiv o hQ b ρ hρ hφ σ) =
      φ.gaugeFixedTargetEquiv o hQ b ρ hρ hφ
        (s.gaugeFixedLinearizationSection hs A.isConnectionForm ψ σ) := by
  rw [SpinCStructure.gaugeFixedLinearizationSection_def,
    SpinCStructure.gaugeFixedLinearizationSection_def, LinearMap.add_apply, LinearMap.add_apply,
    map_add, φ.gaugeFixedPotentialSection_variationEquiv hφ hs ht]
  congr 1
  refine ContMDiffSection.prod_ext (𝕜' := ℝ) ?_ ?_
  · simp [variationEquiv, gaugeFixedTargetEquiv, φ.abelianDeformationSection_eq hφ hs ht]
  · simp only [variationEquiv, gaugeFixedTargetEquiv, ContMDiffSection.sndLinearMap_blockLinearMap,
      ContMDiffSection.sndLinearMap_prodCongr, LinearMap.zero_apply, zero_add]
    exact φ.halfSpinorDiracSection_associatedSectionEquiv hφ hs ht A _ rfl _ _

/-! ### The complex structures -/

variable {oB : Manifold.Orientation IB B (Fin (2 + 2))} {j : SmoothAlmostComplexStructure IB B}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oB.orientationAt x)
  (hto : ∀ x, OrthonormalFrameLift.fiberOrientation t
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oB.orientationAt x)
  (hjo : j.IsCompatibleOrientation oB)

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] [ContMDiffFiberBundle ∞ SpinC t.P IB IC] in
/-- The action `(θ, χ) ↦ (θ, Φ χ)` carries the complex structure `(θ, χ) ↦ (j₁ θ, i χ)` of the
variations for `s` to that for `t`. -/
theorem variationEquiv_variationComplexStructure (σ : Γ(Λ¹⊕W⁺)[s]) :
    φ.variationEquiv o hQ b ρ hρ hφ (s.variationComplexStructure ρ hρ j σ) =
      t.variationComplexStructure ρ hρ j (φ.variationEquiv o hQ b ρ hρ hφ σ) := by
  refine ContMDiffSection.prod_ext (𝕜' := ℝ) ?_ ?_
  · ext x : 1
    simp [variationEquiv, ContMDiffSection.fstLinearMap_apply]
  · ext x : 1
    simp [ContMDiffSection.sndLinearMap_apply,
      PrincipalBundle.Equiv.associatedContinuousLinearEquiv_apply_eq ℝ ℂ]

omit [SigmaCompactSpace B] in
/-- The action `(f, ω, χ) ↦ (f, Φ ω, Φ χ)` carries the complex structure
`(f, ω, χ) ↦ (J_S(f, ω), i χ)` of the values for `s` to that for `t`. -/
theorem gaugeFixedTargetEquiv_gaugeFixedTargetComplexStructure (w : Γ(ℝ⊕Λ⁺⊕W⁻)[s]) :
    φ.gaugeFixedTargetEquiv o hQ b ρ hρ hφ
        (s.gaugeFixedTargetComplexStructure (ρ := ρ) (hρ := hρ) hs hso hjo w) =
      t.gaugeFixedTargetComplexStructure (ρ := ρ) (hρ := hρ) ht hto hjo
        (φ.gaugeFixedTargetEquiv o hQ b ρ hρ hφ w) := by
  ext x : 1
  rw [gaugeFixedTargetEquiv_apply, SpinCStructure.gaugeFixedTargetComplexStructure_apply_apply,
    SpinCStructure.gaugeFixedTargetComplexStructure_apply_apply, gaugeFixedTargetEquiv_def,
    ContMDiffSection.fstLinearMap_prodCongr,
    φ.abelianDeformationTargetComplexStructure_apply hφ hs ht hso hto hjo,
    abelianDeformationTargetEquiv_apply, ContMDiffSection.prodCongr_apply]
  simp [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_apply_eq ℝ ℂ,
    ContMDiffSection.sndLinearMap_apply]

end TauCeti.OrthonormalFrameLift.Equiv
