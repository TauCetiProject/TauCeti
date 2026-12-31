/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.LabelConjugation
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.HalfSpinor
import TauCeti.Geometry.Manifold.VectorBundle.Associated.EquivariantMap
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.AlmostComplex.ChargeConjugation

/-!
# Charge conjugation of smooth spinors from the label `E` to the label `K ⊗ E⁻¹`

Let `s_ω` be the canonical `Spinᶜ` structure of a rank-four bundle with an orthogonal complex
structure over a manifold, `K` its canonical line, and `E` the Hermitian line of a principal
`U(1)`-bundle. Charge conjugation of spinors followed by Taubes's isomorphism
`conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)` is a fibrewise conjugate-linear isometric equivalence

`Θ : W^ε(s_ω ⊗ E)_x ≃ W^ε'(s_ω ⊗ (K ⊗ E⁻¹))_x`,  `ε' = conj ε`

(`TauCeti.OrthonormalFrameBundle.halfSpinorBundleChargeConjTwistEquiv`). Since Taubes's
isomorphism is smooth
(`TauCeti.OrthonormalFrameBundle.contMDiff_fiberwiseMap_chargeConjTwistEquivTwistCanonicalBundle`),
`Θ` preserves smoothness of spinor fields in both directions. This gives the real-linear
equivalence of the spaces of smooth spinors of the two labels.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.halfSpinorSectionChargeConjTwistEquiv`: the equivalence
  `Γ(W^ε(s_ω ⊗ E)) ≃ Γ(W^ε'(s_ω ⊗ (K ⊗ E⁻¹)))` of smooth spinors.

## Main results

* `TauCeti.OrthonormalFrameBundle.contMDiffAt_halfSpinorBundleChargeConjTwistEquiv_iff`: a spinor
  field `ψ` is smooth at a point exactly when `Θ ψ` is.
* `TauCeti.OrthonormalFrameBundle.halfSpinorSectionChargeConjTwistEquiv_smul_function`: the
  equivalence of smooth spinors is linear over the smooth real functions.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.4.
-/

public section

noncomputable section

open Bundle Manifold CliffordAlgebra Module TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open scoped ContDiff Manifold

namespace TauCeti.OrthonormalFrameBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {X : Type} [TopologicalSpace X] [ChartedSpace HB X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  {hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)}
  {hJ₂ : ∀ x v, J x (J x v) = -v}
  {hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v}
  {hF : finrank ℝ F = 4} {e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))}
  {h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1}
  {h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {j : W ≃ₗᵢ⋆[ℂ] W} {hj : ∀ v w, j (ρ (ι Q v) w) = ρ (ι Q v) (j w)}
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  {ε ε' : ℂ}

/-- The canonical `Spinᶜ` structure, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂

/-- The circle bundle `K ⊗ E⁻¹` of the conjugate label, abbreviated in this file. -/
local notation "𝔨" =>
  Tensor Circle (canonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂) (Inverse Circle L)

/-- Taubes's isomorphism `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)`, abbreviated in this file. -/
local notation "𝔱" => chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ L

/-- **A spinor field of `s_ω ⊗ E` is smooth at a point exactly when its image `Θ ψ`, a spinor field
of `s_ω ⊗ (K ⊗ E⁻¹)`, is.** -/
theorem contMDiffAt_halfSpinorBundleChargeConjTwistEquiv_iff (hε : starRingEnd ℂ ε = ε')
    {ψ : ∀ x, ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ ε x} {x : X} :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε')) ∞
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε') y
          (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε y
            (ψ y))) x ↔
      ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ ε)) ∞
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ ε) y (ψ y)) x := by
  -- `j`, as a real-linear equivalence of the model half-spinors.
  let j' : o.HalfSpinModel hQ b ρ hρ ε ≃L[ℝ] o.HalfSpinModel hQ b ρ hρ ε' :=
    LinearEquiv.toContinuousLinearEquiv ((Orientation.HalfSpinModel.conjEquiv hρ hρ j hj hε)
      |>.toLinearEquiv.restrictScalarsₛₗ ℝ)
  -- `Θ [p, φ] = [𝔱 [p, 1], j φ]`.
  refine AssociatedBundle.contMDiffAt_comp_iff_of_apply_mk_eq_mk
    (Ψ := fun y ↦ halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε y)
    ((contMDiff_fiberwiseMap_chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂
      L).fiberwiseMap_comp ((𝔰).twist L).contMDiff_fiberwiseMap_chargeConjInl) j' fun y p φ ↦ ?_
  rw [halfSpinorBundleChargeConjTwistEquiv_apply]
  refine (congrArg _ (((𝔰).twist L).halfSpinorBundleChargeConjEquiv_mk o hQ b hρ hρ j hj hε p
    φ)).trans ?_
  refine ((𝔱).associatedContinuousLinearEquiv_mk ..).trans ?_
  simp [j']

variable (IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj) in
/-- **Charge conjugation of smooth spinors from the label `E` to the label `K ⊗ E⁻¹`**: the
real-linear equivalence `Γ(W^ε(s_ω ⊗ E)) ≃ Γ(W^ε'(s_ω ⊗ (K ⊗ E⁻¹)))`, `ε' = conj ε`, applying
`TauCeti.OrthonormalFrameBundle.halfSpinorBundleChargeConjTwistEquiv` at every point. -/
def halfSpinorSectionChargeConjTwistEquiv (hε : starRingEnd ℂ ε = ε') :
    Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ ε⟯ ≃ₗ[ℝ]
      Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε',
        ((𝔰).twist (𝔨)).halfSpinorBundle o hQ b ρ hρ ε'⟯ where
  toFun ψ := ⟨fun x ↦ halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L
      hε x (ψ x),
    fun _ ↦ (contMDiffAt_halfSpinorBundleChargeConjTwistEquiv_iff L hε).2 (ψ.contMDiff _)⟩
  invFun φ := ⟨fun x ↦ (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L
      hε x).symm (φ x),
    fun _ ↦ (contMDiffAt_halfSpinorBundleChargeConjTwistEquiv_iff (hj := hj) L hε).1 <| by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using φ.contMDiff _⟩
  map_add' ψ φ := ContMDiffSection.ext fun x ↦
    (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε x).map_add
      (ψ x) (φ x)
  map_smul' c ψ := ContMDiffSection.ext fun x ↦
    map_real_smul (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε x)
      (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε x).continuous
      c (ψ x)
  left_inv ψ := ContMDiffSection.ext fun x ↦
    (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε
      x).symm_apply_apply (ψ x)
  right_inv φ := ContMDiffSection.ext fun x ↦
    (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε
      x).apply_symm_apply (φ x)

/-- Charge conjugation of smooth spinors between the two labels is taken pointwise. -/
@[simp]
theorem halfSpinorSectionChargeConjTwistEquiv_apply (hε : starRingEnd ℂ ε = ε')
    (ψ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε,
      ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ ε⟯) (x : X) :
    halfSpinorSectionChargeConjTwistEquiv IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε ψ x =
      halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε x (ψ x) :=
  (rfl)

/-- The inverse of charge conjugation of smooth spinors between the two labels is taken
pointwise. -/
@[simp]
theorem halfSpinorSectionChargeConjTwistEquiv_symm_apply (hε : starRingEnd ℂ ε = ε')
    (φ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε',
      ((𝔰).twist (𝔨)).halfSpinorBundle o hQ b ρ hρ ε'⟯) (x : X) :
    (halfSpinorSectionChargeConjTwistEquiv IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε).symm φ x =
      (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε x).symm
        (φ x) :=
  (rfl)

/-- Charge conjugation of smooth spinors between the two labels is linear over the smooth real
functions. -/
@[simp]
theorem halfSpinorSectionChargeConjTwistEquiv_smul_function (hε : starRingEnd ℂ ε = ε')
    (f : C^∞⟮IB, X; ℝ⟯)
    (ψ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε,
      ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ ε⟯) :
    halfSpinorSectionChargeConjTwistEquiv IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε (f • ψ) =
      f • halfSpinorSectionChargeConjTwistEquiv IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε ψ := by
  ext x : 1
  rw [halfSpinorSectionChargeConjTwistEquiv_apply, ContMDiffSection.smul_apply,
    ContMDiffSection.smul_apply, halfSpinorSectionChargeConjTwistEquiv_apply]
  exact map_real_smul _
    (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε x).continuous
    _ _

end TauCeti.OrthonormalFrameBundle
