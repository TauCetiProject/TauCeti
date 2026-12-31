/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.LabelConjugation
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.HalfSpinor
import TauCeti.Geometry.Manifold.FiberBundle.Associated.EquivariantMap
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Equivariant
import TauCeti.Geometry.Manifold.VectorBundle.Associated.EquivariantMap
import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Basic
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
`Θ` preserves smoothness of spinor fields in both directions. This gives the equivalence of the
spaces of smooth spinors of the two labels: charge conjugation of smooth spinors
(`TauCeti.SpinCStructure.halfSpinorSectionChargeConjEquiv`) followed by transport along the smooth
isomorphism of half-spinor bundles induced by Taubes's isomorphism
(`TauCeti.ContMDiffSection.mapEquiv`).

## Main definitions

* `TauCeti.OrthonormalFrameBundle.halfSpinorSectionChargeConjTwistEquiv`: the real-linear
  equivalence `Γ(W^ε(s_ω ⊗ E)) ≃ Γ(W^ε'(s_ω ⊗ (K ⊗ E⁻¹)))` of smooth spinors.
* `TauCeti.OrthonormalFrameBundle.halfSpinorSectionChargeConjTwistLinearEquiv`: the same map, as an
  equivalence linear over the smooth real functions.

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
`TauCeti.OrthonormalFrameBundle.halfSpinorBundleChargeConjTwistEquiv` at every point. It is charge
conjugation of smooth spinors followed by transport along the isomorphism of half-spinor bundles
induced by Taubes's isomorphism, which is smooth with smooth inverse because Taubes's isomorphism
is. -/
def halfSpinorSectionChargeConjTwistEquiv (hε : starRingEnd ℂ ε = ε') :
    Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ ε⟯ ≃ₗ[ℝ]
      Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε',
        ((𝔰).twist (𝔨)).halfSpinorBundle o hQ b ρ hρ ε'⟯ :=
  (((𝔰).twist L).halfSpinorSectionChargeConjEquiv IB hρ hρ j hj hε).trans
    (ContMDiffSection.mapEquiv
      (fun x ↦ ((𝔱).associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ ε')
        x).toLinearEquiv.restrictScalars ℝ)
      (ContMDiff.associatedBundle_of_apply_mk_eq_mk (f := id)
        (Ψ := fun x ↦ (𝔱).associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ ε') x)
        (contMDiff_fiberwiseMap_chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂ L)
        contDiff_id (fun _ p v ↦ (𝔱).associatedContinuousLinearEquiv_mk p v) contMDiff_id)
      (ContMDiff.associatedBundle_of_apply_mk_eq_mk (f := id)
        (Ψ := fun x ↦
          ((𝔱).associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ ε') x).symm)
        (contMDiff_symm_of_equivariant (fun x ↦ (𝔱).toEquiv x) (fun x g p ↦ (𝔱).map_smul x p g)
          (contMDiff_fiberwiseMap_chargeConjTwistEquivTwistCanonicalBundle hJ hJ₂ hJ₀ hF e h₀ h₂
            L))
        contDiff_id (fun x q v ↦ by
          conv_lhs => rw [← ((𝔱).toEquiv x).apply_symm_apply q]
          exact (𝔱).associatedContinuousLinearEquiv_symm_mk _ v) contMDiff_id))

/-- Charge conjugation of smooth spinors between the two labels is taken pointwise. -/
@[simp]
theorem halfSpinorSectionChargeConjTwistEquiv_apply (hε : starRingEnd ℂ ε = ε')
    (ψ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε,
      ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ ε⟯) (x : X) :
    halfSpinorSectionChargeConjTwistEquiv IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε ψ x =
      halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε x (ψ x) := by
  -- By definition, the map is charge conjugation of sections followed by `mapEquiv` along `𝔱`.
  calc
    _ = (𝔱).associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ ε') x
          (((𝔰).twist L).halfSpinorSectionChargeConjEquiv IB hρ hρ j hj hε ψ x) :=
      ContMDiffSection.mapEquiv_apply _ _ _ _ x
    _ = _ := by
      rw [SpinCStructure.halfSpinorSectionChargeConjEquiv_apply,
        halfSpinorBundleChargeConjTwistEquiv_apply]

/-- The inverse of charge conjugation of smooth spinors between the two labels is taken
pointwise. -/
@[simp]
theorem halfSpinorSectionChargeConjTwistEquiv_symm_apply (hε : starRingEnd ℂ ε = ε')
    (φ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε',
      ((𝔰).twist (𝔨)).halfSpinorBundle o hQ b ρ hρ ε'⟯) (x : X) :
    (halfSpinorSectionChargeConjTwistEquiv IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε).symm φ x =
      (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε x).symm
        (φ x) := by
  apply (halfSpinorBundleChargeConjTwistEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε x).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← halfSpinorSectionChargeConjTwistEquiv_apply,
    LinearEquiv.apply_symm_apply]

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

variable (IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj) in
/-- **Charge conjugation of smooth spinors from the label `E` to the label `K ⊗ E⁻¹`, linear over
the smooth functions**: the equivalence
`TauCeti.OrthonormalFrameBundle.halfSpinorSectionChargeConjTwistEquiv` as an isomorphism of modules
over the smooth real functions. -/
def halfSpinorSectionChargeConjTwistLinearEquiv (hε : starRingEnd ℂ ε = ε') :
    Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ ε⟯
      ≃ₗ[C^∞⟮IB, X; ℝ⟯] Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε',
        ((𝔰).twist (𝔨)).halfSpinorBundle o hQ b ρ hρ ε'⟯ :=
  (halfSpinorSectionChargeConjTwistEquiv IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L
    hε).toAddEquiv.toLinearEquiv (halfSpinorSectionChargeConjTwistEquiv_smul_function L hε)

/-- The equivalence linear over the smooth functions is charge conjugation of smooth spinors between
the two labels. -/
@[simp]
theorem halfSpinorSectionChargeConjTwistLinearEquiv_apply (hε : starRingEnd ℂ ε = ε')
    (ψ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε,
      ((𝔰).twist L).halfSpinorBundle o hQ b ρ hρ ε⟯) :
    halfSpinorSectionChargeConjTwistLinearEquiv IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε ψ =
      halfSpinorSectionChargeConjTwistEquiv IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε ψ :=
  (rfl)

/-- The inverse of the equivalence linear over the smooth functions is the inverse of charge
conjugation of smooth spinors between the two labels. -/
@[simp]
theorem halfSpinorSectionChargeConjTwistLinearEquiv_symm_apply (hε : starRingEnd ℂ ε = ε')
    (φ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε',
      ((𝔰).twist (𝔨)).halfSpinorBundle o hQ b ρ hρ ε'⟯) :
    (halfSpinorSectionChargeConjTwistLinearEquiv IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε).symm
        φ =
      (halfSpinorSectionChargeConjTwistEquiv IB hJ hJ₂ hJ₀ hF e h₀ h₂ o hQ b hρ j hj L hε).symm φ :=
  (rfl)

end TauCeti.OrthonormalFrameBundle
