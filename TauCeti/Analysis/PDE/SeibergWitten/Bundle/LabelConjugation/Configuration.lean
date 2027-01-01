/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Equiv
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.LabelConjugation
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.AlmostComplex.ChargeConjugation
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Tensor

/-!
# Seiberg–Witten solutions for the labels `E` and `K ⊗ E⁻¹`

Let `X` be a Riemannian four-manifold with an orthogonal almost complex structure, `s_ω` its
canonical `Spinᶜ` structure, `K` its canonical line and `E` a Hermitian line. Charge conjugation
followed by Taubes's isomorphism `𝔱 : conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)`
(`TauCeti.OrthonormalFrameBundle.chargeConjTwistEquivTwistCanonicalBundle`) carries a configuration
`(A, ψ)` of `s_ω ⊗ E` to the configuration `(𝔱_* Ā, Θ ψ)` of `s_ω ⊗ (K ⊗ E⁻¹)`. Here `Θ` is the
conjugate-linear isometry of half-spinor bundles
`TauCeti.OrthonormalFrameBundle.halfSpinorBundleChargeConjTwistEquiv`.

This is a bijection of configurations which turns the gauge transformation `u` into `ū`. It carries
the solutions of the Seiberg–Witten equations `(F_A - η)⁺ = q(ψ)`, `D_A ψ = 0` with perturbation
`η` onto the solutions with perturbation `-η`. So the solution quotient of the label `E` for `η` is
in bijection with that of the label `K ⊗ E⁻¹` for `-η`.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.monopoleConfigurationChargeConjTwistEquiv`: the bijection
  `(A, ψ) ↦ (𝔱_* Ā, Θ ψ)` of configurations.
* `TauCeti.OrthonormalFrameBundle.monopoleSolutionsChargeConjTwistEquiv`: its restriction to
  solutions.
* `TauCeti.OrthonormalFrameBundle.monopoleModuliChargeConjTwistEquiv`: the bijection of solutions
  modulo gauge.

## Main results

* `TauCeti.OrthonormalFrameBundle.monopoleConfigurationChargeConjTwistEquiv_smul`: `u` goes to `ū`.
* `TauCeti.OrthonormalFrameBundle.isSolution_monopoleConfigurationChargeConjTwistEquiv_iff`: the
  Seiberg–Witten equations of the two labels correspond, with opposite perturbations.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.4 and §6.8.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.OrthonormalFrameBundle

section General

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HB X] [IsManifold IB ∞ X] [T2Space X]
  [SigmaCompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : X ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : X ↦ TangentSpace IB x)]
  {j : SmoothAlmostComplexStructure IB X}
  (hj : ∀ x (v w : TangentSpace IB x), ⟪j x v, j x w⟫ = ⟪v, w⟫)
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ EB = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  (hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v))
  (θ : W ≃ₗᵢ⋆[ℂ] W') (hθ : ∀ v w, θ (ρ (ι Q v) w) = ρ' (ι Q v) (θ w))
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)]

/-- The canonical `Spinᶜ` structure of `(X, j)`, abbreviated in this section. -/
local notation "𝔰" => (canonicalSpinCStructure (F := EB) (E := fun x : X ↦ TangentSpace IB x)
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂ :
    SpinCStructure EB (fun x : X ↦ TangentSpace IB x) 4)

/-- The circle bundle `K ⊗ E⁻¹` of the conjugate label, abbreviated in this section. -/
local notation "𝔨" => Tensor Circle
  (canonicalBundle (F := EB) (E := fun x : X ↦ TangentSpace IB x)
    (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
    (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂)
  (Inverse Circle L)

/-- Taubes's isomorphism `conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)`, abbreviated in this section. -/
local notation "𝔱" => chargeConjTwistEquivTwistCanonicalBundle
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂ L

/-- Taubes's isomorphism is smooth. -/
local notation "h𝔱" => contMDiff_fiberwiseMap_chargeConjTwistEquivTwistCanonicalBundle
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂ L

/-! ### Configurations -/

/-- **Charge conjugation of configurations from the label `E` to the label `K ⊗ E⁻¹`**: the
bijection `(A, ψ) ↦ (𝔱_* Ā, Θ ψ)` from the configurations of `s_ω ⊗ E` to those of
`s_ω ⊗ (K ⊗ E⁻¹)`. It is charge conjugation
(`TauCeti.SpinCStructure.monopoleConfigurationChargeConjEquiv`) followed by transport along
Taubes's isomorphism `𝔱 : conj (s_ω ⊗ E) ≃ s_ω ⊗ (K ⊗ E⁻¹)`. -/
def monopoleConfigurationChargeConjTwistEquiv :
    ((𝔰).twist L).MonopoleConfiguration o hQ b ρ hρ IB ≃
      ((𝔰).twist 𝔨).MonopoleConfiguration o hQ b ρ' hρ' IB :=
  (((𝔰).twist L).monopoleConfigurationChargeConjEquiv o hQ b hρ hρ' θ hθ IB).trans
    ((𝔱).monopoleConfigurationEquiv o hQ b ρ' hρ' h𝔱)

/-- The connection of the conjugate configuration is the conjugate connection, transported along
Taubes's isomorphism. -/
@[simp]
theorem connection_monopoleConfigurationChargeConjTwistEquiv
    (c : ((𝔰).twist L).MonopoleConfiguration o hQ b ρ hρ IB) :
    (monopoleConfigurationChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L
        c).connection =
      (𝔱).detConnectionEquiv h𝔱 (((𝔰).twist L).detConnectionChargeConjEquiv c.connection) :=
  ((𝔱).connection_monopoleConfigurationEquiv h𝔱 _).trans <| congrArg _ <|
    ((𝔰).twist L).connection_monopoleConfigurationChargeConjEquiv hρ hρ' θ hθ c

/-- The spinor of the conjugate configuration is the conjugate spinor, transported along Taubes's
isomorphism. -/
@[simp]
theorem spinor_monopoleConfigurationChargeConjTwistEquiv
    (c : ((𝔰).twist L).MonopoleConfiguration o hQ b ρ hρ IB) :
    (monopoleConfigurationChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L c).spinor =
      (𝔱).associatedSectionEquiv (o.HalfSpinModel hQ b ρ' hρ' 1) h𝔱
        (((𝔰).twist L).halfSpinorSectionChargeConjEquiv IB hρ hρ' θ hθ (map_one _) c.spinor) :=
  ((𝔱).spinor_monopoleConfigurationEquiv h𝔱 _).trans <| congrArg _ <|
    ((𝔰).twist L).spinor_monopoleConfigurationChargeConjEquiv hρ hρ' θ hθ c

/-- The connection of the configuration with conjugate `c` is obtained from that of `c` by
transport along the inverse of Taubes's isomorphism and inverse conjugation. -/
@[simp]
theorem connection_monopoleConfigurationChargeConjTwistEquiv_symm
    (c : ((𝔰).twist 𝔨).MonopoleConfiguration o hQ b ρ' hρ' IB) :
    ((monopoleConfigurationChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L).symm
        c).connection =
      ((𝔰).twist L).detConnectionChargeConjEquiv.symm
        (((𝔱).detConnectionEquiv h𝔱).symm c.connection) :=
  (((𝔰).twist L).connection_monopoleConfigurationChargeConjEquiv_symm hρ hρ' θ hθ _).trans <|
    congrArg _ <| (𝔱).connection_monopoleConfigurationEquiv_symm h𝔱 c

/-- The spinor of the configuration with conjugate `c` is obtained from that of `c` by transport
along the inverse of Taubes's isomorphism and inverse conjugation. -/
@[simp]
theorem spinor_monopoleConfigurationChargeConjTwistEquiv_symm
    (c : ((𝔰).twist 𝔨).MonopoleConfiguration o hQ b ρ' hρ' IB) :
    ((monopoleConfigurationChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L).symm
        c).spinor =
      (((𝔰).twist L).halfSpinorSectionChargeConjEquiv IB hρ hρ' θ hθ (map_one _)).symm
        (((𝔱).associatedSectionEquiv (o.HalfSpinModel hQ b ρ' hρ' 1) h𝔱).symm c.spinor) :=
  (((𝔰).twist L).spinor_monopoleConfigurationChargeConjEquiv_symm hρ hρ' θ hθ _).trans <|
    congrArg _ <| (𝔱).spinor_monopoleConfigurationEquiv_symm h𝔱 c

/-- **Charge conjugation between the labels inverts gauge transformations**: the gauge
transformation `u` of the label `E` goes to the gauge transformation `ū` of the label `K ⊗ E⁻¹`. -/
theorem monopoleConfigurationChargeConjTwistEquiv_smul (u : C^∞⟮IB, X; 𝓡 1, Circle⟯)
    (c : ((𝔰).twist L).MonopoleConfiguration o hQ b ρ hρ IB) :
    monopoleConfigurationChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L (u • c) =
      u⁻¹ • monopoleConfigurationChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L c :=
  (congrArg ((𝔱).monopoleConfigurationEquiv o hQ b ρ' hρ' h𝔱)
    (((𝔰).twist L).monopoleConfigurationChargeConjEquiv_smul hρ hρ' θ hθ u c)).trans
      ((𝔱).monopoleConfigurationEquiv_smul h𝔱 u⁻¹ _)

/-! ### Solutions and their gauge quotients -/

section Solutions

variable [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {cov : CovariantDerivative IB EB (fun x : X ↦ TangentSpace IB x)}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : X ↦ TangentSpace IB x) cov)
  (η : SmoothForm IB X ℝ 2)

/-- The frame map of the twist of the canonical `Spinᶜ` structure by a circle bundle is smooth. -/
local notation "h𝔰[" M "]" => SpinCStructure.contMDiff_fiberwiseMap_frameFiber_twist M
  (SmoothAlmostComplexStructure.contMDiff_fiberwiseMap_frameFiber_canonicalSpinCStructure _ hj hJ₀
    hF e h₀ h₂)

/-- **The Seiberg–Witten equations of the labels `E` and `K ⊗ E⁻¹` correspond**: `(𝔱_* Ā, Θ ψ)`
solves the equations of `s_ω ⊗ (K ⊗ E⁻¹)` with perturbation `-η` if and only if `(A, ψ)` solves
those of `s_ω ⊗ E` with perturbation `η`. -/
theorem isSolution_monopoleConfigurationChargeConjTwistEquiv_iff
    {c : ((𝔰).twist L).MonopoleConfiguration o hQ b ρ hρ IB} :
    (monopoleConfigurationChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L
        c).IsSolution h𝔰[𝔨] hcov (-η) ↔
      c.IsSolution h𝔰[L] hcov η :=
  ((𝔱).isSolution_monopoleConfigurationEquiv_iff h𝔱
    (((𝔰).twist L).contMDiff_fiberwiseMap_frameFiber_chargeConj h𝔰[L]) h𝔰[𝔨] hcov (-η)).trans
      (SpinCStructure.isSolution_monopoleConfigurationChargeConjEquiv_iff hρ hρ' θ hθ h𝔰[L] hcov η)

/-- **Charge conjugation of solutions from the label `E` to the label `K ⊗ E⁻¹`**: the bijection
`(A, ψ) ↦ (𝔱_* Ā, Θ ψ)` from the solutions for `s_ω ⊗ E` with perturbation `η` to the solutions for
`s_ω ⊗ (K ⊗ E⁻¹)` with perturbation `-η`. It is charge conjugation of solutions followed by
transport along Taubes's isomorphism. -/
def monopoleSolutionsChargeConjTwistEquiv :
    SpinCStructure.monopoleSolutions o hQ b ρ hρ h𝔰[L] hcov η ≃
      SpinCStructure.monopoleSolutions o hQ b ρ' hρ' h𝔰[𝔨] hcov (-η) :=
  (SpinCStructure.monopoleSolutionsChargeConjEquiv hρ hρ' θ hθ h𝔰[L] hcov η).trans
    ((𝔱).monopoleSolutionsEquiv o hQ b ρ' hρ' h𝔱
      (((𝔰).twist L).contMDiff_fiberwiseMap_frameFiber_chargeConj h𝔰[L]) h𝔰[𝔨] hcov (-η))

/-- Charge conjugation of solutions between the labels is that of the underlying configurations. -/
@[simp]
theorem coe_monopoleSolutionsChargeConjTwistEquiv
    (c : SpinCStructure.monopoleSolutions o hQ b ρ hρ h𝔰[L] hcov η) :
    (monopoleSolutionsChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L hcov η c :
        ((𝔰).twist 𝔨).MonopoleConfiguration o hQ b ρ' hρ' IB) =
      monopoleConfigurationChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L c :=
  ((𝔱).coe_monopoleSolutionsEquiv h𝔱 _ h𝔰[𝔨] hcov (-η) _).trans <| congrArg _ <|
    SpinCStructure.coe_monopoleSolutionsChargeConjEquiv hρ hρ' θ hθ h𝔰[L] hcov η c

/-- The inverse of charge conjugation of solutions between the labels is that of the underlying
configurations. -/
@[simp]
theorem coe_monopoleSolutionsChargeConjTwistEquiv_symm
    (c : SpinCStructure.monopoleSolutions o hQ b ρ' hρ' h𝔰[𝔨] hcov (-η)) :
    ((monopoleSolutionsChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L hcov η).symm c :
        ((𝔰).twist L).MonopoleConfiguration o hQ b ρ hρ IB) =
      (monopoleConfigurationChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L).symm c :=
  (SpinCStructure.coe_monopoleSolutionsChargeConjEquiv_symm hρ hρ' θ hθ h𝔰[L] hcov η _).trans <|
    congrArg _ <| (𝔱).coe_monopoleSolutionsEquiv_symm h𝔱 _ h𝔰[𝔨] hcov (-η) c

/-- **The solution quotients of the labels `E` and `K ⊗ E⁻¹` are in bijection**: the bijection
`[A, ψ] ↦ [𝔱_* Ā, Θ ψ]` from the solutions modulo gauge for `s_ω ⊗ E` with perturbation `η` to those
for `s_ω ⊗ (K ⊗ E⁻¹)` with perturbation `-η`. It is charge conjugation of the solution quotients
followed by transport along Taubes's isomorphism. -/
def monopoleModuliChargeConjTwistEquiv :
    SpinCStructure.MonopoleModuli o hQ b ρ hρ h𝔰[L] hcov η ≃
      SpinCStructure.MonopoleModuli o hQ b ρ' hρ' h𝔰[𝔨] hcov (-η) :=
  (SpinCStructure.monopoleModuliChargeConjEquiv hρ hρ' θ hθ h𝔰[L] hcov η).trans
    ((𝔱).monopoleModuliEquiv o hQ b ρ' hρ' h𝔱
      (((𝔰).twist L).contMDiff_fiberwiseMap_frameFiber_chargeConj h𝔰[L]) h𝔰[𝔨] hcov (-η))

/-- The bijection of solution quotients sends the class of a solution to the class of its
conjugate. -/
@[simp]
theorem monopoleModuliChargeConjTwistEquiv_mk
    (c : SpinCStructure.monopoleSolutions o hQ b ρ hρ h𝔰[L] hcov η) :
    monopoleModuliChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L hcov η
        (Quotient.mk _ c) =
      Quotient.mk _
        (monopoleSolutionsChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L hcov η c) :=
  (congrArg _ (SpinCStructure.monopoleModuliChargeConjEquiv_mk hρ hρ' θ hθ h𝔰[L] hcov η c)).trans
    ((𝔱).monopoleModuliEquiv_mk h𝔱 _ h𝔰[𝔨] hcov (-η) _)

/-- The inverse bijection of solution quotients sends the class of a solution to the class of the
solution with that conjugate. -/
@[simp]
theorem monopoleModuliChargeConjTwistEquiv_symm_mk
    (c : SpinCStructure.monopoleSolutions o hQ b ρ' hρ' h𝔰[𝔨] hcov (-η)) :
    (monopoleModuliChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L hcov η).symm
        (Quotient.mk _ c) =
      Quotient.mk _
        ((monopoleSolutionsChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ' θ hθ L hcov η).symm
          c) :=
  (congrArg _ ((𝔱).monopoleModuliEquiv_symm_mk h𝔱 _ h𝔰[𝔨] hcov (-η) c)).trans
    (SpinCStructure.monopoleModuliChargeConjEquiv_symm_mk hρ hρ' θ hθ h𝔰[L] hcov η _)

end Solutions

end General

/-! ### The spinor of the conjugate configuration -/

section Theta

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace HB X] [IsManifold IB ∞ X] [T2Space X]
  [SigmaCompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : X ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : X ↦ TangentSpace IB x)]
  {j : SmoothAlmostComplexStructure IB X}
  (hj : ∀ x (v w : TangentSpace IB x), ⟪j x v, j x w⟫ = ⟪v, w⟫)
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ EB = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (θ : W ≃ₗᵢ⋆[ℂ] W) (hθ : ∀ v w, θ (ρ (ι Q v) w) = ρ (ι Q v) (θ w))
  (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
  [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L]
  [ContMDiffFiberBundle ∞ Circle L IB (𝓡 1)]

/-- The canonical `Spinᶜ` structure of `(X, j)`, abbreviated in this section. -/
local notation "𝔰" => (canonicalSpinCStructure (F := EB) (E := fun x : X ↦ TangentSpace IB x)
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂ :
    SpinCStructure EB (fun x : X ↦ TangentSpace IB x) 4)

/-- **The spinor of the conjugate configuration is `Θ ψ`**, where `Θ` is the conjugate-linear
isometry `W⁺(s_ω ⊗ E) ≃ W⁺(s_ω ⊗ (K ⊗ E⁻¹))`
(`TauCeti.OrthonormalFrameBundle.halfSpinorBundleChargeConjTwistEquiv`), for a conjugate-linear map
of one Clifford module to itself. The map `Θ` is defined over a base in `Type`, so this
lemma is stated there. -/
theorem spinor_monopoleConfigurationChargeConjTwistEquiv_apply
    (c : ((𝔰).twist L).MonopoleConfiguration o hQ b ρ hρ IB) (x : X) :
    (monopoleConfigurationChargeConjTwistEquiv hj hJ₀ hF e h₀ h₂ o hQ b hρ hρ θ hθ L c).spinor x =
      halfSpinorBundleChargeConjTwistEquiv
        (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
        (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o hQ b hρ θ hθ L (map_one _) x
        (c.spinor x) := by
  rw [spinor_monopoleConfigurationChargeConjTwistEquiv,
    PrincipalBundle.Equiv.associatedSectionEquiv_apply,
    SpinCStructure.halfSpinorSectionChargeConjEquiv_apply,
    halfSpinorBundleChargeConjTwistEquiv_apply,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_apply_eq ℝ ℂ]

end Theta

end TauCeti.OrthonormalFrameBundle
