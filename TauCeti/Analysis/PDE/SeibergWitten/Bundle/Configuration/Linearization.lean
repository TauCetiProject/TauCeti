/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.HomotopySection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CircleSMul
import TauCeti.Analysis.InnerProductSpace.Complex.Basic

/-!
# Gauge covariance of the linearized Seiberg–Witten equations

Let `s` be a smooth `Spinᶜ` structure on a Riemannian four-manifold `B`. A gauge transformation
`u : B → U(1)` carries a configuration `c = (A, ψ)` to `u • c = (A - 2 u⁻¹ du, u ψ)`. Its
derivative carries a variation `(θ, φ)` of `c` to the variation `(θ, u φ)` of `u • c`, and
correspondingly it acts on the values of the Seiberg–Witten equations with a gauge-fixing condition
by `(f, ω, χ) ↦ (f, ω, u χ)`. This file proves that the gauge-fixed linearizations

`ℒ(θ, φ) = (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection`) at `c` and at `u • c` correspond under
these isomorphisms. In the first two rows `Re⟪i ψ, φ⟫` and `q'(ψ, φ)` are invariant when both
spinors are multiplied by `u`, and in the last row Clifford multiplication is complex linear and
the Dirac operator is gauge covariant. In particular `ℒ` is bijective at `c` if and only if it is
bijective at `u • c`.

On an almost Hermitian four-manifold the same holds for all operators of Taubes's path `L_t` from
`ℒ` to a complex-linear operator
(`TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopySection`), and the two isomorphisms commute
with the complex structures of the variations and of the values. So gauge transformations preserve
the data which orient the determinant line of `ℒ`.

## Main definitions

* `TauCeti.SpinCStructure.variationGaugeEquiv`: the isomorphism `(θ, φ) ↦ (θ, u φ)` of variations.
* `TauCeti.SpinCStructure.gaugeFixedTargetGaugeEquiv`: the isomorphism `(f, ω, χ) ↦ (f, ω, u χ)`
  of values.

## Main results

* `TauCeti.SpinCStructure.halfSpinorDiracSection_smul_circleSMulSectionEquiv`: gauge covariance of
  the chiral Dirac operators.
* `TauCeti.SpinCStructure.gaugeFixedPotentialSection_circleSMulSectionEquiv`: gauge covariance of
  the zeroth-order part of `ℒ`.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationSection_smul`: gauge covariance of `ℒ`.
* `TauCeti.SpinCStructure.bijective_gaugeFixedLinearizationSection_smul_iff`,
  `TauCeti.SpinCStructure.surjective_gaugeFixedLinearizationSection_smul_iff`: gauge transformations
  preserve nondegeneracy and surjectivity of `ℒ`.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopySection_smul`: gauge covariance of `L_t`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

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

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_configurationLinearizationModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "S⁻" => o.HalfSpinModel hQ b ρ hρ (-1)
local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The bundle of one-forms `Λ¹ T*B`. -/
local notation "Λ¹B" => fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x

/-- The smooth variations `(θ, φ)`, as sections of `Λ¹ T*B ⊕ W⁺`. -/
local notation "Γ(Λ¹⊕W⁺)[" s "]" => Cₛ^∞⟮IB; (EB [⋀^Fin 1]→L[ℝ] ℝ) × S⁺,
  Λ¹B ×ᵇ SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The smooth sections of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`. -/
local notation "Γ(ℝ⊕Λ⁺⊕W⁻)[" s "]" => Cₛ^∞⟮IB; (ℝ × Λ⁺) × S⁻,
  SpinCStructure.gaugeFixedTargetBundle o hQ b ρ hρ s⟯

/-! ### The action of gauge transformations on variations and values -/

section Equiv

variable (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

variable (o hQ b ρ hρ) in
/-- **The derivative of a gauge transformation** `u` on variations of configurations:
`(θ, φ) ↦ (θ, u φ)`, where `θ` is the variation of the coordinate of the connections `A + i θ`. -/
def variationGaugeEquiv (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) :
    Γ(Λ¹⊕W⁺)[s] ≃ₗ[C^∞⟮IB, B; ℝ⟯] Γ(Λ¹⊕W⁺)[s] :=
  ContMDiffSection.prodCongr (.refl _ _) u.circleSMulSectionEquiv

/-- The value of `(θ, u φ)` at a point. -/
@[simp]
theorem variationGaugeEquiv_apply (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) (σ : Γ(Λ¹⊕W⁺)[s]) (x : B) :
    s.variationGaugeEquiv o hQ b ρ hρ u σ x = ((σ x).1, (u x : ℂ) • (σ x).2) := by
  simp [variationGaugeEquiv]

/-- The one-form of a gauge transformed variation is that of the variation. -/
@[simp]
theorem fstLinearMap_variationGaugeEquiv (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) (σ : Γ(Λ¹⊕W⁺)[s]) :
    ContMDiffSection.fstLinearMap ℝ IB _ S⁺ ∞ Λ¹B (s.halfSpinorBundle o hQ b ρ hρ 1)
        (s.variationGaugeEquiv o hQ b ρ hρ u σ) =
      ContMDiffSection.fstLinearMap ℝ IB _ S⁺ ∞ Λ¹B (s.halfSpinorBundle o hQ b ρ hρ 1) σ :=
  ContMDiffSection.fstLinearMap_prodCongr _ _ σ

/-- The spinor of a gauge transformed variation is the gauge transform of its spinor. -/
@[simp]
theorem sndLinearMap_variationGaugeEquiv (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) (σ : Γ(Λ¹⊕W⁺)[s]) :
    ContMDiffSection.sndLinearMap ℝ IB _ S⁺ ∞ Λ¹B (s.halfSpinorBundle o hQ b ρ hρ 1)
        (s.variationGaugeEquiv o hQ b ρ hρ u σ) =
      u.circleSMulSectionEquiv (ContMDiffSection.sndLinearMap ℝ IB _ S⁺ ∞ Λ¹B
        (s.halfSpinorBundle o hQ b ρ hρ 1) σ) :=
  ContMDiffSection.sndLinearMap_prodCongr _ _ σ

/-- The constant gauge transformation `1` acts trivially on variations. -/
@[simp]
theorem variationGaugeEquiv_one :
    s.variationGaugeEquiv o hQ b ρ hρ (1 : C^∞⟮IB, B; 𝓡 1, Circle⟯) = .refl _ _ := by
  ext σ x : 2
  simp

/-- **The group law** on variations: the action of `u v` is that of `v` followed by that of `u`. -/
theorem variationGaugeEquiv_mul (u v : C^∞⟮IB, B; 𝓡 1, Circle⟯) :
    s.variationGaugeEquiv o hQ b ρ hρ (u * v) =
      (s.variationGaugeEquiv o hQ b ρ hρ v).trans (s.variationGaugeEquiv o hQ b ρ hρ u) := by
  ext σ x : 2
  simp [mul_smul]

/-- The inverse of the action of `u` on variations is the action of `u⁻¹`. -/
@[simp]
theorem variationGaugeEquiv_symm (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) :
    (s.variationGaugeEquiv o hQ b ρ hρ u).symm = s.variationGaugeEquiv o hQ b ρ hρ u⁻¹ := by
  rw [variationGaugeEquiv, variationGaugeEquiv, ContMDiffSection.prodCongr_symm,
    ContMDiffMap.circleSMulSectionEquiv_symm, LinearEquiv.refl_symm]

variable (o hQ b ρ hρ) in
/-- **The action of a gauge transformation** `u` on the values of the gauge-fixed linearization:
`(f, ω, χ) ↦ (f, ω, u χ)`. -/
def gaugeFixedTargetGaugeEquiv (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) :
    Γ(ℝ⊕Λ⁺⊕W⁻)[s] ≃ₗ[C^∞⟮IB, B; ℝ⟯] Γ(ℝ⊕Λ⁺⊕W⁻)[s] :=
  ContMDiffSection.prodCongr (.refl _ _) u.circleSMulSectionEquiv

/-- The value of `(f, ω, u χ)` at a point. -/
@[simp]
theorem gaugeFixedTargetGaugeEquiv_apply (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) (w : Γ(ℝ⊕Λ⁺⊕W⁻)[s])
    (x : B) :
    s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u w x = ((w x).1, (u x : ℂ) • (w x).2) := by
  simp [gaugeFixedTargetGaugeEquiv]

/-- The components of `(f, ω, u χ)` in `ℝ ⊕ Λ⁺_s` are those of `(f, ω, χ)`. -/
@[simp]
theorem fstLinearMap_gaugeFixedTargetGaugeEquiv (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (w : Γ(ℝ⊕Λ⁺⊕W⁻)[s]) :
    ContMDiffSection.fstLinearMap ℝ IB (ℝ × Λ⁺) S⁻ ∞ (Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b)
        (s.halfSpinorBundle o hQ b ρ hρ (-1)) (s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u w) =
      ContMDiffSection.fstLinearMap ℝ IB (ℝ × Λ⁺) S⁻ ∞
        (Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) (s.halfSpinorBundle o hQ b ρ hρ (-1)) w :=
  ContMDiffSection.fstLinearMap_prodCongr _ _ w

/-- The component of `(f, ω, u χ)` in `W⁻` is the gauge transform of that of `(f, ω, χ)`. -/
@[simp]
theorem sndLinearMap_gaugeFixedTargetGaugeEquiv (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (w : Γ(ℝ⊕Λ⁺⊕W⁻)[s]) :
    ContMDiffSection.sndLinearMap ℝ IB (ℝ × Λ⁺) S⁻ ∞ (Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b)
        (s.halfSpinorBundle o hQ b ρ hρ (-1)) (s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u w) =
      u.circleSMulSectionEquiv (ContMDiffSection.sndLinearMap ℝ IB (ℝ × Λ⁺) S⁻ ∞
        (Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) (s.halfSpinorBundle o hQ b ρ hρ (-1)) w) :=
  ContMDiffSection.sndLinearMap_prodCongr _ _ w

/-- The constant gauge transformation `1` acts trivially on values. -/
@[simp]
theorem gaugeFixedTargetGaugeEquiv_one :
    s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ (1 : C^∞⟮IB, B; 𝓡 1, Circle⟯) = .refl _ _ := by
  ext σ x : 2
  simp

/-- **The group law** on values: the action of `u v` is that of `v` followed by that of `u`. -/
theorem gaugeFixedTargetGaugeEquiv_mul (u v : C^∞⟮IB, B; 𝓡 1, Circle⟯) :
    s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ (u * v) =
      (s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ v).trans
        (s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u) := by
  ext σ x : 2
  simp [mul_smul]

/-- The inverse of the action of `u` on values is the action of `u⁻¹`. -/
@[simp]
theorem gaugeFixedTargetGaugeEquiv_symm (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) :
    (s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u).symm =
      s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u⁻¹ := by
  rw [gaugeFixedTargetGaugeEquiv, gaugeFixedTargetGaugeEquiv, ContMDiffSection.prodCongr_symm,
    ContMDiffMap.circleSMulSectionEquiv_symm, LinearEquiv.refl_symm]

end Equiv

/-! ### Gauge covariance of the linearization -/

section Covariance

variable [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceConfigurationLinearization (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
      finrank_euclideanSpace_fin)⟩

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceConfigurationLinearization :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- **Gauge covariance of the Dirac operators on sections**: `D_(u • A) (u φ) = u D_A φ` for the
chiral Dirac operator `Γ(W^ε) → Γ(W^(-ε))` of every smooth metric connection on the tangent
bundle. -/
theorem halfSpinorDiracSection_smul_circleSMulSectionEquiv {ε ε' : ℂ} (hε : ε' = -ε)
    (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) (c : s.MonopoleConfiguration o hQ b ρ hρ IB)
    (φ : Cₛ^∞⟮IB; o.HalfSpinModel hQ b ρ hρ ε, s.halfSpinorBundle o hQ b ρ hρ ε⟯) :
    s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov (u • c).connection.isConnectionForm
        (u.circleSMulSectionEquiv φ) =
      u.circleSMulSectionEquiv (s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov
        c.connection.isConnectionForm φ) := by
  ext x : 1
  have hφ : ⇑(u.circleSMulSectionEquiv φ) = fun y ↦ (u y : ℂ) • φ y :=
    funext (u.circleSMulSectionEquiv_apply φ)
  rw [halfSpinorDiracSection_apply, ContMDiffMap.circleSMulSectionEquiv_apply,
    halfSpinorDiracSection_apply, hφ, MonopoleConfiguration.coe_connection_smul]
  exact halfSpinorDiracOperator_add_mpullback_proj_circleLogDeriv_smul s hs _ cov hε hcov
    c.connection.isConnectionForm u ((φ.contMDiff x).mdifferentiableAt (by simp))

omit [SigmaCompactSpace B] in
/-- **Gauge covariance of the zeroth-order part** of the gauge-fixed linearization: if the terms
`(Re⟪i ψ, φ⟫, -q'(ψ, φ), (i / 2) c(θ♯) ψ)` at `ψ` are `(f, ω, χ)`, then those of `(θ, u φ)` at `u ψ`
are `(f, ω, u χ)`. -/
theorem gaugeFixedPotentialSection_circleSMulSectionEquiv (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (ψ : Cₛ^∞⟮IB; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯) (σ : Γ(Λ¹⊕W⁺)[s]) :
    s.gaugeFixedPotentialSection hs (u.circleSMulSectionEquiv ψ)
        (s.variationGaugeEquiv o hQ b ρ hρ u σ) =
      s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u (s.gaugeFixedPotentialSection hs ψ σ) := by
  ext x : 1
  have hu := Circle.norm_coe (u x)
  rw [gaugeFixedPotentialSection_apply, gaugeFixedTargetGaugeEquiv_apply,
    gaugeFixedPotentialSection_apply, variationGaugeEquiv_apply,
    ContMDiffMap.circleSMulSectionEquiv_apply]
  dsimp only
  rw [smul_comm Complex.I, inner_smul_smul_of_norm_eq_one hu,
    s.quadraticTwoFormSelfDualPolar_smul_smul_of_norm_eq_one hu, halfCliffordOneFormSection_apply,
    halfCliffordOneFormSection_apply, _root_.map_smul, smul_comm (Complex.I / 2)]

/-- **Gauge covariance of the gauge-fixed linearization.** If `ℒ(θ, φ) = (f, ω, χ)` at `c`, then
`ℒ(θ, u φ) = (f, ω, u χ)` at `u • c`. -/
theorem gaugeFixedLinearizationSection_smul (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) (σ : Γ(Λ¹⊕W⁺)[s]) :
    s.gaugeFixedLinearizationSection hs (u • c).connection.isConnectionForm (u • c).spinor
        (s.variationGaugeEquiv o hQ b ρ hρ u σ) =
      s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor σ) := by
  have hψ : (u • c).spinor = u.circleSMulSectionEquiv c.spinor := ContMDiffSection.ext fun x ↦ by
    rw [MonopoleConfiguration.spinor_smul_apply, ContMDiffMap.circleSMulSectionEquiv_apply]
  rw [gaugeFixedLinearizationSection_def, gaugeFixedLinearizationSection_def, LinearMap.add_apply,
    LinearMap.add_apply, map_add, hψ, gaugeFixedPotentialSection_circleSMulSectionEquiv]
  congr 1
  refine ContMDiffSection.prod_ext (𝕜' := ℝ) ?_ ?_
  · simp
  · simp [halfSpinorDiracSection_smul_circleSMulSectionEquiv]

-- Not a `simp` lemma: processing the attribute exceeds the default heartbeat limit. The sign of a
-- configuration simplifies by `MonopoleConfiguration.canonicalSign_smul` instead.
/-- **Gauge transformations preserve nondegeneracy**: the gauge-fixed linearization is bijective at
`u • c` if and only if it is bijective at `c`. -/
theorem bijective_gaugeFixedLinearizationSection_smul_iff (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) :
    Function.Bijective (s.gaugeFixedLinearizationSection hs (u • c).connection.isConnectionForm
        (u • c).spinor) ↔
      Function.Bijective (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm
        c.spinor) := by
  refine ((s.variationGaugeEquiv o hQ b ρ hρ u).bijective.of_comp_iff _).symm.trans
    (.trans (iff_of_eq (congrArg _ (funext fun σ ↦ ?_)))
      ((s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u).bijective.of_comp_iff' _))
  exact gaugeFixedLinearizationSection_smul hs u c σ

/-- **Gauge transformations preserve regularity**: the gauge-fixed linearization is surjective at
`u • c` if and only if it is surjective at `c`. -/
theorem surjective_gaugeFixedLinearizationSection_smul_iff (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) :
    Function.Surjective (s.gaugeFixedLinearizationSection hs (u • c).connection.isConnectionForm
        (u • c).spinor) ↔
      Function.Surjective (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm
        c.spinor) := by
  refine ((s.variationGaugeEquiv o hQ b ρ hρ u).surjective.of_comp_iff _).symm.trans
    (.trans (iff_of_eq (congrArg _ (funext fun σ ↦ ?_)))
      ((s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u).comp_surjective _))
  exact gaugeFixedLinearizationSection_smul hs u c σ

variable {oB : Manifold.Orientation IB B (Fin (2 + 2))} {j : SmoothAlmostComplexStructure IB B}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oB.orientationAt x)
  (hjo : j.IsCompatibleOrientation oB)

/-- **Gauge covariance of Taubes's path.** Let `A` be the connection of a configuration `c`, with
gauge transform `A - 2 u⁻¹ du`, and let `ψ` be any smooth positive spinor. For every `t`, if
`L_t(θ, φ) = (f, ω, χ)` at `(A, ψ)`, then `L_t(θ, u φ) = (f, ω, u χ)` at
`(A - 2 u⁻¹ du, u ψ)`. -/
theorem gaugeFixedLinearizationHomotopySection_smul (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ IB) (t : ℝ)
    (ψ : Cₛ^∞⟮IB; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯) (σ : Γ(Λ¹⊕W⁺)[s]) :
    s.gaugeFixedLinearizationHomotopySection hs hso hjo (u • c).connection.isConnectionForm t
        (u.circleSMulSectionEquiv ψ) (s.variationGaugeEquiv o hQ b ρ hρ u σ) =
      s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u
        (s.gaugeFixedLinearizationHomotopySection hs hso hjo c.connection.isConnectionForm t ψ
          σ) := by
  ext x : 1
  -- The components at `x` of the gauge covariance of the zeroth-order terms.
  have h := DFunLike.congr_fun (gaugeFixedPotentialSection_circleSMulSectionEquiv hs u ψ σ) x
  rw [gaugeFixedPotentialSection_apply, gaugeFixedTargetGaugeEquiv_apply,
    gaugeFixedPotentialSection_apply, variationGaugeEquiv_apply,
    ContMDiffMap.circleSMulSectionEquiv_apply] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (Prod.ext_iff.trans (and_congr_left' Prod.ext_iff)).1 h
  dsimp only at h₁ h₂ h₃
  rw [gaugeFixedTargetGaugeEquiv_apply, gaugeFixedLinearizationHomotopySection_apply,
    gaugeFixedLinearizationHomotopySection_apply, fstLinearMap_variationGaugeEquiv,
    sndLinearMap_variationGaugeEquiv, halfSpinorDiracSection_smul_circleSMulSectionEquiv,
    ContMDiffMap.circleSMulSectionEquiv_apply, ContMDiffMap.circleSMulSectionEquiv_apply,
    variationGaugeEquiv_apply]
  dsimp only
  rw [h₁, neg_injective h₂, h₃, smul_add]

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- The action `(θ, φ) ↦ (θ, u φ)` commutes with the complex structure `(θ, φ) ↦ (j₁ θ, i φ)` of
the variations. -/
theorem variationGaugeEquiv_variationComplexStructure (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (σ : Γ(Λ¹⊕W⁺)[s]) :
    s.variationGaugeEquiv o hQ b ρ hρ u (s.variationComplexStructure ρ hρ j σ) =
      s.variationComplexStructure ρ hρ j (s.variationGaugeEquiv o hQ b ρ hρ u σ) := by
  ext x : 1
  rw [variationGaugeEquiv_apply, variationComplexStructure_apply_apply,
    variationComplexStructure_apply_apply, fstLinearMap_variationGaugeEquiv,
    variationGaugeEquiv_apply, smul_comm]

omit [SigmaCompactSpace B] in
/-- The action `(f, ω, χ) ↦ (f, ω, u χ)` commutes with the complex structure
`(f, ω, χ) ↦ (J_S(f, ω), i χ)` of the values. -/
theorem gaugeFixedTargetGaugeEquiv_gaugeFixedTargetComplexStructure
    (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) (w : Γ(ℝ⊕Λ⁺⊕W⁻)[s]) :
    s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u
        (s.gaugeFixedTargetComplexStructure (ρ := ρ) (hρ := hρ) hs hso hjo w) =
      s.gaugeFixedTargetComplexStructure (ρ := ρ) (hρ := hρ) hs hso hjo
        (s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u w) := by
  ext x : 1
  rw [gaugeFixedTargetGaugeEquiv_apply, gaugeFixedTargetComplexStructure_apply_apply,
    gaugeFixedTargetComplexStructure_apply_apply, fstLinearMap_gaugeFixedTargetGaugeEquiv,
    gaugeFixedTargetGaugeEquiv_apply, smul_comm]

end Covariance

end TauCeti.SpinCStructure
