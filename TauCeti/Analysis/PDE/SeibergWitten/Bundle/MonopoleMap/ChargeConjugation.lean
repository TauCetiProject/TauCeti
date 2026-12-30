/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.MonopoleMap.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.ChargeConjugation

/-!
# Charge conjugation of the Seiberg–Witten equations

Let `s` be a smooth `Spinᶜ` structure on the tangent bundle of a Riemannian four-manifold `B`, let
`s' = s.chargeConj` be its charge conjugate, and let `j : W ≃ W'` be a conjugate-linear isometric
equivalence of model Hermitian Clifford modules commuting with Clifford multiplication, such as the
quaternionic structure of the spinors. Charge conjugation sends a determinant connection `A`, a
positive spinor `ψ`, a self-dual perturbation `η` and a gauge transformation `u : B → U(1)` of `s`
to those of `s'` given by

`(A, ψ, η, u) ↦ (Ā, Θ ψ, -κ η, u⁻¹)`,

where `Ā` is the conjugate connection (`TauCeti.SpinCStructure.conjDetConnection`), `Θ` is charge
conjugation of spinors `ψ ↦ j ψ` and `κ` is the identification of the self-dual two-forms of `s`
and `s'`. This file proves that it carries the Seiberg–Witten map `(F_A⁺ - q(ψ) - η, D_A ψ)` of `s`
to that of `s'`, up to the linear isomorphism `(-κ, Θ)` of the values, so that `(A, ψ)` solves the
Seiberg–Witten equations of `s` with perturbation `η` exactly when `(Ā, Θ ψ)` solves those of `s'`
with perturbation `-κ η`. It is equivariant for the action `u · (A, ψ) = (A - 2 u⁻¹ du, u ψ)` of the
gauge groups along `u ↦ u⁻¹`, by `Θ (u ψ) = u⁻¹ Θ ψ`
(`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv_circle_smul`) and
`TauCeti.SpinCStructure.conjDetConnection_add_mpullback_proj_circleLogDeriv`.

As in `TauCeti.SpinCStructure.monopoleMap`, a real self-dual form `α` stands for the imaginary form
`i α`.

## Main results

* `TauCeti.SpinCStructure.quadraticTwoFormSelfDual_halfSpinorBundleChargeConjEquiv`:
  `q(Θ ψ) = -κ q(ψ)` in the bundles of self-dual two-forms.
* `TauCeti.SpinCStructure.quadraticTwoFormSelfDualPolar_halfSpinorBundleChargeConjEquiv`:
  `q'(Θ ψ, Θ φ) = -κ q'(ψ, φ)` for its polarization.
* `TauCeti.SpinCStructure.monopoleMap_chargeConj`: charge conjugation carries the Seiberg–Witten map
  of `s` to that of `s'`.
* `TauCeti.SpinCStructure.monopoleMap_chargeConj_eq_zero_iff`: it carries the solutions of the
  Seiberg–Witten equations of `s` to those of `s'`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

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
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  {hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)}
  {j : W ≃ₗᵢ⋆[ℂ] W'} {hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)} {ε ε' : ℂ}

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_chargeConjMonopoleModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-! ### Charge conjugation of the quadratic map -/

section Fibre

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (s : SpinCStructure F E 4)

/-- **Charge conjugation reverses the quadratic map of the Seiberg–Witten equations** with values in
the self-dual two-forms: `q(Θ ψ) = -κ q(ψ)`, for the identification `κ` of the self-dual two-forms
of a `Spinᶜ` structure and of its charge conjugate. -/
@[simp]
theorem quadraticTwoFormSelfDual_halfSpinorBundleChargeConjEquiv {x : X}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.chargeConj.quadraticTwoFormSelfDual o hQ b ρ' hρ'
        (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (map_one _) x ψ) =
      -s.selfDualTwoFormBundleChargeConjEquiv o hQ b x
        (s.quadraticTwoFormSelfDual o hQ b ρ hρ ψ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [halfSpinorBundleChargeConjEquiv_mk, quadraticTwoFormSelfDual_mk, quadraticTwoFormSelfDual_mk,
    selfDualTwoFormBundleChargeConjEquiv_mk, ← AssociatedBundle.mk_neg (P := s.chargeConj.P)]
  -- It remains to compare the values of the model quadratic maps, as two-vectors of `V`.
  refine congrArg _ (Subtype.ext (TwoFormModel.toExteriorPower.injective ?_))
  simp [SeibergWitten.quadraticTwoForm_positiveHalfSpinorsConjEquiv]

/-- **Charge conjugation reverses the polarization of the quadratic map**:
`q'(Θ ψ, Θ φ) = -κ q'(ψ, φ)`. -/
@[simp]
theorem quadraticTwoFormSelfDualPolar_halfSpinorBundleChargeConjEquiv {x : X}
    (ψ φ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.chargeConj.quadraticTwoFormSelfDualPolar o hQ b ρ' hρ' x
        (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (map_one _) x ψ)
        (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (map_one _) x φ) =
      -s.selfDualTwoFormBundleChargeConjEquiv o hQ b x
        (s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x ψ φ) := by
  rw [← sub_eq_iff_eq_add'.2 (s.quadraticTwoFormSelfDual_add ψ φ),
    ← sub_eq_iff_eq_add'.2 (s.chargeConj.quadraticTwoFormSelfDual_add _ _), ← map_add]
  rw [quadraticTwoFormSelfDual_halfSpinorBundleChargeConjEquiv,
    quadraticTwoFormSelfDual_halfSpinorBundleChargeConjEquiv,
    quadraticTwoFormSelfDual_halfSpinorBundleChargeConjEquiv, map_sub, map_add]
  abel

end Fibre

/-! ### The Seiberg–Witten map -/

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  (cov : CovariantDerivative IB EB (fun x : B ↦ TangentSpace IB x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

variable [IB.Boundaryless]

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- **Charge conjugation of the Seiberg–Witten map.** Let `s'` be the charge conjugate of a smooth
`Spinᶜ` structure `s` on the tangent bundle of a Riemannian four-manifold. For a determinant
connection `A`, a positive spinor `ψ` and a self-dual perturbation `η` of `s`, the Seiberg–Witten
map of `s'` at `(Ā, Θ ψ, -κ η)` is the image of the Seiberg–Witten map of `s` at `(A, ψ, η)` under
`(-κ, Θ)`:

`F_Ā⁺ - q(Θ ψ) + κ η = -κ (F_A⁺ - q(ψ) - η)`,  `D_Ā (Θ ψ) = Θ (D_A ψ)`. -/
theorem monopoleMap_chargeConj (hε : ε = -1) (hε' : ε' = -1)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA : IsConnectionForm A) (ψ : Cₛ^∞⟮IB; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (η : Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯) :
    s.chargeConj.monopoleMap o hQ b ρ' hρ' (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) cov
        hε' hcov (s.isConnectionForm_conjDetConnection hA)
        (s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj (map_one _) ψ)
        (-s.selfDualChargeConjSection o hQ b η) =
      (-s.selfDualChargeConjSection o hQ b (s.monopoleMap o hQ b ρ hρ hs cov hε hcov hA ψ η).1,
        s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj (by simp [hε, hε'])
          (s.monopoleMap o hQ b ρ hρ hs cov hε hcov hA ψ η).2) := by
  rw [monopoleMap_def, monopoleMap_def]
  refine Prod.ext ?_
    (s.halfSpinorDiracSection_chargeConj_conjDetConnection hs cov _ hε hε' hcov hA ψ)
  -- The quadratic terms correspond.
  have hq : (⟨fun x ↦ s.chargeConj.quadraticTwoFormSelfDual o hQ b ρ' hρ'
        (s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj (map_one _) ψ x),
        (s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj (map_one _)
          ψ).contMDiff.quadraticTwoFormSelfDual⟩ :
      Cₛ^∞⟮IB; Λ⁺, s.chargeConj.selfDualTwoFormBundle o hQ b⟯) =
        -s.selfDualChargeConjSection o hQ b ⟨fun x ↦ s.quadraticTwoFormSelfDual o hQ b ρ hρ (ψ x),
          ψ.contMDiff.quadraticTwoFormSelfDual⟩ := by
    ext x : 1
    rw [ContMDiffSection.coe_neg, Pi.neg_apply, selfDualChargeConjSection_apply]
    simp only [ContMDiffSection.coeFn_mk, halfSpinorSectionChargeConjEquiv_apply,
      quadraticTwoFormSelfDual_halfSpinorBundleChargeConjEquiv]
  simp only [hq, s.selfDualCurvatureSection_chargeConj_conjDetConnection hs hA, map_sub]
  abel

/-- **Charge conjugation of the Seiberg–Witten equations**: `(Ā, Θ ψ)` solves the Seiberg–Witten
equations of the charge conjugate with perturbation `-κ η` exactly when `(A, ψ)` solves those of the
`Spinᶜ` structure `s` with perturbation `η`. -/
theorem monopoleMap_chargeConj_eq_zero_iff (hε : ε = -1) (hε' : ε' = -1)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : B ↦ TangentSpace IB x) cov)
    (hA : IsConnectionForm A) (ψ : Cₛ^∞⟮IB; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (η : Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯) :
    s.chargeConj.monopoleMap o hQ b ρ' hρ' (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) cov
        hε' hcov (s.isConnectionForm_conjDetConnection hA)
        (s.halfSpinorSectionChargeConjEquiv IB hρ hρ' j hj (map_one _) ψ)
        (-s.selfDualChargeConjSection o hQ b η) = 0 ↔
      s.monopoleMap o hQ b ρ hρ hs cov hε hcov hA ψ η = 0 := by
  rw [s.monopoleMap_chargeConj hs cov hε hε' hcov hA, Prod.mk_eq_zero,
    neg_eq_zero, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero]

end TauCeti.SpinCStructure
