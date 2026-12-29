/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Homotopy
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.ComplexOrientation
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Invertible

/-!
# The orientation of the gauge-fixed linearized Seiberg–Witten equations

Let `X` be a closed Riemannian four-manifold with a compatible almost complex structure `j`, `s` a
`Spinᶜ` structure on `TX` inducing the orientation, and `ℒ` the gauge-fixed linearization of the
Seiberg–Witten equations at a connection `A` on the determinant circle bundle and a smooth positive
spinor `ψ`, as a Fredholm operator `H^(t + 1)(Λ¹ T*X ⊕ W⁺) → H^t((ℝ ⊕ Λ⁺) ⊕ W⁻)`. The operator `ℒ`
is only real linear, but it differs by an operator of order zero from
`L_1(θ, φ) = (T_1 θ, D_A⁺ φ)`, the end point at the zero spinor of the path of
`TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopySection`, which is complex linear for the
almost complex structures `(θ, φ) ↦ (j₁ θ, i φ)` and `(f, η, χ) ↦ (J_S(f, η), i χ)`. The complex
orientation of the determinant line of `L_1` therefore gives an orientation of the determinant line
of `ℒ` at every `(A, ψ)`
(`TauCeti.SpinCStructure.gaugeFixedLinearizationDetLineOrientation`).

The orientation may be computed from any other operator which is complex linear for the same almost
complex structures and differs from `ℒ` in order zero. In particular it may be computed from the end
point of the path at another connection and another spinor `ψ₀` with `c(j v) ψ₀ = i c(v) ψ₀`
(`TauCeti.SpinCStructure.gaugeFixedLinearizationDetLineOrientation_eq`).

If `u` is such a spinor and has no zeros, then for large `r` every operator of the path at
`(A, √r u)` is injective, by an estimate of Taubes. The linearization at `(A, √r u)` is therefore an
isomorphism of sign `+1`
(`TauCeti.SpinCStructure.`
`exists_forall_detLineSign_gaugeFixedLinearizationDetLineOrientation_sqrt_smul_eq_one`).

## Main definitions

* `TauCeti.SpinCStructure.gaugeFixedLinearizationDetLineOrientation`: the orientation of the
  determinant line of the gauge-fixed linearization given by the almost complex structure.

## Main results

* `TauCeti.SpinCStructure.gaugeFixedLinearizationDetLineOrientation_eq`: the orientation does not
  depend on the complex-linear operator it is computed from.
* `TauCeti.SpinCStructure.`
  `exists_forall_detLineSign_gaugeFixedLinearizationDetLineOrientation_sqrt_smul_eq_one`: the
  sign of the linearization at `(A, √r u)` is `1` for large `r`.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Appendix A.2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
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
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  (s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hjo : j.IsCompatibleOrientation oX)
  (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceLinearizationOrientation :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_linearizationOrientationModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceLinearizationOrientation (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "S⁻" => o.HalfSpinModel hQ b ρ hρ (-1)
local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮I₀; S⁺, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The smooth variations `(θ, φ)`, as sections of `Λ¹ T*X ⊕ W⁺`. -/
local notation "Γ(Λ¹⊕W⁺)" => Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × S⁺,
  (fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×ᵇ
    SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The smooth sections of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`. -/
local notation "Γ(ℝ⊕Λ⁺⊕W⁻)" => Cₛ^∞⟮I₀; (ℝ × Λ⁺) × S⁻,
  SpinCStructure.gaugeFixedTargetBundle o hQ b ρ hρ s⟯

omit [CompactSpace X] in
/-- The gauge-fixed linearization at `(A, ψ)` differs in order zero from the end point `L_1` of the
path at any other `(A₀, ψ₀)`. -/
theorem gaugeFixedLinearizationSection_sub_homotopySection_mem_differentialOperators_zero
    [SigmaCompactSpace X] (hA' : IsConnectionForm A')
    {A₀ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA₀ : IsConnectionForm A₀) (ψ ψ₀ : Γ(W⁺)) (t : ℝ) :
    s.gaugeFixedLinearizationSection hs hA' ψ -
        s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA₀ t ψ₀ ∈
      differentialOperators ℝ C^∞⟮I₀, X; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 0 := by
  have h := sub_mem
    (s.gaugeFixedLinearizationSection_sub_mem_differentialOperators_zero hs hA₀ hA' ψ₀ ψ)
    (s.gaugeFixedLinearizationHomotopySection_sub_mem_differentialOperators_zero hs hjo hoX hA₀ t
      ψ₀)
  rwa [sub_sub_sub_cancel_right] at h

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (P : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

omit [T2Space X] [CompactSpace X] [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace I₀ x)] [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace I₀ x)] [ContMDiffFiberBundle ∞ SpinC s.P I₀ IC]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- At the zero spinor the condition `c(j v) ψ = i c(v) ψ` holds. -/
private theorem cliffordMul_zero_eq (x : X) (v : TangentSpace I₀ x) :
    s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x (j x v) ((0 : Γ(W⁺)) x) =
      Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x v ((0 : Γ(W⁺)) x) := by
  rw [ContMDiffSection.coe_zero, Pi.zero_apply, map_zero, map_zero, smul_zero]

-- The type is left to be inferred: it is the one of `IsSectionElliptic.complexDetLineOrientation`.
-- Written out here, it would be elaborated with the product topology on the fibre `Λ¹ × S⁺` instead
-- of the topology of the product norm, and comparing the two inside the norms of the Sobolev spaces
-- times out.
/-- **The orientation of the determinant line of the gauge-fixed linearization given by an almost
complex structure.** For every connection `A` and every smooth positive spinor `ψ`, the gauge-fixed
linearization `ℒ : H^(t + 1)(Λ¹ T*X ⊕ W⁺) → H^t((ℝ ⊕ Λ⁺) ⊕ W⁻)` at `(A, ψ)` differs in order zero
from the operator `(θ, φ) ↦ (T_1 θ, D_A⁺ φ)`, which is complex linear for `(θ, φ) ↦ (j₁ θ, i φ)` and
`(f, η, χ) ↦ (J_S(f, η), i χ)`. This is the complex orientation of the determinant line of that
operator, transported to `ℒ` along the segment joining them. -/
def gaugeFixedLinearizationDetLineOrientation (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) {t k : ℝ}
    (hk : t + (1 : ℕ) = k) :=
  (s.isSectionElliptic_gaugeFixedLinearizationHomotopySection hs hjo hoX hA' 1 (0 : Γ(W⁺))
    ).complexDetLineOrientation P P'
      s.gaugeFixedSourceComplexStructure_mem_differentialOperators_zero
      (s.gaugeFixedTargetComplexStructure_mem_differentialOperators_zero hs hjo hoX)
      (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ)
      (s.isComplexLinearMap_gaugeFixedLinearizationHomotopySection_one hs hjo hoX hA'
        s.cliffordMul_zero_eq)
      (s.gaugeFixedLinearizationSection_sub_homotopySection_mem_differentialOperators_zero hs hjo
        hoX hA' hA' ψ 0 1) one_pos hk

/-- **The orientation may be computed at any connection and any spinor `ψ₀` with
`c(j v) ψ₀ = i c(v) ψ₀`**: it is the complex orientation of the determinant line of the operator
`L_1` at `(A₀, ψ₀)`, transported to the gauge-fixed linearization at `(A, ψ)`. -/
theorem gaugeFixedLinearizationDetLineOrientation_eq (hA' : IsConnectionForm A')
    {A₀ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA₀ : IsConnectionForm A₀) (ψ : Γ(W⁺)) {ψ₀ : Γ(W⁺)}
    (hψ₀ : ∀ x v, s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x (j x v) (ψ₀ x) =
      Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x v (ψ₀ x))
    {t k : ℝ} (hk : t + (1 : ℕ) = k) :
    s.gaugeFixedLinearizationDetLineOrientation hs hjo hoX P P' hA' ψ hk =
      (s.isSectionElliptic_gaugeFixedLinearizationHomotopySection hs hjo hoX hA₀ 1 ψ₀
        ).complexDetLineOrientation P P'
          s.gaugeFixedSourceComplexStructure_mem_differentialOperators_zero
          (s.gaugeFixedTargetComplexStructure_mem_differentialOperators_zero hs hjo hoX)
          (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ)
          (s.isComplexLinearMap_gaugeFixedLinearizationHomotopySection_one hs hjo hoX hA₀ hψ₀)
          (s.gaugeFixedLinearizationSection_sub_homotopySection_mem_differentialOperators_zero hs
            hjo hoX hA' hA₀ ψ ψ₀ 1) one_pos hk :=
  IsSectionElliptic.complexDetLineOrientation_congr P P' _ _ _ _ _ _ _ _ _ _ _ hk

/-- **The linearization at `(A, √r u)` has sign `+1` for large `r`.** Let `u` be a smooth positive
spinor without zeros on a closed almost Hermitian four-manifold, with `c(j v) u = i c(v) u` for
every tangent vector `v`. There is a threshold `R` such that for every `r ≥ R` and every real `t`
the gauge-fixed linearization `H^(t + 1) → H^t` at `(A, √r u)` has sign `1` for the orientation of
its determinant line given by the almost complex structure. -/
theorem exists_forall_detLineSign_gaugeFixedLinearizationDetLineOrientation_sqrt_smul_eq_one
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hA' : IsConnectionForm A') {u : Γ(W⁺)}
    (hu : ∀ x v, s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x (j x v) (u x) =
      Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x v (u x))
    (hu₀ : ∀ x, u x ≠ 0) :
    ∃ R, ∀ r ≥ R, ∀ {t k : ℝ} (hk : t + (1 : ℕ) = k),
      (s.gaugeFixedLinearizationDetLineOrientation hs hjo hoX P P' hA' (√r • u) hk).detLineSign =
        1 := by
  obtain ⟨R, hR⟩ :=
    s.exists_forall_injective_gaugeFixedLinearizationHomotopySection_sqrt_smul hs hjo hoX hW hA' hu₀
  refine ⟨R, fun r hr t k hk ↦ ?_⟩
  have hu' (x : X) (v : TangentSpace I₀ x) :
      s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x (j x v) ((√r • u) x) =
        Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x v ((√r • u) x) := by
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, LinearMap.map_smul_of_tower,
      LinearMap.map_smul_of_tower, hu, smul_comm]
  rw [s.gaugeFixedLinearizationDetLineOrientation_eq hs hjo hoX P P' hA' hA' _ hu' hk]
  refine IsSectionElliptic.detLineSign_complexDetLineOrientation_of_forall_injective P P' _ _ _ _ _
    _ _ hk (s.index_sobolev_gaugeFixedLinearizationSection_eq_zero hs P P' hW hA' hu₀ _ hk)
    fun τ hτ ↦ ?_
  rw [s.gaugeFixedLinearizationHomotopySection_one_add_smul hs hjo hoX hA' τ (√r • u)]
  exact hR r hr (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

end TauCeti.SpinCStructure
