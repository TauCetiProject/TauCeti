/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.HomotopySection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.CanonicalOrientation
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Invertible

/-!
# The canonical orientation of the linearized Seiberg–Witten equations

Let `X` be a closed almost Hermitian four-manifold with almost complex structure `j`, let `s` be a
smooth `Spinᶜ` structure inducing the orientation of `j`, let `A` be a connection on its determinant
circle bundle and `ψ` a smooth positive spinor. The gauge-fixed linearization `ℒ` of the
Seiberg–Witten equations at `(A, ψ)` is joined by Taubes's path `L_t`, `0 ≤ t ≤ 1`, to the operator
`L_1` (`TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopySection`), which is complex linear
when `c(j v) ψ = i c(v) ψ` for all tangent vectors `v`. This file orients the determinant line of
`ℒ : H^(t + 1) → H^t` and computes the sign of the orientation at a large spinor.

**The orientation.** At the zero spinor `L_1` is the complex-linear operator `T_1 ⊕ D_A⁺`, where
`T_1` is the complex-linear counterpart of `T θ = (2 div θ♯, d⁺θ)`. For every spinor `ψ` the
operator `ℒ` differs from it in order zero, so on Sobolev spaces it is a compact perturbation of a
complex-linear Fredholm operator, and its determinant line is oriented by the complex orientation of
`T_1 ⊕ D_A⁺` (`TauCeti.SpinCStructure.gaugeFixedLinearizationCanonicalOrientation`). The same
orientation is obtained from the complex-linear operator `L_1` at any spinor `ψ'` with
`c(j v) ψ' = i c(v) ψ'`
(`TauCeti.SpinCStructure.gaugeFixedLinearizationCanonicalOrientation_eq`).

**The sign.** Let `u` be a nowhere-vanishing smooth positive spinor with `c(j v) u = i c(v) u`, such
as the canonical spinor of an almost Hermitian four-manifold. For large `r` every operator `L_t` at
`√r u` is invertible. Computing the orientation from `L_1` at `√r u`, it is therefore the
orientation given by the invertibility of `ℒ`, and its sign is `1` (`TauCeti.SpinCStructure.`
`exists_forall_detLineSign_gaugeFixedLinearizationCanonicalOrientation_sqrt_smul_eq_one`).

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2, for the orientation of determinant lines by
  complex-linear operators.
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

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceLinearizationCanonicalOrientation :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceLinearizationCanonicalOrientation :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_linearizationCanonicalOrientationModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceLinearizationCanonicalOrientation (x : X) :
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

/-- The one-form of a variation. -/
local notation "θ[" σ "]" => SmoothBundleForm.ofContMDiffSection
  (ContMDiffSection.fstLinearMap ℝ I₀ (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) S⁺ ∞
    (fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x)
    (SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s) σ)

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
  (hjo : j.IsCompatibleOrientation oX) (hA' : IsConnectionForm A')

/-- **Injectivity along the path on smooth sections, uniformly in `t`.** Let `u` be a
nowhere-vanishing smooth positive spinor. For every sufficiently large `r` and every `t ∈ [0, 1]`
the operator `L_t` at `(A, √r u)` is injective on smooth sections. -/
theorem exists_forall_injective_gaugeFixedLinearizationHomotopySection_sqrt_smul
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (u : Γ(W⁺)) (hu₀ : ∀ x, u x ≠ 0) :
    ∃ R, ∀ r ≥ R, ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective
      (s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t (√r • u)) := by
  obtain ⟨R, hR⟩ := s.exists_forall_eq_zero_of_gaugeFixedLinearizationHomotopy_sqrt_smul_eq_zero
    hs hjo hso h₂ hA' u.contMDiff hu₀
  refine ⟨R, fun r hr t ht ↦ (injective_iff_map_eq_zero _).2 fun σ hσ ↦ ?_⟩
  have hφ : ContMDiff I₀ (ModelWithCorners.prod I₀ 𝓘(ℝ, S⁺)) ∞
      (fun y ↦ TotalSpace.mk' S⁺ y (σ y).2) := by
    simpa only [ContMDiffSection.sndLinearMap_apply] using
      (ContMDiffSection.sndLinearMap ℝ I₀ (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) S⁺ ∞
        (fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x)
        (SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s) σ).contMDiff
  have h := hR r hr t ht θ[σ] (fun y ↦ (σ y).2) hφ fun x ↦ by
    rw [← ContMDiffSection.coe_smul,
      ← s.gaugeFixedLinearizationHomotopySection_apply_eq_gaugeFixedLinearizationHomotopy hs hso
        hjo hA' t (√r • u) σ x, hσ]
    exact Prod.ext rfl (Prod.ext (map_zero _) rfl)
  refine ContMDiffSection.ext fun x ↦ Prod.ext ?_ (congrFun h.2 x)
  have hθ := congrFun (congrArg Subtype.val h.1) x
  rw [SmoothBundleForm.coe_ofContMDiffSection, ContMDiffSection.fstLinearMap_apply] at hθ
  exact hθ

/-- **The gauge-fixed linearization at `ψ` differs from `L_1` at `ψ'` in order zero**, for all
smooth positive spinors `ψ` and `ψ'`. -/
theorem gaugeFixedLinearizationSection_sub_homotopySection_one_mem_differentialOperators_zero
    (ψ ψ' : Γ(W⁺)) :
    s.gaugeFixedLinearizationSection hs hA' ψ -
        s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' 1 ψ' ∈
      differentialOperators ℝ C^∞⟮I₀, X; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 0 :=
  sub_mem_comm_iff.1
    (s.gaugeFixedLinearizationHomotopySection_sub_mem_differentialOperators_zero hs hso hjo hA' 1
      ψ ψ')

/-! ### The orientation of the determinant line -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (P : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

/-- **The canonical orientation of the linearized Seiberg–Witten equations.** Let `s` be a smooth
`Spinᶜ` structure on a closed four-manifold which induces the orientation of a compatible almost
complex structure `j`. At a connection `A` and a smooth positive spinor `ψ`, the determinant line of
the gauge-fixed linearization `ℒ : H^(t + 1) → H^t` is oriented by the complex orientation of the
operator `L_1 = T_1 ⊕ D_A⁺` at the zero spinor, which is complex linear for
`(θ, φ) ↦ (j₁ θ, i φ)` and `(f, η, χ) ↦ (J_S(f, η), i χ)` and differs from `ℒ` in order zero. -/
@[expose] def gaugeFixedLinearizationCanonicalOrientation (ψ : Γ(W⁺)) {t k : ℝ}
    (hk : t + (1 : ℕ) = k) :=
  (s.isSectionElliptic_gaugeFixedLinearizationHomotopySection hs hso hjo hA' 1
    (0 : Γ(W⁺))).sobolevCanonicalDetLineOrientation P P'
    (s.variationComplexStructure_mem_differentialOperators_zero (j := j))
    (s.gaugeFixedTargetComplexStructure_mem_differentialOperators_zero hs hso hjo)
    (s.isComplexLinearMap_gaugeFixedLinearizationHomotopySection_one hs hso hjo hA'
      fun x v ↦ by simp)
    (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ)
    (s.gaugeFixedLinearizationSection_sub_homotopySection_one_mem_differentialOperators_zero hs hso
      hjo hA' ψ 0) one_pos hk

/-- **The canonical orientation is computed by `L_1` at every complex-linear spinor.** If
`c(j v) ψ' = i c(v) ψ'` for all tangent vectors `v`, then `L_1` at `ψ'` is complex linear, and its
complex orientation induces the canonical orientation of the determinant line of the linearization
at every spinor `ψ`. -/
theorem gaugeFixedLinearizationCanonicalOrientation_eq (ψ : Γ(W⁺)) {ψ' : Γ(W⁺)}
    (hψ' : ∀ x v, s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x (j x v) (ψ' x) =
      Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x v (ψ' x))
    {t k : ℝ} (hk : t + (1 : ℕ) = k) :
    s.gaugeFixedLinearizationCanonicalOrientation hs hso hjo hA' P P' ψ hk =
      (s.isSectionElliptic_gaugeFixedLinearizationHomotopySection hs hso hjo hA' 1
        ψ').sobolevCanonicalDetLineOrientation P P'
        (s.variationComplexStructure_mem_differentialOperators_zero (j := j))
        (s.gaugeFixedTargetComplexStructure_mem_differentialOperators_zero hs hso hjo)
        (s.isComplexLinearMap_gaugeFixedLinearizationHomotopySection_one hs hso hjo hA' hψ')
        (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ)
        (s.gaugeFixedLinearizationSection_sub_homotopySection_one_mem_differentialOperators_zero hs
          hso hjo hA' ψ ψ') one_pos hk :=
  IsSectionElliptic.sobolevCanonicalDetLineOrientation_congr P P' _ _ _ _ _ _ _ _ _ _ _ _

/-- **The sign of the canonical orientation at a large spinor.** Let `u` be a nowhere-vanishing
smooth positive spinor with `c(j v) u = i c(v) u` for all tangent vectors `v`. There is a threshold
`R` such that for every `r ≥ R` and every real `t` the linearization `ℒ : H^(t + 1) → H^t` at
`(A, √r u)` is invertible and the canonical orientation of its determinant line has sign `1`: it is
the orientation given by invertibility. -/
theorem exists_forall_detLineSign_gaugeFixedLinearizationCanonicalOrientation_sqrt_smul_eq_one
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (u : Γ(W⁺)) (hu₀ : ∀ x, u x ≠ 0)
    (hu : ∀ x v, s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x (j x v) (u x) =
      Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x v (u x)) :
    ∃ R, ∀ r ≥ R, ∀ {t k : ℝ} (hk : t + (1 : ℕ) = k),
      (s.gaugeFixedLinearizationCanonicalOrientation hs hso hjo hA' P P' (√r • u)
        hk).detLineSign = 1 := by
  obtain ⟨R, hR⟩ := s.exists_forall_injective_gaugeFixedLinearizationHomotopySection_sqrt_smul hs
    hso hjo hA' h₂ u hu₀
  refine ⟨R, fun r hr t k hk ↦ ?_⟩
  have hψ (x : X) (v : TangentSpace I₀ x) :
      s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x (j x v) ((√r • u) x) =
        Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x v ((√r • u) x) := by
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, LinearMap.map_smul_of_tower,
      LinearMap.map_smul_of_tower, hu x v, smul_comm]
  rw [s.gaugeFixedLinearizationCanonicalOrientation_eq hs hso hjo hA' P P' _ hψ hk]
  refine IsSectionElliptic.detLineSign_sobolevCanonicalDetLineOrientation_of_forall_injective
    P P' _ _ _ _ _ _ _ _
    (s.index_sobolev_gaugeFixedLinearizationSection_eq_zero hs P P' h₂ hA' hu₀ _ hk)
    fun a ha ↦ ?_
  -- The segment from `L_1` to `L_0` is the path `L_(1 - a)`.
  have hseg : s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' 1 (√r • u) +
      a • (s.gaugeFixedLinearizationSection hs hA' (√r • u) -
        s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' 1 (√r • u)) =
      s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' (1 - a) (√r • u) := by
    rw [s.gaugeFixedLinearizationHomotopySection_eq_add_smul_sub hs hso hjo hA' (1 - a)]
    refine LinearMap.ext fun σ ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
    module
  rw [hseg]
  exact hR r hr (1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩

end TauCeti.SpinCStructure
