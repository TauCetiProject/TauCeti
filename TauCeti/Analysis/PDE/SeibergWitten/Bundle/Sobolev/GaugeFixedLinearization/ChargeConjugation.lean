/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.ConjugationSign.Orientation

/-!
# The conjugation sign of the gauge-fixed linearized Seiberg–Witten equations

Let `X` be a closed Riemannian four-manifold with a smooth `Spinᶜ` structure `s`, which
orients it. The gauge-fixed linearization `ℒ_ψ` of the Seiberg–Witten equations at a connection `A`
on the determinant circle bundle and a smooth positive spinor `ψ`
(`TauCeti.SpinCStructure.sobolevGaugeFixedLinearizationL`) is joined to `ℒ_0 = T ⊕ D_A⁺` by the
Fredholm operators `ℒ_{c ψ}`, `0 ≤ c ≤ 1`. Here `T θ = (2 div θ♯, d⁺θ)`, with
`dim ker T = b₁` and `dim coker T = b₀ + b₂⁺`, and `D_A⁺` is the complex-linear Dirac operator. An
element `x ≠ 0` of `det T`, which plays the role of a homology orientation of `X`, and the complex
orientation of `det D_A⁺` therefore orient `det ℒ_ψ`
(`TauCeti.SpinCStructure.gaugeFixedLinearizationOrientation`). At a regular solution this orients
the moduli space.

Charge conjugation `(θ, φ) ↦ (-θ, Θ φ)` intertwines `ℒ_ψ` with the gauge-fixed linearization
`ℒ'_{Θψ}` of the charge conjugate `Spinᶜ` structure `s'` at `(Ā, Θ ψ)`
(`TauCeti.SpinCStructure.sobolevGaugeFixedLinearizationL_chargeConj`), so it carries orientations of
`det ℒ_ψ` to orientations of `det ℒ'_{Θψ}`. The main result compares them. Let `2k` be the index of
`ℒ_ψ`, the expected dimension of the moduli space. The integral of the `k`-th power of the point
class `μ(pt)` changes by `(-1) ^ k` under conjugation, since the base point fibration is conjugated,
and

`(-1) ^ k · Θ_* (orientation of det ℒ_ψ given by x) =
  (-1) ^ ((b₀ - b₁ + b₂⁺) / 2) · (orientation of det ℒ'_{Θψ} given by x)`

(`TauCeti.SpinCStructure.neg_one_pow_smul_map_gaugeFixedLinearizationOrientation`). The sign on the
right depends only on the topology of `X`. It is the sign in the charge conjugation symmetry of the
Seiberg–Witten invariants. For connected `X` it is `(-1) ^ ((1 - b₁ + b₂⁺) / 2)`, by
`TauCeti.SpinCStructure.neg_one_pow_smul_map_gaugeFixedLinearizationOrientation_of_connectedSpace`.

## Main definitions

* `TauCeti.SpinCStructure.sobolevAbelianDeformationTargetChargeConjEquiv`: the identification
  `(f, ω) ↦ (f, κ ω)` of the Sobolev sections of `ℝ ⊕ Λ⁺_s` and `ℝ ⊕ Λ⁺_{s'}`.
* `TauCeti.SpinCStructure.sobolevVariationChargeConjEquiv`,
  `TauCeti.SpinCStructure.sobolevGaugeFixedTargetChargeConjEquiv`: charge conjugation of the
  variations and of the values of the linearization.
* `TauCeti.SpinCStructure.abelianDeformationDetLineChargeConjEquiv`,
  `TauCeti.SpinCStructure.gaugeFixedLinearizationDetLineChargeConjEquiv`: charge conjugation of the
  determinant lines of `T` and of `ℒ_ψ`.

## Main results

* `TauCeti.SpinCStructure.sobolevAbelianDeformationL_chargeConj`: the operators `T` of `s` and `s'`
  correspond.
* `TauCeti.SpinCStructure.sobolevGaugeFixedLinearizationL_chargeConj`: charge conjugation of `ℒ_ψ`.
* `TauCeti.SpinCStructure.isConjugateIntertwiner_sobolevDiracL`,
  `TauCeti.SpinCStructure.isConjugation_sobolevGaugeFixedLinearizationL`: charge conjugation is a
  conjugation of deformations of direct sums.
* `TauCeti.SpinCStructure.neg_one_pow_smul_map_gaugeFixedLinearizationOrientation`: the conjugation
  sign.
* `TauCeti.SpinCStructure.detLineSign_gaugeFixedLinearizationOrientation_chargeConj`: the
  conjugation sign for determinant signs.

## References

* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapters 4 and 6.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup MeasureTheory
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
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  {hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)}
  (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))
  {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_sobolevLinearizationChargeConjModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The bundle of one-forms `Λ¹ T*X`. -/
local notation "Λ¹X" => fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ 1,
  SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The topology on the dual of the negative half-spinor bundle. It is found here, but not when the
type of `P₄` below is elaborated. -/
local instance instTopologicalSpaceTotalSpaceNegativeSpinorDualSobolevLinearizationChargeConj :
    TopologicalSpace (TotalSpace (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x) :=
  inferInstance

variable {κ₁ κ₂ κ₂' κ₃ κ₃' κ₄ κ₄' : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₂']
  [Fintype κ₃] [Fintype κ₃'] [Fintype κ₄] [Fintype κ₄']
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂' : SquareChartPartition κ₂' 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ' hρ' 1 →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' 1 x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n)
    (ℝ × TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃' : SquareChartPartition κ₃' 𝓘(ℝ, CoordinateSpace n)
    (ℝ × TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ (Trivial X ℝ ×ᵇ s.chargeConj.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₄' : SquareChartPartition κ₄' 𝓘(ℝ, CoordinateSpace n)
    (o.HalfSpinModel hQ b ρ' hρ' (-1) →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' (-1) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r t : ℝ}

/-! ### Charge conjugation of variations and of values -/

variable (t) in
/-- **The identification of the Sobolev sections of `ℝ ⊕ Λ⁺`** `(f, ω) ↦ (f, κ ω)` of a `Spinᶜ`
structure and its charge conjugate. -/
def sobolevAbelianDeformationTargetChargeConjEquiv : P₃.sobolevSpace t ≃L[ℝ] P₃'.sobolevSpace t :=
  P₃.sobolevSpaceMapEquiv P₃' (s.abelianDeformationTargetChargeConjEquiv o hQ b) t

/-- The identification `(f, ω) ↦ (f, κ ω)` is the isomorphism of Sobolev spaces
(`TauCeti.SquareChartPartition.sobolevSpaceMapEquiv`) induced by that of the smooth sections. -/
theorem sobolevAbelianDeformationTargetChargeConjEquiv_def :
    s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t =
      P₃.sobolevSpaceMapEquiv P₃' (s.abelianDeformationTargetChargeConjEquiv o hQ b) t :=
  (rfl)

/-- On smooth sections, the identification `(f, ω) ↦ (f, κ ω)` is taken pointwise. -/
@[simp]
theorem sobolevAbelianDeformationTargetChargeConjEquiv_ofContMDiffSection
    (u : Cₛ^∞⟮I₀; ℝ × Λ⁺, Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯) :
    s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t (P₃.ofContMDiffSection t u) =
      P₃'.ofContMDiffSection t (s.abelianDeformationTargetChargeConjEquiv o hQ b u) :=
  P₃.sobolevSpaceMapEquiv_ofContMDiffSection P₃' _ u

/-- On smooth sections, the inverse of `(f, ω) ↦ (f, κ ω)` is taken pointwise. -/
@[simp]
theorem sobolevAbelianDeformationTargetChargeConjEquiv_symm_ofContMDiffSection
    (u : Cₛ^∞⟮I₀; ℝ × Λ⁺, Trivial X ℝ ×ᵇ s.chargeConj.selfDualTwoFormBundle o hQ b⟯) :
    (s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t).symm (P₃'.ofContMDiffSection t u) =
      P₃.ofContMDiffSection t ((s.abelianDeformationTargetChargeConjEquiv o hQ b).symm u) :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 (by simp)

variable (r) in
/-- **Charge conjugation of Sobolev variations** `(θ, φ) ↦ (-θ, Θ φ)`. -/
def sobolevVariationChargeConjEquiv :
    (P₁.sobolevSpace r × P₂.sobolevSpace r) ≃L[ℝ] P₁.sobolevSpace r × P₂'.sobolevSpace r :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r)

/-- Charge conjugation of Sobolev variations is the product of `-1` and `Θ`. -/
theorem sobolevVariationChargeConjEquiv_def :
    s.sobolevVariationChargeConjEquiv j hj P₁ P₂ P₂' r =
      (ContinuousLinearEquiv.neg ℝ).prodCongr
        (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r) :=
  (rfl)

/-- The defining formula of charge conjugation of Sobolev variations. -/
@[simp]
theorem sobolevVariationChargeConjEquiv_apply (p : P₁.sobolevSpace r × P₂.sobolevSpace r) :
    s.sobolevVariationChargeConjEquiv j hj P₁ P₂ P₂' r p =
      (-p.1, s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r p.2) :=
  (rfl)

/-- The inverse of charge conjugation of Sobolev variations: `(θ, φ) ↦ (-θ, Θ⁻¹ φ)`. -/
@[simp]
theorem sobolevVariationChargeConjEquiv_symm_apply (p : P₁.sobolevSpace r × P₂'.sobolevSpace r) :
    (s.sobolevVariationChargeConjEquiv j hj P₁ P₂ P₂' r).symm p =
      (-p.1, (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r).symm p.2) :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 (by simp)

variable (t) in
/-- **Charge conjugation of the values of the gauge-fixed linearization** on Sobolev spaces,
`((f, ω), χ) ↦ (-(f, κ ω), Θ χ)`. -/
def sobolevGaugeFixedTargetChargeConjEquiv :
    (P₃.sobolevSpace t × P₄.sobolevSpace t) ≃L[ℝ] P₃'.sobolevSpace t × P₄'.sobolevSpace t :=
  ((s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t).trans
    (ContinuousLinearEquiv.neg ℝ)).prodCongr
      (s.sobolevSpinorChargeConjEquiv j hj (by simp) P₄ P₄' t)

/-- Charge conjugation of the values of the gauge-fixed linearization is the product of
`(f, ω) ↦ -(f, κ ω)` and `Θ`. -/
theorem sobolevGaugeFixedTargetChargeConjEquiv_def :
    s.sobolevGaugeFixedTargetChargeConjEquiv j hj P₃ P₃' P₄ P₄' t =
      ((s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t).trans
        (ContinuousLinearEquiv.neg ℝ)).prodCongr
          (s.sobolevSpinorChargeConjEquiv j hj (by simp) P₄ P₄' t) :=
  (rfl)

/-- The defining formula of charge conjugation of the values of the gauge-fixed linearization. -/
@[simp]
theorem sobolevGaugeFixedTargetChargeConjEquiv_apply (q : P₃.sobolevSpace t × P₄.sobolevSpace t) :
    s.sobolevGaugeFixedTargetChargeConjEquiv j hj P₃ P₃' P₄ P₄' t q =
      (-s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t q.1,
        s.sobolevSpinorChargeConjEquiv j hj (by simp) P₄ P₄' t q.2) :=
  (rfl)

/-- The inverse of charge conjugation of the values of the gauge-fixed linearization:
`((f, ω), χ) ↦ (-(f, κ⁻¹ ω), Θ⁻¹ χ)`. -/
@[simp]
theorem sobolevGaugeFixedTargetChargeConjEquiv_symm_apply
    (q : P₃'.sobolevSpace t × P₄'.sobolevSpace t) :
    (s.sobolevGaugeFixedTargetChargeConjEquiv j hj P₃ P₃' P₄ P₄' t).symm q =
      (-(s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t).symm q.1,
        (s.sobolevSpinorChargeConjEquiv j hj (by simp) P₄ P₄' t).symm q.2) :=
  (ContinuousLinearEquiv.symm_apply_eq _).2 (by simp)

/-! ### The intertwining relations -/

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceSobolevLinearizationChargeConj :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceSobolevLinearizationChargeConj :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceSobolevLinearizationChargeConj (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

/-- **The abelian deformation operator of the charge conjugate** on Sobolev spaces is that of `s`,
through the identification `(f, ω) ↦ (f, κ ω)`. -/
theorem sobolevAbelianDeformationL_chargeConj (h : t + (1 : ℕ) ≤ r) (θ : P₁.sobolevSpace r) :
    s.chargeConj.sobolevAbelianDeformationL (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        P₁ P₃' h θ =
      s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t
        (s.sobolevAbelianDeformationL hs P₁ P₃ h θ) := by
  induction θ using (P₁.denseRange_ofContMDiffSection r).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih θ => simp [s.abelianDeformationSection_chargeConj hs]

variable (hA' : IsConnectionForm A')

/-- **Charge conjugation of the gauge-fixed linearization on Sobolev spaces**: `(θ, φ) ↦ (-θ, Θ φ)`
and `((f, ω), χ) ↦ (-(f, κ ω), Θ χ)` intertwine the gauge-fixed linearization of the
Seiberg–Witten equations at `(A, ψ)` with that of the equations of the charge conjugate at
`(Ā, Θ ψ)`. -/
theorem sobolevGaugeFixedLinearizationL_chargeConj (ψ : Γ(W⁺)) (h : t + (1 : ℕ) ≤ r)
    (p : P₁.sobolevSpace r × P₂.sobolevSpace r) :
    s.chargeConj.sobolevGaugeFixedLinearizationL
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₂' P₃' P₄'
        (s.isConnectionForm_conjDetConnection hA')
        (s.halfSpinorSectionChargeConjEquiv I₀ hρ hρ' j hj (map_one _) ψ) h
        (s.sobolevVariationChargeConjEquiv j hj P₁ P₂ P₂' r p) =
      s.sobolevGaugeFixedTargetChargeConjEquiv j hj P₃ P₃' P₄ P₄' t
        (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h p) := by
  have key := P₁.sobolevDifferentialOperatorProdCLM_prodCongr_sobolevSpaceMapEquiv P₂ P₃ P₄ P₁ P₂'
    P₃' P₄' (.neg _) (s.halfSpinorSectionChargeConjLinearEquiv I₀ hρ hρ' j hj (map_one _))
    ((s.abelianDeformationTargetChargeConjEquiv o hQ b).trans (.neg _))
    (s.halfSpinorSectionChargeConjLinearEquiv I₀ hρ hρ' j hj (by simp))
    (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ)
    (s.chargeConj.gaugeFixedLinearizationSection_mem_differentialOperators_one
      (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) (s.isConnectionForm_conjDetConnection hA')
      (s.halfSpinorSectionChargeConjEquiv I₀ hρ hρ' j hj (map_one _) ψ)) h
    (fun u ↦ by
      rw [← variationChargeConjEquiv_def, ← gaugeFixedTargetChargeConjEquiv_def]
      exact s.gaugeFixedLinearizationSection_chargeConj j hj hs hA' ψ u) p
  rw [SquareChartPartition.sobolevSpaceMapEquiv_neg,
    ← P₃.sobolevSpaceMapEquiv_trans P₃' _ P₃', SquareChartPartition.sobolevSpaceMapEquiv_neg,
    ← sobolevAbelianDeformationTargetChargeConjEquiv_def,
    ← sobolevSpinorChargeConjEquiv_def, ← sobolevSpinorChargeConjEquiv_def,
    ← sobolevGaugeFixedLinearizationL_def, ← sobolevGaugeFixedLinearizationL_def] at key
  rw [sobolevVariationChargeConjEquiv_def, sobolevGaugeFixedTargetChargeConjEquiv_def]
  exact key

/-! ### The conjugation sign -/

/-- **Charge conjugation of the determinant line of `T`**: the isomorphism `det T ≃ det T'` induced
by the identity of the one-forms and by `(f, ω) ↦ (f, κ ω)`. -/
def abelianDeformationDetLineChargeConjEquiv (h : t + (1 : ℕ) ≤ r) :
    (s.sobolevAbelianDeformationL hs P₁ P₃ h).detLine ≃ₗ[ℝ]
      (s.chargeConj.sobolevAbelianDeformationL (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        P₁ P₃' h).detLine :=
  (s.sobolevAbelianDeformationL hs P₁ P₃ h).detLineCongr (.refl ℝ _)
    (s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t)
    (ContinuousLinearMap.ext (s.sobolevAbelianDeformationL_chargeConj P₁ P₃ P₃' hs h))

/-- The isomorphism `det T ≃ det T'` is induced by the identity and by `(f, ω) ↦ (f, κ ω)`. -/
theorem abelianDeformationDetLineChargeConjEquiv_def (h : t + (1 : ℕ) ≤ r) :
    s.abelianDeformationDetLineChargeConjEquiv P₁ P₃ P₃' hs h =
      (s.sobolevAbelianDeformationL hs P₁ P₃ h).detLineCongr (.refl ℝ _)
        (s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t)
        (ContinuousLinearMap.ext (s.sobolevAbelianDeformationL_chargeConj P₁ P₃ P₃' hs h)) :=
  (rfl)

/-- **Charge conjugation of the determinant line of the gauge-fixed linearization**: the isomorphism
`det ℒ_ψ ≃ det ℒ'_{Θψ}` induced by `(θ, φ) ↦ (-θ, Θ φ)` and `((f, ω), χ) ↦ (-(f, κ ω), Θ χ)`. -/
def gaugeFixedLinearizationDetLineChargeConjEquiv (ψ : Γ(W⁺)) (h : t + (1 : ℕ) ≤ r) :
    (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h).detLine ≃ₗ[ℝ]
      (s.chargeConj.sobolevGaugeFixedLinearizationL
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₂' P₃' P₄'
        (s.isConnectionForm_conjDetConnection hA')
        (s.halfSpinorSectionChargeConjEquiv I₀ hρ hρ' j hj (map_one _) ψ) h).detLine :=
  (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h).detLineCongr
    (s.sobolevVariationChargeConjEquiv j hj P₁ P₂ P₂' r)
    (s.sobolevGaugeFixedTargetChargeConjEquiv j hj P₃ P₃' P₄ P₄' t)
    (ContinuousLinearMap.ext
      (s.sobolevGaugeFixedLinearizationL_chargeConj j hj P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs hA' ψ h))

/-- The isomorphism `det ℒ_ψ ≃ det ℒ'_{Θψ}` is induced by charge conjugation of variations and of
values. -/
theorem gaugeFixedLinearizationDetLineChargeConjEquiv_def (ψ : Γ(W⁺)) (h : t + (1 : ℕ) ≤ r) :
    s.gaugeFixedLinearizationDetLineChargeConjEquiv j hj P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs hA' ψ h =
      (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h).detLineCongr
        (s.sobolevVariationChargeConjEquiv j hj P₁ P₂ P₂' r)
        (s.sobolevGaugeFixedTargetChargeConjEquiv j hj P₃ P₃' P₄ P₄' t)
        (ContinuousLinearMap.ext
          (s.sobolevGaugeFixedLinearizationL_chargeConj j hj P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs hA' ψ h)) :=
  (rfl)

/-- Charge conjugation of Sobolev spinors is a conjugate linear intertwiner of the Dirac operators
`D_A⁺` and `D_Ā⁺` of a `Spinᶜ` structure and of its charge conjugate. -/
theorem isConjugateIntertwiner_sobolevDiracL (h' : t + 1 ≤ r) :
    SeibergWitten.IsConjugateIntertwiner
      (sobolevDiracL hs h' (leviCivitaConnection I₀ X) (isMetricCompatible_leviCivitaConnection I₀)
        hA' rfl P₂ P₄)
      (sobolevDiracL (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) h'
        (leviCivitaConnection I₀ X) (isMetricCompatible_leviCivitaConnection I₀)
        (s.isConnectionForm_conjDetConnection hA') rfl P₂' P₄')
      (P₂.sobolevAlmostComplexStructure r) (P₄.sobolevAlmostComplexStructure t)
      (P₂'.sobolevAlmostComplexStructure r) (P₄'.sobolevAlmostComplexStructure t)
      (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r)
      (s.sobolevSpinorChargeConjEquiv j hj (by simp) P₄ P₄' t) where
  map_apply := s.sobolevDiracL_sobolevSpinorChargeConjEquiv j hj hs (map_one _) rfl rfl P₂ P₂' P₄
    P₄' (leviCivitaConnection I₀ X) (isMetricCompatible_leviCivitaConnection I₀) hA' h'
  map_complexStructure_domain φ := by simp
  map_complexStructure_codomain φ := by simp

/-- Charge conjugation is a conjugation between the deformations `ℒ_ψ` of `T ⊕ D_A⁺` and `ℒ'_{Θψ}`
of `T' ⊕ D_Ā⁺`. -/
theorem isConjugation_sobolevGaugeFixedLinearizationL (ψ : Γ(W⁺)) (h : t + (1 : ℕ) ≤ r) :
    SeibergWitten.IsConjugation (s.sobolevAbelianDeformationL hs P₁ P₃ h)
      (s.chargeConj.sobolevAbelianDeformationL (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        P₁ P₃' h)
      (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h)
      (s.chargeConj.sobolevGaugeFixedLinearizationL
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₂' P₃' P₄'
        (s.isConnectionForm_conjDetConnection hA')
        (s.halfSpinorSectionChargeConjEquiv I₀ hρ hρ' j hj (map_one _) ψ) h)
      (.refl ℝ _) (s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t)
      (s.sobolevSpinorChargeConjEquiv j hj (map_one _) P₂ P₂' r)
      (s.sobolevSpinorChargeConjEquiv j hj (by simp) P₄ P₄' t)
      (s.sobolevVariationChargeConjEquiv j hj P₁ P₂ P₂' r)
      (s.sobolevGaugeFixedTargetChargeConjEquiv j hj P₃ P₃' P₄ P₄' t) where
  comp_left := ContinuousLinearMap.ext (s.sobolevAbelianDeformationL_chargeConj P₁ P₃ P₃' hs h)
  domain_apply := s.sobolevVariationChargeConjEquiv_apply j hj P₁ P₂ P₂'
  codomain_apply := s.sobolevGaugeFixedTargetChargeConjEquiv_apply j hj P₃ P₃' P₄ P₄'
  comp_eq := ContinuousLinearMap.ext
    (s.sobolevGaugeFixedLinearizationL_chargeConj j hj P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs hA' ψ h)

variable (om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2)))
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
include hom in
/-- **The conjugation sign of the determinant line.** Let `X` be a closed Riemannian four-manifold
and let the index of the gauge-fixed linearization `ℒ_ψ` at `(A, ψ)` be `2k`. Let `x ≠ 0` be an
element of the determinant line of `T θ = (2 div θ♯, d⁺θ)`, which plays the role of a homology
orientation since `dim ker T = b₁` and `dim coker T = b₀ + b₂⁺`.
Charge conjugation `det ℒ_ψ ≃ det ℒ'_{Θψ}` carries `(-1) ^ k` times the orientation of `det ℒ_ψ`
given by `x` to `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` times the orientation of `det ℒ'_{Θψ}`, for the
charge conjugate structure, given by the image of `x`. The number `b₀ - b₁ + b₂⁺` is even, since the
index of `ℒ_ψ` is. The factor `(-1) ^ k` is the sign of conjugation on the `k`-th power of the first
Chern class of a circle bundle, such as the base point fibration of the moduli space. -/
theorem neg_one_pow_smul_map_gaugeFixedLinearizationOrientation (ψ : Γ(W⁺))
    (h : t + (1 : ℕ) = r) {k : ℕ}
    (hk : (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h.le).index = 2 * k)
    {x : (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).detLine} (hx : x ≠ 0) :
    (-1 : ℝˣ) ^ k • Module.Ray.map
        (s.gaugeFixedLinearizationDetLineChargeConjEquiv j hj P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs hA' ψ h.le)
        (s.gaugeFixedLinearizationOrientation hs P₁ P₂ P₃ P₄ hA' ψ h hx) =
      (-1 : ℝˣ) ^ ((finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) -
          finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms om).subtype) : ℤ) / 2) •
        s.chargeConj.gaugeFixedLinearizationOrientation
          (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₂' P₃' P₄'
          (s.isConnectionForm_conjDetConnection hA')
          (s.halfSpinorSectionChargeConjEquiv I₀ hρ hρ' j hj (map_one _) ψ) h
          (x := s.abelianDeformationDetLineChargeConjEquiv P₁ P₃ P₃' hs h.le x)
          ((LinearEquiv.map_ne_zero_iff _).2 hx) := by
  rw [gaugeFixedLinearizationDetLineChargeConjEquiv_def,
    abelianDeformationDetLineChargeConjEquiv_def, gaugeFixedLinearizationOrientation_def,
    gaugeFixedLinearizationOrientation_def, sub_add_eq_add_sub, ← Nat.cast_add]
  -- The conclusion is unified first, which identifies the instances on the Sobolev spaces.
  apply SeibergWitten.neg_one_pow_smul_map_detLineCongr_splitDetLineOrientation
  · exact s.isConjugateIntertwiner_sobolevDiracL j hj P₂ P₂' P₄ P₄' hs hA' (by exact_mod_cast h.le)
  · exact s.isConjugation_sobolevGaugeFixedLinearizationL j hj P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs hA' ψ h.le
  · exact s.finrank_ker_sobolevAbelianDeformationL hs P₁ P₃ om hom h.le
  · exact s.finrank_quotient_range_sobolevAbelianDeformationL hs P₁ P₃ om hom h
  · exact hk

include hom in
/-- **The conjugation sign for determinant signs.** Let `x ≠ 0` be an element of the determinant
line of `T θ = (2 div θ♯, d⁺θ)`. At `(Ā, Θ ψ)`, for the charge conjugate structure and the image of
`x`, the determinant sign of the gauge-fixed linearization is `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` times
its determinant sign at `(A, ψ)` for `x`. Both signs are `0` when the linearization is not
invertible. -/
theorem detLineSign_gaugeFixedLinearizationOrientation_chargeConj (ψ : Γ(W⁺))
    (h : t + (1 : ℕ) = r)
    {x : (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).detLine} (hx : x ≠ 0) :
    ((s.chargeConj.gaugeFixedLinearizationOrientation
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₂' P₃' P₄'
        (s.isConnectionForm_conjDetConnection hA')
        (s.halfSpinorSectionChargeConjEquiv I₀ hρ hρ' j hj (map_one _) ψ) h
        (x := s.abelianDeformationDetLineChargeConjEquiv P₁ P₃ P₃' hs h.le x)
        ((LinearEquiv.map_ne_zero_iff _).2 hx)).detLineSign : ℤ) =
      ((finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) -
          finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms om).subtype) : ℤ) / 2).negOnePow *
        (s.gaugeFixedLinearizationOrientation hs P₁ P₂ P₃ P₄ hA' ψ h hx).detLineSign := by
  rw [abelianDeformationDetLineChargeConjEquiv_def, gaugeFixedLinearizationOrientation_def,
    gaugeFixedLinearizationOrientation_def, sub_add_eq_add_sub, ← Nat.cast_add]
  -- The conclusion is unified first, which identifies the instances on the Sobolev spaces.
  apply SeibergWitten.detLineSign_splitDetLineOrientation_eq_negOnePow_mul
  · exact s.isConjugateIntertwiner_sobolevDiracL j hj P₂ P₂' P₄ P₄' hs hA' (by exact_mod_cast h.le)
  · exact s.isConjugation_sobolevGaugeFixedLinearizationL j hj P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs hA' ψ h.le
  · exact s.finrank_ker_sobolevAbelianDeformationL hs P₁ P₃ om hom h.le
  · exact s.finrank_quotient_range_sobolevAbelianDeformationL hs P₁ P₃ om hom h

include hom in
/-- **The conjugation sign of the determinant line on a connected four-manifold** is
`(-1) ^ ((1 - b₁ + b₂⁺) / 2)`: the case `b₀ = 1` of
`TauCeti.SpinCStructure.neg_one_pow_smul_map_gaugeFixedLinearizationOrientation`. -/
theorem neg_one_pow_smul_map_gaugeFixedLinearizationOrientation_of_connectedSpace
    [ConnectedSpace X] (ψ : Γ(W⁺)) (h : t + (1 : ℕ) = r) {k : ℕ}
    (hk : (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h.le).index = 2 * k)
    {x : (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).detLine} (hx : x ≠ 0) :
    (-1 : ℝˣ) ^ k • Module.Ray.map
        (s.gaugeFixedLinearizationDetLineChargeConjEquiv j hj P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs hA' ψ h.le)
        (s.gaugeFixedLinearizationOrientation hs P₁ P₂ P₃ P₄ hA' ψ h hx) =
      (-1 : ℝˣ) ^ ((1 - finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms om).subtype) : ℤ) / 2) •
        s.chargeConj.gaugeFixedLinearizationOrientation
          (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₂' P₃' P₄'
          (s.isConnectionForm_conjDetConnection hA')
          (s.halfSpinorSectionChargeConjEquiv I₀ hρ hρ' j hj (map_one _) ψ) h
          (x := s.abelianDeformationDetLineChargeConjEquiv P₁ P₃ P₃' hs h.le x)
          ((LinearEquiv.map_ne_zero_iff _).2 hx) := by
  have hb₀ : (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) : ℤ) = 1 := by
    rw [finrank_deRhamCohomology_zero, Nat.cast_one]
  have key := s.neg_one_pow_smul_map_gaugeFixedLinearizationOrientation j hj P₁ P₂ P₂' P₃ P₃' P₄
    P₄' hs hA' om hom ψ h hk hx
  rwa [hb₀] at key

end TauCeti.SpinCStructure
