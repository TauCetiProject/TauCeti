/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.CanonicalOrientation.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.ChargeConjugation

/-!
# The conjugation sign of the canonical orientation of the Seiberg–Witten equations

Let `X` be a closed almost Hermitian four-manifold with almost complex structure `J`, let `s` be a
smooth `Spinᶜ` structure on `X` inducing the orientation of `J`, and let `s'` be its charge
conjugate. The structure `J` orients the determinant line of the gauge-fixed linearization of the
Seiberg–Witten equations of `s` at every `(A, ψ)`, and that of the equations of `s'` at `(Ā, Θ ψ)`
(`TauCeti.SpinCStructure.gaugeFixedLinearizationCanonicalOrientation`). Both signs refer to the same
`J`, but charge conjugation is conjugate linear on spinors, so it need not carry one orientation to
the other; the two differ by a sign. The main result is

`sign' (Ā, Θ ψ) = (-1) ^ ((b₀ - b₁ + b₂⁺) / 2) · sign (A, ψ)`

(`TauCeti.SpinCStructure.detLineSign_gaugeFixedLinearizationCanonicalOrientation_chargeConj`). For
connected `X` the exponent is `(1 - b₁ + b₂⁺) / 2`.

The proof goes through homology orientations. The canonical orientation of `det ℒ_ψ` has the sign of
the orientation given by the canonical orientation of `det T`, where `T θ = (2 div θ♯, d⁺θ)`
(`TauCeti.SpinCStructure.`
`detLineSign_gaugeFixedLinearizationCanonicalOrientation_eq_gaugeFixedLinearizationOrientation`).
The orientation of `det T` depends only on `J` and on the metric, so it is preserved by charge
conjugation (`TauCeti.SpinCStructure.`
`map_abelianDeformationDetLineChargeConjEquiv_abelianDeformationCanonicalOrientation`). The sign is
therefore the one for a fixed homology orientation.

At a large multiple `√c u` of a nowhere-vanishing spinor `u` with `c(J v) u = i c(v) u`, such as the
canonical spinor, the sign for `s` is `1`. So the sign for `s'` at the conjugate configuration is
`(-1) ^ ((1 - b₁ + b₂⁺) / 2)`
(`TauCeti.SpinCStructure.`
`exists_detLineSign_gaugeFixedLinearizationCanonicalOrientation_chargeConj_sqrt_smul_eq_negOnePow`).

## Main results

* `TauCeti.SpinCStructure.`
  `map_abelianDeformationDetLineChargeConjEquiv_abelianDeformationCanonicalOrientation`: charge
  conjugation preserves the canonical orientation of `det T`.
* `TauCeti.SpinCStructure.detLineSign_gaugeFixedLinearizationCanonicalOrientation_chargeConj`: the
  conjugation sign of the canonical orientation.
* `TauCeti.SpinCStructure.`
  `detLineSign_gaugeFixedLinearizationCanonicalOrientation_chargeConj_of_connectedSpace`: the same
  for connected `X`.
* `TauCeti.SpinCStructure.`
  `exists_detLineSign_gaugeFixedLinearizationCanonicalOrientation_chargeConj_sqrt_smul_eq_negOnePow`
  gives the sign at the conjugate of a large spinor.

## References

* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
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
local instance finiteDimensional_canonicalOrientationChargeConjModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The bundle of one-forms `Λ¹ T*X`. -/
local notation "Λ¹X" => fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ 1,
  SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The topology on the dual of the negative half-spinor bundle. It is found here, but not when the
type of `P₄` below is elaborated. -/
local instance instTopologicalSpaceTotalSpaceNegativeSpinorDualCanonicalOrientationChargeConj :
    TopologicalSpace (TotalSpace (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x) :=
  inferInstance

variable {κ₁ κ₃ κ₃' : Type*} [Fintype κ₁] [Fintype κ₃] [Fintype κ₃']
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n)
    (ℝ × TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃' : SquareChartPartition κ₃' 𝓘(ℝ, CoordinateSpace n)
    (ℝ × TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ (Trivial X ℝ ×ᵇ s.chargeConj.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r t : ℝ}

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
local instance instIsContinuousRiemannianBundleTangentSpaceCanonicalOrientationChargeConj :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceCanonicalOrientationChargeConj :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceCanonicalOrientationChargeConj (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

/-! ### The canonical orientation of the abelian deformation operator -/

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
  (hJo : J.IsCompatibleOrientation oX)

/-- Charge conjugation of the values of `T₁` is complex linear on Sobolev spaces. -/
private theorem sobolevAbelianDeformationTargetChargeConjEquiv_sobolevSpaceComplexStructure
    (w : P₃.sobolevSpace t) :
    s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t (P₃.sobolevSpaceComplexStructure
        (s.abelianDeformationTargetComplexStructure_mem_differentialOperators_zero hs hso hJo)
          t w) =
      P₃'.sobolevSpaceComplexStructure
        (s.chargeConj.abelianDeformationTargetComplexStructure_mem_differentialOperators_zero
          (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
          (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo) t
        (s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t w) := by
  rw [sobolevAbelianDeformationTargetChargeConjEquiv_def]
  exact P₃.sobolevSpaceMapEquiv_sobolevSpaceComplexStructure P₃' _ _ _
    (fun u ↦ (s.abelianDeformationTargetComplexStructure_chargeConj hs hso hJo u).symm) w

/-- The complex-linear operators `T₁` of `s` and `s'` correspond on Sobolev spaces. -/
private theorem sobolevDifferentialOperatorCLM_abelianDeformationHomotopySection_chargeConj
    (h : t + (1 : ℕ) ≤ r) (θ : P₁.sobolevSpace r) :
    P₁.sobolevDifferentialOperatorCLM P₃'
        (s.chargeConj.abelianDeformationHomotopySection_mem_differentialOperators_one
          (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
          (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo 1) h θ =
      s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t
        (P₁.sobolevDifferentialOperatorCLM P₃
          (s.abelianDeformationHomotopySection_mem_differentialOperators_one hs hso hJo 1) h
            θ) := by
  induction θ using (P₁.denseRange_ofContMDiffSection r).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih θ => simp [s.abelianDeformationHomotopySection_chargeConj hs hso hJo]

/-- **Charge conjugation preserves the orientation of `det T` given by `J`.** The isomorphism
`det T ≃ det T'` of the determinant lines of the abelian deformation operators of a `Spinᶜ`
structure and of its charge conjugate, induced by `(f, ω) ↦ (f, κ ω)`, carries the canonical
orientation given by the almost complex structure `J` through `T₁`
(`TauCeti.SpinCStructure.abelianDeformationCanonicalOrientation`) to the canonical orientation given
by `J`. -/
theorem map_abelianDeformationDetLineChargeConjEquiv_abelianDeformationCanonicalOrientation
    (h : t + (1 : ℕ) = r) :
    Module.Ray.map (s.abelianDeformationDetLineChargeConjEquiv P₁ P₃ P₃' hs h.le)
        (s.abelianDeformationCanonicalOrientation hs P₁ P₃ hso hJo h) =
      s.chargeConj.abelianDeformationCanonicalOrientation
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₃'
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo h := by
  rw [abelianDeformationDetLineChargeConjEquiv_def, abelianDeformationCanonicalOrientation_def,
    abelianDeformationCanonicalOrientation_def, ContinuousLinearMap.detLineCongr_def]
  exact IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation
    (E := P₁.sobolevSpace r) (F := P₃.sobolevSpace t) (E' := P₁.sobolevSpace r)
    (F' := P₃'.sobolevSpace t) _ _ _ _ _ _ (.refl ℝ _)
    (s.sobolevAbelianDeformationTargetChargeConjEquiv P₃ P₃' t) (fun _ ↦ rfl)
    (s.sobolevAbelianDeformationTargetChargeConjEquiv_sobolevSpaceComplexStructure P₃ P₃' hs hso
      hJo)
    (ContinuousLinearMap.ext
      (s.sobolevDifferentialOperatorCLM_abelianDeformationHomotopySection_chargeConj P₁ P₃ P₃' hs
        hso hJo h.le))
    (ContinuousLinearMap.ext (s.sobolevAbelianDeformationL_chargeConj P₁ P₃ P₃' hs h.le))

/-- An element of `det T` in the canonical orientation, whose image is in that of `det T'`. -/
private theorem exists_rayOfNeZero_eq_abelianDeformationCanonicalOrientation
    (h : t + (1 : ℕ) = r) :
    ∃ (x : (s.sobolevAbelianDeformationL hs P₁ P₃ h.le).detLine) (hx : x ≠ 0),
      rayOfNeZero ℝ x hx = s.abelianDeformationCanonicalOrientation hs P₁ P₃ hso hJo h ∧
      rayOfNeZero ℝ (s.abelianDeformationDetLineChargeConjEquiv P₁ P₃ P₃' hs h.le x)
          ((LinearEquiv.map_ne_zero_iff _).2 hx) =
        s.chargeConj.abelianDeformationCanonicalOrientation
          (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs) P₁ P₃'
          (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo h := by
  rw [← s.map_abelianDeformationDetLineChargeConjEquiv_abelianDeformationCanonicalOrientation P₁ P₃
    P₃' hs hso hJo h]
  induction s.abelianDeformationCanonicalOrientation hs P₁ P₃ hso hJo h using Module.Ray.ind with
  | h x hx => exact ⟨x, hx, rfl, rfl⟩

/-! ### The conjugation sign -/

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  (P : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (R : SquareChartPartition ι' 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ' hρ' 1 →L[ℝ] ℝ)
    fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' 1 x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (R' : SquareChartPartition κ' 𝓘(ℝ, CoordinateSpace n)
    ((ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ' hρ' (-1) →L[ℝ] ℝ)
    fun x ↦ s.chargeConj.gaugeFixedTargetBundle o hQ b ρ' hρ' x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (hA' : IsConnectionForm A')

include P₁ P₃ P₃' in
/-- The conjugation sign of the canonical orientation, computed with square chart partitions `P₁`,
…, `P₄'` of the summands. -/
private theorem detLineSign_chargeConj_aux {κ₂ κ₂' κ₄ κ₄' : Type*} [Fintype κ₂] [Fintype κ₂']
    [Fintype κ₄] [Fintype κ₄']
    (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle I₀ X x)
    (P₂' : SquareChartPartition κ₂' 𝓘(ℝ, CoordinateSpace n)
      (o.HalfSpinModel hQ b ρ' hρ' 1 →L[ℝ] ℝ)
      fun x ↦ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' 1 x →L[ℝ] DensityBundle I₀ X x)
    (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, CoordinateSpace n)
      (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x)
    (P₄' : SquareChartPartition κ₄' 𝓘(ℝ, CoordinateSpace n)
      (o.HalfSpinModel hQ b ρ' hρ' (-1) →L[ℝ] ℝ)
      fun x ↦ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' (-1) x →L[ℝ] DensityBundle I₀ X x)
    (ψ : Γ(W⁺)) (h : t + (1 : ℕ) = r) :
    ((s.chargeConj.gaugeFixedLinearizationCanonicalOrientation
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo
        (s.isConnectionForm_conjDetConnection hA') R R'
        (s.halfSpinorSectionChargeConjEquiv I₀ hρ hρ' j hj (map_one _) ψ) h).detLineSign : ℤ) =
      ((finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) -
          finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms oX (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms oX).subtype) : ℤ) / 2).negOnePow *
        (s.gaugeFixedLinearizationCanonicalOrientation hs hso hJo hA' P P' ψ h).detLineSign := by
  obtain ⟨x, hx, hox, hox'⟩ :=
    s.exists_rayOfNeZero_eq_abelianDeformationCanonicalOrientation P₁ P₃ P₃' hs hso hJo h
  rw [detLineSign_gaugeFixedLinearizationCanonicalOrientation_eq_gaugeFixedLinearizationOrientation
      s hs P₁ P₂ P₃ P₄ hso hJo hA' P P' ψ h hx hox,
    detLineSign_gaugeFixedLinearizationCanonicalOrientation_eq_gaugeFixedLinearizationOrientation
      s.chargeConj _ P₁ P₂' P₃' P₄' _ hJo _ R R' _ h _ hox']
  exact s.detLineSign_gaugeFixedLinearizationOrientation_chargeConj j hj P₁ P₂ P₂' P₃ P₃' P₄ P₄' hs
    hA' oX hso ψ h hx

/-- **The conjugation sign of the canonical orientation.** Let `X` be a closed almost Hermitian
four-manifold with almost complex structure `J`, and let `s` be a smooth `Spinᶜ` structure inducing
the orientation of `J`. For the canonical orientations given by `J`, the determinant sign of the
gauge-fixed linearization of the Seiberg–Witten equations of the charge conjugate structure at
`(Ā, Θ ψ)` is `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` times that of the equations of `s` at `(A, ψ)`. Both
signs are `0` when the linearization is not invertible. -/
theorem detLineSign_gaugeFixedLinearizationCanonicalOrientation_chargeConj (ψ : Γ(W⁺))
    (h : t + (1 : ℕ) = r) :
    ((s.chargeConj.gaugeFixedLinearizationCanonicalOrientation
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo
        (s.isConnectionForm_conjDetConnection hA') R R'
        (s.halfSpinorSectionChargeConjEquiv I₀ hρ hρ' j hj (map_one _) ψ) h).detLineSign : ℤ) =
      ((finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) -
          finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms oX (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms oX).subtype) : ℤ) / 2).negOnePow *
        (s.gaugeFixedLinearizationCanonicalOrientation hs hso hJo hA' P P' ψ h).detLineSign := by
  let P₁ := (exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    (V := fun x : X ↦ (TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x))
      |>.choose_spec.some
  let P₂ := (exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle I₀ X x))
      |>.choose_spec.some
  let P₂' := (exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ' hρ' 1 →L[ℝ] ℝ)
    (V := fun x ↦ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' 1 x →L[ℝ] DensityBundle I₀ X x))
      |>.choose_spec.some
  let P₃ := (exists_squareChartPartition (I := I₀) (F := ℝ × Λ⁺ →L[ℝ] ℝ)
    (V := fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ] DensityBundle I₀ X x))
      |>.choose_spec.some
  let P₃' := (exists_squareChartPartition (I := I₀) (F := ℝ × Λ⁺ →L[ℝ] ℝ)
    (V := fun x ↦ (Trivial X ℝ ×ᵇ s.chargeConj.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle I₀ X x))
      |>.choose_spec.some
  let P₄ := (exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x))
      |>.choose_spec.some
  let P₄' := (exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ' hρ' (-1) →L[ℝ] ℝ)
    (V := fun x ↦ s.chargeConj.halfSpinorBundle o hQ b ρ' hρ' (-1) x →L[ℝ] DensityBundle I₀ X x))
      |>.choose_spec.some
  exact s.detLineSign_chargeConj_aux j hj P₁ P₃ P₃' hs hso hJo P P' R R' hA' P₂ P₂' P₄ P₄' ψ h

/-- **The conjugation sign of the canonical orientation on a connected four-manifold** is
`(-1) ^ ((1 - b₁ + b₂⁺) / 2)`: the case `b₀ = 1` of
`TauCeti.SpinCStructure.detLineSign_gaugeFixedLinearizationCanonicalOrientation_chargeConj`. -/
theorem detLineSign_gaugeFixedLinearizationCanonicalOrientation_chargeConj_of_connectedSpace
    [ConnectedSpace X] (ψ : Γ(W⁺)) (h : t + (1 : ℕ) = r) :
    ((s.chargeConj.gaugeFixedLinearizationCanonicalOrientation
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo
        (s.isConnectionForm_conjDetConnection hA') R R'
        (s.halfSpinorSectionChargeConjEquiv I₀ hρ hρ' j hj (map_one _) ψ) h).detLineSign : ℤ) =
      ((1 - finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms oX (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms oX).subtype) : ℤ) / 2).negOnePow *
        (s.gaugeFixedLinearizationCanonicalOrientation hs hso hJo hA' P P' ψ h).detLineSign := by
  have hb₀ : (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) : ℤ) = 1 := by
    rw [finrank_deRhamCohomology_zero, Nat.cast_one]
  have key := s.detLineSign_gaugeFixedLinearizationCanonicalOrientation_chargeConj j hj hs hso hJo
    P P' R R' hA' ψ h
  rwa [hb₀] at key

/-- **The canonical sign at the conjugate of a large spinor.** Let `u` be a nowhere-vanishing smooth
positive spinor with `c(J v) u = i c(v) u` for all tangent vectors `v`, on a connected closed almost
Hermitian four-manifold whose positive half-spinors have complex dimension `2`. For all large `c`,
the linearization of the Seiberg–Witten equations of the charge conjugate structure at
`(Ā, Θ (√c u))` has the canonical sign `(-1) ^ ((1 - b₁ + b₂⁺) / 2)`. In contrast, at
`(A, √c u)` the canonical sign is `1` (`TauCeti.SpinCStructure.`
`exists_forall_detLineSign_gaugeFixedLinearizationCanonicalOrientation_sqrt_smul_eq_one`). -/
theorem
    exists_detLineSign_gaugeFixedLinearizationCanonicalOrientation_chargeConj_sqrt_smul_eq_negOnePow
    [ConnectedSpace X] (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (u : Γ(W⁺))
    (hu₀ : ∀ x, u x ≠ 0)
    (hu : ∀ x v, s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x (J x v) (u x) =
      Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x v (u x)) :
    ∃ c₀, ∀ c ≥ c₀, ∀ {t r : ℝ} (h : t + (1 : ℕ) = r),
      ((s.chargeConj.gaugeFixedLinearizationCanonicalOrientation
        (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
        (fun x ↦ (s.fiberOrientation_chargeConj _ x).trans (hso x)) hJo
        (s.isConnectionForm_conjDetConnection hA') R R'
        (s.halfSpinorSectionChargeConjEquiv I₀ hρ hρ' j hj (map_one _) (√c • u))
          h).detLineSign : ℤ) =
      ((1 - finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms oX (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms oX).subtype) : ℤ) / 2).negOnePow := by
  let P := (exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    (V := fun x ↦ ((TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle I₀ X x))
      |>.choose_spec.some
  let P' := (exists_squareChartPartition (I := I₀)
    (F := (ℝ × Λ⁺) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ] DensityBundle I₀ X x))
      |>.choose_spec.some
  obtain ⟨c₀, hc₀⟩ :=
    s.exists_forall_detLineSign_gaugeFixedLinearizationCanonicalOrientation_sqrt_smul_eq_one hs hso
      hJo hA' P P' h₂ u hu₀ hu
  refine ⟨c₀, fun c hc t r h ↦ ?_⟩
  rw [s.detLineSign_gaugeFixedLinearizationCanonicalOrientation_chargeConj_of_connectedSpace j hj
    hs hso hJo P P' R R' hA' _ h, hc₀ c hc h, SignType.coe_one, mul_one]

end TauCeti.SpinCStructure
