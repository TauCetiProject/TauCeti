/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Orientation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Solution
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count.ChargeConjugation
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Sign
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Uniqueness
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Clifford.Projection
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.TwoVector

/-!
# The canonical `Spinᶜ` structure of a symplectic four-manifold counts `+1`

Let `(X, g, j)` be a closed Riemannian four-manifold with an orthogonal almost complex structure
whose Kähler form `ω` is closed. Its canonical `Spinᶜ` structure `s_ω` carries the canonical spinor
`u₀` and Taubes's canonical connection `A₀` on the determinant circle bundle
(`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection`). This file computes the signed count
(`TauCeti.SpinCStructure.canonicalMonopoleCount`) of the solutions of the Seiberg–Witten equations
of `s_ω` with Taubes's perturbation: for all large `r` and the two-form `F_{A₀} - (r / 4) ω` it is
`1` (`TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
`exists_forall_ge_canonicalMonopoleCount_eq_one`).

This is the computation at the perturbations of Taubes's ray which underlies his theorem that the
Seiberg–Witten invariant of `s_ω` is `±1`, with the sign fixed by the orientation of the determinant
line through the complex-linear operator `T_1 ⊕ D_A⁺`. It is not proved here that the count is
independent of the metric and of the perturbation. To identify it with the Seiberg–Witten invariant
one needs this independence, together with `b₂⁺ > 1` or a fixed chamber. The value `1` is what the
empty curve contributes to the count of pseudoholomorphic curves. Three facts enter:

* `(A₀, √r u₀)` is a solution (`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Solution`);
* for large `r` every solution is gauge equivalent to it
  (`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Uniqueness`);
* for large `r` it is nondegenerate, with sign `1` in the canonical orientation
  (`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Sign`).

The perturbations of the ray are not chosen generically. The count is nevertheless the regular one,
since its only solution is nondegenerate.

Charge conjugation of the count (`TauCeti.SpinCStructure.canonicalMonopoleCount_chargeConj`) gives
the value for the charge conjugate of `s_ω`, which is `s_ω ⊗ K` with `K` the canonical line: for
all large `r` and the perturbation `-(F_{A₀} - (r / 4) ω)` the count is
`(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)`.

## Main results

* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `exists_forall_ge_canonicalMonopoleCount_eq_one`: the count is `1` for large `r`.
* `TauCeti.OrthonormalFrameBundle.IsCanonicalConnection.`
  `exists_forall_ge_canonicalMonopoleCount_chargeConj_eq_negOnePow`: the count of the charge
  conjugate structure is `(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)` for large `r`.

## Smoothness of the canonical `Spinᶜ` structure

The principal bundle of `s_ω` and its frame map are smooth because `j` and the metric are
(`TauCeti.SmoothAlmostComplexStructure.contMDiffFiberBundle_canonicalSpinCStructure`,
`TauCeti.SmoothAlmostComplexStructure.`
`contMDiff_fiberwiseMap_frameFiber_canonicalSpinCStructure`), so neither is a hypothesis here.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

/-- The proof that `ℝⁿ` has dimension four, from the dimension `Fact`. -/
local notation "hF[" n "]" => Eq.trans
  (Eq.symm (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)))
  finrank_euclideanSpace_fin

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hj : ∀ x (v w : TangentSpace 𝓘(ℝ, CoordinateSpace n) x), ⟪j x v, j x w⟫ = ⟪v, w⟫)
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalCanonicalCountModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceCanonicalCount (x : X) :
    Fact (finrank ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) = 4) :=
  ⟨(finrank_tangentSpace x).trans hF[n]⟩

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
        (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF[n] e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1}
  {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)

/-- The canonical `Spinᶜ` structure of `(X, j)`, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF[n] e h₀ h₂

/-- The frame map of the canonical `Spinᶜ` structure is smooth. -/
local notation "h𝔰" =>
  SmoothAlmostComplexStructure.contMDiff_fiberwiseMap_frameFiber_canonicalSpinCStructure _ hj hJ₀
    hF[n] e h₀ h₂

/-- The canonical spinor `u₀`, as a smooth section of `W⁺`. -/
local notation "u₀" => canonicalSpinorSection
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF[n] e h₀ h₂ o hQ
  b ρ hρ hJV hu 𝓘(ℝ, CoordinateSpace n) ∞

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelCanonicalCount {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) := InnerProductSpace.complexToReal

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCanonicalCount :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceCanonicalCount :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The Hodge star of two-vectors of the tangent space at `x`, for the orientation induced by the
canonical `Spinᶜ` structure. -/
local notation "⋆[" x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) = 4) :
      2 + 2 = finrank ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x))

/-- The curvature two-form `F` of the determinant connection at `x`, `F_A = i F`, as a
two-vector. -/
local notation "F♯[" hA' ", " x "]" => LinearEquiv.symm
  (alternatingFormEquiv (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 2)
  (Subtype.val (IsConnectionForm.circleCurvature hA') x)

include hJV in
/-- The Seiberg–Witten equations with perturbation the two-form `F_{A'} - (r / 4) ω`, as the
equations between two-vectors and spinors of Taubes's perturbation `η_r`. The argument follows
`isSolution_circleCurvature_sub_smul_kahlerTwoForm_iff` in Tau Ceti PR 23997,
https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/23997. -/
private theorem isSolution_iff_canonicalPerturbation
    (he : (e.map b.repr.symm).toBasis.orientation = o) (hA' : IsConnectionForm A') (r : ℝ)
    {c : (𝔰).MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, CoordinateSpace n)} :
    c.IsSolution h𝔰 (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, CoordinateSpace n))
        (hA'.circleCurvature - (r / 4) • j.kahlerTwoForm hj) ↔
      (∀ x, (2 : ℝ)⁻¹ • (F♯[c.connection.isConnectionForm, x] +
          ⋆[x] F♯[c.connection.isConnectionForm, x]) =
        (𝔰).quadraticTwoForm o hQ b ρ hρ x (c.spinor x) +
          canonicalPerturbation hj hJ₀ hF[n] e h₀ h₂ o b hA' r x) ∧
      ∀ x, (𝔰).halfSpinorDiracOperator o hQ b ρ hρ h𝔰 c.connection.val
        (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) X) rfl
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, CoordinateSpace n)) c.spinor x = 0 := by
  rw [SpinCStructure.MonopoleConfiguration.isSolution_iff]
  refine and_congr_left' (forall_congr' fun x ↦ ?_)
  have hω : ⋆[x] (j.almostComplexStructureAt x).kahlerForm =
      (j.almostComplexStructureAt x).kahlerForm :=
    hodgeStar_kahlerForm _ _ hJ₀ hF[n] e h₀ h₂ o b hJV
      (hodgeStar_kahlerForm_model e h₀ h₂ o b hJV he) fun v ↦ by simp
  -- Compare the self-dual two-forms through their two-vectors.
  rw [← ((𝔰).selfDualTwoVector o hQ b x).injective.eq_iff,
    SpinCStructure.selfDualTwoVector_selfDualPartForm, SpinCStructure.selfDualTwoVector_apply,
    SpinCStructure.selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDual,
    LinearEquiv.symm_apply_apply, canonicalPerturbation_def]
  simp only [Submodule.coe_sub, Pi.sub_apply, Submodule.coe_smul, Pi.smul_apply, map_sub,
    _root_.map_smul, j.alternatingFormEquiv_symm_kahlerTwoForm hj, hω]
  constructor <;> intro h <;> linear_combination (norm := module) h

include hJV hu in
/-- **The canonical `Spinᶜ` structure of a closed symplectic four-manifold counts `+1`.** Let
`(X, g, j)` be a closed Riemannian four-manifold with an orthogonal almost complex structure whose
Kähler form `ω` is closed, with its canonical `Spinᶜ` structure `s_ω` and Taubes's canonical
connection `A₀`. Orient `X` by `s_ω`; this is the orientation of `j`
(`TauCeti.OrthonormalFrameBundle.`
`isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure`). There is `r₀` such that for
every `r ≥ r₀` the signed count of the gauge classes of solutions of the Seiberg–Witten equations of
`s_ω` with perturbation the two-form `F_{A₀} - (r / 4) ω` is `1`. -/
theorem IsCanonicalConnection.exists_forall_ge_canonicalMonopoleCount_eq_one
    (hA : IsCanonicalConnection hj hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ u A') (hu₁ : ‖u‖ = 1)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
    (hω : (j.kahlerTwoForm hj).IsClosed) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀, SpinCStructure.canonicalMonopoleCount o hQ b ρ hρ h𝔰 hoX
      (isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure hj hJ₀ hF[n] e h₀ h₂ o b
        hJV he hoX)
      (hA.isConnectionForm.circleCurvature - (r / 4) • j.kahlerTwoForm hj) = 1 := by
  have hjo := isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure hj hJ₀ hF[n] e h₀
    h₂ o b hJV he hoX
  obtain ⟨_, ⟨P⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n))
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    (V := fun x : X ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      (𝔰).halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  obtain ⟨_, ⟨P'⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n))
    (F := (ℝ × SpinCStructure.TwoFormModel.selfDual o hQ b) ×
      o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x : X ↦ (𝔰).gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  obtain ⟨R, hR⟩ :=
    exists_forall_detLineSign_gaugeFixedLinearizationCanonicalOrientation_canonicalSpinor_eq_one
      hj hJ₀ e h₀ h₂ o hQ b ρ hρ hJV hu P P' hoX hjo hW (norm_ne_zero_iff.1 (by simp [hu₁]))
      hA.isConnectionForm
  obtain ⟨r₁, hr₁⟩ := hA.exists_forall_ge_exists_gauge_eq hj hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ hJV hu
    hu₁ hW he hω
  refine ⟨max 0 (max R r₁), fun r hr ↦ ?_⟩
  obtain ⟨hr₀, hrR, hr⟩ : 0 ≤ r ∧ R ≤ r ∧ r₁ ≤ r := by simpa using hr
  -- The canonical solution `(A₀, √r u₀)`.
  let c : (𝔰).MonopoleConfiguration o hQ b ρ hρ 𝓘(ℝ, CoordinateSpace n) :=
    ⟨⟨A', mem_connectionForms_iff.2 hA.isConnectionForm⟩, √r • u₀⟩
  have hψ (x : X) : c.spinor x = ((√r : ℝ) : ℂ) • canonicalSpinor
      (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ u x := by
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, coe_canonicalSpinorSection,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  have hc := (isSolution_iff_canonicalPerturbation hj hJ₀ e h₀ h₂ o hQ b ρ hρ hJV he
    hA.isConnectionForm r (c := c)).2 ⟨fun x ↦ by
      rw [hψ]
      exact selfDualPart_circleCurvature_eq_quadraticTwoForm_canonicalSpinor_add hj hJ₀ hF[n] e h₀
        h₂ o hQ b ρ hρ hJV hu hu₁ hA.isConnectionForm hW he hr₀ x, fun x ↦ by
      rw [funext hψ]
      exact hA.halfSpinorDiracOperator_smul_canonicalSpinor_eq_zero hj hJ₀ hF[n] e h₀ h₂ o hQ b ρ
        hρ hJV hu hu₁ hW he hω √r x⟩
  rw [SpinCStructure.canonicalMonopoleCount_eq_of_forall_exists_smul_eq h𝔰 hoX hjo hc
    fun c' hc' ↦ ?_]
  · rw [← c.detLineSign_gaugeFixedLinearizationCanonicalOrientation h𝔰 hoX hjo P P'
      (zero_add ((1 : ℕ) : ℝ))]
    rw [hR r hrR _, SignType.coe_one]
  · obtain ⟨h₁, h₂'⟩ := (isSolution_iff_canonicalPerturbation hj hJ₀ e h₀ h₂ o hQ b ρ hρ hJV he
      hA.isConnectionForm r).1 hc'
    obtain ⟨v, hv, hψ'⟩ := hr₁ r hr _ c'.connection.isConnectionForm c'.spinor
      c'.spinor.contMDiff h₂' h₁
    refine ⟨v, SpinCStructure.MonopoleConfiguration.ext (Subtype.ext ?_)
      (ContMDiffSection.ext fun x ↦ ?_)⟩
    · rw [SpinCStructure.MonopoleConfiguration.coe_connection_smul, hv]
    · rw [SpinCStructure.MonopoleConfiguration.spinor_smul_apply, hψ, hψ']

include hJV hu in
/-- **The charge conjugate of the canonical `Spinᶜ` structure of a closed symplectic four-manifold
counts `±1`.** Let `(X, g, j)` be a closed Riemannian four-manifold with an orthogonal almost
complex structure whose Kähler form `ω` is closed, oriented by its canonical `Spinᶜ` structure
`s_ω`, and let `A₀` be Taubes's canonical connection. There is `r₀` such that for every `r ≥ r₀` the
signed count of the gauge classes of solutions of the Seiberg–Witten equations of the charge
conjugate of `s_ω` with perturbation the two-form `-(F_{A₀} - (r / 4) ω)` is
`(-1) ^ ((b₀ - b₁ + b₂⁺) / 2)`. For connected `X` the exponent is `(1 - b₁ + b₂⁺) / 2`. The charge
conjugate of `s_ω` is `s_ω ⊗ K`, with `K` the canonical line
(`TauCeti.OrthonormalFrameBundle.chargeConjEquivTwistCanonicalBundle`). -/
theorem IsCanonicalConnection.exists_forall_ge_canonicalMonopoleCount_chargeConj_eq_negOnePow
    {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
    {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
    (hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v))
    (θ : W ≃ₗᵢ⋆[ℂ] W') (hθ : ∀ v w, θ (ρ (ι Q v) w) = ρ' (ι Q v) (θ w))
    (hA : IsCanonicalConnection hj hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ u A') (hu₁ : ‖u‖ = 1)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
    (hω : (j.kahlerTwoForm hj).IsClosed) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀, SpinCStructure.canonicalMonopoleCount o hQ b ρ' hρ'
      ((𝔰).contMDiff_fiberwiseMap_frameFiber_chargeConj h𝔰)
      (fun x ↦ ((𝔰).fiberOrientation_chargeConj _ x).trans (hoX x))
      (isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure hj hJ₀ hF[n] e h₀ h₂ o b
        hJV he hoX)
      (-(hA.isConnectionForm.circleCurvature - (r / 4) • j.kahlerTwoForm hj)) =
      ((finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 0) -
          finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) X 1) +
          finrank ℝ ((harmonicForms oX (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms oX).subtype) : ℤ) / 2).negOnePow := by
  obtain ⟨r₀, hr₀⟩ := hA.exists_forall_ge_canonicalMonopoleCount_eq_one hj hJ₀ e h₀ h₂ o hQ b ρ hρ
    hJV hu hu₁ hW he hoX hω
  refine ⟨r₀, fun r hr ↦ ?_⟩
  rw [SpinCStructure.canonicalMonopoleCount_chargeConj hρ hρ' θ hθ h𝔰 hoX, hr₀ r hr, mul_one]

end TauCeti.OrthonormalFrameBundle
