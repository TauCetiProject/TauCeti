/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.CoulombGauge
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.MonopoleMap.WittenBound
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth
import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Fredholm
import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem
import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Lp
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.SobolevPairing
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.SemilinearLimit
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.SemilinearSystem
import TauCeti.Topology.VectorBundle.DiscSphere

/-!
# The elliptic bootstrap and limits for the Seiberg–Witten equations

Let `X` be a closed oriented Riemannian four-manifold with a smooth `Spinᶜ` structure `s`, let `A'`
be a smooth reference connection on the determinant circle bundle, and write a connection as
`A = A' + i θ`. In Coulomb gauge `d*θ = 0` the Seiberg–Witten equations `F_A⁺ = q(ψ) + η`,
`D_A ψ = 0` are the first-order system

`(-2 d*θ, d⁺θ) = (0, q(ψ)) + (0, η - F_{A'}⁺)`, `D_{A'} ψ = -(i / 2) c(θ♯) ψ`,

whose linear parts are elliptic and whose nonlinear terms are quadratic and of order zero. This file
applies the uniform estimates for such systems
(`TauCeti.IsSectionElliptic.exists_forall_norm_ofContMDiffSection_le_of_semilinear_of_ker`): in a
family of smooth solutions in Coulomb gauge, whose perturbations `η` are bounded in `H^t` with
`t > 1`, both `θ` and `ψ` are bounded in `H^(t + 1)`, provided that the spinors are bounded
pointwise and the harmonic parts of the `θ` are bounded, that is, the `L²` pairings of the `θ` with
each harmonic one-form. The kernel of `θ ↦ (-2 d*θ, d⁺θ)` consists of the harmonic one-forms.

For the Levi-Civita connection, when the positive half-spinors have complex dimension two, the
pointwise bound on the spinors is not a hypothesis: Witten's
bound `|ψ|² ≤ max 0 (sup (2 √2 |η| - Scal))` provides it, since the perturbations are bounded
pointwise by the Sobolev embedding `H^t ⊂ C⁰` for `t > 2`. The hypothesis on `θ` cannot be omitted
when the first Betti number of `X` is positive. The equations and the gauge condition do not bound
the harmonic part of `θ`, and gauge transformations which are not homotopic to a constant translate
it by a lattice.

A sequence of solutions in Coulomb gauge that is bounded in `H^q` and whose perturbations converge
has a subsequence converging in `H^r`, for `2 < r < q`, to a smooth solution, by the corresponding
statement for semilinear systems
(`TauCeti.IsSectionElliptic.exists_subseq_tendsto_of_semilinear`).

## Main results

* `TauCeti.SpinCStructure.exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_eq_zero`: the
  bootstrap for a metric connection on the tangent bundle and spinors with values in a compact set.
* `SpinCStructure.exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_leviCivita_eq_zero`:
  the bootstrap for the Levi-Civita connection.
* `TauCeti.SpinCStructure.exists_subseq_tendsto_of_monopoleMap_eq_zero`: bounded sequences of
  solutions in Coulomb gauge subconverge to smooth solutions.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.3.
* E. Witten, *Monopoles and four-manifolds*, Math. Res. Lett. 1 (1994), 769–796, §3.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace TauCeti.SpinCStructure

open TwoFormModel Orientation.HalfSpinModel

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
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "Λ⁺" => selfDual o hQ b
local notation "Λ⁰" => fun x : X ↦ TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial X ℝ x

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceBootstrap :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

-- The Levi-Civita connection and the Riemannian volume are defined for a continuous metric, which
-- the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceBootstrap :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

/-! ### The equations in Coulomb gauge as a semilinear elliptic system -/

variable (s o hQ b ρ hρ) in
/-- The bilinear map `(ψ, φ) ↦ (0, q'(ψ, φ) / 2)`, for the polarization `q'` of `q`. -/
private def quadraticSection :=
  ContMDiffSection.inrBilin (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) Λ⁰ 2⁻¹
    (AssociatedBundle.bilinearSection ∞ I₀ s.P (quadraticTwoFormSelfDualPolarL o hQ b ρ hρ)
      quadraticTwoFormSelfDualPolarL_smul_smul)

omit [T2Space X] [CompactSpace X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n) (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC] in
private theorem quadraticSection_apply_self (x : X) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    quadraticSection o hQ b ρ hρ s x ψ ψ = (0, s.quadraticTwoFormSelfDual o hQ b ρ hρ ψ) := by
  rw [quadraticSection, ContMDiffSection.inrBilin_apply,
    bilinearSection_quadraticTwoFormSelfDualPolarL_apply, quadraticTwoFormSelfDualPolar_self,
    inv_smul_smul₀ two_ne_zero]

variable {om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
  (cov : CovariantDerivative 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  -- Elaborating `cov` last keeps the norm of the model from being chosen for the fibres.
  (hcov : CovariantDerivative.IsMetricCompatible (I := 𝓘(ℝ, CoordinateSpace n))
    (F := CoordinateSpace n) (V := fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)
    (by exact cov))
  (hA' : IsConnectionForm A')
  {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n) (selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

omit [T2Space X] [CompactSpace X] in
include hom in
/-- The curvature equation in Coulomb gauge: for the connection `A' + i θ`, the equations `d*θ = 0`
and `F⁺ = q(ψ) + η` hold exactly when `(-2 d*θ, d⁺θ) = (0, q(ψ)) + (0, η - F_{A'}⁺)`. -/
private theorem coulombSelfDualDerivSection_eq_iff (θ : SmoothForm I₀ X ℝ 1)
    (hA'' : IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ)))
    (ψ : Cₛ^∞⟮I₀; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (η : Cₛ^∞⟮I₀; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯) :
    (∀ x, coulombSelfDualDerivSection o hQ b om hs (SmoothBundleForm.toContMDiffSection θ) x =
      quadraticSection o hQ b ρ hρ s x (ψ x) (ψ x) +
        (ContMDiffSection.inrSection I₀ ∞ (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) Λ⁰ Λ⁺
          (s.selfDualTwoFormBundle o hQ b)).clmApply (η - s.selfDualCurvatureSection o hQ b hs hA')
          x) ↔
      SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) θ = 0 ∧
        ∀ x, s.selfDualCurvatureSection o hQ b hs hA'' x =
          s.quadraticTwoFormSelfDual o hQ b ρ hρ (ψ x) + η x := by
  have hθ : SmoothBundleForm.ofContMDiffSection (SmoothBundleForm.toContMDiffSection θ) = θ := by
    simp
  have hd : SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) θ = 0 ↔
      ∀ x, ((-2 : ℝ) • SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) θ).val x =
        0 := by
    rw [← smul_eq_zero_iff_right (show (-2 : ℝ) ≠ 0 by norm_num), Subtype.ext_iff, funext_iff]
    rfl
  rw [hd, ← forall_and]
  refine forall_congr' fun x ↦ ?_
  rw [selfDualCurvatureSection_add_mpullback_proj_mapCoeff s hs hA' θ hA'',
    ContMDiffSection.coe_add, Pi.add_apply, ← eq_sub_iff_add_eq',
    coulombSelfDualDerivSection_apply hs hom, hθ, quadraticSection_apply_self,
    ContMDiffSection.clmApply_apply, ContMDiffSection.inrSection_apply, Prod.ext_iff]
  simp [add_sub_assoc]

include hcov in
/-- The Dirac equation of the translated connection: `D_{A' + iθ} ψ = 0` exactly when
`D_{A'} ψ = -(i / 2) c(θ♯) ψ`. -/
private theorem halfSpinorDiracSection_eq_iff {ε : ℂ} (hε : ε = -1) (θ : SmoothForm I₀ X ℝ 1)
    (hA'' : IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ)))
    (ψ : Cₛ^∞⟮I₀; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯) (x : X) :
    s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' ψ x =
      (-s.halfCliffordOneFormSection o hQ b ρ hρ hs hε) x
        (SmoothBundleForm.toContMDiffSection θ x) (ψ x) ↔
    s.halfSpinorDiracOperator o hQ b ρ hρ hs
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ)) cov hε hcov ψ x = 0 := by
  rw [← halfSpinorDiracSection_apply s hs cov hε hcov hA'',
    s.halfSpinorDiracSection_add_mpullback_proj_mapCoeff_apply hs cov hε hcov hA' θ hA'' ψ x,
    add_eq_zero_iff_eq_neg, SmoothBundleForm.toContMDiffSection_apply, ContMDiffSection.coe_neg,
    Pi.neg_apply, neg_apply, neg_apply]

/-! ### The harmonic part of the connection form -/

variable [MeasurableSpace X] [BorelSpace X]

omit [ContinuousFiberNorm (CoordinateSpace n) (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- The `L²` pairings with a basis of the harmonic one-forms, as a continuous linear map on `H^1`.
It is injective on the harmonic one-forms. -/
private theorem exists_harmonicPairing (om : Manifold.Orientation I₀ X (Fin (2 + 2))) :
    ∃ (d : ℕ) (α : Fin d → harmonicForms om (show 0 + 1 + 3 = 2 + 2 from rfl))
      (T : P₁.sobolevSpace 1 →L[ℝ] (Fin d → ℝ)),
      (∀ (θ : SmoothForm I₀ X ℝ 1) i,
        T (P₁.ofContMDiffSection 1 (SmoothBundleForm.toContMDiffSection θ)) i =
          ∫ x, alternatingFormInner (TangentSpace I₀ x) 1 (θ.val x) ((α i).val.val x)
            ∂riemannianVolume I₀ X) ∧
      ∀ w : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
          fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x⟯,
        SmoothBundleForm.ofContMDiffSection w ∈
            harmonicForms om (show 0 + 1 + 3 = 2 + 2 from rfl) →
          T (P₁.ofContMDiffSection 1 w) = 0 → w = 0 := by
  have := finiteDimensional_harmonicForms om (show 0 + 1 + 3 = 2 + 2 from rfl)
  let β := Module.finBasis ℝ (harmonicForms om (show 0 + 1 + 3 = 2 + 2 from rfl))
  let B := P₁.sobolevMetricPairing P₁ (SeibergWitten.oneFormGramMetric n X)
    (show (0 : ℝ) ≤ 1 + 1 by norm_num)
  let T : P₁.sobolevSpace 1 →L[ℝ] (Fin (finrank ℝ
      (harmonicForms om (show 0 + 1 + 3 = 2 + 2 from rfl))) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      B.flip (P₁.ofContMDiffSection 1 (SmoothBundleForm.toContMDiffSection (β i).val))
  refine ⟨_, β, T, fun θ i ↦ ?_, fun w hw hT ↦ ?_⟩
  · simp [T, B]
  -- `w` pairs to zero with the basis, hence with all harmonic forms, and so with itself.
  · let ℓ : harmonicForms om (show 0 + 1 + 3 = 2 + 2 from rfl) →ₗ[ℝ] ℝ :=
      (B (P₁.ofContMDiffSection 1 w)).toLinearMap ∘ₗ P₁.ofContMDiffSection 1 ∘ₗ
        (SmoothBundleForm.toContMDiffSectionEquiv I₀ ℝ (Trivial X ℝ) 1).toLinearMap ∘ₗ
          Submodule.subtype _
    have hℓ' (α) : ℓ α = B (P₁.ofContMDiffSection 1 w)
        (P₁.ofContMDiffSection 1 (SmoothBundleForm.toContMDiffSection α.val)) := by
      simp only [ℓ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]
      rw [SmoothBundleForm.toContMDiffSectionEquiv_apply]
      rfl
    have hℓ : ℓ = 0 := β.ext fun i ↦ (hℓ' _).trans (congrFun hT i)
    refine P₁.ofContMDiffSection_injective 1 (((P₁.sobolevMetricPairing_self_eq_zero_iff
      (SeibergWitten.oneFormGramMetric n X) (show (0 : ℝ) ≤ 1 + 1 by norm_num)).1 ?_).trans
        (map_zero _).symm)
    have hww := hℓ' ⟨_, hw⟩
    rw [SmoothBundleForm.toContMDiffSection_ofContMDiffSection, hℓ, LinearMap.zero_apply] at hww
    exact hww.symm

include hom hA' in
/-- **The elliptic bootstrap for the Seiberg–Witten equations.** Let `(A' + i θ j, ψ j)` be smooth
solutions of `F_A⁺ = q(ψ) + η j`, `D_A ψ = 0` on a closed oriented Riemannian four-manifold, for a
metric connection on the tangent bundle, in Coulomb gauge `d* (θ j) = 0`. Suppose that the values of
all `ψ j` lie in one compact subset of the total space of the spinor bundle, that the `L²` pairings
of the `θ j` with each harmonic one-form are bounded, and that the `η j` are bounded in `H^t` with
`t > 1`. Then the `θ j` and the `ψ j` are bounded in `H^(t + 1)`. -/
theorem exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_eq_zero {ε : ℂ} (hε : ε = -1)
    {J : Type*} {θ : J → SmoothForm I₀ X ℝ 1}
    (hA'' : ∀ j, IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra (θ j))))
    {ψ : J → Cₛ^∞⟮I₀; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯}
    {η : J → Cₛ^∞⟮I₀; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯}
    (hsol : ∀ j, s.monopoleMap o hQ b ρ hρ hs cov hε hcov (hA'' j) (ψ j) (η j) = 0)
    (hθ : ∀ j, SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) (θ j) = 0)
    (hθh : ∀ α ∈ harmonicForms om (show 0 + 1 + 3 = 2 + 2 from rfl), ∃ C, ∀ j,
      |∫ x, alternatingFormInner (TangentSpace I₀ x) 1 ((θ j).val x) (α.val x)
        ∂riemannianVolume I₀ X| ≤ C)
    {K : Set (TotalSpace S⁺ (s.halfSpinorBundle o hQ b ρ hρ 1))} (hK : IsCompact K)
    (hψ : ∀ j x, TotalSpace.mk' S⁺ x (ψ j x) ∈ K)
    {t : ℝ} (ht : 1 < t) (hη : ∃ C, ∀ j, ‖P₃.ofContMDiffSection t (η j)‖ ≤ C) :
    ∃ C, ∀ j,
      ‖P₁.ofContMDiffSection (t + 1) (SmoothBundleForm.toContMDiffSection (θ j))‖ ≤ C ∧
        ‖P₂.ofContMDiffSection (t + 1) (ψ j)‖ ≤ C := by
  have hn : (n : ℝ) = 4 := by
    have h : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n) := Fact.out
    have : 4 = n := by simpa using h
    exact_mod_cast this.symm
  obtain ⟨_, ⟨B₁⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × Λ⁺) →L[ℝ] ℝ)
    (V := fun x ↦ (Λ⁰ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ] DensityBundle I₀ X x)
  have hsol' := fun j ↦ (monopoleMap_eq_zero_iff s hs cov hε hcov (hA'' j) (ψ j) (η j)).1 (hsol j)
  -- The inhomogeneous terms `(0, η - F⁺)` are bounded in `H^t`.
  let q := ContMDiffSection.inrSection I₀ ∞ (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) Λ⁰ Λ⁺
    (s.selfDualTwoFormBundle o hQ b)
  let F := s.selfDualCurvatureSection o hQ b hs hA'
  have hf : ∃ C, ∀ j, ‖B₁.ofContMDiffSection t (q.clmApply (η j - F))‖ ≤ C := by
    obtain ⟨C, hC⟩ := hη
    let T := P₃.sobolevMapCLM B₁ q.contMDiff t
    refine ⟨‖T‖ * (C + ‖P₃.ofContMDiffSection t F‖), fun j ↦ ?_⟩
    have hT := P₃.sobolevMapCLM_ofContMDiffSection B₁ q.contMDiff (s := t) (η j - F)
    refine hT ▸ T.le_opNorm_of_le ?_
    rw [map_sub]
    exact (norm_sub_le _ _).trans (by gcongr; exact hC j)
  -- The harmonic parts of the `θ j` are bounded.
  obtain ⟨d, α, T, hTα, hT⟩ := exists_harmonicPairing P₁ om
  choose C hC using fun i ↦ hθh (α i).val (α i).property
  have hu : ∃ C, ∀ j,
      ‖T (P₁.ofContMDiffSection 1 (SmoothBundleForm.toContMDiffSection (θ j)))‖ ≤ C := by
    refine ⟨∑ i, |C i|, fun j ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_⟩
    rw [hTα, Real.norm_eq_abs]
    exact ((hC i j).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  exact (isSectionElliptic_coulombSelfDualDerivSection hs hom
    ).exists_forall_norm_ofContMDiffSection_le_of_semilinear_of_ker P₁ P₂ B₁
      (quadraticSection o hQ b ρ hρ s) (-s.halfCliffordOneFormSection o hQ b ρ hρ hs hε)
      (s.isSectionElliptic_halfSpinorDiracSection hs cov hε hcov hA')
      (by linarith) (by linarith)
      (fun j ↦ (coulombSelfDualDerivSection_eq_iff hs hom hA' (θ j) (hA'' j) (ψ j) (η j)).2
        ⟨hθ j, (hsol' j).1⟩)
      (fun j x ↦ (halfSpinorDiracSection_eq_iff hs cov hcov hA' hε (θ j) (hA'' j) (ψ j) x).2
        ((hsol' j).2 x))
      hK hψ T (fun w hw ↦ hT w ((coulombSelfDualDerivSection_eq_zero_iff hs hom).1 hw)) hu hf

omit [MeasurableSpace X] [BorelSpace X] in
include hom in
/-- The equations in Coulomb gauge pass to limits: bounded solutions of the semilinear system with
converging inhomogeneous terms subconverge to a smooth solution. -/
private theorem exists_subseq_tendsto_of_coulombSelfDualDerivSection_eq {ε : ℂ} (hε : ε = -1)
    {κ : Type*} [Fintype κ]
    (B₁ : SquareChartPartition κ I₀ (((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × Λ⁺) →L[ℝ] ℝ)
      fun x ↦ (Λ⁰ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ] DensityBundle I₀ X x)
    {u : ℕ → Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ,
      fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x⟯}
    {ψ : ℕ → Cₛ^∞⟮I₀; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯}
    {f : ℕ → Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × Λ⁺,
      Λ⁰ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯}
    (h₁ : ∀ j x, coulombSelfDualDerivSection o hQ b om hs (u j) x =
      quadraticSection o hQ b ρ hρ s x (ψ j x) (ψ j x) + f j x)
    (h₂ : ∀ j x, s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' (ψ j) x =
      (-s.halfCliffordOneFormSection o hQ b ρ hρ hs hε) x (u j x) (ψ j x))
    {r q : ℝ} (hr : 2 < r) (hrq : r < q)
    (hu : ∃ C, ∀ j, ‖P₁.ofContMDiffSection q (u j)‖ ≤ C)
    (hψ : ∃ C, ∀ j, ‖P₂.ofContMDiffSection q (ψ j)‖ ≤ C)
    {f₀ : Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × Λ⁺,
      Λ⁰ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯}
    (hf : Tendsto (fun j ↦ B₁.ofContMDiffSection (r - 1) (f j)) atTop
      (𝓝 (B₁.ofContMDiffSection (r - 1) f₀))) :
    ∃ (θ₀ : SmoothForm I₀ X ℝ 1) (ψ₀ : Cₛ^∞⟮I₀; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
      (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ x, coulombSelfDualDerivSection o hQ b om hs (SmoothBundleForm.toContMDiffSection θ₀) x =
        quadraticSection o hQ b ρ hρ s x (ψ₀ x) (ψ₀ x) + f₀ x) ∧
      (∀ x, s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' ψ₀ x =
        (-s.halfCliffordOneFormSection o hQ b ρ hρ hs hε) x
          (SmoothBundleForm.toContMDiffSection θ₀ x) (ψ₀ x)) ∧
      Tendsto (fun j ↦ P₁.ofContMDiffSection r (u (φ j))) atTop
        (𝓝 (P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ₀))) ∧
      Tendsto (fun j ↦ P₂.ofContMDiffSection r (ψ (φ j))) atTop
        (𝓝 (P₂.ofContMDiffSection r ψ₀)) := by
  have hn : (n : ℝ) < 2 * r := by
    have h : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n) := Fact.out
    have : 4 = n := by simpa using h
    rw [← this]
    push_cast
    linarith
  obtain ⟨_, ⟨B₂⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ hρ ε →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ ε x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨u₀, ψ₀, φ, hφ, h⟩ :=
    (isSectionElliptic_coulombSelfDualDerivSection hs hom).exists_subseq_tendsto_of_semilinear
      P₁ P₂ B₁ B₂ (quadraticSection o hQ b ρ hρ s)
      (-s.halfCliffordOneFormSection o hQ b ρ hρ hs hε)
      (s.isSectionElliptic_halfSpinorDiracSection hs cov hε hcov hA') hn hrq h₁ h₂ hu hψ hf
  refine ⟨SmoothBundleForm.ofContMDiffSection u₀, ψ₀, φ, hφ, ?_⟩
  rwa [SmoothBundleForm.toContMDiffSection_ofContMDiffSection]

omit [MeasurableSpace X] [BorelSpace X] in
include hom hA' in
/-- **Limits of solutions of the Seiberg–Witten equations in Coulomb gauge.** Let
`(A' + i θ j, ψ j)` be smooth solutions of `F_A⁺ = q(ψ) + η j`, `D_A ψ = 0` on a closed oriented
Riemannian four-manifold, for a metric connection on the tangent bundle, in Coulomb gauge
`d* (θ j) = 0`. Suppose that the `θ j` and the `ψ j` are bounded in `H^q`, that `2 < r < q`, and
that `η j → η₀` in `H^(r - 1)`, with `η₀` smooth. Then a subsequence of `(θ j, ψ j)` converges in
`H^r` to a smooth `(θ₀, ψ₀)` for which `(A' + i θ₀, ψ₀)` solves the equations with perturbation
`η₀`, in Coulomb gauge. -/
theorem exists_subseq_tendsto_of_monopoleMap_eq_zero {ε : ℂ} (hε : ε = -1)
    {θ : ℕ → SmoothForm I₀ X ℝ 1}
    (hA'' : ∀ j, IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra (θ j))))
    {ψ : ℕ → Cₛ^∞⟮I₀; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯}
    {η : ℕ → Cₛ^∞⟮I₀; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯}
    (hsol : ∀ j, s.monopoleMap o hQ b ρ hρ hs cov hε hcov (hA'' j) (ψ j) (η j) = 0)
    (hθ : ∀ j, SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) (θ j) = 0)
    {r q : ℝ} (hr : 2 < r) (hrq : r < q)
    (hθq : ∃ C, ∀ j, ‖P₁.ofContMDiffSection q (SmoothBundleForm.toContMDiffSection (θ j))‖ ≤ C)
    (hψq : ∃ C, ∀ j, ‖P₂.ofContMDiffSection q (ψ j)‖ ≤ C)
    {η₀ : Cₛ^∞⟮I₀; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯}
    (hη : Tendsto (fun j ↦ P₃.ofContMDiffSection (r - 1) (η j)) atTop
      (𝓝 (P₃.ofContMDiffSection (r - 1) η₀))) :
    ∃ (θ₀ : SmoothForm I₀ X ℝ 1) (ψ₀ : Cₛ^∞⟮I₀; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
      (φ : ℕ → ℕ), StrictMono φ ∧
      SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) θ₀ = 0 ∧
      s.monopoleMap o hQ b ρ hρ hs cov hε hcov (hA'.add_mpullback_proj
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ₀)) ψ₀ η₀ = 0 ∧
      Tendsto (fun j ↦ P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection (θ (φ j))))
        atTop (𝓝 (P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ₀))) ∧
      Tendsto (fun j ↦ P₂.ofContMDiffSection r (ψ (φ j))) atTop
        (𝓝 (P₂.ofContMDiffSection r ψ₀)) := by
  obtain ⟨_, ⟨B₁⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := ((CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) × Λ⁺) →L[ℝ] ℝ)
    (V := fun x ↦ (Λ⁰ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ] DensityBundle I₀ X x)
  have hsol' := fun j ↦ (monopoleMap_eq_zero_iff s hs cov hε hcov (hA'' j) (ψ j) (η j)).1 (hsol j)
  -- The inhomogeneous terms `(0, η - F⁺)` converge in `H^(r - 1)`.
  let i := ContMDiffSection.inrSection I₀ ∞ (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) Λ⁰ Λ⁺
    (s.selfDualTwoFormBundle o hQ b)
  let F := s.selfDualCurvatureSection o hQ b hs hA'
  have hT (β : Cₛ^∞⟮I₀; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯) :
      P₃.sobolevMapCLM B₁ i.contMDiff (r - 1)
        (P₃.ofContMDiffSection (r - 1) β - P₃.ofContMDiffSection (r - 1) F) =
      B₁.ofContMDiffSection (r - 1) (i.clmApply (β - F)) := by
    rw [← map_sub]
    exact P₃.sobolevMapCLM_ofContMDiffSection B₁ i.contMDiff (s := r - 1) (β - F)
  have hf : Tendsto (fun j ↦ B₁.ofContMDiffSection (r - 1) (i.clmApply (η j - F))) atTop
      (𝓝 (B₁.ofContMDiffSection (r - 1) (i.clmApply (η₀ - F)))) := by
    simp only [← hT]
    exact ((P₃.sobolevMapCLM B₁ i.contMDiff (r - 1)).continuous.tendsto _).comp
      (hη.sub_const _)
  obtain ⟨θ₀, ψ₀, φ, hφ, h₁, h₂, h⟩ :=
    exists_subseq_tendsto_of_coulombSelfDualDerivSection_eq hs hom cov hcov hA' P₁ P₂ hε B₁
      (fun j ↦ (coulombSelfDualDerivSection_eq_iff hs hom hA' (θ j) (hA'' j) (ψ j) (η j)).2
        ⟨hθ j, (hsol' j).1⟩)
      (fun j x ↦ (halfSpinorDiracSection_eq_iff hs cov hcov hA' hε (θ j) (hA'' j) (ψ j) x).2
        ((hsol' j).2 x))
      hr hrq hθq hψq hf
  have hA₀ := hA'.add_mpullback_proj (SmoothForm.mapCoeff realToCircleLieAlgebra θ₀)
  obtain ⟨hθ₀, hF₀⟩ := (coulombSelfDualDerivSection_eq_iff hs hom hA' θ₀ hA₀ ψ₀ η₀).1 h₁
  exact ⟨θ₀, ψ₀, φ, hφ, hθ₀, (monopoleMap_eq_zero_iff s hs cov hε hcov hA₀ ψ₀ η₀).2
    ⟨hF₀, fun x ↦ (halfSpinorDiracSection_eq_iff hs cov hcov hA' hε θ₀ hA₀ ψ₀ x).1 (h₂ x)⟩, h⟩

/-! ### Solutions for the Levi-Civita connection -/

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n) (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC] in
/-- Self-dual two-forms in a compact subset of `Λ⁺_s` have bounded norms in `Λ²_s`. -/
private theorem exists_norm_selfDualTwoFormBundleInclusion_le
    {K : Set (TotalSpace Λ⁺ (s.selfDualTwoFormBundle o hQ b))} (hK : IsCompact K) :
    ∃ C, ∀ x (α : s.selfDualTwoFormBundle o hQ b x), TotalSpace.mk' Λ⁺ x α ∈ K →
      ‖s.selfDualTwoFormBundleInclusion o hQ b α‖ ≤ C := by
  have hc : Continuous fun z : TotalSpace Λ⁺ (s.selfDualTwoFormBundle o hQ b) ↦
      TotalSpace.mk' (TwoFormModel hQ b) (E := s.twoFormBundle hQ b) z.proj
        (s.selfDualTwoFormBundleInclusion o hQ b z.snd) :=
    ((contMDiff_hom_bundle_iff (IB := I₀) (n := ∞) _).1
      (AssociatedBundle.contMDiff_continuousLinearMap (selfDual o hQ b).subtypeL
        fun _ _ ↦ rfl)).continuous.congr fun z ↦ by
          rw [selfDualTwoFormBundleInclusion_eq_continuousLinearMap]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((ContinuousFiberNorm.continuous_norm (F := TwoFormModel hQ b)
      (E := s.twoFormBundle hQ b)).comp hc).continuousOn
  exact ⟨C, fun x α hα ↦ (le_abs_self _).trans (hC _ hα)⟩

include hom hA' in
/-- **The elliptic bootstrap for the Seiberg–Witten equations of the Levi-Civita connection.** Let
`(A' + i θ j, ψ j)` be smooth solutions of `F_A⁺ = q(ψ) + η j`, `D_A ψ = 0` on a closed oriented
Riemannian four-manifold, in Coulomb gauge `d* (θ j) = 0`, when the positive half-spinors have
complex dimension two. If the `L²` pairings of the `θ j` with each harmonic one-form are bounded and
the `η j` are bounded in `H^t` with `t > 2`, then the `θ j` and the `ψ j` are bounded in
`H^(t + 1)`. No bound on the spinors is assumed, since they satisfy Witten's bound. -/
theorem exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_leviCivita_eq_zero
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    {J : Type*} {θ : J → SmoothForm I₀ X ℝ 1}
    (hA'' : ∀ j, IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra (θ j))))
    {ψ : J → Cₛ^∞⟮I₀; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯}
    {η : J → Cₛ^∞⟮I₀; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯}
    (hsol : ∀ j, s.monopoleMap o hQ b ρ hρ hs (leviCivitaConnection I₀ X) rfl
      (isMetricCompatible_leviCivitaConnection I₀) (hA'' j) (ψ j) (η j) = 0)
    (hθ : ∀ j, SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) (θ j) = 0)
    (hθh : ∀ α ∈ harmonicForms om (show 0 + 1 + 3 = 2 + 2 from rfl), ∃ C, ∀ j,
      |∫ x, alternatingFormInner (TangentSpace I₀ x) 1 ((θ j).val x) (α.val x)
        ∂riemannianVolume I₀ X| ≤ C)
    {t : ℝ} (ht : 2 < t) (hη : ∃ C, ∀ j, ‖P₃.ofContMDiffSection t (η j)‖ ≤ C) :
    ∃ C, ∀ j,
      ‖P₁.ofContMDiffSection (t + 1) (SmoothBundleForm.toContMDiffSection (θ j))‖ ≤ C ∧
        ‖P₂.ofContMDiffSection (t + 1) (ψ j)‖ ≤ C := by
  -- The perturbations take values in a compact set, by the Sobolev embedding.
  obtain ⟨K₃, hK₃, hK₃η⟩ : ∃ K : Set (TotalSpace Λ⁺ (s.selfDualTwoFormBundle o hQ b)),
      IsCompact K ∧ ∀ j x, TotalSpace.mk' Λ⁺ x (η j x) ∈ K := by
    obtain ⟨C, hC⟩ := hη
    have h : finrank ℝ (CoordinateSpace n) = 4 :=
      (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = _).symm.trans finrank_euclideanSpace_fin
    obtain ⟨K, hK, hKη⟩ := P₃.exists_isCompact_forall_mem_of_norm_ofContMDiffSection_le (s := t)
      (by rw [h]; push_cast; linarith) C
    exact ⟨K, hK, fun j ↦ hKη (η j) (hC j)⟩
  obtain ⟨Cη, hCη⟩ := exists_norm_selfDualTwoFormBundleInclusion_le hK₃
  obtain ⟨S, -, hS⟩ := (leviCivitaConnection I₀ X).exists_nonneg_forall_neg_le_scalarCurvature
  -- Witten's bound puts the spinors in a disc bundle.
  have hψ (j) (x : X) : ‖ψ j x‖ ≤ √(max 0 (2 * √2 * Cη + S)) :=
    Real.le_sqrt_of_sq_le <| s.norm_sq_le_max_of_monopoleMap_eq_zero hs h₂ (hA'' j) (hsol j)
      (fun y ↦ by
        have := mul_le_mul_of_nonneg_left (hCη y (η j y) (hK₃η j y))
          (by positivity : 0 ≤ 2 * √2)
        linarith [hS y]) x
  let : InnerProductSpace ℝ S⁺ := InnerProductSpace.complexToReal
  have : IsContinuousRiemannianBundle S⁺ (s.halfSpinorBundle o hQ b ρ hρ 1) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)
  exact exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_eq_zero hs hom _
    (isMetricCompatible_leviCivitaConnection I₀) hA' P₁ P₂ P₃ rfl hA'' hsol hθ hθh
    (isCompact_setOf_norm_le_bundle (F := S⁺) (V := s.halfSpinorBundle o hQ b ρ hρ 1)
      (continuous_const (y := √(max 0 (2 * √2 * Cη + S))))) hψ (by linarith) hη

end TauCeti.SpinCStructure
