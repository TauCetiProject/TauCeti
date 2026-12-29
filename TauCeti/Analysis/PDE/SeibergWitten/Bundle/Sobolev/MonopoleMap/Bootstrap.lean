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
import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Embedding.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Lp
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.SemilinearSystem
import TauCeti.Topology.VectorBundle.DiscSphere

/-!
# The elliptic bootstrap for the Seiberg–Witten equations

Let `X` be a closed oriented Riemannian four-manifold with a smooth `Spinᶜ` structure `s`, let `A'`
be a smooth reference connection on the determinant circle bundle, and write a connection as
`A = A' + i θ`. In Coulomb gauge `d*θ = 0` the Seiberg–Witten equations `F_A⁺ = q(ψ) + η`,
`D_A ψ = 0` are the first-order system

`(-2 d*θ, d⁺θ) = (0, q(ψ)) + (0, η - F_{A'}⁺)`, `D_{A'} ψ = -(i / 2) c(θ♯) ψ`,

whose linear parts are elliptic and whose nonlinear terms are quadratic and of order zero. This file
applies the uniform estimates for such systems
(`TauCeti.IsSectionElliptic.exists_forall_norm_ofContMDiffSection_le_of_semilinear`): in a family of
smooth solutions in Coulomb gauge, whose perturbations `η` are bounded in `H^t` with `t > 1`, both
`θ` and `ψ` are bounded in `H^(t + 1)`, provided that the spinors are bounded pointwise and the `θ`
are bounded in `H^r` for some real `r`, which may be negative.

For the Levi-Civita connection, when the positive half-spinors have complex dimension two, the
pointwise bound on the spinors is not a hypothesis: Witten's
bound `|ψ|² ≤ max 0 (sup (2 √2 |η| - Scal))` provides it, since the perturbations are bounded
pointwise by the Sobolev embedding `H^t ⊂ C⁰` for `t > 2`. The hypothesis on `θ` cannot be omitted
when the first Betti number of `X` is positive. The equations and the gauge condition do not bound
the harmonic part of `θ`, and gauge transformations which are not homotopic to a constant translate
it by a lattice.

## Main results

* `TauCeti.SpinCStructure.exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_eq_zero`: the
  bootstrap for a metric connection on the tangent bundle and spinors with values in a compact set.
* `TauCeti.SpinCStructure.`
  `exists_isCompact_forall_mem_of_norm_ofContMDiffSection_selfDualTwoFormBundle_le`:
  self-dual two-forms which are bounded in `H^t`, `t > 2`, take values in a compact set.
* `SpinCStructure.exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_leviCivita_eq_zero`:
  the bootstrap for the Levi-Civita connection.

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
open scoped Manifold ContDiff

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
/-- The curvature equation in Coulomb gauge: if `d*θ = 0` and `F⁺ = q(ψ) + η` for the connection
`A' + i θ`, then `(-2 d*θ, d⁺θ) = (0, q(ψ)) + (0, η - F_{A'}⁺)`. -/
private theorem coulombSelfDualDerivSection_eq (θ : SmoothForm I₀ X ℝ 1)
    (hθ : SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) θ = 0)
    (hA'' : IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ)))
    (ψ : Cₛ^∞⟮I₀; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (η : Cₛ^∞⟮I₀; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯)
    (h : ∀ x, s.selfDualCurvatureSection o hQ b hs hA'' x =
      s.quadraticTwoFormSelfDual o hQ b ρ hρ (ψ x) + η x) (x : X) :
    coulombSelfDualDerivSection o hQ b om hs (SmoothBundleForm.toContMDiffSection θ) x =
      quadraticSection o hQ b ρ hρ s x (ψ x) (ψ x) +
        (ContMDiffSection.inrSection I₀ ∞ (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ) Λ⁰ Λ⁺
          (s.selfDualTwoFormBundle o hQ b)).clmApply (η - s.selfDualCurvatureSection o hQ b hs hA')
          x := by
  have hx := h x
  rw [selfDualCurvatureSection_add_mpullback_proj_mapCoeff s hs hA' θ hA'',
    ContMDiffSection.coe_add, Pi.add_apply, ← eq_sub_iff_add_eq'] at hx
  have hθ' : SmoothBundleForm.ofContMDiffSection (SmoothBundleForm.toContMDiffSection θ) = θ := by
    simp
  rw [coulombSelfDualDerivSection_apply hs hom, hx, hθ', hθ, quadraticSection_apply_self,
    ContMDiffSection.clmApply_apply, ContMDiffSection.inrSection_apply]
  simp [add_sub_assoc]

include hcov in
/-- The Dirac equation of the translated connection: if `D_{A' + iθ} ψ = 0`, then
`D_{A'} ψ = -(i / 2) c(θ♯) ψ`. -/
private theorem halfSpinorDiracSection_eq {ε : ℂ} (hε : ε = -1) (θ : SmoothForm I₀ X ℝ 1)
    (hA'' : IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ)))
    (ψ : Cₛ^∞⟮I₀; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (h : ∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ)) cov hε hcov ψ x = 0) (x : X) :
    s.halfSpinorDiracSection o hQ b ρ hρ hs cov hε hcov hA' ψ x =
      (-s.halfCliffordOneFormSection o hQ b ρ hρ hs hε) x
        (SmoothBundleForm.toContMDiffSection θ x) (ψ x) := by
  have hx :=
    s.halfSpinorDiracSection_add_mpullback_proj_mapCoeff_apply hs cov hε hcov hA' θ hA'' ψ x
  rw [halfSpinorDiracSection_apply, h, eq_comm, add_eq_zero_iff_eq_neg] at hx
  rw [hx, SmoothBundleForm.toContMDiffSection_apply, ContMDiffSection.coe_neg, Pi.neg_apply,
    neg_apply, neg_apply]

include hom hA' in
/-- **The elliptic bootstrap for the Seiberg–Witten equations.** Let `(A' + i θ j, ψ j)` be smooth
solutions of `F_A⁺ = q(ψ) + η j`, `D_A ψ = 0` on a closed oriented Riemannian four-manifold, for a
metric connection on the tangent bundle, in Coulomb gauge `d* (θ j) = 0`. Suppose that the values of
all `ψ j` lie in one compact subset of the total space of the spinor bundle, that the `θ j` are
bounded in `H^r` for some real `r`, and that the `η j` are bounded in `H^t` with `t > 1`. Then the
`θ j` and the `ψ j` are bounded in `H^(t + 1)`. -/
theorem exists_forall_norm_ofContMDiffSection_le_of_monopoleMap_eq_zero {ε : ℂ} (hε : ε = -1)
    {J : Type*} {θ : J → SmoothForm I₀ X ℝ 1}
    (hA'' : ∀ j, IsConnectionForm
      (A' + SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra (θ j))))
    {ψ : J → Cₛ^∞⟮I₀; S⁺, s.halfSpinorBundle o hQ b ρ hρ 1⟯}
    {η : J → Cₛ^∞⟮I₀; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯}
    (hsol : ∀ j, s.monopoleMap o hQ b ρ hρ hs cov hε hcov (hA'' j) (ψ j) (η j) = 0)
    (hθ : ∀ j, SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) (θ j) = 0)
    {r : ℝ}
    (hθr : ∃ C, ∀ j, ‖P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection (θ j))‖ ≤ C)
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
  exact (isSectionElliptic_coulombSelfDualDerivSection hs hom
    ).exists_forall_norm_ofContMDiffSection_le_of_semilinear P₁ P₂ B₁
      (quadraticSection o hQ b ρ hρ s) (-s.halfCliffordOneFormSection o hQ b ρ hρ hs hε)
      (s.isSectionElliptic_halfSpinorDiracSection hs cov hε hcov hA')
      (by linarith) (by linarith)
      (fun j ↦ coulombSelfDualDerivSection_eq hs hom hA' (θ j) (hθ j) (hA'' j) (ψ j) (η j)
        (hsol' j).1)
      (fun j ↦ halfSpinorDiracSection_eq hs cov hcov hA' hε (θ j) (hA'' j) (ψ j)
        (hsol' j).2)
      hK hψ hθr hf

/-! ### Solutions for the Levi-Civita connection -/

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceBootstrap :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

omit [T2Space X] [CompactSpace X]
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

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] in
/-- **`H^t`-bounded self-dual two-forms take values in a compact set**, for `t > 2`, by the Sobolev
embedding `H^t ⊂ C⁰` in dimension four: for a family `η j` of smooth self-dual two-forms bounded in
`H^t`, there is a compact subset of the total space of `Λ⁺` which contains all values `η j x`. -/
theorem exists_isCompact_forall_mem_of_norm_ofContMDiffSection_selfDualTwoFormBundle_le
    {J : Type*}
    {η : J → Cₛ^∞⟮I₀; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯} {t : ℝ} (ht : 2 < t)
    (hη : ∃ C, ∀ j, ‖P₃.ofContMDiffSection t (η j)‖ ≤ C) :
    ∃ K : Set (TotalSpace Λ⁺ (s.selfDualTwoFormBundle o hQ b)),
      IsCompact K ∧ ∀ j x, TotalSpace.mk' Λ⁺ x (η j x) ∈ K := by
  obtain ⟨C, hC⟩ := hη
  have h : finrank ℝ (CoordinateSpace n) = 4 :=
    (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = _).symm.trans finrank_euclideanSpace_fin
  obtain ⟨K, hK, hKη⟩ := P₃.exists_isCompact_forall_mem_of_norm_ofContMDiffSection_le (s := t)
    (by rw [h]; push_cast; linarith) C
  exact ⟨K, hK, fun j ↦ hKη (η j) (hC j)⟩

include hom hA' in
/-- **The elliptic bootstrap for the Seiberg–Witten equations of the Levi-Civita connection.** Let
`(A' + i θ j, ψ j)` be smooth solutions of `F_A⁺ = q(ψ) + η j`, `D_A ψ = 0` on a closed oriented
Riemannian four-manifold, in Coulomb gauge `d* (θ j) = 0`, when the positive half-spinors have
complex dimension two. If the `θ j` are bounded in `H^r` for some real `r` and the `η j` are bounded
in `H^t` with `t > 2`, then the `θ j` and the `ψ j` are bounded in `H^(t + 1)`. No bound on the
spinors is assumed, since they satisfy Witten's bound. -/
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
    {r : ℝ}
    (hθr : ∃ C, ∀ j, ‖P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection (θ j))‖ ≤ C)
    {t : ℝ} (ht : 2 < t) (hη : ∃ C, ∀ j, ‖P₃.ofContMDiffSection t (η j)‖ ≤ C) :
    ∃ C, ∀ j,
      ‖P₁.ofContMDiffSection (t + 1) (SmoothBundleForm.toContMDiffSection (θ j))‖ ≤ C ∧
        ‖P₂.ofContMDiffSection (t + 1) (ψ j)‖ ≤ C := by
  obtain ⟨K₃, hK₃, hK₃η⟩ :=
    exists_isCompact_forall_mem_of_norm_ofContMDiffSection_selfDualTwoFormBundle_le P₃ ht hη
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
    (isMetricCompatible_leviCivitaConnection I₀) hA' P₁ P₂ P₃ rfl hA'' hsol hθ hθr
    (isCompact_setOf_norm_le_bundle (F := S⁺) (V := s.halfSpinorBundle o hQ b ρ hρ 1)
      (continuous_const (y := √(max 0 (2 * √2 * Cη + S))))) hψ (by linarith) hη

end TauCeti.SpinCStructure
