/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.OneForm
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita

/-!
# The gauge-fixed linearization and the local gauge slice

Let `X` be a closed Riemannian four-manifold with a smooth `Spinᶜ` structure, let `A` be a smooth
connection on the determinant circle bundle, and let `ψ` be a smooth positive spinor. The
gauge-fixed linearization of the Seiberg–Witten equations at `(A, ψ)` is

`ℒ_ψ (θ, φ) = ((2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ)), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

(`TauCeti.SpinCStructure.sobolevGaugeFixedLinearizationL`). This file identifies its components with
the two maps which appear in the construction of the moduli space near `(A, ψ)`:

* the component `2 div θ♯ + Re⟪i ψ, φ⟫` in functions is the formal adjoint `d₀*(θ, φ)` of the
  infinitesimal gauge action at `ψ` (`TauCeti.SeibergWitten.sobolevGaugeAdjoint`), whose kernel is
  the local gauge slice;
* the components in `Λ⁺` and `W⁻` are the derivative of the Seiberg–Witten map at `(A, ψ)`
  (`TauCeti.SpinCStructure.sobolevMonopoleMapDeriv`).

In the linearization one-forms are sections of the bundle of alternating maps, and in the gauge
slice they are sections of the bundle of linear maps. The two are identified by
`TauCeti.SquareChartPartition.sobolevOneFormEquiv`.

If `ℒ_ψ` is injective on smooth sections, then it is injective on `H^r` by elliptic regularity, and
its range is closed since it is Fredholm. So the pair of `d₀*` and the derivative of the
Seiberg–Witten map is bounded below on `H^r`. This is the hypothesis under which the gauge orbit of
a solution is isolated among the solutions.

## Main results

* `TauCeti.SpinCStructure.fst_sobolevSpaceProdEquiv_sobolevGaugeFixedLinearizationL`: the first
  component of `ℒ_ψ` is `d₀*`.
* `TauCeti.SpinCStructure.sobolevMonopoleMapDeriv_zero_eq_sobolevGaugeFixedLinearizationL`: the
  other components of `ℒ_ψ` are the derivative of the Seiberg–Witten map.
* `TauCeti.SpinCStructure.exists_antilipschitzWith_sobolevGaugeAdjoint_sobolevMonopoleMapDeriv`: if
  `ℒ_ψ` is injective, then `d₀*` and the derivative of the Seiberg–Witten map are together bounded
  below.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup MeasureTheory
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

open SquareChartPartition TwoFormModel Orientation.HalfSpinModel

/-! ### Lower bounds -/

/-- If `L = (e⁻¹ (S, D₁), D₂)` is bounded below for an isomorphism `e`, then so is
`q ↦ (S q, (D₁ q, D₂ q))`. -/
private theorem exists_antilipschitzWith_prod_of_components {Y Y₀ Y₁ Y₃ Y₄ : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
    [NormedAddCommGroup Y₄] [NormedSpace ℝ Y₄] (e : Y₃ ≃L[ℝ] Y₀ × Y₁) {L : Y →L[ℝ] Y₃ × Y₄}
    {S : Y → Y₀} {D : Y → Y₁ × Y₄} (hL : ∃ K, AntilipschitzWith K L)
    (hS : ∀ q, (e (L q).1).1 = S q) (hD : ∀ q, D q = ((e (L q).1).2, (L q).2)) :
    ∃ K, AntilipschitzWith K fun q ↦ (S q, D q) := by
  obtain ⟨K, hK⟩ := hL
  have h := ((e.prodCongr (.refl ℝ Y₄)).trans (.prodAssoc ℝ _ _ _)).antilipschitzWith.comp hK
  have heq : (fun q ↦ (S q, D q)) =
      ⇑((e.prodCongr (.refl ℝ Y₄)).trans (.prodAssoc ℝ _ _ _)) ∘ ⇑L :=
    funext fun q ↦ by rw [hD, ← hS]; rfl
  exact ⟨_, heq ▸ h⟩

section Injective

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V']
  [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, CoordinateSpace n)]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W' : M → Type*} [TopologicalSpace (TotalSpace G' W')]
  [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)] [∀ x, TopologicalSpace (W' x)]
  [FiberBundle G' W'] [VectorBundle ℝ G' W']
  [ContMDiffVectorBundle ∞ G' W' 𝓘(ℝ, CoordinateSpace n)]

/-- An elliptic operator between direct sums which is injective on smooth sections is bounded below
on pairs of Sobolev sections: its kernel consists of smooth sections, and its range is closed. -/
private theorem exists_antilipschitzWith_sobolevDifferentialOperatorProdCLM
    (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
      (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (A' : SquareChartPartition ι' 𝓘(ℝ, CoordinateSpace n) (F' →L[ℝ] ℝ)
      (fun x ↦ V' x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (B' : SquareChartPartition κ' 𝓘(ℝ, CoordinateSpace n) (G' →L[ℝ] ℝ)
      (fun x ↦ W' x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {m : ℕ} {s t : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F × G, V ×ᵇ W⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F' × G', V' ×ᵇ W'⟯}
    {hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ _ _ m}
    (hPe : IsSectionElliptic ⟨P, hP⟩) (h : t + m = s) (hinj : Function.Injective P) :
    ∃ K, AntilipschitzWith K (A.sobolevDifferentialOperatorProdCLM B A' B' hP h.le) := by
  obtain ⟨_, ⟨C⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n))
    (F := F × G →L[ℝ] ℝ)
    (V := fun x : M ↦ (V ×ᵇ W) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  obtain ⟨_, ⟨C'⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n))
    (F := F' × G' →L[ℝ] ℝ)
    (V := fun x : M ↦ (V' ×ᵇ W') x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  refine ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range _ ?_
    (hPe.isFredholm_sobolevDifferentialOperatorProdCLM A B A' B' h).isClosed_range
  refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
  have hu : (A.sobolevSpaceProdEquiv B C s).symm q ∈
      (C.sobolevDifferentialOperatorCLM C' hP h.le).ker := by
    refine (A'.sobolevSpaceProdEquiv B' C' t).injective ?_
    rw [map_zero, ContinuousLinearMap.coe_coe,
      A.sobolevSpaceProdEquiv_sobolevDifferentialOperatorCLM B C A' B' C',
      ContinuousLinearEquiv.apply_symm_apply, hq]
  rw [hPe.ker_sobolevDifferentialOperatorCLM C C' h.le, LinearMap.ker_eq_bot.2 hinj,
    Submodule.map_bot, Submodule.mem_bot] at hu
  exact (A.sobolevSpaceProdEquiv B C s).symm.map_eq_zero_iff.1 hu

end Injective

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
local instance instIsContinuousRiemannianBundleTangentSpaceSobolevSlice :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceSobolevSlice :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_sobolevSliceModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceSobolevSlice (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The bundle of one-forms `Λ¹ T*X`. -/
local notation "Λ¹X" => fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ 1,
  SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The topology on the dual of the negative half-spinor bundle. It is found here, but not when the
type of `P₄` below is elaborated. -/
local instance instTopologicalSpaceTotalSpaceNegativeSpinorDualSobolevSlice :
    TopologicalSpace (TotalSpace (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x) :=
  inferInstance

variable {κ₀ κ₁ κ₁' κ₂ κ₃ κ₃' κ₄ : Type*} [Fintype κ₀] [Fintype κ₁] [Fintype κ₁'] [Fintype κ₃']
  [Fintype κ₂] [Fintype κ₃] [Fintype κ₄]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₀ : SquareChartPartition κ₀ 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₁' : SquareChartPartition κ₁' 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃' : SquareChartPartition κ₃' 𝓘(ℝ, CoordinateSpace n) (TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n)
    (ℝ × TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r t : ℝ}

/-- The real inner product on the model of the positive half-spinors is the real part of the complex
one. -/
local instance instInnerProductSpaceRealHalfSpinModelSobolevSlice :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ 1) :=
  InnerProductSpace.complexToReal

/-! ### The three components on smooth sections -/

variable (hA' : IsConnectionForm A')

/-- The first component of `ℒ_ψ (θ, φ)` is `d₀*(θ, φ) = -2 ∇*θ + ⟪i ψ, φ⟫`. -/
private theorem fst_fst_gaugeFixedLinearizationSection (ψ φ : Γ(W⁺))
    (θ : SmoothForm I₀ X ℝ 1) {σ} (hσ : (ContMDiffSection.prodLinearEquiv ℝ I₀ _ _ ∞ Λ¹X
      (s.halfSpinorBundle o hQ b ρ hρ 1)).symm (SmoothBundleForm.toContMDiffSection θ, φ) = σ) :
    ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _
        (s.gaugeFixedLinearizationSection hs hA' ψ σ)) =
      (-2 : ℝ) • (CovariantDerivative.trivial (I := I₀) (M := X) ℝ).smoothFormalAdjoint
          (leviCivitaConnection I₀ X) (SmoothForm.degreeOneEquiv θ) +
        ((ContMDiffRiemannianMetric.ofInnerProductSpace I₀ ∞ (o.HalfSpinModel hQ b ρ hρ 1)
          (s.halfSpinorBundle o hQ b ρ hρ 1)).toBilinearSection.clmApply
            (ContMDiffSection.clmApply ⟨_, contMDiff_smulIEquiv_bundle⟩ ψ)).clmApply φ := by
  have hσ₁ : ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ σ =
      SmoothBundleForm.toContMDiffSection θ := by simp [← hσ]
  have hσ₂ : ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ σ = φ := by simp [← hσ]
  have hθ x : (σ x).1 = θ.val x := by
    have h := DFunLike.congr_fun hσ₁ x
    rwa [ContMDiffSection.fstLinearMap_apply, SmoothBundleForm.toContMDiffSection_apply] at h
  have hφ x : (σ x).2 = φ x := by rw [← hσ₂, ContMDiffSection.sndLinearMap_apply]
  refine ContMDiffSection.ext fun x ↦ ?_
  rw [ContMDiffSection.fstLinearMap_apply, ContMDiffSection.fstLinearMap_apply,
    gaugeFixedLinearizationSection_apply, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, CovariantDerivative.smoothFormalAdjoint_apply,
    SmoothForm.formalAdjoint_trivial_degreeOneEquiv]
  simp only [hθ, hφ, smul_eq_mul, neg_mul_neg]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [ContMDiffSection.clmApply_apply, ContMDiffRiemannianMetric.toBilinearSection_apply,
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner, ContMDiffSection.coeFn_mk,
    ContinuousLinearEquiv.coe_coe, Complex.smulIEquiv_apply]
  exact (inner_real_eq_re_inner ℂ (Complex.I • ψ x) (φ x)).symm

/-- The second component of `ℒ_ψ (θ, φ)` is `d⁺θ - q'(ψ, φ)`. -/
private theorem snd_fst_gaugeFixedLinearizationSection (ψ φ : Γ(W⁺))
    (θ : SmoothForm I₀ X ℝ 1) {σ} (hσ : (ContMDiffSection.prodLinearEquiv ℝ I₀ _ _ ∞ Λ¹X
      (s.halfSpinorBundle o hQ b ρ hρ 1)).symm (SmoothBundleForm.toContMDiffSection θ, φ) = σ)
    {τ : Cₛ^∞⟮I₀; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯}
    (hτ : ∀ x, τ x = s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x (ψ x) (φ x)) :
    ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _
        (s.gaugeFixedLinearizationSection hs hA' ψ σ)) =
      s.selfDualDerivSection o hQ b hs (SmoothBundleForm.toContMDiffSection θ) - τ := by
  have hσ₁ : ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ σ =
      SmoothBundleForm.toContMDiffSection θ := by simp [← hσ]
  have hσ₂ : ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ σ = φ := by simp [← hσ]
  refine ContMDiffSection.ext fun x ↦ ?_
  rw [ContMDiffSection.sndLinearMap_apply, ContMDiffSection.fstLinearMap_apply,
    gaugeFixedLinearizationSection_apply, hσ₁, ContMDiffSection.coe_sub, Pi.sub_apply, hτ,
    ← hσ₂, ContMDiffSection.sndLinearMap_apply]

/-- The third component of `ℒ_ψ (θ, φ)` is `D_A φ + (i / 2) c(θ♯) ψ`. -/
private theorem snd_gaugeFixedLinearizationSection (ψ φ : Γ(W⁺))
    (θ : SmoothForm I₀ X ℝ 1) {σ} (hσ : (ContMDiffSection.prodLinearEquiv ℝ I₀ _ _ ∞ Λ¹X
      (s.halfSpinorBundle o hQ b ρ hρ 1)).symm (SmoothBundleForm.toContMDiffSection θ, φ) = σ)
    {ζ : Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ (-1), s.halfSpinorBundle o hQ b ρ hρ (-1)⟯}
    (hζ : ∀ x, ζ x = s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x
      (SmoothBundleForm.toContMDiffSection θ x) (ψ x)) :
    ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ (s.gaugeFixedLinearizationSection hs hA' ψ σ) =
      s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection I₀ X) rfl
        (isMetricCompatible_leviCivitaConnection I₀) hA' φ + ζ := by
  have hσ₁ : ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ σ =
      SmoothBundleForm.toContMDiffSection θ := by simp [← hσ]
  have hσ₂ : ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ σ = φ := by simp [← hσ]
  refine ContMDiffSection.ext fun x ↦ ?_
  rw [ContMDiffSection.sndLinearMap_apply, gaugeFixedLinearizationSection_apply, hσ₂,
    ContMDiffSection.coe_add, Pi.add_apply, hζ, ← hσ₁, ContMDiffSection.fstLinearMap_apply]

/-! ### The components on Sobolev spaces -/

variable (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
  (h : r - 1 + (1 : ℕ) ≤ r)

/-- The gauge-fixing row of `ℒ_ψ` on the classes of smooth sections. -/
private theorem fst_sobolevGaugeFixedLinearizationL_ofContMDiffSection (ψ φ : Γ(W⁺))
    (θ : SmoothForm I₀ X ℝ 1) :
    (P₀.sobolevSpaceProdEquiv P₃' P₃ (r - 1)
        (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h
          (P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ),
            P₂.ofContMDiffSection r φ)).1).1 =
      SeibergWitten.sobolevGaugeAdjoint P₀ P₁' P₂ hr (P₂.ofContMDiffSection r ψ)
        (P₁'.ofContMDiffSection r (SmoothForm.degreeOneEquiv θ), P₂.ofContMDiffSection r φ) := by
  rw [sobolevGaugeFixedLinearizationL_ofContMDiffSection, sobolevSpaceProdEquiv_ofContMDiffSection,
    fst_fst_gaugeFixedLinearizationSection s hs hA' ψ φ θ rfl, map_add, _root_.map_smul,
    SeibergWitten.sobolevGaugeAdjoint_apply, sobolevComplexStructureL_ofContMDiffSection,
    sobolevInnerL_ofContMDiffSection,
    CovariantDerivative.sobolevFormalAdjointCLM_ofContMDiffSection, inclusion_ofContMDiffSection]

/-- **The gauge-fixing row.** The component of `ℒ_ψ (θ, φ)` in functions is the formal adjoint
`d₀*(θ, φ) = -2 d*θ + ⟪i ψ, φ⟫` of the infinitesimal gauge action at `ψ`. -/
theorem fst_sobolevSpaceProdEquiv_sobolevGaugeFixedLinearizationL (ψ : Γ(W⁺))
    (q : P₁.sobolevSpace r × P₂.sobolevSpace r) :
    (P₀.sobolevSpaceProdEquiv P₃' P₃ (r - 1)
        (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h q).1).1 =
      SeibergWitten.sobolevGaugeAdjoint P₀ P₁' P₂ hr (P₂.ofContMDiffSection r ψ)
        (P₁.sobolevOneFormEquiv P₁' r q.1, q.2) := by
  induction q using ((P₁.denseRange_ofContMDiffSection r).prodMap
    (P₂.denseRange_ofContMDiffSection r)).induction_on with
  | hp =>
    exact isClosed_eq
      (continuous_fst.comp ((P₀.sobolevSpaceProdEquiv P₃' P₃ (r - 1)).continuous.comp
        (continuous_fst.comp (ContinuousLinearMap.continuous _))))
      ((ContinuousLinearMap.continuous _).comp
        (((P₁.sobolevOneFormEquiv P₁' r).continuous.comp continuous_fst).prodMk continuous_snd))
  | ih p =>
    have hθ := SmoothBundleForm.toContMDiffSection_ofContMDiffSection p.1
    rw [Prod.map_apply, ← hθ, sobolevOneFormEquiv_ofContMDiffSection]
    exact fst_sobolevGaugeFixedLinearizationL_ofContMDiffSection ..

/-- The equation rows of `ℒ_ψ` on the classes of smooth sections. -/
private theorem sobolevMonopoleMapDeriv_zero_ofContMDiffSection (h' : r - 1 + 1 ≤ r)
    (ψ φ : Γ(W⁺)) (θ : SmoothForm I₀ X ℝ 1) :
    sobolevMonopoleMapDeriv hs P₁ P₃' hr h' (leviCivitaConnection I₀ X)
        (isMetricCompatible_leviCivitaConnection I₀) hA' rfl P₂ P₄ 0 (P₂.ofContMDiffSection r ψ)
        ((P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ),
          P₂.ofContMDiffSection r φ), 0) =
      ((P₀.sobolevSpaceProdEquiv P₃' P₃ (r - 1)
          (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h
            (P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ),
              P₂.ofContMDiffSection r φ)).1).2,
        (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h
          (P₁.ofContMDiffSection r (SmoothBundleForm.toContMDiffSection θ),
            P₂.ofContMDiffSection r φ)).2) := by
  rw [sobolevGaugeFixedLinearizationL_ofContMDiffSection, sobolevSpaceProdEquiv_ofContMDiffSection,
    sobolevMonopoleMapDeriv_apply]
  dsimp only
  rw [ContinuousLinearMap.map_zero₂, zero_add, sub_zero,
    sobolevQuadraticTwoFormSelfDualPolarL_ofContMDiffSection,
    sobolevSelfDualDerivL_ofContMDiffSection, sobolevDiracL_ofContMDiffSection,
    sobolevHalfCliffordOneFormL_ofContMDiffSection, inclusion_ofContMDiffSection,
    inclusion_ofContMDiffSection, ← map_sub, ← map_add]
  refine congrArg₂ Prod.mk (congrArg _ ?_) (congrArg _ ?_)
  · exact (snd_fst_gaugeFixedLinearizationSection s hs hA' ψ φ θ rfl fun x ↦ by
      rw [ContMDiffSection.clmApply_apply, ContMDiffSection.clmApply_apply,
        bilinearSection_quadraticTwoFormSelfDualPolarL_apply]).symm
  · exact (snd_gaugeFixedLinearizationSection s hs hA' ψ φ θ rfl fun _ ↦ rfl).symm

/-- **The equation rows.** The components of `ℒ_ψ (θ, φ)` in `Λ⁺ ⊕ W⁻` are the derivative of the
Seiberg–Witten map at `(A, ψ)` in the direction `(θ, φ)`. -/
theorem sobolevMonopoleMapDeriv_zero_eq_sobolevGaugeFixedLinearizationL (h' : r - 1 + 1 ≤ r)
    (ψ : Γ(W⁺)) (q : P₁.sobolevSpace r × P₂.sobolevSpace r) :
    sobolevMonopoleMapDeriv hs P₁ P₃' hr h' (leviCivitaConnection I₀ X)
        (isMetricCompatible_leviCivitaConnection I₀) hA' rfl P₂ P₄ 0 (P₂.ofContMDiffSection r ψ)
        (q, 0) =
      ((P₀.sobolevSpaceProdEquiv P₃' P₃ (r - 1)
          (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h q).1).2,
        (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ h q).2) := by
  induction q using ((P₁.denseRange_ofContMDiffSection r).prodMap
    (P₂.denseRange_ofContMDiffSection r)).induction_on with
  | hp =>
    exact isClosed_eq ((ContinuousLinearMap.continuous _).comp (.prodMk_left 0))
      ((continuous_snd.comp ((P₀.sobolevSpaceProdEquiv P₃' P₃ (r - 1)).continuous.comp
        (continuous_fst.comp (ContinuousLinearMap.continuous _)))).prodMk
          (continuous_snd.comp (ContinuousLinearMap.continuous _)))
  | ih p =>
    have hθ := SmoothBundleForm.toContMDiffSection_ofContMDiffSection p.1
    rw [Prod.map_apply, ← hθ]
    exact sobolevMonopoleMapDeriv_zero_ofContMDiffSection ..

/-- If `ℒ_ψ` is injective on smooth sections, then it is bounded below on Sobolev sections. -/
private theorem exists_antilipschitzWith_sobolevGaugeFixedLinearizationL (ψ : Γ(W⁺))
    (ht : t + (1 : ℕ) = r)
    (hinj : Function.Injective (s.gaugeFixedLinearizationSection hs hA' ψ)) :
    ∃ K, AntilipschitzWith K (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ ht.le) := by
  rw [sobolevGaugeFixedLinearizationL_def]
  exact exists_antilipschitzWith_sobolevDifferentialOperatorProdCLM P₁ P₂ P₃ P₄
    (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ) ht hinj

/-- **The gauge-fixed derivative is bounded below.** Suppose that `ℒ_ψ` is injective on smooth
sections. Then the operator `(θ, φ) ↦ (d₀*(θ, φ), (d⁺θ - q'(ψ, φ), D_A φ + (i / 2) c(θ♯) ψ))` on
`H^r(Λ¹) × H^r(W⁺)`, `r > 2`, is bounded below. Its first component defines the gauge slice at
`(A, ψ)`, and the second is the derivative of the Seiberg–Witten map. -/
theorem exists_antilipschitzWith_sobolevGaugeAdjoint_sobolevMonopoleMapDeriv (h' : r - 1 + 1 ≤ r)
    (ψ : Γ(W⁺)) (hinj : Function.Injective (s.gaugeFixedLinearizationSection hs hA' ψ)) :
    ∃ K, AntilipschitzWith K fun q : P₁.sobolevSpace r × P₂.sobolevSpace r ↦
      (SeibergWitten.sobolevGaugeAdjoint P₀ P₁' P₂ hr (P₂.ofContMDiffSection r ψ)
          (P₁.sobolevOneFormEquiv P₁' r q.1, q.2),
        sobolevMonopoleMapDeriv hs P₁ P₃' hr h' (leviCivitaConnection I₀ X)
          (isMetricCompatible_leviCivitaConnection I₀) hA' rfl P₂ P₄ 0
          (P₂.ofContMDiffSection r ψ) (q, 0)) := by
  obtain ⟨_, ⟨P₃⟩⟩ := exists_squareChartPartition (I := I₀) (F := ℝ × Λ⁺ →L[ℝ] ℝ)
    (V := fun x : X ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle I₀ X x)
  have ht : r - 1 + (1 : ℕ) = r := by simp
  exact exists_antilipschitzWith_prod_of_components (P₀.sobolevSpaceProdEquiv P₃' P₃ (r - 1))
    (s.exists_antilipschitzWith_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA' ψ ht hinj)
    (s.fst_sobolevSpaceProdEquiv_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₀ P₁' P₃' P₃ P₄ hA' hr
      ht.le ψ)
    (s.sobolevMonopoleMapDeriv_zero_eq_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₀ P₃' P₃ P₄ hA' hr
      ht.le h' ψ)

end TauCeti.SpinCStructure
