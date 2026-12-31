/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.Configuration.Topology
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.GaugeFixedLinearization.Basic
import TauCeti.Analysis.Fredholm.ConstantNullity
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.InnerProduct

/-!
# Continuity of the gauge-fixed Seiberg–Witten linearization in the configuration

Let `X` be a closed Riemannian four-manifold with a smooth `Spinᶜ` structure. At a smooth
configuration `c = (A, ψ)` the gauge-fixed linearization is

`ℒ_c (θ, φ) = (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`.

This file proves that `ℒ_c : H^r(Λ¹) × H^r(W⁺) → H^t(ℝ ⊕ Λ⁺) × H^t(W⁻)` depends continuously on `c`
for the operator norm, when the configurations carry the `H^r` topology, `4 < 2 r` and `t + 1 ≤ r`.
It follows that the smooth configurations at which `ℒ_c` is injective, surjective or bijective on
smooth sections form open sets.

For a reference connection `A₀` and `A = A₀ + i a`, the operators at `(A, ψ)` and at `(A₀, 0)`
differ by the terms of order zero

`(θ, φ) ↦ (Re⟪i ψ, φ⟫, -q'(ψ, φ), (i / 2) c(a♯) φ + (i / 2) c(θ♯) ψ)`,

which are bilinear in `(a, ψ)` and `(θ, φ)`. By the Sobolev multiplication theorem they are given by
bounded bilinear maps on `H^r`. Surjectivity is open among all operators between Banach spaces, and
injectivity is open near the Fredholm operator `ℒ_c`. By elliptic regularity both can be tested on
smooth sections.

## Main results

* `TauCeti.SpinCStructure.continuous_sobolevGaugeFixedLinearizationL`: `c ↦ ℒ_c` is continuous.
* `TauCeti.SpinCStructure.isOpen_setOf_surjective_gaugeFixedLinearizationSection`,
  `TauCeti.SpinCStructure.isOpen_setOf_injective_gaugeFixedLinearizationSection`,
  `TauCeti.SpinCStructure.isOpen_setOf_bijective_gaugeFixedLinearizationSection`: surjectivity,
  injectivity and bijectivity of `ℒ_c` on smooth sections are open conditions on `c`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open Orientation.HalfSpinModel
open scoped ContDiff Manifold InnerProductSpace Topology

namespace TauCeti.SpinCStructure

/-! ### The terms of order zero -/

section ZerothOrder

variable {Y₁ Y₂ Z₀ Z₁ Z Z₃ Z₄ : Type*}
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
  [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Z₃] [NormedSpace ℝ Z₃] [NormedAddCommGroup Z₄] [NormedSpace ℝ Z₄]

/-- The composite of a continuous bilinear map with a continuous linear map, evaluated on a sum of
two values which lie in the range of a linear map `j`. -/
private theorem exists_bilinear_add_eq_apply {S : Type*} [AddCommGroup S] [Module ℝ S]
    (j : S →ₗ[ℝ] Z₀) (g : Z₀ →L[ℝ] Z₄) (c : Y₁ →L[ℝ] Y₂ →L[ℝ] Z₀) :
    ∃ C : Y₁ →L[ℝ] Y₂ →L[ℝ] Z₄, ∀ a φ θ ψ u v, c a φ = j u → c θ ψ = j v →
      C a φ + C θ ψ = g (j (u + v)) :=
  ⟨ContinuousLinearMap.compL ℝ Y₂ Z₀ Z₄ g ∘L c, fun a φ θ ψ u v hu hv ↦ by
    rw [map_add, map_add, ← hu, ← hv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]⟩

/-- For continuous bilinear maps `f` and `q` and continuous linear maps `g` and `e`, the map
`(ψ, φ) ↦ g (e⁻¹ (f(ψ, φ), -q(ψ, φ)))` is continuous and bilinear. -/
private theorem exists_bilinear_eq_symm_apply (f : Y₂ →L[ℝ] Y₂ →L[ℝ] Z₀)
    (q : Y₂ →L[ℝ] Y₂ →L[ℝ] Z₁) (e : Z ≃L[ℝ] Z₀ × Z₁) (g : Z →L[ℝ] Z₃) :
    ∃ B : Y₂ →L[ℝ] Y₂ →L[ℝ] Z₃, ∀ ψ φ z₀ z₁, f ψ φ = z₀ → q ψ φ = -z₁ →
      B ψ φ = g (e.symm (z₀, z₁)) :=
  ⟨ContinuousLinearMap.compL ℝ Y₂ Z₀ Z₃ (g ∘L e.symm.toContinuousLinearMap ∘L .inl ℝ Z₀ Z₁) ∘L f -
    ContinuousLinearMap.compL ℝ Y₂ Z₁ Z₃ (g ∘L e.symm.toContinuousLinearMap ∘L .inr ℝ Z₀ Z₁) ∘L q,
    fun ψ φ z₀ z₁ h₀ h₁ ↦ by
      rw [← neg_neg z₁, ← h₁, ← h₀]
      simp [← map_sub]⟩

/-- Let `f` and `c` be continuous bilinear maps, and let `L` be an operator which differs from a
fixed one by `(θ, φ) ↦ (f(y₂, φ), c(y₁, φ) + c(θ, y₂))` on a dense set of pairs `(θ, φ)`. Then `L`
is a continuous function of `y = (y₁, y₂)`, for the operator norm. -/
private theorem exists_continuous_forall_eq_of_eq_add {S T : Type*}
    {u : S → Y₁} {v : T → Y₂} (hu : DenseRange u) (hv : DenseRange v)
    (f : Y₂ →L[ℝ] Y₂ →L[ℝ] Z₃) (c : Y₁ →L[ℝ] Y₂ →L[ℝ] Z₄) (L₀ : Y₁ × Y₂ →L[ℝ] Z₃ × Z₄) :
    ∃ N : Y₁ × Y₂ → Y₁ × Y₂ →L[ℝ] Z₃ × Z₄, Continuous N ∧
      ∀ (y : Y₁ × Y₂) (L : Y₁ × Y₂ →L[ℝ] Z₃ × Z₄),
        (∀ θ φ, (L (u θ, v φ)).1 = (L₀ (u θ, v φ)).1 + f y.2 (v φ)) →
        (∀ θ φ, (L (u θ, v φ)).2 = (L₀ (u θ, v φ)).2 + (c y.1 (v φ) + c (u θ) y.2)) →
          L = N y := by
  let N (y : Y₁ × Y₂) : Y₁ × Y₂ →L[ℝ] Z₃ × Z₄ :=
    (f y.2 ∘L .snd ℝ Y₁ Y₂).prod (c y.1 ∘L .snd ℝ Y₁ Y₂ + c.flip y.2 ∘L .fst ℝ Y₁ Y₂)
  have hN : Continuous N := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    (((f.continuous.comp continuous_snd).clm_comp continuous_const).prodMk
      (((c.continuous.comp continuous_fst).clm_comp continuous_const).add
        ((c.flip.continuous.comp continuous_snd).clm_comp continuous_const)))
  exact ⟨fun y ↦ L₀ + N y, continuous_const.add hN, fun y L h₁ h₂ ↦ DFunLike.coe_injective <|
    (hu.prodMap hv).equalizer L.continuous (L₀ + N y).continuous <| funext fun p ↦
      Prod.ext (h₁ p.1 p.2) (h₂ p.1 p.2)⟩

/-- Linear maps `j` and `k` take `a` to its value at `b` plus the value at the difference. -/
private theorem apply_apply_eq_add_of_eq {S S' : Type*} [AddCommGroup S] [Module ℝ S]
    [AddCommGroup S'] [Module ℝ S'] (j : S →ₗ[ℝ] S') (k : S' →ₗ[ℝ] Z₀) {a b : S} {z : Z₀}
    (h : z = k (j (a - b))) : k (j a) = k (j b) + z := by
  rw [h, map_sub, map_sub, add_sub_cancel]

end ZerothOrder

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
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_linearizationContinuityModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceLinearizationContinuity (x : X) :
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
local instance instTopologicalSpaceTotalSpaceNegativeSpinorDualLinearizationContinuity :
    TopologicalSpace (TotalSpace (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x) :=
  inferInstance

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelLinearizationContinuity {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) := InnerProductSpace.complexToReal

/-- The smooth variations `(θ, φ)` of a configuration. -/
local notation "Γ(Λ¹⊕W⁺)" => Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) ×
  o.HalfSpinModel hQ b ρ hρ 1, Λ¹X ×ᵇ SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The Dirac operators of `A₀` and `A = A₀ + i θ` differ by `(i / 2) c(θ♯)`. -/
private theorem halfSpinorDiracSection_apply_eq_add (A₀ : s.DetConnection I₀)
    {A : SmoothForm (ModelWithCorners.prod I₀ (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) {θ : SmoothForm I₀ X ℝ 1}
    (h : A = A₀.val + SmoothForm.mpullback _
      (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ)) (φ : Γ(W⁺)) (x : X) :
    s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection I₀ X) rfl
        (isMetricCompatible_leviCivitaConnection I₀) hA φ x =
      s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection I₀ X) rfl
          (isMetricCompatible_leviCivitaConnection I₀) A₀.isConnectionForm φ x +
        s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (θ.val x) (φ x) := by
  subst h
  exact s.halfSpinorDiracSection_add_mpullback_proj_mapCoeff_apply hs
    (leviCivitaConnection I₀ X) rfl (isMetricCompatible_leviCivitaConnection I₀)
    A₀.isConnectionForm θ hA φ x

/-- **The change of the gauge-fixed linearization.** The linearization at `(A₀ + i a, ψ)` differs
from that at `(A₀, 0)` by the terms of order zero
`(θ, φ) ↦ (Re⟪i ψ, φ⟫, -q'(ψ, φ), (i / 2) c(a♯) φ + (i / 2) c(θ♯) ψ)`. -/
private theorem gaugeFixedLinearizationSection_apply_eq_add (A₀ : s.DetConnection I₀)
    (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) (σ : Γ(Λ¹⊕W⁺)) (x : X) :
    s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor σ x =
      s.gaugeFixedLinearizationSection hs A₀.isConnectionForm (0 : Γ(W⁺)) σ x +
        (((⟪Complex.I • c.spinor x, (σ x).2⟫_ℂ).re,
          -s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x (c.spinor x) (σ x).2),
          s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x
              ((relativeOneForm A₀ c.connection).val x) (σ x).2 +
            s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (σ x).1 (c.spinor x)) := by
  rw [gaugeFixedLinearizationSection_apply, gaugeFixedLinearizationSection_apply,
    halfSpinorDiracSection_apply_eq_add hs A₀ c.connection.isConnectionForm
      (coe_eq_add_mpullback_relativeOneForm A₀ c.connection)]
  -- With the generic `map_zero`, instance search for the fibrewise operator spaces times out.
  simp only [ContMDiffSection.coe_zero, Pi.zero_apply,
    (s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x).map_zero,
    (s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (σ x).1).map_zero, zero_apply, smul_zero,
    inner_zero_left, Complex.zero_re, add_zero, sub_zero, Prod.mk_add_mk,
    ContMDiffSection.sndLinearMap_apply]
  simp only [sub_eq_add_neg, add_assoc]

/-- The component in `W⁻` of the difference of the linearizations at `c` and at `(A₀, 0)`. -/
private theorem sndLinearMap_gaugeFixedLinearizationSection_sub_apply (A₀ : s.DetConnection I₀)
    (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) (σ : Γ(Λ¹⊕W⁺)) (x : X) :
    ContMDiffSection.sndLinearMap ℝ I₀ (ℝ × Λ⁺) (o.HalfSpinModel hQ b ρ hρ (-1)) ∞
        (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) (s.halfSpinorBundle o hQ b ρ hρ (-1))
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor σ -
          s.gaugeFixedLinearizationSection hs A₀.isConnectionForm (0 : Γ(W⁺)) σ) x =
      s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x
          (SmoothBundleForm.toContMDiffSection (relativeOneForm A₀ c.connection) x) (σ x).2 +
        s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (σ x).1 (c.spinor x) := by
  rw [ContMDiffSection.sndLinearMap_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    gaugeFixedLinearizationSection_apply_eq_add hs A₀ c σ x, add_sub_cancel_left,
    SmoothBundleForm.toContMDiffSection_apply]

/-! ### Continuity on Sobolev spaces -/

variable {κ₀ κ₁ κ₂ κ₃ κ₄ κ₅ : Type*} [Fintype κ₀] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
  [Fintype κ₄] [Fintype κ₅]
  (P₀ : SquareChartPartition κ₀ 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₅ : SquareChartPartition κ₅ 𝓘(ℝ, CoordinateSpace n) (TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : X ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, CoordinateSpace n)
    (ℝ × TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P₄ : SquareChartPartition κ₄ 𝓘(ℝ, CoordinateSpace n) (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  {r t : ℝ}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- The pairing `(ψ, φ) ↦ Re⟪i ψ, φ⟫` on Sobolev spaces. -/
private theorem exists_sobolev_re_inner (hr : finrank ℝ (CoordinateSpace n) < 2 * r) :
    ∃ F : P₂.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₀.sobolevSpace r,
      ∀ (ψ φ : Γ(W⁺)) (f : Cₛ^∞⟮I₀; ℝ, Trivial X ℝ⟯),
        (∀ x, f x = (⟪Complex.I • ψ x, φ x⟫_ℂ).re) →
          F (P₂.ofContMDiffSection r ψ) (P₂.ofContMDiffSection r φ) =
            P₀.ofContMDiffSection r f := by
  refine ⟨P₀.sobolevInnerL P₂ hr ∘L P₂.sobolevComplexStructureL r, fun ψ φ f hf ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply,
    SquareChartPartition.sobolevComplexStructureL_ofContMDiffSection,
    SquareChartPartition.sobolevInnerL_ofContMDiffSection]
  refine congrArg _ (ContMDiffSection.ext fun x ↦ ?_)
  rw [hf, ContMDiffSection.clmApply_apply, ContMDiffSection.clmApply_apply,
    ContMDiffRiemannianMetric.toBilinearSection_apply,
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner, inner_real_eq_re_inner ℂ,
    ContMDiffSection.clmApply_apply]
  simp

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- A smooth section of `ℝ ⊕ Λ⁺` is recovered from the Sobolev classes of its components. -/
private theorem sobolevSpaceProdEquiv_symm_fst_snd (δ : Cₛ^∞⟮I₀; ℝ × TwoFormModel.selfDual o hQ b,
      Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯) :
    (P₀.sobolevSpaceProdEquiv P₅ P₃ r).symm
        (P₀.ofContMDiffSection r (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ δ),
          P₅.ofContMDiffSection r (ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ δ)) =
      P₃.ofContMDiffSection r δ := by
  rw [SquareChartPartition.sobolevSpaceProdEquiv_symm_ofContMDiffSection,
    ← ContMDiffSection.prodLinearEquiv_apply, LinearEquiv.symm_apply_apply]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- Bilinear maps `f` and `q` into the Sobolev spaces of the functions and of the self-dual forms
give the bilinear map `(f, -q)` into the Sobolev space of the sum. -/
private theorem exists_bilinear_eq_prod (htr : t ≤ r) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (f : Y →L[ℝ] Y →L[ℝ] P₀.sobolevSpace r)
    (q : Y →L[ℝ] Y →L[ℝ] P₅.sobolevSpace r) :
    ∃ B : Y →L[ℝ] Y →L[ℝ] P₃.sobolevSpace t,
      ∀ (y z : Y) (δ : Cₛ^∞⟮I₀; ℝ × TwoFormModel.selfDual o hQ b,
        Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯),
        f y z = P₀.ofContMDiffSection r (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ δ) →
        q y z = P₅.ofContMDiffSection r (-ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ δ) →
          B y z = P₃.ofContMDiffSection t δ := by
  obtain ⟨B, hB⟩ := exists_bilinear_eq_symm_apply f q (P₀.sobolevSpaceProdEquiv P₅ P₃ r)
    (P₃.inclusion htr)
  refine ⟨B, fun y z δ hf hq ↦ (hB _ _ _ _ hf (hq.trans (map_neg _ _))).trans ?_⟩
  rw [sobolevSpaceProdEquiv_symm_fst_snd, SquareChartPartition.inclusion_ofContMDiffSection]

/-- A bilinear map which on smooth spinors is the pairing `(ψ, φ) ↦ (Re⟪i ψ, φ⟫, -q'(ψ, φ))`. -/
private def IsSpinorPairing
    (B : P₂.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₃.sobolevSpace t) : Prop :=
  ∀ (ψ φ : Γ(W⁺)) (δ : Cₛ^∞⟮I₀; ℝ × TwoFormModel.selfDual o hQ b,
    Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b⟯),
    (∀ x, δ x = ((⟪Complex.I • ψ x, φ x⟫_ℂ).re,
      -s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x (ψ x) (φ x))) →
      B (P₂.ofContMDiffSection r ψ) (P₂.ofContMDiffSection r φ) = P₃.ofContMDiffSection t δ

/-- A bilinear map which on smooth sections is the pairing `(a, φ) ↦ (i / 2) c(a♯) φ`. This is
stated for the sum of two values, which is given by the pointwise sum. -/
private def IsCliffordPairing
    (C : P₁.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₄.sobolevSpace t) : Prop :=
  ∀ (a θ : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ, Λ¹X⟯) (φ ψ : Γ(W⁺))
    (δ : Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ (-1), s.halfSpinorBundle o hQ b ρ hρ (-1)⟯),
    (∀ x, δ x = s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (a x) (φ x) +
      s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (θ x) (ψ x)) →
      C (P₁.ofContMDiffSection r a) (P₂.ofContMDiffSection r φ) +
        C (P₁.ofContMDiffSection r θ) (P₂.ofContMDiffSection r ψ) = P₄.ofContMDiffSection t δ

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
include P₀ P₅ in
/-- The pairing `(ψ, φ) ↦ (Re⟪i ψ, φ⟫, -q'(ψ, φ))` is bounded from `H^r × H^r` to `H^t`. -/
private theorem exists_isSpinorPairing (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (htr : t ≤ r) : ∃ B : P₂.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₃.sobolevSpace t,
      IsSpinorPairing P₂ P₃ B := by
  obtain ⟨F, hF⟩ := exists_sobolev_re_inner P₀ P₂ hr
  obtain ⟨B, hB⟩ := exists_bilinear_eq_prod P₀ P₅ P₃ htr F
    (s.sobolevQuadraticTwoFormSelfDualPolarL P₂ P₅ hr)
  refine ⟨B, fun ψ φ δ hδ ↦ hB _ _ δ (hF ψ φ _ fun x ↦ ?_)
    ((sobolevQuadraticTwoFormSelfDualPolarL_ofContMDiffSection P₅ hr ψ φ).trans
      (congrArg _ (ContMDiffSection.ext fun x ↦ ?_)))⟩
  · rw [ContMDiffSection.fstLinearMap_apply, hδ]
  · rw [ContMDiffSection.coe_neg, Pi.neg_apply, ContMDiffSection.sndLinearMap_apply, hδ, neg_neg,
      ContMDiffSection.clmApply_apply, ContMDiffSection.clmApply_apply,
      bilinearSection_quadraticTwoFormSelfDualPolarL_apply]

/-- The pairing `(a, φ) ↦ (i / 2) c(a♯) φ` is bounded from `H^r × H^r` to `H^t`. -/
private theorem exists_isCliffordPairing (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (htr : t ≤ r) : ∃ C : P₁.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₄.sobolevSpace t,
      IsCliffordPairing hs P₁ P₂ P₄ C := by
  obtain ⟨C, hC⟩ := exists_bilinear_add_eq_apply (P₄.ofContMDiffSection r) (P₄.inclusion htr)
    (sobolevHalfCliffordOneFormL (ε := 1) (ε' := -1) hs P₁ hr rfl P₂ P₄)
  refine ⟨C, fun a θ φ ψ δ hδ ↦ (hC _ _ _ _ _ _
    (sobolevHalfCliffordOneFormL_ofContMDiffSection hs P₁ hr rfl P₂ P₄ a φ)
    (sobolevHalfCliffordOneFormL_ofContMDiffSection hs P₁ hr rfl P₂ P₄ θ ψ)).trans ?_⟩
  rw [SquareChartPartition.inclusion_ofContMDiffSection]
  exact congrArg _ (ContMDiffSection.ext fun x ↦ (hδ x).symm)

/-- On the Sobolev classes of smooth sections `θ` and `φ`, the gauge-fixed linearization is given
by the operator on smooth sections, applied to a section `σ` with components `θ` and `φ`. -/
private theorem exists_sobolevGaugeFixedLinearizationL_ofContMDiffSection (h : t + (1 : ℕ) ≤ r)
    (θ : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ, Λ¹X⟯) (φ : Γ(W⁺)) :
    ∃ σ : Γ(Λ¹⊕W⁺), ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ σ = θ ∧
      ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _ σ = φ ∧
      ∀ {A : SmoothForm (ModelWithCorners.prod I₀ (𝓡 1))
        (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
        (hA : IsConnectionForm A) (ψ : Γ(W⁺)),
        s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hA ψ h
            (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r φ) =
          (P₃.ofContMDiffSection t (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _
              (s.gaugeFixedLinearizationSection hs hA ψ σ)),
            P₄.ofContMDiffSection t (ContMDiffSection.sndLinearMap ℝ I₀ _ _ ∞ _ _
              (s.gaugeFixedLinearizationSection hs hA ψ σ))) := by
  have hσ := (ContMDiffSection.prodLinearEquiv ℝ I₀ _ _ ∞ _ _).apply_symm_apply (θ, φ)
  rw [ContMDiffSection.prodLinearEquiv_apply, Prod.mk.injEq] at hσ
  exact ⟨_, hσ.1, hσ.2, fun hA ψ ↦
    s.sobolevGaugeFixedLinearizationL_ofContMDiffSection hs P₁ P₂ P₃ P₄ hA ψ h θ φ⟩

/-- **The change of the gauge-fixed linearization on Sobolev spaces**, component in `ℝ ⊕ Λ⁺`. -/
private theorem sobolevGaugeFixedLinearizationL_fst_eq_add (h : t + (1 : ℕ) ≤ r)
    {B : P₂.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₃.sobolevSpace t}
    (hB : IsSpinorPairing P₂ P₃ B)
    (A₀ : s.DetConnection I₀) (c : s.MonopoleConfiguration o hQ b ρ hρ I₀)
    (θ : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ, Λ¹X⟯) (φ : Γ(W⁺)) :
    (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ c.connection.isConnectionForm c.spinor h
        (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r φ)).1 =
      (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ A₀.isConnectionForm 0 h
        (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r φ)).1 +
        B (MonopoleConfiguration.sobolevCoordinates P₁ P₂ r A₀ c).2
          (P₂.ofContMDiffSection r φ) := by
  obtain ⟨σ, -, hσ, hL⟩ := exists_sobolevGaugeFixedLinearizationL_ofContMDiffSection hs P₁ P₂ P₃ P₄
    h θ φ
  rw [MonopoleConfiguration.sobolevCoordinates_snd, hL, hL]
  refine apply_apply_eq_add_of_eq _ _ (hB c.spinor φ _ fun x ↦ ?_)
  rw [ContMDiffSection.fstLinearMap_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    gaugeFixedLinearizationSection_apply_eq_add hs A₀ c σ x, add_sub_cancel_left, ← hσ,
    ContMDiffSection.sndLinearMap_apply]

/-- **The change of the gauge-fixed linearization on Sobolev spaces**, component in `W⁻`. -/
private theorem sobolevGaugeFixedLinearizationL_snd_eq_add (h : t + (1 : ℕ) ≤ r)
    {C : P₁.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₄.sobolevSpace t}
    (hC : IsCliffordPairing hs P₁ P₂ P₄ C)
    (A₀ : s.DetConnection I₀) (c : s.MonopoleConfiguration o hQ b ρ hρ I₀)
    (θ : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ, Λ¹X⟯) (φ : Γ(W⁺)) :
    (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ c.connection.isConnectionForm c.spinor h
        (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r φ)).2 =
      (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ A₀.isConnectionForm 0 h
        (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r φ)).2 +
        (C (MonopoleConfiguration.sobolevCoordinates P₁ P₂ r A₀ c).1 (P₂.ofContMDiffSection r φ) +
          C (P₁.ofContMDiffSection r θ)
            (MonopoleConfiguration.sobolevCoordinates P₁ P₂ r A₀ c).2) := by
  obtain ⟨σ, hσ₁, hσ₂, hL⟩ := exists_sobolevGaugeFixedLinearizationL_ofContMDiffSection hs P₁ P₂ P₃
    P₄ h θ φ
  rw [MonopoleConfiguration.sobolevCoordinates_fst, MonopoleConfiguration.sobolevCoordinates_snd,
    hL, hL]
  refine apply_apply_eq_add_of_eq _ _ (hC _ θ φ c.spinor _ fun x ↦ ?_)
  rw [sndLinearMap_gaugeFixedLinearizationSection_sub_apply, ← hσ₁, ← hσ₂,
    ContMDiffSection.sndLinearMap_apply, ContMDiffSection.fstLinearMap_apply]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- The operators which differ from `L₀` by terms of order zero with coefficients `y`, given by the
pairings `B` and `C`, depend continuously on `y`. -/
private theorem exists_continuous_forall_eq_of_ofContMDiffSection
    (B : P₂.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₃.sobolevSpace t)
    (C : P₁.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₄.sobolevSpace t)
    (L₀ : P₁.sobolevSpace r × P₂.sobolevSpace r →L[ℝ] P₃.sobolevSpace t × P₄.sobolevSpace t) :
    ∃ N : P₁.sobolevSpace r × P₂.sobolevSpace r →
        P₁.sobolevSpace r × P₂.sobolevSpace r →L[ℝ] P₃.sobolevSpace t × P₄.sobolevSpace t,
      Continuous N ∧ ∀ (y : P₁.sobolevSpace r × P₂.sobolevSpace r)
        (L : P₁.sobolevSpace r × P₂.sobolevSpace r →L[ℝ] P₃.sobolevSpace t × P₄.sobolevSpace t),
        (∀ (θ : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ, Λ¹X⟯) (φ : Γ(W⁺)),
          (L (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r φ)).1 =
            (L₀ (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r φ)).1 +
              B y.2 (P₂.ofContMDiffSection r φ)) →
        (∀ (θ : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ, Λ¹X⟯) (φ : Γ(W⁺)),
          (L (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r φ)).2 =
            (L₀ (P₁.ofContMDiffSection r θ, P₂.ofContMDiffSection r φ)).2 +
              (C y.1 (P₂.ofContMDiffSection r φ) + C (P₁.ofContMDiffSection r θ) y.2)) →
          L = N y :=
  exists_continuous_forall_eq_of_eq_add (Y₁ := P₁.sobolevSpace r) (Y₂ := P₂.sobolevSpace r)
    (Z₃ := P₃.sobolevSpace t) (Z₄ := P₄.sobolevSpace t) (P₁.denseRange_ofContMDiffSection r)
    (P₂.denseRange_ofContMDiffSection r) B C L₀

/-- In the `H^r` coordinates of the configurations for a reference connection `A₀`, the gauge-fixed
linearization is given by a continuous map. -/
private theorem exists_continuous_sobolevGaugeFixedLinearizationL_eq (h : t + (1 : ℕ) ≤ r)
    {B : P₂.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₃.sobolevSpace t}
    (hB : IsSpinorPairing P₂ P₃ B)
    {C : P₁.sobolevSpace r →L[ℝ] P₂.sobolevSpace r →L[ℝ] P₄.sobolevSpace t}
    (hC : IsCliffordPairing hs P₁ P₂ P₄ C) (A₀ : s.DetConnection I₀) :
    ∃ N : P₁.sobolevSpace r × P₂.sobolevSpace r →
        P₁.sobolevSpace r × P₂.sobolevSpace r →L[ℝ] P₃.sobolevSpace t × P₄.sobolevSpace t,
      Continuous N ∧ ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀,
        s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ c.connection.isConnectionForm c.spinor h =
          N (MonopoleConfiguration.sobolevCoordinates P₁ P₂ r A₀ c) := by
  obtain ⟨N, hN, hL⟩ := exists_continuous_forall_eq_of_ofContMDiffSection P₁ P₂ P₃ P₄ B C
    (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ A₀.isConnectionForm 0 h)
  exact ⟨N, hN, fun c ↦ hL _ _
    (sobolevGaugeFixedLinearizationL_fst_eq_add hs P₁ P₂ P₃ P₄ h hB A₀ c)
    (sobolevGaugeFixedLinearizationL_snd_eq_add hs P₁ P₂ P₃ P₄ h hC A₀ c)⟩

/-- **The gauge-fixed linearization depends continuously on the configuration.** Give the smooth
configurations `c = (A, ψ)` the `H^r` topology, with `dim X = 4 < 2 r`. For `t + 1 ≤ r` the
linearization `ℒ_c : H^r(Λ¹) × H^r(W⁺) → H^t(ℝ ⊕ Λ⁺) × H^t(W⁻)` is continuous in `c` for the
operator norm. -/
theorem continuous_sobolevGaugeFixedLinearizationL (hr : finrank ℝ (CoordinateSpace n) < 2 * r)
    (h : t + (1 : ℕ) ≤ r) :
    Continuous fun c' : MonopoleConfiguration.WithSobolevTopology P₁ P₂ r ↦
      let c := (MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm c'
      s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ c.connection.isConnectionForm c.spinor
        h := by
  obtain ⟨_, ⟨P₀⟩⟩ := exists_squareChartPartition (I := I₀) (F := ℝ →L[ℝ] ℝ)
    (V := fun x : X ↦ Trivial X ℝ x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P₅⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := TwoFormModel.selfDual o hQ b →L[ℝ] ℝ)
    (V := fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x)
  have htr : t ≤ r := by push_cast at h; linarith
  obtain ⟨B, hB⟩ := exists_isSpinorPairing P₀ P₅ P₂ P₃ hr htr
  obtain ⟨C, hC⟩ := exists_isCliffordPairing hs P₁ P₂ P₄ hr htr
  refine continuous_iff_continuousAt.2 fun c₀ ↦ ?_
  -- The connection of `c₀` is the reference connection near `c₀`.
  obtain ⟨N, hN, hL⟩ := exists_continuous_sobolevGaugeFixedLinearizationL_eq hs P₁ P₂ P₃ P₄ h
    hB hC ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm c₀).connection
  exact ((hN.comp (MonopoleConfiguration.isInducing_sobolevCoordinates P₁ P₂ r _).continuous).congr
    fun c ↦ (hL _).symm).continuousAt

/-! ### Open conditions on the linearization -/

/-- A condition `p` on the smooth configurations is open in the `H^r` topology, for
`dim X = 4 < 2 r`, if for all square chart partitions `P₃` and `P₄` defining `H^(r - 1)` it is a
condition `q` on the operators `ℒ_c : H^r → H^(r - 1)` which holds near each `ℒ_c` with `p c`. -/
private theorem isOpen_preimage_setOf_of_sobolevGaugeFixedLinearizationL
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) {p : s.MonopoleConfiguration o hQ b ρ hρ I₀ → Prop}
    (hp : ∀ {n₃ n₄ : ℕ} (P₃ : SquareChartPartition (Fin n₃) I₀ (ℝ × Λ⁺ →L[ℝ] ℝ)
        fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ] DensityBundle I₀ X x)
      (P₄ : SquareChartPartition (Fin n₄) I₀ (o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
        fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x)
      (h : r - 1 + (1 : ℕ) = r),
      ∃ q : (P₁.sobolevSpace r × P₂.sobolevSpace r →L[ℝ]
          P₃.sobolevSpace (r - 1) × P₄.sobolevSpace (r - 1)) → Prop,
        (∀ c, p c ↔ q (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄
          c.connection.isConnectionForm c.spinor h.le)) ∧
        ∀ c, p c → ∀ᶠ L in 𝓝 (s.sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄
          c.connection.isConnectionForm c.spinor h.le), q L) :
    IsOpen ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm ⁻¹' {c | p c}) := by
  obtain ⟨_, ⟨P₃⟩⟩ := exists_squareChartPartition (I := I₀) (F := ℝ × Λ⁺ →L[ℝ] ℝ)
    (V := fun x ↦ (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P₄⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ (-1) x →L[ℝ] DensityBundle I₀ X x)
  have h : r - 1 + (1 : ℕ) = r := by simp
  obtain ⟨q, hpq, hq⟩ := hp P₃ P₄ h
  exact isOpen_iff_eventually.2 fun c hc ↦
    ((continuous_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ hr h.le).continuousAt.eventually
      (hq _ hc)).mono fun c' hc' ↦ (hpq _).2 hc'

/-- **Surjectivity of the gauge-fixed linearization is an open condition**: the smooth
configurations at which `ℒ` is surjective on smooth sections form an open set in the `H^r` topology,
for `dim X = 4 < 2 r`. -/
theorem isOpen_setOf_surjective_gaugeFixedLinearizationSection
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) :
    IsOpen ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm ⁻¹'
      {c | Function.Surjective
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)}) :=
  isOpen_preimage_setOf_of_sobolevGaugeFixedLinearizationL hs P₁ P₂ hr fun P₃ P₄ h ↦
    ⟨fun L ↦ Function.Surjective L,
      fun _ ↦ (s.surjective_sobolevGaugeFixedLinearizationL_iff hs P₁ P₂ P₃ P₄ _ _ h).symm,
      fun _ hc ↦ TauCeti.isOpen_setOf_surjective_of_completeSpace.mem_nhds
        ((s.surjective_sobolevGaugeFixedLinearizationL_iff hs P₁ P₂ P₃ P₄ _ _ h).2 hc)⟩

/-- **Injectivity of the gauge-fixed linearization is an open condition**: the smooth configurations
at which `ℒ` is injective on smooth sections form an open set in the `H^r` topology, for
`dim X = 4 < 2 r`. -/
theorem isOpen_setOf_injective_gaugeFixedLinearizationSection
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) :
    IsOpen ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm ⁻¹'
      {c | Function.Injective
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)}) :=
  isOpen_preimage_setOf_of_sobolevGaugeFixedLinearizationL hs P₁ P₂ hr fun P₃ P₄ h ↦
    ⟨fun L ↦ Function.Injective L,
      fun _ ↦ (s.injective_sobolevGaugeFixedLinearizationL_iff hs P₁ P₂ P₃ P₄ _ _ h.le).symm,
      fun _ hc ↦ (s.isFredholm_sobolevGaugeFixedLinearizationL hs P₁ P₂ P₃ P₄ _ _ h
        ).eventually_injective (T := id) continuousAt_id
          ((s.injective_sobolevGaugeFixedLinearizationL_iff hs P₁ P₂ P₃ P₄ _ _ h.le).2 hc)⟩

/-- **Bijectivity of the gauge-fixed linearization is an open condition**: the nondegenerate smooth
configurations form an open set in the `H^r` topology, for `dim X = 4 < 2 r`. -/
theorem isOpen_setOf_bijective_gaugeFixedLinearizationSection
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) :
    IsOpen ((MonopoleConfiguration.withSobolevTopologyEquiv P₁ P₂ r).symm ⁻¹'
      {c | Function.Bijective
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)}) :=
  (isOpen_setOf_injective_gaugeFixedLinearizationSection hs P₁ P₂ hr).inter
    (isOpen_setOf_surjective_gaugeFixedLinearizationSection hs P₁ P₂ hr)

end TauCeti.SpinCStructure
