/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Proper
public import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Symplectic.AlmostComplex
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The Seiberg–Witten configurations of Sobolev class modulo gauge

Let `M` be a compact connected manifold modelled on `ℝⁿ`, let `W → M` be a complex vector bundle,
for instance the bundle `W⁺` of a `Spinᶜ` structure on a four-manifold, and let `n < 2 s`. The gauge
group `G` of class `H^(s + 1)` (`TauCeti.SeibergWitten.SobolevGaugeGroup`), large gauge
transformations included, acts on the space `H^s(T*M) × H^s(W)` of configurations `(a, ψ)` of class
`H^s`. This file proves that the action is proper, computes the stabilizers, and deduces that the
space of gauge orbits is Hausdorff.

* **Properness.** The logarithmic derivative of a gauge transformation which carries `(a, ψ)` to
  `(a', ψ')` is `(a - a') / 2`. If both configurations converge, so does this one-form, and the
  gauge transformation accumulates because the logarithmic derivative is a proper map on `G`
  (`TauCeti.SeibergWitten.SobolevGaugeGroup.isProperMap_logDeriv`).
* **Stabilizers.** A gauge transformation fixing a configuration has logarithmic derivative zero, so
  it is a constant `z ∈ S¹`; and `z ψ = ψ` forces `z = 1` unless `ψ = 0`. So `G` acts freely on the
  irreducible configurations, those with `ψ ≠ 0`, and the stabilizer of a reducible one is the
  circle of constants.

## Main definitions

* `TauCeti.SeibergWitten.SobolevGaugeGroup.const`: the constant gauge transformations.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.irreducibleConfigurations`: the irreducible
  configurations, as a gauge-invariant subset.

## Main results

* The instances `ProperSMul` of the gauge group on configurations and on the irreducible ones.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.stabilizer_eq_bot`,
  `TauCeti.SeibergWitten.SobolevGaugeGroup.stabilizer_eq_range_const`: the stabilizers.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.t2Space_quotient`,
  `TauCeti.SeibergWitten.SobolevGaugeGroup.t2Space_quotient_irreducibleConfigurations`: the
  quotients of all configurations and of the irreducible ones are Hausdorff.

## References

* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff Real

namespace TauCeti.SeibergWitten

open BundleDistribution SquareChartPartition TauCeti.Manifold CovariantDerivative

section General

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x}
  {B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x} {s : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

namespace SobolevGaugeGroup

/-! ### Constant gauge transformations -/

variable (A s) in
/-- The constant gauge transformations, as a homomorphism from the circle. -/
def const : Circle →* SobolevGaugeGroup A s :=
  (ofSmooth A s).comp
    { toFun := ContMDiffMap.const
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

/-- The gauge transformation of `z` is that of the constant map with value `z`. -/
theorem const_apply (z : Circle) : const A s z = ofSmooth A s (ContMDiffMap.const z) :=
  (rfl)

/-- Distinct constants are distinct gauge transformations. -/
theorem const_injective [Nonempty M] : Function.Injective (const A s) := fun z w h ↦ by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  exact congrArg (fun v : C^∞⟮I₀, M; 𝓡 1, Circle⟯ ↦ v x₀) (ofSmooth_injective h)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, ContinuousConstSMul ℂ (W x)] [FiberBundle F W] [VectorBundle ℝ F W] [VectorBundle ℂ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, CoordinateSpace n)]
  {C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x}
  [hs : Fact (finrank ℝ (CoordinateSpace n) < 2 * s)]

/-- A constant `z = x + i y` acts on spinors by `ψ ↦ x ψ + y i ψ`, and trivially on one-forms. -/
theorem const_smul (z : Circle) (p : B.sobolevSpace s × C.sobolevSpace s) :
    const A s z • p =
      (p.1, (z : ℂ).re • p.2 + (z : ℂ).im • C.sobolevComplexStructureL s p.2) := by
  rw [const_apply, ofSmooth_smul, sobolevCircleTransform_apply, sobolevCircleLogDeriv_def,
    ContMDiffMap.circleLogDeriv_const, map_zero, map_zero, smul_zero, sub_zero]
  refine congrArg (Prod.mk _) ((C.denseRange_ofContMDiffSection s).induction_on
    (p := fun ψ ↦ C.sobolevSpaceMapEquiv C (ContMDiffMap.const z).circleSMulSectionEquiv s ψ =
      (z : ℂ).re • ψ + (z : ℂ).im • C.sobolevComplexStructureL s ψ) p.2
    (isClosed_eq (ContinuousLinearEquiv.continuous _) ((continuous_const_smul _).add
      ((continuous_const_smul _).comp (C.sobolevComplexStructureL s).continuous))) fun σ ↦ ?_)
  have hσ : (ContMDiffMap.const z).circleSMulSectionEquiv σ = (z : ℂ).re • σ +
      (z : ℂ).im • ContMDiffSection.clmApply ⟨_, contMDiff_smulIEquiv_bundle⟩ σ := by
    ext x
    simp only [ContMDiffMap.circleSMulSectionEquiv_apply, ContMDiffMap.const_apply,
      ContMDiffSection.coe_add, ContMDiffSection.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContMDiffSection.clmApply_apply, ContMDiffSection.coeFn_mk, ContinuousLinearEquiv.coe_coe,
      Complex.smulIEquiv_apply]
    have h (w : ℂ) (v : W x) : w • v = w.re • v + w.im • Complex.I • v := by
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
        simp [Complex.real_smul]
      conv_lhs => rw [hw, add_smul, smul_assoc, smul_assoc, one_smul]
    exact h _ _
  rw [sobolevSpaceMapEquiv_ofContMDiffSection, sobolevComplexStructureL_ofContMDiffSection, hσ,
    map_add, map_smul, map_smul]

/-- A constant `z ≠ 1` fixes no nonzero spinor. -/
private theorem eq_one_of_const_smul_eq {z : Circle} {p : B.sobolevSpace s × C.sobolevSpace s}
    (hp : p.2 ≠ 0) (h : const A s z • p = p) : z = 1 := by
  rw [const_smul] at h
  -- `p.2` and `i p.2` are linearly independent.
  have h₁ : ((z : ℂ).re - 1) • p.2 + (z : ℂ).im • AlmostComplexStructure.ofLinearMap
      (C.sobolevComplexStructureL s) (fun _ ↦ sobolevComplexStructureL_sobolevComplexStructureL _)
        p.2 = 0 := by
    rw [AlmostComplexStructure.ofLinearMap_apply, sub_smul, one_smul, sub_add_eq_add_sub]
    exact sub_eq_zero.2 (congrArg Prod.snd h)
  have hz := LinearIndependent.pair_iff.1
    ((AlmostComplexStructure.ofLinearMap _ _).linearIndependent_pair hp) _ _ h₁
  exact Circle.ext (Complex.ext (by simpa [sub_eq_zero] using hz.1) (by simpa using hz.2))

/-! ### Irreducible configurations -/

/-- Gauge transformations preserve the reducible configurations, those with zero spinor. -/
@[simp]
theorem smul_snd_eq_zero_iff {g : SobolevGaugeGroup A s}
    {p : B.sobolevSpace s × C.sobolevSpace s} : (g • p).2 = 0 ↔ p.2 = 0 := by
  have key (g : SobolevGaugeGroup A s) (p : B.sobolevSpace s × C.sobolevSpace s) (hp : p.2 = 0) :
      (g • p).2 = 0 := by
    have hv (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯) (q : B.sobolevSpace s × C.sobolevSpace s)
        (hq : q.2 = 0) : (sobolevCircleTransform B C s v q).2 = 0 := by
      simp only [sobolevCircleTransform_apply, hq, map_zero]
    obtain ⟨v, f, rfl⟩ := exists_eq_ofSmooth_mul_exp g
    rw [mul_smul, exp_smul, ofSmooth_smul]
    refine hv v _ ((denseRange_smoothToSobolev A (s + 1)).induction_on
      (p := fun f ↦ (sobolevGaugeTransform A B C hs.out f p).2 = 0) f
      (isClosed_eq (((contDiff_sobolevGaugeTransform (k := 0) A B C hs.out).continuous.comp
        (Continuous.prodMk_left p)).snd) continuous_const) fun g ↦ ?_)
    rw [← sobolevCircleTransform_circleExp]
    exact hv _ p hp
  exact ⟨fun h ↦ by simpa using key g⁻¹ _ h, key g p⟩

variable (A B s C) in
/-- **The irreducible configurations** of class `H^s`, those with nonzero spinor, as a subset
invariant under the gauge group. -/
def irreducibleConfigurations :
    SubMulAction (SobolevGaugeGroup A s) (B.sobolevSpace s × C.sobolevSpace s) where
  carrier := {p | p.2 ≠ 0}
  smul_mem' _ _ hp := smul_snd_eq_zero_iff.not.2 hp

/-- A configuration is irreducible when its spinor is not zero. -/
@[simp]
theorem mem_irreducibleConfigurations {p : B.sobolevSpace s × C.sobolevSpace s} :
    p ∈ irreducibleConfigurations A B s C ↔ p.2 ≠ 0 :=
  Iff.rfl

/-- The irreducible configurations are open. -/
theorem isOpen_irreducibleConfigurations :
    IsOpen (irreducibleConfigurations A B s C : Set (B.sobolevSpace s × C.sobolevSpace s)) :=
  isOpen_ne.preimage continuous_snd

end SobolevGaugeGroup

end General

section Connected

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x}
  {B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x} {s : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

namespace SobolevGaugeGroup

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, ContinuousConstSMul ℂ (W x)] [FiberBundle F W] [VectorBundle ℝ F W] [VectorBundle ℂ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, CoordinateSpace n)]
  {C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x}
  [hs : Fact (finrank ℝ (CoordinateSpace n) < 2 * s)]

/-! ### Properness of the action -/

variable [PathConnectedSpace M]

/-- **The gauge group acts properly on configurations.** -/
instance : ProperSMul (SobolevGaugeGroup A s) (B.sobolevSpace s × C.sobolevSpace s) := by
  refine properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.2
    ⟨inferInstance, fun 𝒰 p₁ p₂ h ↦ ?_⟩
  have h₁ : Filter.Tendsto (fun q : SobolevGaugeGroup A s × (B.sobolevSpace s × C.sobolevSpace s) ↦
      (q.1 • q.2).1) 𝒰 (nhds p₁.1) := (continuous_fst.fst.tendsto (p₁, p₂)).comp h
  have h₂ : Filter.Tendsto (fun q : SobolevGaugeGroup A s × (B.sobolevSpace s × C.sobolevSpace s) ↦
      q.2.1) 𝒰 (nhds p₂.1) := (continuous_snd.fst.tendsto (p₁, p₂)).comp h
  -- The logarithmic derivative of `g` is `(a - a') / 2` for `g (a, ψ) = (a', ψ')`.
  have hlog : Filter.Tendsto (fun q : SobolevGaugeGroup A s ×
      (B.sobolevSpace s × C.sobolevSpace s) ↦ logDeriv B q.1) 𝒰
        (nhds (.ofAdd ((2 : ℝ)⁻¹ • (p₂.1 - p₁.1)))) := by
    refine ((continuous_ofAdd.tendsto _).comp ((h₂.sub h₁).const_smul (2 : ℝ)⁻¹)).congr fun q ↦ ?_
    simp only [Function.comp_apply, smul_fst, sub_sub_cancel]
    rw [inv_smul_smul₀ two_ne_zero, ofAdd_toAdd]
  obtain ⟨g, -, hg⟩ := (isProperMap_iff_ultrafilter.1 (isProperMap_logDeriv (B := B))).2
    (𝒰 := 𝒰.map Prod.fst) (Filter.tendsto_map'_iff.2 hlog)
  exact ⟨g, hg⟩

/-- **The quotient of the configurations by the gauge group is Hausdorff.** -/
instance t2Space_quotient : T2Space (MulAction.orbitRel.Quotient (SobolevGaugeGroup A s)
    (B.sobolevSpace s × C.sobolevSpace s)) :=
  t2Space_quotient_mulAction_of_properSMul

/-! ### Stabilizers -/

/-- A gauge transformation fixing a configuration is constant. -/
private theorem exists_eq_const_of_smul_eq {g : SobolevGaugeGroup A s}
    {p : B.sobolevSpace s × C.sobolevSpace s} (h : g • p = p) : ∃ z, g = const A s z := by
  refine (logDeriv_eq_one_iff (B := B)).1 (toAdd_eq_zero.1 ?_)
  have h₁ := (smul_fst g p).symm.trans (congrArg Prod.fst h)
  exact (smul_eq_zero.1 (sub_eq_self.1 h₁)).resolve_left two_ne_zero

/-- **The stabilizer of an irreducible configuration is trivial.** -/
theorem stabilizer_eq_bot {p : B.sobolevSpace s × C.sobolevSpace s} (hp : p.2 ≠ 0) :
    MulAction.stabilizer (SobolevGaugeGroup A s) p = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  obtain ⟨z, rfl⟩ := exists_eq_const_of_smul_eq hg
  rw [eq_one_of_const_smul_eq hp hg, map_one]

/-- **The stabilizer of a reducible configuration is the constant circle.** -/
theorem stabilizer_eq_range_const {p : B.sobolevSpace s × C.sobolevSpace s} (hp : p.2 = 0) :
    MulAction.stabilizer (SobolevGaugeGroup A s) p = (const A s).range := by
  refine le_antisymm (fun g hg ↦ ?_) ?_
  · obtain ⟨z, rfl⟩ := exists_eq_const_of_smul_eq hg
    exact ⟨z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    rw [MulAction.mem_stabilizer_iff, const_smul, hp, map_zero, smul_zero, smul_zero, add_zero,
      ← hp]

/-- The gauge group acts freely on the irreducible configurations. -/
theorem stabilizer_irreducibleConfigurations_eq_bot (p : irreducibleConfigurations A B s C) :
    MulAction.stabilizer (SobolevGaugeGroup A s) p = ⊥ := by
  rw [SubMulAction.stabilizer_of_subMul, stabilizer_eq_bot p.property]

/-- **The gauge group acts properly on the irreducible configurations.** -/
instance : ProperSMul (SobolevGaugeGroup A s) (irreducibleConfigurations A B s C) :=
  Topology.IsEmbedding.subtypeVal.properSMul fun _ _ ↦ rfl

/-- **The quotient of the irreducible configurations by the gauge group is Hausdorff.** -/
instance t2Space_quotient_irreducibleConfigurations :
    T2Space (MulAction.orbitRel.Quotient (SobolevGaugeGroup A s)
      (irreducibleConfigurations A B s C)) :=
  t2Space_quotient_mulAction_of_properSMul

end SobolevGaugeGroup

end Connected

end TauCeti.SeibergWitten
