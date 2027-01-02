/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.DerivedAction
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Integrable
public import TauCeti.RepresentationTheory.Automorphic.Smoothing.Basic
public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Measurable
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.RepresentationTheory.Automorphic.Smoothing.Deriv

/-!
# Smoothing is continuous on functions of uniform moderate growth

Let `G` be a second countable real Lie group and `Gf` a topological group, with
left-invariant measures `μ` and `m`, where `m` is s-finite and finite on compact sets. Let `K` be a
height on `G × Gf` such that some negative power of `K (·, 1)` is `μ`-integrable, and `Γ` a subgroup
of `G × Gf`, for instance the group of rational points of a reductive group. An adelic Schwartz
function `Φ` acts on a function `f` of uniform moderate growth by
`(R(Φ) f) x = ∫ p, Φ p * f (x * p) ∂(μ.prod m)`. This file proves that `R(Φ) f` depends continuously
on both `Φ` and `f`, for `Φ` of a fixed compact support and open level `J'` in the finite variable,
and `f` of a fixed level `J` and a fixed exponent `N`. The result has level `J'` and the same
exponent `N`.

The reason is the estimate `p_u(R(Φ) f) ≤ A * ∫ K ^ k * ‖u · Φ‖ * p_1(f)` for every `u` in the
enveloping algebra, where `A` and `k` do not depend on `u`, `Φ` and `f`. All derivatives fall on
`Φ`, so on the right only the supremum of `‖f‖ / K ^ N` occurs. The integral is a continuous
seminorm of `Φ`.

## Main definitions

* `TauCeti.UniformGrowthStage.smoothing`: the operators `R(Φ)` on the stages, a bilinear map.

## Main results

* `TauCeti.AdelicSchwartzFunction.smoothing_mem_uniformGrowthStage`: `R(Φ) φ` lies in the
  stage of the level `J` and the exponent `N` if `Φ` is left invariant under `J` in the finite
  variable and `φ = O(K ^ N)` is a left `Γ`-invariant measurable function.
* `TauCeti.AdelicSchwartzFunction.smoothing_mem_uniformModerateGrowth`: `R(Φ) φ` has uniform
  moderate growth, for every left `Γ`-invariant measurable function `φ` of moderate growth.
* `TauCeti.UniformGrowthStage.exists_forall_seminorm_smoothing_le`: the estimate.
* `TauCeti.UniformGrowthStage.continuous_smoothing`: joint continuity.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.5.8, eq. (2.5.8.6), p. 18.
-/

public section

noncomputable section

open Asymptotics MeasureTheory TopologicalSpace
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open adelicSmoothFunctions
open _root_.TauCeti.UniversalEnvelopingAlgebra (representation)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf]
  {K : GroupHeight (G × Gf)} {Γ : Subgroup (G × Gf)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup Gf] [MeasurableSpace Gf] [BorelSpace Gf]

variable [FiniteDimensional ℝ E] [I.Boundaryless] {μ : Measure G} [μ.IsMulLeftInvariant]
  {m : Measure Gf} [SFinite m] [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant]
  (hK : K.restrictFst.HasIntegrableInvPow μ)

/-- **Smoothing turns moderate growth into uniform moderate growth**, with the same exponent. If `Φ`
is left invariant in the finite variable under `J`, and `φ = O(K ^ N)` is left invariant under `Γ`,
then `R(Φ) φ` lies in the stage of the level `J` and the exponent `N`. -/
theorem AdelicSchwartzFunction.smoothing_mem_uniformGrowthStage
    (Φ : AdelicSchwartzFunction I K.restrictFst Gf) {φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)}
    {J : Subgroup Gf} {N : ℝ} (hJ : ∀ u ∈ J, ∀ g h, Φ (g, u * h) = Φ (g, h))
    (hΓ : ∀ γ ∈ Γ, ∀ x, φ.val (γ * x) = φ.val x) (hN : φ.val =O[⊤] fun p ↦ K p ^ N) :
    smoothing hK Φ φ ∈ uniformGrowthStage I K Γ J N :=
  mem_uniformGrowthStage.2 ⟨smoothing_mem_level hK Φ φ hJ, smoothing_mem_leftInvariant hK Φ φ hΓ,
    mem_uniformGrowth.2 (isBigO_representation_smoothing hK Φ φ hN)⟩

/-- **Smoothing turns moderate growth into uniform moderate growth**: if `φ` is a measurable left
`Γ`-invariant function of moderate growth, then `R(Φ) φ` is a left `Γ`-invariant function of uniform
moderate growth, for every adelic Schwartz function `Φ`. -/
theorem AdelicSchwartzFunction.smoothing_mem_uniformModerateGrowth
    (Φ : AdelicSchwartzFunction I K.restrictFst Gf) {φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)}
    (hΓ : ∀ γ ∈ Γ, ∀ x, φ.val (γ * x) = φ.val x) :
    smoothing hK Φ φ ∈ uniformModerateGrowth I K Γ := by
  obtain ⟨N, -, hN⟩ := (GroupHeight.mem_moderateGrowthSubmodule.1 φ.property).2.isBigO
  obtain ⟨J, hJ⟩ := Φ.exists_openSubgroup_forall_eq
  exact uniformGrowthStage_le_uniformModerateGrowth
    (smoothing_mem_uniformGrowthStage hK Φ (fun u hu g h ↦ (hJ u hu g h).1) hΓ hN)

namespace UniformGrowthStage

variable {C : Compacts Gf} {J : Subgroup Gf} {J' : OpenSubgroup Gf} {N : ℝ}

private theorem smoothing_mem
    (φ : adelicSchwartzStage I K.restrictFst (C : Set Gf) (J' : Subgroup Gf))
    (f : UniformGrowthStage I K Γ J N) :
    AdelicSchwartzFunction.smoothing hK (.ofStage C J' φ)
      (toModerateGrowth I K Γ J N (μ.prod m) f) ∈ uniformGrowthStage I K Γ J'.toSubgroup N := by
  obtain ⟨-, hΓ, hN⟩ := mem_uniformGrowthStage.1 (toSmooth_mem f)
  refine AdelicSchwartzFunction.smoothing_mem_uniformGrowthStage hK _ (fun u hu g h ↦ ?_)
    (by simpa using mem_leftInvariant_iff.1 hΓ) (by simpa using mem_uniformGrowth.1 hN 1)
  simp [(mem_biInvariantSupportedIn.1 φ.property).2.mul_left h hu]

variable (Γ m J N C J') in
/-- **Smoothing on the stages**: `R(Φ) f`, for an adelic Schwartz function `Φ` of the compact
support `C` and the open level `J'` in the finite variable and a function `f` of level `J` and
exponent `N`. It has level `J'` and exponent `N`. -/
def smoothing : adelicSchwartzStage I K.restrictFst (C : Set Gf) (J' : Subgroup Gf) →ₗ[ℂ]
    UniformGrowthStage I K Γ J N →ₗ[ℂ] UniformGrowthStage I K Γ J'.toSubgroup N :=
  LinearMap.mk₂ ℂ (fun φ f ↦ .mk _ (smoothing_mem (m := m) hK φ f))
    (fun _ _ _ ↦ ext <| by simp) (fun _ _ _ ↦ ext <| by simp)
    (fun _ _ _ ↦ ext <| by simp) (fun _ _ _ ↦ ext <| by simp)

variable (m)

/-- On the underlying smooth functions `R(Φ)` is `TauCeti.AdelicSchwartzFunction.smoothing`. -/
theorem toSmooth_smoothing
    (φ : adelicSchwartzStage I K.restrictFst (C : Set Gf) (J' : Subgroup Gf))
    (f : UniformGrowthStage I K Γ J N) :
    toSmooth I K Γ J'.toSubgroup N (smoothing Γ m hK C J J' N φ f) =
      AdelicSchwartzFunction.smoothing hK (.ofStage C J' φ)
        (toModerateGrowth I K Γ J N (μ.prod m) f) := by
  rw [smoothing, LinearMap.mk₂_apply, toSmooth_mk]

/-- The values of `R(Φ) f` are `∫ p, Φ p * f (x * p) ∂(μ.prod m)`. -/
@[simp]
theorem toSmooth_smoothing_apply
    (φ : adelicSchwartzStage I K.restrictFst (C : Set Gf) (J' : Subgroup Gf))
    (f : UniformGrowthStage I K Γ J N) (x : G × Gf) :
    (toSmooth I K Γ J'.toSubgroup N (smoothing Γ m hK C J J' N φ f)).val x =
      ∫ p, φ.val p.2 p.1 * (toSmooth I K Γ J N f).val (x * p) ∂μ.prod m := by
  simp [toSmooth_smoothing]

variable (I K) in
/-- **The seminorms of a smoothed function.** For every exponent `N` there are a constant `A` and a
natural number `k` such that `p_u(R(Φ) f) ≤ A * ∫ K ^ k * ‖u · Φ‖ * p_1(f)`, for all `Γ`, supports
and levels, all `Φ` and `f`, and every `u` in the enveloping algebra, which acts on `Φ` through the
derivative of left translation. In particular no derivative of `f` occurs. -/
theorem exists_forall_seminorm_smoothing_le (N : ℝ) :
    ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧ ∀ (Γ : Subgroup (G × Gf)) (C : Compacts Gf) (J : Subgroup Gf)
      (J' : OpenSubgroup Gf) (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
      (φ : adelicSchwartzStage I K.restrictFst (C : Set Gf) (J' : Subgroup Gf))
      (f : UniformGrowthStage I K Γ J N),
      seminorm u (smoothing Γ m hK C J J' N φ f) ≤
        A * AdelicSchwartzFunction.integralSeminorm I m hK k (UniversalEnvelopingAlgebra.lift ℂ
          (AdelicSchwartzFunction.leftDerivedAction I Gf _) u (.ofStage C J' φ)) *
            seminorm 1 f := by
  obtain ⟨A, k, hA, h⟩ :=
    AdelicSchwartzFunction.exists_forall_norm_smoothing_le_integral I m hK N
  refine ⟨A, k, hA, fun Γ C J J' u φ f ↦ (seminorm_le_iff _ _).2 fun x ↦ ?_⟩
  have hf (p : G × Gf) :
      ‖(toModerateGrowth I K Γ J N (μ.prod m) f).val p‖ ≤ seminorm 1 f * K p ^ N := by
    simpa using norm_representation_le 1 f p
  rw [toSmooth_smoothing, AdelicSchwartzFunction.representation_smoothing,
    AdelicSchwartzFunction.integralSeminorm_apply]
  exact h _ _ _ hf x

variable (Γ C J J' N) in
/-- **Smoothing is jointly continuous on the stages**: `R(Φ) f` depends continuously on the pair of
an adelic Schwartz function `Φ`, of fixed compact support and open level in the finite variable, and
a function `f` of uniform moderate growth, of fixed level and exponent. -/
theorem continuous_smoothing :
    Continuous fun p : adelicSchwartzStage I K.restrictFst (C : Set Gf) (J' : Subgroup Gf) ×
      UniformGrowthStage I K Γ J N ↦ smoothing Γ m hK C J J' N p.1 p.2 := by
  obtain ⟨A, k, hA, h⟩ := exists_forall_seminorm_smoothing_le I K m hK N
  have hS := adelicSchwartzStage.withSeminorms (I := I) (H := K.restrictFst) C.isCompact J'.isOpen
  refine hS.continuous_bilinear_of_seminorm_le (withSeminorms I K Γ J N)
    (withSeminorms I K Γ J'.toSubgroup N) (smoothing Γ m hK C J J' N) fun u ↦ ?_
  let q := (AdelicSchwartzFunction.integralSeminorm I m hK k).comp
    (UniversalEnvelopingAlgebra.lift ℂ (AdelicSchwartzFunction.leftDerivedAction I Gf _) u ∘ₗ
      AdelicSchwartzFunction.ofStage C J')
  have hq : Continuous q := by
    rw [Seminorm.coe_comp, LinearMap.coe_comp]
    exact (AdelicSchwartzFunction.continuous_integralSeminorm I m hK k).comp
      ((AdelicSchwartzFunction.continuous_lift_leftDerivedAction u).comp
        (AdelicSchwartzFunction.continuous_ofStage C J'))
  obtain ⟨s, b, -, hb⟩ := Seminorm.bound_sum_of_continuous hS q hq
  refine ⟨s, {1}, A * b, fun φ f ↦ ?_⟩
  rw [Finset.sum_singleton, seminormFamily_apply, seminormFamily_apply, mul_assoc A]
  refine (h Γ C J J' u φ f).trans ?_
  gcongr
  simpa [q, NNReal.smul_def] using Seminorm.le_def.1 hb φ

end UniformGrowthStage

end TauCeti
