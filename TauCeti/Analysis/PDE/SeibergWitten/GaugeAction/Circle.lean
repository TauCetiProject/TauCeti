/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Sobolev
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CircleSMul
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Equiv
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Smooth circle-valued maps acting on Sobolev configurations

Let `M` be a compact manifold modelled on `ℝⁿ` and `W → M` a complex vector bundle, for instance the
bundle `W⁺` of a `Spinᶜ` structure on a four-manifold. A smooth circle-valued map `v` acts on the
pairs `(a, ψ)` of a one-form and a section of `W` of class `H^s` by

`v · (a, ψ) = (a - 2 λ_v, v ψ)`,   `λ_v = -i dlog v`,

which is the change of a connection `A₀ + i a` of the determinant line and of a spinor under the
gauge transformation `v`. The maps `v` need not be exponentials: they represent every component of
the gauge group. This file constructs the action, for every real `s`, and compares it with the
action of `e^{i f}`, for `f` of class `H^(s + 1)` and `n < 2 s`, of
`TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Sobolev`: the two agree on `e^{i g}` for smooth `g`,
and they commute.

## Main definitions

* `TauCeti.SeibergWitten.sobolevCircleLogDeriv`: the class of `λ_v` in `H^s(T*M)`.
* `TauCeti.SeibergWitten.sobolevCircleTransform`: the action `(a, ψ) ↦ (a - 2 λ_v, v ψ)`.

## Main results

* `TauCeti.SeibergWitten.sobolevCircleTransform_mul`: the group law.
* `TauCeti.SeibergWitten.sobolevCircleTransform_circleExp`: the action of `e^{i g}`, `g` smooth.
* `TauCeti.SeibergWitten.sobolevCircleTransform_sobolevGaugeTransform_comm`: the actions of `v` and
  `e^{i f}` commute.

## References

* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SeibergWitten

open BundleDistribution SquareChartPartition TauCeti.Manifold CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [FiberBundle F W] [VectorBundle ℝ F W] [VectorBundle ℂ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (s : ℝ)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### The logarithmic derivative -/

/-- **The logarithmic derivative of a smooth circle-valued map in `H^s`**: the element of
`H^s(T*M)` of the smooth one-form `λ_v = -i dlog v`. -/
def sobolevCircleLogDeriv (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯) : B.sobolevSpace s :=
  B.ofContMDiffSection s (SmoothForm.degreeOneEquiv v.circleLogDeriv)

/-- The logarithmic derivative in `H^s(T*M)` is the class of the smooth section `λ_v`. -/
theorem sobolevCircleLogDeriv_def (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯) :
    sobolevCircleLogDeriv B s v =
      B.ofContMDiffSection s (SmoothForm.degreeOneEquiv v.circleLogDeriv) :=
  (rfl)

/-- The logarithmic derivative turns products into sums. -/
@[simp]
theorem sobolevCircleLogDeriv_mul (v w : C^∞⟮I₀, M; 𝓡 1, Circle⟯) :
    sobolevCircleLogDeriv B s (v * w) =
      sobolevCircleLogDeriv B s v + sobolevCircleLogDeriv B s w := by
  simp only [sobolevCircleLogDeriv_def, ContMDiffMap.circleLogDeriv_mul, map_add]

/-- The logarithmic derivative of the constant map `1` vanishes. -/
@[simp]
theorem sobolevCircleLogDeriv_one : sobolevCircleLogDeriv B s 1 = 0 := by
  rw [sobolevCircleLogDeriv_def, ContMDiffMap.circleLogDeriv_one, map_zero, map_zero]

/-- The logarithmic derivative of a constant map vanishes. -/
@[simp]
theorem sobolevCircleLogDeriv_const (z : Circle) :
    sobolevCircleLogDeriv B s (ContMDiffMap.const z) = 0 := by
  rw [sobolevCircleLogDeriv_def, ContMDiffMap.circleLogDeriv_const, map_zero, map_zero]

/-- The logarithmic derivative of `e^{i g}` is `dg`. -/
theorem sobolevCircleLogDeriv_circleExp (g : C^∞⟮I₀, M; ℝ⟯) :
    sobolevCircleLogDeriv B s g.circleExp = (CovariantDerivative.trivial (I := I₀) (M := M)
      ℝ).sobolevCovariantDerivativeCLM A B le_rfl (smoothToSobolev A (s + 1) g) := by
  rw [sobolevCircleLogDeriv_def, smoothToSobolev_apply,
    sobolevCovariantDerivativeCLM_ofContMDiffSection, ContMDiffMap.circleLogDeriv_circleExp]
  refine congrArg _ (ContMDiffSection.ext fun x ↦ ?_)
  refine (SmoothForm.degreeOneEquiv_mextDerivₗ _ x).trans ?_
  simp [trivial_apply]

/-! ### The action on configurations -/

/-- **The action of a smooth circle-valued map** `v` on configurations of class `H^s`:
`v · (a, ψ) = (a - 2 λ_v, v ψ)`. -/
def sobolevCircleTransform (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯)
    (p : B.sobolevSpace s × C.sobolevSpace s) : B.sobolevSpace s × C.sobolevSpace s :=
  (p.1 - (2 : ℝ) • sobolevCircleLogDeriv B s v,
    C.sobolevSpaceMapEquiv C v.circleSMulSectionEquiv s p.2)

/-- The defining formula `v · (a, ψ) = (a - 2 λ_v, v ψ)`. -/
theorem sobolevCircleTransform_apply (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯)
    (p : B.sobolevSpace s × C.sobolevSpace s) :
    sobolevCircleTransform B C s v p = (p.1 - (2 : ℝ) • sobolevCircleLogDeriv B s v,
      C.sobolevSpaceMapEquiv C v.circleSMulSectionEquiv s p.2) :=
  (rfl)

/-- A smooth circle-valued map acts by a continuous transformation. -/
theorem continuous_sobolevCircleTransform (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯) :
    Continuous (sobolevCircleTransform B C s v) :=
  (continuous_fst.sub continuous_const).prodMk
    ((C.sobolevSpaceMapEquiv C v.circleSMulSectionEquiv s).continuous.comp continuous_snd)

/-- The constant map `1` acts trivially. -/
@[simp]
theorem sobolevCircleTransform_one (p : B.sobolevSpace s × C.sobolevSpace s) :
    sobolevCircleTransform B C s 1 p = p := by
  rw [sobolevCircleTransform_apply, ContMDiffMap.circleSMulSectionEquiv_one,
    sobolevSpaceMapEquiv_refl, sobolevCircleLogDeriv_one, smul_zero, sub_zero,
    ContinuousLinearEquiv.refl_apply]

/-- **The group law**: `v w` acts as `w` followed by `v`. -/
theorem sobolevCircleTransform_mul (v w : C^∞⟮I₀, M; 𝓡 1, Circle⟯)
    (p : B.sobolevSpace s × C.sobolevSpace s) :
    sobolevCircleTransform B C s (v * w) p =
      sobolevCircleTransform B C s v (sobolevCircleTransform B C s w p) := by
  simp only [sobolevCircleTransform_apply]
  rw [ContMDiffMap.circleSMulSectionEquiv_mul, ← C.sobolevSpaceMapEquiv_trans C,
    sobolevCircleLogDeriv_mul, smul_add, sub_add_eq_sub_sub_swap, ContinuousLinearEquiv.trans_apply]

variable {s} [∀ x, ContinuousConstSMul ℂ (W x)]

/-- The two definitions of the action of `e^{i g}`, for smooth `g`, agree. -/
theorem sobolevCircleTransform_circleExp (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (g : C^∞⟮I₀, M; ℝ⟯) :
    sobolevCircleTransform B C s g.circleExp =
      sobolevGaugeTransform A B C hs (smoothToSobolev A (s + 1) g) := by
  refine ((B.denseRange_ofContMDiffSection s).prodMap
    (C.denseRange_ofContMDiffSection s)).equalizer
    (continuous_sobolevCircleTransform B C s _) ?_ (funext fun ⟨η, σ⟩ ↦ ?_)
  · exact (contDiff_sobolevGaugeTransform (k := 0) A B C hs).continuous.comp
      (Continuous.prodMk_right _)
  · simp only [Function.comp_apply, Prod.map_apply]
    rw [smoothToSobolev_apply, sobolevGaugeTransform_ofContMDiffSection A B C hs _ _
      (ζ := g.circleExp.circleSMulSectionEquiv σ) (fun x ↦ by simp [Circle.coe_exp]),
      sobolevCircleTransform_apply, sobolevSpaceMapEquiv_ofContMDiffSection, map_sub, map_smul,
      sobolevCircleLogDeriv_circleExp A, smoothToSobolev_apply,
      sobolevCovariantDerivativeCLM_ofContMDiffSection]

/-- The actions of a smooth circle-valued map and of `e^{i f}` commute. -/
theorem sobolevCircleTransform_sobolevGaugeTransform_comm
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯)
    (f : A.sobolevSpace (s + 1)) (p : B.sobolevSpace s × C.sobolevSpace s) :
    sobolevCircleTransform B C s v (sobolevGaugeTransform A B C hs f p) =
      sobolevGaugeTransform A B C hs f (sobolevCircleTransform B C s v p) := by
  have hc := (contDiff_sobolevGaugeTransform (k := 0) A B C hs).continuous
  refine (denseRange_smoothToSobolev A (s + 1)).induction_on
    (p := fun f ↦ sobolevCircleTransform B C s v (sobolevGaugeTransform A B C hs f p) =
      sobolevGaugeTransform A B C hs f (sobolevCircleTransform B C s v p)) f
    (isClosed_eq ((continuous_sobolevCircleTransform B C s v).comp
      (hc.comp (Continuous.prodMk_left p))) (hc.comp (Continuous.prodMk_left _))) fun g ↦ ?_
  rw [← sobolevCircleTransform_circleExp, ← sobolevCircleTransform_mul, mul_comm,
    sobolevCircleTransform_mul]

end SeibergWitten

end TauCeti
