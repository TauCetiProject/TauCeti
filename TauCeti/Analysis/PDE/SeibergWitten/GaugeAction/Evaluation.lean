/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Group
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Sobolev gauge transformations as continuous circle-valued maps

Let `M` be a compact manifold of dimension `n`, and let `G` be the gauge group of class `H^(s + 1)`
of the Seiberg–Witten equations (`TauCeti.SeibergWitten.SobolevGaugeGroup`). It is defined as a
quotient, of formal products `v e^{i f}` of a smooth circle-valued map `v` and the exponential of a
function `f` of class `H^(s + 1)`. For `n < 2 (s + 1)` the function `f` is continuous by the Sobolev
embedding, so `v e^{i f}` is a continuous map from `M` to the circle. This file proves that the
resulting homomorphism

`G → C(M, S¹)`,   `v e^{i f} ↦ (x ↦ v x · exp (i f x))`,

is continuous and injective: the elements of `G` are functions on `M`. In particular a gauge
transformation has a value at each point, which depends continuously on it.

Injectivity is a regularity statement. If `v e^{i f} = 1` as functions, then `e^{i f} = v⁻¹` is
smooth, and as `t ↦ e^{i t}` is a local diffeomorphism, the continuous function `f` is smooth. So
`(v, f)` is one of the relations that define `G`.

## Main definitions

* `TauCeti.SeibergWitten.SobolevGaugeGroup.toContinuousMap`: the gauge transformations of class
  `H^(s + 1)` as continuous circle-valued maps.

## Main results

* `TauCeti.SeibergWitten.SobolevGaugeGroup.toContinuousMap_injective`: a gauge transformation is
  determined by its values.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.continuous_toContinuousMap`: convergence in the gauge
  group implies uniform convergence.

## References

* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten.SobolevGaugeGroup

open SquareChartPartition TauCeti.Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {ι : Type*} [Fintype ι]
  {A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x} {s : ℝ}
  (hs : finrank ℝ (CoordinateSpace n) < 2 * (s + 1))

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (A) in
/-- **Gauge transformations of class `H^(s + 1)` as continuous circle-valued maps**, for
`dim M < 2 (s + 1)`: the map `v e^{i f}` has the value `v x · exp (i f x)` at `x`. -/
def toContinuousMap : SobolevGaugeGroup A s →* C(M, Circle) :=
  lift
    { toFun := fun v ↦ ⟨v, v.contMDiff.continuous⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
    { toFun := fun f ↦ ⟨fun x ↦ Circle.exp (A.continuousSection hs f.toAdd x), by
        exact Circle.exp.continuous.comp
          ((A.continuous_continuousSection_trivial hs).comp (Continuous.prodMk_right f.toAdd))⟩
      map_one' := ContinuousMap.ext fun x ↦ by simp
      map_mul' := fun f g ↦ ContinuousMap.ext fun x ↦ by simp [Circle.exp_add] }
    (fun _ _ ↦ .all _ _)
    (fun g ↦ ContinuousMap.ext fun x ↦ (g.circleExp_apply x).trans <| by simp)

/-- The values of a smooth gauge transformation. -/
@[simp]
theorem toContinuousMap_ofSmooth_apply (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯) (x : M) :
    toContinuousMap A hs (ofSmooth A s v) x = v x :=
  congrArg (fun u : C(M, Circle) ↦ u x) (lift_ofSmooth _ _ _ _ v)

/-- The values of the gauge transformation `e^{i f}`. -/
@[simp]
theorem toContinuousMap_exp_apply (f : Multiplicative (A.sobolevSpace (s + 1))) (x : M) :
    toContinuousMap A hs (exp A s f) x = Circle.exp (A.continuousSection hs f.toAdd x) :=
  congrArg (fun u : C(M, Circle) ↦ u x) (lift_exp _ _ _ _ f)

/-- The values of a constant gauge transformation. -/
@[simp]
theorem toContinuousMap_const_apply (z : Circle) (x : M) :
    toContinuousMap A hs (const A s z) x = z := by
  rw [const_apply, toContinuousMap_ofSmooth_apply, ContMDiffMap.const_apply]

/-- **The values of a gauge transformation depend continuously on it**, for the topology of uniform
convergence. -/
theorem continuous_toContinuousMap : Continuous (toContinuousMap (s := s) A hs) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_of_forall_ofSmooth_mul_exp fun v ↦ ?_)
  simp only [Function.uncurry_apply_pair, map_mul, mul_apply,
    toContinuousMap_ofSmooth_apply, toContinuousMap_exp_apply, toAdd_ofAdd]
  exact (v.contMDiff.continuous.comp continuous_snd).mul
    (Circle.exp.continuous.comp (A.continuous_continuousSection_trivial hs))

/-- **A gauge transformation of class `H^(s + 1)` is determined by its values.** -/
theorem toContinuousMap_injective : Function.Injective (toContinuousMap (s := s) A hs) := by
  refine (injective_iff_map_eq_one _).2 fun g hg ↦ ?_
  obtain ⟨v, f, rfl⟩ := exists_eq_ofSmooth_mul_exp g
  have hx (x : M) : Circle.exp (A.continuousSection hs f x) = (v x)⁻¹ := by
    have h := congrArg (fun u : C(M, Circle) ↦ u x) hg
    simp only [map_mul, mul_apply, toContinuousMap_ofSmooth_apply,
      toContinuousMap_exp_apply, toAdd_ofAdd, one_apply] at h
    exact eq_inv_of_mul_eq_one_right h
  -- The continuous function `f` is a lift of the smooth map `v⁻¹` through a local diffeomorphism.
  have hf : ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ fun x ↦ (A.continuousSection hs f x : ℝ) :=
    (IsLocalDiffeomorph.comp_contMDiff_iff (fun t ↦ isLocalDiffeomorphAt_circleExp t)
      ((A.continuous_continuousSection_trivial hs).comp (Continuous.prodMk_right f))).1
        ((v⁻¹).contMDiff.congr hx)
  obtain ⟨h, rfl⟩ : ∃ h : C^∞⟮I₀, M; ℝ⟯, smoothToSobolev A (s + 1) h = f :=
    ⟨⟨_, hf⟩, A.continuousSection_injective hs <| funext fun x ↦
      continuousSection_smoothToSobolev A hs _ x⟩
  rw [← ofSmooth_circleExp, ← map_mul, ← map_one (ofSmooth A s)]
  refine congrArg _ (ContMDiffMap.ext fun x ↦ ?_)
  rw [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.circleExp_apply,
    ← continuousSection_smoothToSobolev A hs, hx, mul_inv_cancel, ContMDiffMap.coe_one,
    Pi.one_apply]

end TauCeti.SeibergWitten.SobolevGaugeGroup
