/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import TauCeti.Topology.Algebra.UniformRing
public import TauCeti.Topology.MetricSpace.Ultra.Completion
import TauCeti.Analysis.Normed.Group.Ultra

/-!
# Norms on completions of seminormed rings

The norm of the completion of a seminormed ring extends the norm of the ring by continuity, so
identities and inequalities between continuous functions of the norm pass from the ring to its
completion. This file records that submultiplicativity without a unit, multiplicativity,
`‖x * y‖ = ‖x‖ * ‖y‖`, and power-multiplicativity, `‖x ^ n‖ = ‖x‖ ^ n`, are such properties.
Completing a nonunital seminormed ring, such as an `L¹` convolution algebra on compactly supported
functions, therefore gives a complete nonunital normed ring. Isometry of a star operation passes
to the completion by `UniformSpace.Completion.instNormedStarGroup` in
`TauCeti.Analysis.CStarAlgebra.Completion`. A power-multiplicative norm determines the
power-bounded elements of a normed ring with a pseudouniformizer: they are exactly the elements
of norm at most one (`TauCeti.Huber.IsPseudoUniformizer.isPowerBounded_iff_norm_le_one`).

## Main results

* `IsPowMul.completion`: the norm of the completion of a seminormed ring with a
  power-multiplicative norm is power-multiplicative.
* `UniformSpace.Completion.instNormMulClass`: the norm of the completion of a nonunital
  seminormed ring with a multiplicative norm is multiplicative.
* `UniformSpace.Completion.instNormOneClass`: the completion of a seminormed ring in which `1`
  has norm `1` has the same property.
* `UniformSpace.Completion.instNonUnitalNormedRing`: the completion of a nonunital seminormed
  ring is a nonunital normed ring.
* `UniformSpace.Completion.isBounded_coeRingHom`: the embedding of a seminormed ring into its
  completion is a bounded ring homomorphism.
* `TauCeti.exists_natCast_norm_sub_lt_one_completion`: natural number representatives of the
  closed unit ball modulo the open unit ball persist under ultrametric completion.
-/

public section

open UniformSpace

/-- **The completion of a seminormed ring with a power-multiplicative norm has a
power-multiplicative norm.** -/
theorem IsPowMul.completion {R : Type*} [SeminormedRing R] (h : IsPowMul (‖·‖ : R → ℝ)) :
    IsPowMul (‖·‖ : Completion R → ℝ) := by
  intro x n hn
  -- Both sides of `‖x ^ n‖ = ‖x‖ ^ n` are continuous in `x` and agree on the dense image of `R`.
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a =>
    have hcoe : ((a ^ n : R) : Completion R) = (a : Completion R) ^ n :=
      map_pow Completion.coeRingHom a n
    simp only [← hcoe, Completion.norm_coe, h a hn]

/-- **The completion of a nonunital seminormed ring with a multiplicative norm has a
multiplicative norm.** -/
instance UniformSpace.Completion.instNormMulClass {R : Type*} [NonUnitalSeminormedRing R]
    [NormMulClass R] : NormMulClass (Completion R) where
  norm_mul x y := by
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a b => simp only [← Completion.coe_mul', Completion.norm_coe, norm_mul]

/-- The completion of a seminormed ring in which `1` has norm `1` has the same property. -/
instance UniformSpace.Completion.instNormOneClass {R : Type*} [SeminormedRing R] [NormOneClass R] :
    NormOneClass (Completion R) where
  norm_one := by rw [← Completion.coe_one, Completion.norm_coe, norm_one]

/-- **The completion of a nonunital seminormed ring is a nonunital normed ring.** For a ring with
unit this is the nonunital part of Mathlib's `NormedRing` instance on the completion. -/
noncomputable instance UniformSpace.Completion.instNonUnitalNormedRing {R : Type*}
    [NonUnitalSeminormedRing R] : NonUnitalNormedRing (Completion R) where
  __ : NormedAddCommGroup (Completion R) := inferInstance
  __ : NonUnitalRing (Completion R) := inferInstance
  norm_mul_le x y := by
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b => simpa only [← Completion.coe_mul', Completion.norm_coe] using norm_mul_le a b

/-- The embedding of a seminormed ring into its completion is a bounded ring homomorphism; it
preserves norms. -/
theorem UniformSpace.Completion.isBounded_coeRingHom {R : Type*} [SeminormedRing R] :
    (Completion.coeRingHom : R →+* Completion R).IsBounded :=
  ⟨1, one_pos, fun a => by simp⟩

namespace TauCeti

/-- If the natural numbers below `p` represent the closed unit ball modulo the open
unit ball, the same representatives suffice in the completion. -/
theorem exists_natCast_norm_sub_lt_one_completion {F : Type*} [SeminormedRing F]
    [IsUltrametricDist F] {p : ℕ}
    (digits : ∀ y : F, ‖y‖ ≤ 1 → ∃ a : ℕ, a < p ∧ ‖y - a‖ < 1)
    (x : Completion F) (hx : ‖x‖ ≤ 1) : ∃ a : ℕ, a < p ∧ ‖x - a‖ < 1 := by
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe x 1 one_pos
  rw [dist_eq_norm] at hy
  have hy' : ‖y‖ ≤ 1 := by
    rw [← Completion.norm_coe]
    exact IsUltrametricDist.norm_le_of_norm_sub_le hx (by rw [norm_sub_rev]; exact hy.le)
  obtain ⟨a, ha, h⟩ := digits y hy'
  have hcast : ((a : F) : Completion F) = a := map_natCast Completion.coeRingHom a
  rw [← Completion.norm_coe, Completion.coe_sub, hcast] at h
  refine ⟨a, ha, ?_⟩
  exact (IsUltrametricDist.norm_sub_le_max_norm_sub x (y : Completion F) a).trans_lt
    (max_lt hy (by rwa [norm_sub_rev]))

end TauCeti
