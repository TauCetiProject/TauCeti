/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import TauCeti.Topology.Algebra.UniformRing
public import TauCeti.Analysis.Normed.Ring.IsBounded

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
* `UniformSpace.Completion.norm_extensionHom_le_mul`: extension preserves any given norm bound.
* `UniformSpace.Completion.norm_extensionHom_le`: extension to the completion preserves
  contractivity.
* `UniformSpace.Completion.isBounded_mapRingHom`: the extension of a bounded ring homomorphism to
  the completions is bounded.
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

/-- Extension to a complete normed ring preserves the given bound on the norm. -/
theorem UniformSpace.Completion.norm_extensionHom_le_mul {R S : Type*} [SeminormedRing R]
    [NormedRing S] [CompleteSpace S] {f : R →+* S} (hf : Continuous f)
    {C : ℝ} (hC : ∀ a, ‖f a‖ ≤ C * ‖a‖) (x : Completion R) :
    ‖Completion.extensionHom f hf x‖ ≤ C * ‖x‖ := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_le Completion.continuous_extension.norm (continuous_const.mul continuous_norm)
  | ih a => simpa only [Completion.extensionHom_coe, Completion.norm_coe] using hC a

/-- The extension of a contractive ring homomorphism to a complete normed ring is contractive. -/
theorem UniformSpace.Completion.norm_extensionHom_le {R S : Type*} [SeminormedRing R]
    [NormedRing S] [CompleteSpace S] {f : R →+* S}
    (hn : ∀ a, ‖f a‖ ≤ ‖a‖) (x : Completion R) :
    ‖Completion.extensionHom f (RingHom.continuous_of_norm_le hn) x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using Completion.norm_extensionHom_le_mul
    (RingHom.continuous_of_norm_le hn) (C := 1) (by simpa only [one_mul] using hn) x

/-- The extension of a bounded ring homomorphism to the completions is bounded. -/
theorem UniformSpace.Completion.isBounded_mapRingHom {R S : Type*} [SeminormedRing R]
    [SeminormedRing S] {f : R →+* S} (hf : f.IsBounded) (hc : Continuous f) :
    (Completion.mapRingHom f hc).IsBounded := by
  obtain ⟨C, hC, hfC⟩ := hf
  refine ⟨C, hC, fun x => ?_⟩
  -- mapRingHom extends the composite with the norm-preserving inclusion.
  exact Completion.norm_extensionHom_le_mul (f := Completion.coeRingHom.comp f)
    (Completion.continuous_coeRingHom.comp hc)
    (fun a => (Completion.norm_coe (f a)).le.trans (hfC a)) x
