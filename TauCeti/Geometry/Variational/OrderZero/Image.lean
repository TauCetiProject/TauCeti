/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.OrderZero.Detection
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Order-zero functionals as an image

Provided the perturbation domain is nonempty, two smooth order-zero integrands
have the same integral on all sections in that domain exactly when their
difference is a field-independent term of integral zero. Equality of Euler
covectors determines a functional only up to a constant.
The Euler map below acts on the actual range of the integral
map, using its quotient by the kernel. No identification with divergences is
needed.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace TauCeti.OrderZero

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b s v : S → E}
variable {f g : densities b}

/-- Vanishing of the vertical derivative is exactly independence of field value. -/
theorem verticalDeriv_eq_zero_iff :
    verticalDeriv b f = 0 ↔ ∀ x y z, f.val x y = f.val x z := by
  constructor
  · intro h x
    refine is_const_of_fderiv_eq_zero ((contDiff_fiber f x).differentiable (by simp)) ?_
    intro y
    rw [← verticalDeriv_apply, h]
    rfl
  · intro h
    funext x y
    have hf : f.val x = fun _ ↦ f.val x 0 := funext fun z ↦ h x z 0
    rw [verticalDeriv_apply, hf]
    exact (hasFDerivAt_const _ _).fderiv

/-- Densities with equal vertical derivatives are equal if they agree at one point
of each fibre. -/
theorem eq_of_verticalDeriv_eq (he : verticalDeriv b f = verticalDeriv b g)
    (h : ∀ x, f.val x (s x) = g.val x (s x)) : f = g := by
  apply Subtype.ext
  funext x
  exact eq_of_fderiv_eq ((contDiff_fiber f x).differentiable (by simp))
    ((contDiff_fiber g x).differentiable (by simp))
    (fun y ↦ by rw [← verticalDeriv_apply, ← verticalDeriv_apply, he]) (s x) (h x)

section

variable [MeasurableSpace S] [OpensMeasurableSpace S] {μ : Measure S}
  [IsFiniteMeasureOnCompacts μ]

theorem integralMap_eq_of_verticalDeriv_eq (he : verticalDeriv b f = verticalDeriv b g)
    (t : sections b) (ht : integralMap μ b f t = integralMap μ b g t) :
    integralMap μ b f = integralMap μ b g := by
  have hd : verticalDeriv b (f - g) = 0 := by rw [map_sub, he, sub_self]
  suffices hz : integralMap μ b (f - g) = 0 by rwa [map_sub, sub_eq_zero] at hz
  funext u
  have eq : (fun x ↦ (f - g).val x (u.val x)) = fun x ↦ (f - g).val x (t.val x) :=
    funext fun x ↦ verticalDeriv_eq_zero_iff.mp hd x _ _
  rw [integralMap_apply, eq, ← integralMap_apply, map_sub, Pi.sub_apply, ht, sub_self]
  rfl

end

variable [FiniteDimensional ℝ S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure S} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Equality of integrals on all sections amounts to a first-variation test
together with one integral value. -/
theorem integralMap_eq_iff (t : sections b) :
    integralMap μ b f = integralMap μ b g ↔
      verticalDeriv b f = verticalDeriv b g ∧ integralMap μ b f t = integralMap μ b g t :=
  ⟨fun h ↦ ⟨verticalDeriv_eq_of_integralMap_eq ⟨t.val, t.property⟩ h, congr_fun h t⟩,
    fun h ↦ integralMap_eq_of_verticalDeriv_eq h.1 t h.2⟩

/-- On a nonempty perturbation domain the kernel consists precisely of spatial
functions of integral zero, viewed as densities constant on each fibre. -/
theorem mem_ker_integralMap_iff (hne : (sections b).Nonempty) :
    f ∈ LinearMap.ker (integralMap μ b) ↔ ∃ c : S → ℝ,
      ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ (∫ x, c x ∂μ) = 0 ∧ ∀ x y, f.val x y = c x := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hf
    have he : verticalDeriv b f = 0 := by
      rw [← map_zero (verticalDeriv b)]
      exact verticalDeriv_eq_of_integralMap_eq (μ := μ) hne (by rw [hf, map_zero])
    obtain ⟨t, ht⟩ := hne
    refine ⟨fun x ↦ f.val x (t x), contDiff_eval f (mem_sections.mp ht).1,
      (hasCompactSupport_eval_iff (A := f.val) (mem_sections.mp ht).2).2
        (mem_densities_iff.mp f.property).2, ?_,
      fun x y ↦ verticalDeriv_eq_zero_iff.mp he x y (t x)⟩
    rw [← integralMap_apply μ f (⟨t, ht⟩ : sections b), hf]
    rfl
  · rintro ⟨c, _, _, hc, he⟩
    funext t
    rw [integralMap_apply]
    simp only [he, hc, Pi.zero_apply]

theorem ker_integralMap_le_ker_verticalDeriv (hne : (sections b).Nonempty) :
    LinearMap.ker (integralMap μ b) ≤ LinearMap.ker (verticalDeriv b) := by
  intro h hh
  obtain ⟨c, _, _, _, he⟩ := (mem_ker_integralMap_iff hne).mp hh
  exact LinearMap.mem_ker.mpr (verticalDeriv_eq_zero_iff.mpr fun x y z ↦
    (he x y).trans (he x z).symm)

/-- The Euler covector of a functional in the image of the integral map. -/
def euler (μ : Measure S) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (hne : (sections b).Nonempty) :
    LinearMap.range (integralMap μ b) →ₗ[ℝ] S → E → StrongDual ℝ E :=
  ((integralMap μ b).rangeRestrict.liftOfSurjective (integralMap μ b).surjective_rangeRestrict)
    ⟨verticalDeriv b, by
      rw [LinearMap.ker_rangeRestrict]
      exact ker_integralMap_le_ker_verticalDeriv hne⟩

@[simp] theorem euler_integralMap (hne : (sections b).Nonempty) (h : densities b) :
    euler μ hne ((integralMap μ b).rangeRestrict h) = verticalDeriv b h := by
  unfold euler
  rw [LinearMap.equivOfSurjective_apply]

/-- The Euler covector and the value at one section determine an integral functional. -/
theorem eq_iff_euler_eq_and_apply_eq (hne : (sections b).Nonempty)
    (F G : LinearMap.range (integralMap μ b)) (t : sections b) :
    F = G ↔ euler μ hne F = euler μ hne G ∧ F.val t = G.val t := by
  obtain ⟨f, rfl⟩ := (integralMap μ b).surjective_rangeRestrict F
  obtain ⟨g, rfl⟩ := (integralMap μ b).surjective_rangeRestrict G
  rw [Subtype.ext_iff, euler_integralMap, euler_integralMap]
  exact integralMap_eq_iff t

/-- The derivative of an actual functional evaluated on a line in its domain. -/
theorem hasDerivAt_apply (F : LinearMap.range (integralMap μ b))
    (hs : s ∈ sections b) (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    HasDerivAt (fun t : ℝ ↦ F.val ⟨s + t • v, add_smul_mem hs hv hk t⟩)
      (∫ x, euler μ ⟨s, hs⟩ F x (s x) (v x) ∂μ) 0 := by
  obtain ⟨h, rfl⟩ := (integralMap μ b).surjective_rangeRestrict F
  have he := euler_integralMap (μ := μ) (b := b) ⟨s, hs⟩ h
  simp only [he]
  exact hasDerivAt_integralMap h hs hv hk

end TauCeti.OrderZero
