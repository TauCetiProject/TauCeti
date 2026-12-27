/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.OrderZero.Canonical

/-!
# Admissible order-zero functionals

The compact support test on the Euler covector picks out a linear subspace of
the integral image. It can be tested directly on a density, and in a symplectic
fibre it guarantees that the Hamiltonian direction generates a line of sections
in the original domain.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace TauCeti.OrderZero

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b s : S → E}
variable [FiniteDimensional ℝ S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure S} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- The submodule of integral functionals whose Euler covector along `b` has compact support. -/
def admissible (μ : Measure S) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (hne : (sections b).Nonempty) : Submodule ℝ (LinearMap.range (integralMap μ b)) where
  carrier := {F | HasCompactSupport (fun x ↦ euler μ hne F x (b x))}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, Pi.zero_apply]
    exact HasCompactSupport.zero
  add_mem' := by
    intro F G hF hG
    simp only [Set.mem_ofPred_eq, map_add, Pi.add_apply] at hF hG ⊢
    exact hF.add hG
  smul_mem' := by
    intro r F hF
    simp only [Set.mem_ofPred_eq, map_smul, Pi.smul_apply] at hF ⊢
    exact hF.smul_left (f := fun _ ↦ r)

variable {hne : (sections b).Nonempty}

theorem mem_admissible_iff {F : LinearMap.range (integralMap μ b)} :
    F ∈ admissible μ hne ↔ HasCompactSupport (fun x ↦ euler μ hne F x (b x)) :=
  (Iff.rfl)

/-- A density defines an admissible functional iff its vertical derivative along
`b` has compact support. -/
theorem integralMap_mem_admissible_iff (h : densities b) :
    (integralMap μ b).rangeRestrict h ∈ admissible μ hne ↔
      HasCompactSupport (fun x ↦ verticalDeriv b h x (b x)) := by
  rw [mem_admissible_iff, euler_integralMap]

/-- Realize a density with compactly supported Euler covector at the reference. -/
def realize (μ : Measure S) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (hne : (sections b).Nonempty) (h : densities b)
    (hc : HasCompactSupport (fun x ↦ verticalDeriv b h x (b x))) : admissible μ hne :=
  ⟨(integralMap μ b).rangeRestrict h, (integralMap_mem_admissible_iff h).mpr hc⟩

@[simp] theorem realize_val (h : densities b)
    (hc : HasCompactSupport (fun x ↦ verticalDeriv b h x (b x))) :
    (realize μ hne h hc).val = (integralMap μ b).rangeRestrict h :=
  (rfl)

theorem exists_realize (F : admissible μ hne) :
    ∃ (h : densities b) (hc : HasCompactSupport (fun x ↦ verticalDeriv b h x (b x))),
      realize μ hne h hc = F := by
  obtain ⟨h, he⟩ := (integralMap μ b).surjective_rangeRestrict F.val
  have hm : (integralMap μ b).rangeRestrict h ∈ admissible μ hne := he.symm ▸ F.property
  exact ⟨h, (integralMap_mem_admissible_iff h).mp hm, Subtype.ext he⟩

variable [FiniteDimensional ℝ E] (σ : SymplecticForm E) (F : admissible μ hne)

theorem hasCompactSupport_hamiltonianField (hs : s ∈ sections b) :
    HasCompactSupport (hamiltonianField σ F.val hne s) :=
  (hasCompactSupport_hamiltonianField_iff σ F.val hne (mem_sections.mp hs).2).mpr
    (mem_admissible_iff.mp F.property)

/-- Moving any distance along the Hamiltonian direction stays in `sections b`. -/
theorem add_smul_hamiltonianField_mem (hs : s ∈ sections b) (t : ℝ) :
    s + t • hamiltonianField σ F.val hne s ∈ sections b :=
  add_smul_mem hs (contDiff_hamiltonianField σ F.val _ (mem_sections.mp hs).1)
    (hasCompactSupport_hamiltonianField σ F hs) t

end TauCeti.OrderZero
