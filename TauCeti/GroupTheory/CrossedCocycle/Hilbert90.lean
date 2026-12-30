/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import TauCeti.GroupTheory.CrossedCocycle.Inflation

/-!
# Hilbert 90 for crossed cocycles

For a finite field extension, `exists_eq_smul_one_of_aut` identifies each unit-valued
crossed cocycle of the automorphism group with a gauge transform of the trivial one.
For a group mapping onto the automorphism group, `exists_eq_smul_of_eqOn_ker` identifies
two such cocycles up to gauge if they agree on the kernel. This compares the scalar
actions on lines with a common weight.

## References

* Noether's form of Hilbert 90, as in Mathlib's
  `groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`.
-/

public section

namespace TauCeti.CrossedCocycle

attribute [local instance] Units.mulDistribMulActionRight

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

/-- Over a finite field extension, every unit-valued crossed cocycle of its automorphism
group is a gauge transform of the trivial cocycle. -/
theorem exists_eq_smul_one_of_aut
    (c : CrossedCocycle (MulDistribMulAction.toMulAut (K ≃ₐ[F] K) Kˣ)) :
    ∃ b : Kˣ, c = b • (1 : CrossedCocycle _) := by
  -- Mathlib's coboundary uses the reciprocal of the gauge convention.
  have hc : groupCohomology.IsMulCocycle₁ (fun g ↦ c⁻¹ g) := by
    intro g k
    exact ((c⁻¹).apply_mul g k).trans (mul_comm _ _)
  obtain ⟨b, hb⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ hc
  refine ⟨b, eq_smul_one_iff.mpr fun g ↦ ?_⟩
  have he : g • b / b = c⁻¹ g := hb g
  rw [inv_apply, div_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq] at he
  exact he

/-- For a surjection onto the automorphism group of a finite field extension, two
unit-valued crossed cocycles for the induced action are gauge equivalent if they
agree on the kernel. -/
theorem exists_eq_smul_of_eqOn_ker {E : Type*} [Group E]
    {f : E →* (K ≃ₐ[F] K)} (hf : Function.Surjective f)
    (c d : CrossedCocycle ((MulDistribMulAction.toMulAut _ Kˣ).comp f))
    (h : ∀ a ∈ f.ker, c a = d a) : ∃ b : Kˣ, c = b • d := by
  have hk : ∀ a ∈ f.ker, (c / d) a = 1 := by
    intro a ha
    rw [div_apply, h a ha, div_self']
  obtain ⟨r, hr⟩ := (exists_comap_eq_iff hf).mpr hk
  obtain ⟨b, hb⟩ := r.exists_eq_smul_one_of_aut
  refine ⟨b, eq_smul_iff.mpr fun a ↦ ?_⟩
  have he := eq_smul_one_iff.mp hb (f a)
  rw [← r.comap_apply f, hr, div_apply, div_mul_eq_mul_div, div_eq_iff_eq_mul] at he
  exact he

end TauCeti.CrossedCocycle
