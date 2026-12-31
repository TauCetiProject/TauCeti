/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Basic.Finite.Defs
public import TauCeti.GroupTheory.CrossedCocycle.Basic
import TauCeti.FieldTheory.GaloisCohomology.FaithfulHilbert90
import TauCeti.GroupTheory.CrossedCocycle.Inflation

/-!
# Hilbert 90 for crossed cocycles

For a finite group acting faithfully on a field by automorphisms,
`exists_eq_smul_one_of_aut` identifies each unit-valued crossed cocycle with a gauge
transform of the trivial one. For a homomorphism whose image is finite and acts
faithfully on the field, `exists_eq_smul_of_eqOn_ker` identifies two crossed cocycles
for the induced action up to gauge if they agree on the kernel.

## References

* Mathlib proves Hilbert 90 for the automorphism group of a finite Galois extension in
  `groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`.
* Tau Ceti generalizes this to finite faithful actions in
  `TauCeti.FieldTheory.GaloisCohomology.FaithfulHilbert90`.
  The proof below uses `groupCohomology.IsMulCocycle₁.isMulCoboundary₁_of_faithfulSMul`.
-/

public section

namespace TauCeti.CrossedCocycle

-- For a general action on K, use the action on units of the faithful-action theorem.
attribute [local instance] Units.mulDistribMulActionRight

variable {G K : Type*} [Group G] [Field K] [MulSemiringAction G K]

/-- Every unit-valued crossed cocycle for a finite group acting faithfully on a field
by automorphisms is a gauge transform of the trivial cocycle. -/
theorem exists_eq_smul_one_of_aut [FaithfulSMul G K] [Finite G]
    (c : CrossedCocycle (MulDistribMulAction.toMulAut G Kˣ)) :
    ∃ b : Kˣ, c = b • (1 : CrossedCocycle _) := by
  -- Mathlib's coboundary uses the reciprocal of the gauge convention.
  have hc : groupCohomology.IsMulCocycle₁ (fun g ↦ c⁻¹ g) := by
    intro g k
    exact ((c⁻¹).apply_mul g k).trans (mul_comm _ _)
  obtain ⟨b, hb⟩ := hc.isMulCoboundary₁_of_faithfulSMul
  refine ⟨b, eq_smul_one_iff.mpr fun g ↦ ?_⟩
  have he : g • b / b = c⁻¹ g := hb g
  rw [inv_apply, div_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq] at he
  exact he

/-- For a homomorphism whose image is finite and acts faithfully on a field,
two unit-valued crossed cocycles for the induced action are gauge equivalent if they
agree on the kernel. -/
theorem exists_eq_smul_of_eqOn_ker {E : Type*} [Group E] {f : E →* G}
    [Finite f.range] [FaithfulSMul f.range K]
    (c d : CrossedCocycle ((MulDistribMulAction.toMulAut G Kˣ).comp f))
    (h : ∀ a ∈ f.ker, c a = d a) : ∃ b : Kˣ, c = b • d := by
  have hk : ∀ a ∈ f.rangeRestrict.ker, (c / d) a = 1 := by
    rw [MonoidHom.ker_rangeRestrict]
    intro a ha
    rw [div_apply, h a ha, div_self']
  obtain ⟨r, hr⟩ := (exists_comap_eq_iff (β := MulDistribMulAction.toMulAut f.range Kˣ)
    (c := c / d) f.rangeRestrict_surjective).mpr hk
  obtain ⟨b, hb⟩ := r.exists_eq_smul_one_of_aut
  refine ⟨b, eq_smul_iff.mpr fun a ↦ ?_⟩
  have he := eq_smul_one_iff.mp hb (f.rangeRestrict a)
  -- Evaluate the descent identity before switching from the range action to that of G.
  have ha : r (f.rangeRestrict a) = c a / d a := calc
    _ = r.comap f.rangeRestrict a := (r.comap_apply f.rangeRestrict a).symm
    _ = (c / d) a := DFunLike.congr_fun hr a
    _ = c a / d a := div_apply c d a
  rw [ha, div_mul_eq_mul_div, div_eq_iff_eq_mul] at he
  exact he

end TauCeti.CrossedCocycle
