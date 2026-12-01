/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Subring.ResidueClass
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of additive characters over cosets and residue classes

An additive character `χ` that is nontrivial on an additive subgroup `H` has integral zero over
every coset `x₀ + H`, for any right-invariant measure: translating by an element `v ∈ H` with
`χ v ≠ 1` multiplies the integral by `χ v` and leaves the coset unchanged. No finiteness of the
measure or integrability of `χ` is needed, because the Bochner integral is totalized.

For a subring `R` and a unit `g`, the residue class `x₀ + g R^ι` is a coset of the lattice
`g R^ι`, so the integral over it of a linear character `x ↦ ψ(ℓ ⬝ᵥ x)` vanishes as soon as
`ψ(ℓ_i g r) ≠ 1` for some coordinate `i` and some `r ∈ R`. These vanishing statements are the
orthogonality input of Weyl differencing for quadratic Gauss integrals over residue classes.

## Main results

* `AddChar.setIntegral_vadd_addSubgroup_eq_zero`: integrals of a character over cosets of a
  subgroup on which it is nontrivial vanish.
* `Subring.integral_addChar_dotProduct_residueClass_eq_zero`: integrals over a residue class of
  linear characters that are nontrivial on its lattice vanish.

## References

This is a step of the Weyl differencing bound for class Gauss sums, whose plan follows
`New.Floors.IntegralPlace.enorm_classGaussSum_sq_le` in
`grh/src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean` of
[grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open MeasureTheory Matrix
open scoped Pointwise

namespace AddChar

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
  (χ : AddChar G Circle) (μ : Measure G) [μ.IsAddRightInvariant]

/-- **Orthogonality on cosets.** If the character `χ` is nontrivial on the additive subgroup `H`,
as witnessed by `v ∈ H` with `χ v ≠ 1`, then its integral over every coset `x₀ + H` vanishes for
a right-invariant measure. -/
theorem setIntegral_vadd_addSubgroup_eq_zero (H : AddSubgroup G) (x₀ : G) {v : G} (hv : v ∈ H)
    (hχ : χ v ≠ 1) : ∫ x in x₀ +ᵥ (H : Set G), (χ x : ℂ) ∂μ = 0 := by
  have hpre : (· + v) ⁻¹' (x₀ +ᵥ (H : Set G)) = x₀ +ᵥ (H : Set G) := by
    ext x
    simp only [Set.mem_preimage, mem_leftAddCoset_iff, SetLike.mem_coe, ← add_assoc]
    exact H.add_mem_cancel_right hv
  have key := setIntegral_map_equiv (μ := μ) (MeasurableEquiv.addRight v) (fun x ↦ (χ x : ℂ))
    (x₀ +ᵥ (H : Set G))
  rw [MeasurableEquiv.coe_addRight, map_add_right_eq_self, hpre] at key
  simp only [map_add_eq_mul, Circle.coe_mul, integral_mul_const] at key
  refine ((mul_eq_mul_left_iff.1 ((mul_one _).trans key)).resolve_left fun h ↦ hχ ?_)
  exact Circle.coe_inj.1 (h.symm.trans Circle.coe_one.symm)

end AddChar

namespace Subring

variable {A ι : Type*} [Ring A] [Fintype ι] [MeasurableSpace A] [MeasurableAdd A]
  (R : Subring A) (μ : Measure A) [SigmaFinite μ] [μ.IsAddLeftInvariant]
  (ψ : AddChar A Circle) (g : Aˣ) (x₀ : ι → A)

/-- **Integrals of linear characters over a class.** If the character `x ↦ ψ(ℓ ⬝ᵥ x)` is
nontrivial on the lattice `g R^ι`, as witnessed by `ψ(ℓ_i g r) ≠ 1` for some `r ∈ R`, then its
integral over every class `x₀ + g R^ι` vanishes. -/
theorem integral_addChar_dotProduct_residueClass_eq_zero (ℓ : ι → A) {i : ι} {r : A}
    (hr : r ∈ R) (hψ : ψ (ℓ i * (g * r)) ≠ 1) :
    ∫ x in R.residueClass g x₀, (ψ (ℓ ⬝ᵥ x) : ℂ) ∂Measure.pi (fun _ : ι ↦ μ) = 0 := by
  classical
  rw [R.residueClass_eq_vadd]
  refine AddChar.setIntegral_vadd_addSubgroup_eq_zero
    (ψ.compAddMonoidHom (AddMonoidHom.mk' (ℓ ⬝ᵥ ·) (dotProduct_add ℓ))) _ _ x₀
    (v := Pi.single i ((g : A) * r)) ?_ ?_
  · refine (R.mem_latticeMultiple g _).2 fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa [← mul_assoc] using hr
    · simp [hj]
  · simpa [dotProduct_single] using hψ

end Subring
