/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Extending scalar maps from p-adic integers to p-adic numbers

In the fixed-ratio chart argument, a chart subring containing the p-adic integers and the inverse
of the prime contains the p-adic scalar field. This packages the fraction-ring lift for that step
of `src/Lib/PadicHodge/Crystalline/FixedRatios.lean` of the community Riemann Hypothesis repository
at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace PadicInt

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

private theorem isUnit_apply_of_mem_nonZeroDivisors (f : ℤ_[p] →+* A) (hp : IsUnit (p : A))
    (x : nonZeroDivisors ℤ_[p]) : IsUnit (f x) := by
  have hx : (x : ℤ_[p]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp x.property
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx
    (PadicInt.irreducible_p (p := p))
  rw [hu, map_mul, map_pow, map_natCast]
  exact (u.isUnit.map f).mul (hp.pow n)

/-- A ring homomorphism from the p-adic integers extends to the p-adic numbers when the image
of the prime is invertible. -/
noncomputable def liftRingHom (f : ℤ_[p] →+* A) (hp : IsUnit (p : A)) : ℚ_[p] →+* A :=
  IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (isUnit_apply_of_mem_nonZeroDivisors f hp)

@[simp]
theorem liftRingHom_algebraMap (f : ℤ_[p] →+* A) (hp : IsUnit (p : A)) (x : ℤ_[p]) :
    liftRingHom f hp (x : ℚ_[p]) = f x :=
  IsLocalization.lift_eq _ x

/-- The p-adic scalar lift takes values in a subring containing its integer scalars and the
inverse of the prime. -/
theorem liftRingHom_mem_subring (f : ℤ_[p] →+* A) (hp : IsUnit (p : A))
    (S : Subring A) (hint : ∀ x : ℤ_[p], f x ∈ S)
    (hinv : (↑(hp.unit⁻¹) : A) ∈ S) (x : ℚ_[p]) : liftRingHom f hp x ∈ S := by
  let g : ℤ_[p] →+* S := f.codRestrict S hint
  have hSp : IsUnit (p : S) := by
    refine IsUnit.of_mul_eq_one ⟨↑(hp.unit⁻¹), hinv⟩ (Subtype.ext ?_)
    change (p : A) * ↑(hp.unit⁻¹) = 1
    exact (congrArg (fun a : A ↦ a * ((hp.unit⁻¹ : Aˣ) : A)) hp.unit_spec).symm.trans
      (Units.mul_inv hp.unit)
  have heq : S.subtype.comp (liftRingHom g hSp) = liftRingHom f hp := by
    apply IsLocalization.ringHom_ext (M := nonZeroDivisors ℤ_[p])
    ext a
    simp [g]
  rw [← heq, RingHom.comp_apply]
  exact (liftRingHom g hSp x).property

end PadicInt

#lint only simpNF unusedArguments
