/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Antipode
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Form

/-!
# The antipode on the Kostant integral form

For a rational Lie algebra `L` and arbitrary families `e : I → L` and `h : J → L`, the antipode
preserves `TauCeti.UniversalEnvelopingAlgebra.kostantForm e h`. It acts on the two families of
generators as follows.

* A divided power of `e i` of degree `n` acquires the integer factor `(-1)^n`.
* The binomial coefficient of `h j` of degree `n` becomes that of `-h j`, an integral linear
  combination of the binomial coefficients of `h j` of degrees at most `n`.

Membership is therefore invariant under the involutive antipode
(`TauCeti.UniversalEnvelopingAlgebra.antipode_mem_kostantForm_iff`).
The antipode reverses products, so its restriction
`TauCeti.UniversalEnvelopingAlgebra.kostantFormAntipode` is a ring equivalence from the form
to its opposite. It supplies the antipode in the integral Hopf algebra structure of
`TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.HopfAlgebra`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §26.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

open UniversalEnvelopingAlgebra

namespace TauCeti.UniversalEnvelopingAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {I J : Type*}
variable (e : I → L) (h : J → L)

/-! ## Images of the generators -/

/-- The antipode of a divided power of a designated root vector lies in the Kostant form. -/
theorem antipode_dividedPower_mem_kostantForm (i : I) (n : ℕ) :
    antipode ℚ (Associative.dividedPower n (ι ℚ (e i))) ∈ kostantForm e h := by
  rw [antipode_dividedPower, antipode_ι, ← neg_one_zsmul, Associative.dividedPower_zsmul]
  exact zsmul_mem (dividedPower_mem_kostantForm e h i n) _

attribute [local instance] TauCeti.moduleNNRat in
/-- The antipode of a binomial coefficient of a designated Cartan vector lies in the Kostant
form. -/
theorem antipode_ringChoose_mem_kostantForm (j : J) (n : ℕ) :
    antipode ℚ (Ring.choose (ι ℚ (h j)) n) ∈ kostantForm e h := by
  rw [antipode_ringChoose, antipode_ι]
  exact Ring.choose_neg_mem fun k _ => ringChoose_mem_kostantForm e h j k

/-! ## Stability of the integral form -/

section Membership

variable {a : UniversalEnvelopingAlgebra ℚ L}

/-- The antipode preserves the Kostant integral form. -/
theorem antipode_mem_kostantForm (ha : a ∈ kostantForm e h) :
    antipode ℚ a ∈ kostantForm e h := by
  have hle : kostantForm e h ≤ antipodeComap ℚ (kostantForm e h) := by
    rw [kostantForm_le_iff]
    simp only [mem_antipodeComap]
    exact ⟨antipode_dividedPower_mem_kostantForm e h, antipode_ringChoose_mem_kostantForm e h⟩
  exact (mem_antipodeComap ℚ).mp (hle ha)

/-- Membership in the Kostant integral form is unchanged by the antipode. -/
@[simp]
theorem antipode_mem_kostantForm_iff :
    antipode ℚ a ∈ kostantForm e h ↔ a ∈ kostantForm e h := by
  refine ⟨fun ha => ?_, antipode_mem_kostantForm e h⟩
  simpa only [antipode_antipode] using antipode_mem_kostantForm e h ha

end Membership

/-- The opposite-valued antipode maps the Kostant form onto its opposite subring. -/
theorem map_antipodeEquiv_kostantForm :
    (kostantForm e h).map (antipodeEquiv (L := L) ℚ).toRingEquiv.toRingHom =
      (kostantForm e h).op := by
  ext b
  rw [RingEquiv.toRingHom_eq_coe, Subring.mem_map_equiv]
  simp

/-! ## The restricted antipode -/

/-- The antipode restricted to the Kostant integral form, as a ring equivalence onto its
opposite ring. -/
noncomputable def kostantFormAntipode :
    kostantForm e h ≃+* (kostantForm e h)ᵐᵒᵖ :=
  ((antipodeEquiv ℚ).toRingEquiv.restrict (kostantForm e h) (kostantForm e h).op
    (by simp [← antipode_apply])).trans (kostantForm e h).mopRingEquivOp.symm

/-- The restricted antipode acts by the ambient antipode on underlying elements. -/
@[simp]
theorem coe_unop_kostantFormAntipode_apply (a : kostantForm e h) :
    ((kostantFormAntipode e h a).unop : UniversalEnvelopingAlgebra ℚ L) = antipode ℚ a := by
  -- State the coercion on the subring carrier, as Mathlib uses the underlying subsemiring.
  have hmop (b : (kostantForm e h)ᵐᵒᵖ) :
      ((kostantForm e h).mopRingEquivOp b : (UniversalEnvelopingAlgebra ℚ L)ᵐᵒᵖ) =
        MulOpposite.op (b.unop : UniversalEnvelopingAlgebra ℚ L) :=
    Subring.mopRingEquivOp_apply_coe _ _
  apply MulOpposite.op_injective
  rw [← hmop]
  simp [kostantFormAntipode, antipode_apply]

/-- The inverse of the restricted antipode also acts by the ambient antipode. -/
@[simp]
theorem coe_unop_kostantFormAntipode_symm_apply (b : (kostantForm e h)ᵐᵒᵖ) :
    ((kostantFormAntipode e h).symm b : UniversalEnvelopingAlgebra ℚ L) =
      antipode ℚ b.unop := by
  have happ := congrArg (antipode ℚ)
    (coe_unop_kostantFormAntipode_apply e h ((kostantFormAntipode e h).symm b))
  simpa only [RingEquiv.apply_symm_apply, antipode_antipode] using happ.symm

end TauCeti.UniversalEnvelopingAlgebra
