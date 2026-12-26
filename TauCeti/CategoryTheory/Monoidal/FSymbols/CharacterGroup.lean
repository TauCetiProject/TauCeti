/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Pre

/-!
# The group of multiplicative families of units for fusion rules

For fusion rules `N` on `ι` and a commutative monoid `R`, `TauCeti.FusionRules.characterGroup N R`
is the group of the families `η : ι → Rˣ` with `η c = η a * η b` whenever the fusion multiplicity
`N_{ab}^c` is not zero. It depends only on the support of the fusion rules. For F-symbols over a
commutative semiring it is the group of monoidal automorphisms of the identity functor of the model
category, see `TauCeti.FSymbols.Model.monoidalAutEquiv`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Mathematical Surveys and
  Monographs 205, AMS (2015), §4.14.
-/

public section

universe u v

namespace TauCeti.FusionRules

variable {ι : Type u}

/-- The group of the families `η` of units of `R`, indexed by the labels, with `η c = η a * η b`
whenever `c` occurs in the product of `a` and `b`. -/
def characterGroup (N : FusionRules ι) (R : Type v) [CommMonoid R] : Subgroup (ι → Rˣ) where
  carrier := {η | ∀ a b c, N.N a b c ≠ 0 → η c = η a * η b}
  one_mem' a b c _ := (mul_one _).symm
  mul_mem' {η θ} hη hθ a b c h := by
    simp only [Pi.mul_apply]
    rw [hη a b c h, hθ a b c h, mul_mul_mul_comm]
  inv_mem' {η} hη a b c h := by
    simp only [Pi.inv_apply]
    rw [hη a b c h, mul_inv]

variable {N : FusionRules ι} {R : Type v} [CommMonoid R]

@[simp]
theorem mem_characterGroup {η : ι → Rˣ} :
    η ∈ N.characterGroup R ↔ ∀ a b c, N.N a b c ≠ 0 → η c = η a * η b :=
  Iff.rfl

/-- The families in `TauCeti.FusionRules.characterGroup` have value `1` at the unit label. -/
@[simp]
theorem characterGroup_apply_unit (η : N.characterGroup R) : η.val N.unit = 1 := by
  have h := η.property N.unit N.unit N.unit (by simp [N.N_unit_left_self])
  exact left_eq_mul.1 h

end TauCeti.FusionRules
