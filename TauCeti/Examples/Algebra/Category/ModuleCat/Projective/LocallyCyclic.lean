/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Encodable
public import TauCeti.Algebra.Category.ModuleCat.Projective.LocallyCyclic
public import TauCeti.Algebra.Module.Projective.Rat
import TauCeti.Data.Rat.ZMultiples

/-!
# Tests: projective dimension of locally cyclic modules

The `ℤ`-module `ℚ` is torsion-free and locally cyclic: two fractions `a / b` and `c / d` are
integer multiples of `1 / (b d)`. It is countable and, not being projective
(`TauCeti.not_projective_int_rat`), it is not cyclic. So it has projective dimension `1`
(`TauCeti.projectiveDimension_eq_one_of_directed`).
-/

public section

open CategoryTheory

namespace TauCeti

/-- *projectiveDimension_int_rat*: `ℚ` has projective dimension `1` over `ℤ`. -/
example : projectiveDimension (ModuleCat.of ℤ ℚ) = 1 := by
  -- Two fractions `a / b` and `c / d` are integer multiples of `1 / (b d)`.
  have h : Directed (· ≤ ·) fun x : ℚ ↦ ℤ ∙ x := by
    intro x y
    have hD : x.den * y.den ≠ 0 := mul_ne_zero x.den_nz y.den_nz
    refine ⟨((x.den * y.den : ℕ) : ℚ)⁻¹, ?_, ?_⟩ <;>
      dsimp only <;>
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton,
        ← AddSubgroup.mem_zmultiples_iff, Rat.mem_zmultiples_inv_natCast_iff hD]
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  exact projectiveDimension_eq_one_of_directed h Set.countable_univ Submodule.span_univ
    fun hp ↦ not_projective_int_rat ((Module.Projective.iff_isPrincipal_top_of_directed h).mpr hp)

end TauCeti
