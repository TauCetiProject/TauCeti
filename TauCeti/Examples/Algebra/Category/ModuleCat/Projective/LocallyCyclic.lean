/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import TauCeti.Algebra.Category.ModuleCat.Projective.LocallyCyclic
public import TauCeti.Algebra.Module.Projective.Rat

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
    have hx : (x.den : ℚ) ≠ 0 := by positivity
    have hy : (y.den : ℚ) ≠ 0 := by positivity
    refine ⟨1 / (x.den * y.den : ℚ), ?_, ?_⟩ <;>
      simp only [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    · refine ⟨x.num * y.den, ?_⟩
      conv_rhs => rw [← Rat.num_div_den x]
      rw [zsmul_eq_mul]
      push_cast
      field_simp
    · refine ⟨y.num * x.den, ?_⟩
      conv_rhs => rw [← Rat.num_div_den y]
      rw [zsmul_eq_mul]
      push_cast
      field_simp
  exact projectiveDimension_eq_one_of_directed h Set.countable_univ Submodule.span_univ
    fun hp ↦ not_projective_int_rat ((Module.Projective.iff_isPrincipal_top_of_directed h).mpr hp)

end TauCeti
