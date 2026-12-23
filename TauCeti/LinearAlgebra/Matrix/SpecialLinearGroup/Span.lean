/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The linear span of the special linear group

Over a commutative ring `R` the matrices of determinant one span the full matrix algebra.
Subtracting the identity from a transvection gives an off-diagonal matrix unit. In dimension at
least two the diagonal units are linear combinations of the identity, two opposite transvections
and their product. Over a field this gives absolute irreducibility of the natural representation
in every positive dimension.
-/

public section

namespace Matrix.SpecialLinearGroup

/-- The determinant-one matrices span all square matrices over a commutative ring. -/
theorem span_range_coe_eq_top (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [CommRing R] :
    Submodule.span R (Set.range fun g : SpecialLinearGroup n R ↦ (g : Matrix n n R)) = ⊤ := by
  set P := Submodule.span R (Set.range fun g : SpecialLinearGroup n R ↦ (g : Matrix n n R))
  have mem (g : SpecialLinearGroup n R) : (g : Matrix n n R) ∈ P :=
    Submodule.subset_span ⟨g, rfl⟩
  refine Submodule.eq_top_iff'.mpr fun M ↦ ?_
  refine Matrix.induction_on' M P.zero_mem (fun _ _ ↦ P.add_mem) ?_
  intro i j a
  by_cases hij : i = j
  · subst j
    cases subsingleton_or_nontrivial n with
    | inl h =>
      have hs : single i i a = a • (1 : Matrix n n R) := by
        ext j k
        simp [Subsingleton.elim j i, Subsingleton.elim k i]
      rw [hs]
      exact P.smul_mem a (mem 1)
    | inr h =>
      obtain ⟨j, hj⟩ := exists_ne i
      -- Expand `(A - 1)(B - 1) = a Eᵢᵢ` as a linear combination in the span.
      let A := transvection hj.symm a
      let B := transvection hj (1 : R)
      simpa [A, B, transvection_coe, mul_add, add_mul] using
        P.sub_mem (P.sub_mem (mem (A * B)) (mem A)) (P.sub_mem (mem B) (mem 1))
  · simpa [transvection_coe] using P.sub_mem (mem (transvection hij a)) (mem 1)

end Matrix.SpecialLinearGroup
