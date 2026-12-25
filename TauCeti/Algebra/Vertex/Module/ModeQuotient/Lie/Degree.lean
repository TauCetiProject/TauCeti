/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Degree
public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Basic

/-!
# Degrees on the mode Lie algebra

When every field of a state of `G p` has weight `p` (`VertexOperator.HasWeight`), the bracket on
the mode quotient adds the degrees defined in `ModeQuotient.Degree`, so the degree-zero piece is a
Lie subalgebra. No finiteness or conformal hypothesis is needed.

## Main declarations

* `bracket_generator_mem_degreeSubmodule`: the bracket of homogeneous generators has the sum
  degree.
* `bracket_mem_degreeSubmodule`: the bracket adds degrees.
* `degreeZeroLieSubalgebra`: the degree-zero piece as a Lie subalgebra.
* `mem_degreeZeroLieSubalgebra`: its membership rule.

## References

* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), arXiv:q-alg/9612010v1, §3, the bracket (3.2).
-/

public section
noncomputable section

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

section Degree

variable {A : FormalVertexAxioms R V} {G : ℤ → Submodule R V}

/-- Under the field-weight hypothesis, the bracket of two generators of degrees `p - m - 1`
and `q - k - 1` has their total degree. -/
theorem bracket_generator_mem_degreeSubmodule
    (hG : ∀ {p : ℤ} {a : V}, a ∈ G p → VertexOperator.HasWeight G p (A.field a))
    {a b : V} {p q m k r : ℤ} (ha : a ∈ G p) (hb : b ∈ G q)
    (hr : p - m - 1 + (q - k - 1) = r) :
    bracket A (generator A a m) (generator A b k) ∈ degreeSubmodule A G r := by
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  rw [bracket_generator_eq_sum A a b m k (N := N) fun i hi ↦ hN i (by exact_mod_cast hi)]
  apply Submodule.sum_mem
  intro i _
  exact zsmul_mem (generator_mem_degreeSubmodule ((hG ha).map_mem i hb) (by omega)) _

/-- **The bracket adds degrees.** If every field of a state of `G p` has weight `p`, the bracket
of elements of degrees `d` and `e` has degree `d + e`. -/
theorem bracket_mem_degreeSubmodule
    (hG : ∀ {p : ℤ} {a : V}, a ∈ G p → VertexOperator.HasWeight G p (A.field a))
    {x y : ModeQuotient A} {d e : ℤ} (hx : x ∈ degreeSubmodule A G d)
    (hy : y ∈ degreeSubmodule A G e) :
    bracket A x y ∈ degreeSubmodule A G (d + e) := by
  have hgen (a : V) (m : ℤ) (ha : a ∈ G (d + m + 1)) :
      degreeSubmodule A G e ≤ (degreeSubmodule A G (d + e)).comap (bracket A (generator A a m)) :=
    degreeSubmodule_le_iff.2 fun b k hb ↦
      Submodule.mem_comap.2 (bracket_generator_mem_degreeSubmodule hG ha hb (by ring))
  have hle : degreeSubmodule A G d ≤ (degreeSubmodule A G (d + e)).comap ((bracket A).flip y) :=
    degreeSubmodule_le_iff.2 fun a m ha ↦ Submodule.mem_comap.2 (by
      rw [LinearMap.flip_apply]
      exact Submodule.mem_comap.1 (hgen a m ha hy))
  simpa only [LinearMap.flip_apply] using Submodule.mem_comap.1 (hle hx)

end Degree

section Lie

variable [Algebra ℚ R] (A : FormalVertexAxioms R V) (G : ℤ → Submodule R V)

/-- The degree-zero piece of the mode quotient, as a Lie subalgebra of the mode Lie algebra,
when every field of a state of `G p` has weight `p`. -/
def degreeZeroLieSubalgebra
    (hG : ∀ {p : ℤ} {a : V}, a ∈ G p → VertexOperator.HasWeight G p (A.field a)) :
    letI := lieRing A
    letI := lieAlgebra A
    LieSubalgebra R (ModeQuotient A) :=
  letI := lieRing A
  letI := lieAlgebra A
  { toSubmodule := degreeSubmodule A G 0
    lie_mem' := fun {x y} hx hy ↦ by
      have h : ⁅x, y⁆ ∈ degreeSubmodule A G 0 := by
        rw [lie_eq_bracket]
        simpa only [add_zero] using bracket_mem_degreeSubmodule hG hx hy
      exact h }

/-- Membership in the degree-zero Lie subalgebra is membership in the degree-zero piece. -/
@[simp]
theorem mem_degreeZeroLieSubalgebra
    (hG : ∀ {p : ℤ} {a : V}, a ∈ G p → VertexOperator.HasWeight G p (A.field a))
    (x : ModeQuotient A) :
    letI := lieRing A
    letI := lieAlgebra A
    x ∈ degreeZeroLieSubalgebra A G hG ↔ x ∈ degreeSubmodule A G 0 :=
  Iff.rfl

end Lie

end TauCeti.FormalVertexAxioms.ModeQuotient
