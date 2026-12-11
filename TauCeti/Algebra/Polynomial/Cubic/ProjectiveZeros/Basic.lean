/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective zeros of a binary cubic form

A cubic `P = ⟨a, b, c, d⟩ : Cubic K` over a field `K` is read as the binary cubic form
`f(u, v) = a u³ + b u² v + c u v² + d v³`, the homogenization `P.toPoly.homogenize 3`
(`Cubic.homogenize_toPoly`). Since `f` is homogeneous, whether it vanishes at a nonzero vector
depends only on the line through that vector, so `f` has a well-defined set of zeros
`Cubic.projectiveZeros P` on the projective line `ℙ¹(K)`, realised as Mathlib's
`Projectivization K (Fin 2 → K)`.

The leading coefficient is allowed to vanish, in which case the point `(1 : 0)` is a zero. The zero
form vanishes on the whole projective line (`Cubic.projectiveZeros_zero`); for a finite field
`𝔽_q` it therefore has `q + 1` zeros (`Cubic.card_projectiveZeros_zero`). For `K = 𝔽_p` and an
integral form reduced modulo `p`, the number of these zeros is the quantity `ω_p(f)` of Bhargava,
Shankar and Tsimerman, which counts the subrings of index `p` of the cubic ring of `f`.

## Main definitions

* `Cubic.projectiveZeros P`: the points of `ℙ¹(K)` at which the binary cubic form of `P` vanishes.

## Main results

* `Cubic.mk_mem_projectiveZeros_iff`: the class of a nonzero vector `v` is a zero exactly when the
  form vanishes at `v`.
* `Cubic.mem_projectiveZeros_iff_eval_rep`: membership can be tested on the chosen representative.
* `Cubic.projectiveZeros_zero`: every point is a zero of the zero form.
* `Cubic.card_projectiveZeros_zero`: over a finite field with `q` elements, the zero form has
  `q + 1` projective zeros.

## References

* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. **193** (2013), 439–499, §3.
-/

public section

open MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Cubic

variable {K : Type*} [Field K] (P : Cubic K)

/-- The **projective zeros** of the binary cubic form `a u³ + b u² v + c u v² + d v³` of `P`: the
points of the projective line `ℙ¹(K)` whose line in `K²` the form vanishes on. For homogeneous
forms this is tested on one nonzero vector of the line (`Cubic.mk_mem_projectiveZeros_iff`). -/
def projectiveZeros : Set (ℙ K (Fin 2 → K)) :=
  {x | ∀ v ∈ x.submodule, eval v (P.toPoly.homogenize 3) = 0}

variable {P}

theorem mem_projectiveZeros {x : ℙ K (Fin 2 → K)} :
    x ∈ P.projectiveZeros ↔ ∀ v ∈ x.submodule, eval v (P.toPoly.homogenize 3) = 0 :=
  Iff.rfl

/-- The class of a nonzero vector `v` is a projective zero of `P` exactly when the binary cubic
form of `P` vanishes at `v`. -/
@[simp]
theorem mk_mem_projectiveZeros_iff (v : Fin 2 → K) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ P.projectiveZeros ↔ eval v (P.toPoly.homogenize 3) = 0 := by
  simp only [mem_projectiveZeros, Projectivization.submodule_mk, Submodule.mem_span_singleton,
    forall_exists_index, forall_apply_eq_imp_iff,
    (Polynomial.isHomogeneous_homogenize P.toPoly).eval_smul, mul_eq_zero, pow_eq_zero_iff,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  exact ⟨fun h ↦ (h 1).resolve_left one_ne_zero, fun h c ↦ .inr h⟩

/-- Membership in the projective zeros can be tested on the chosen representative `x.rep`. -/
theorem mem_projectiveZeros_iff_eval_rep (x : ℙ K (Fin 2 → K)) :
    x ∈ P.projectiveZeros ↔ eval x.rep (P.toPoly.homogenize 3) = 0 := by
  conv_lhs => rw [← x.mk_rep]
  exact mk_mem_projectiveZeros_iff _ _

/-- The zero form vanishes at every point of the projective line. -/
@[simp]
theorem projectiveZeros_zero : (0 : Cubic K).projectiveZeros = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ ↦ by simp [Cubic.zero]

/-- Over a finite field with `q` elements, the zero form has `q + 1` projective zeros, the points
of `ℙ¹(𝔽_q)`. -/
theorem card_projectiveZeros_zero [Finite K] :
    Nat.card (0 : Cubic K).projectiveZeros = Nat.card K + 1 := by
  rw [projectiveZeros_zero, Nat.card_univ]
  exact Projectivization.card_of_finrank_two K _ (Module.finrank_fin_fun K)

end Cubic
