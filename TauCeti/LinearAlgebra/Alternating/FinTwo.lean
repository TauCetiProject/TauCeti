/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Alternating maps of two vectors

An alternating map `f : M [⋀^Fin 2]→ₗ[R] N` of two vectors, such as an area form on a plane
lattice, is evaluated on `![x, y]`. Mathlib states the linearity of `f` in the first vector as
`AlternatingMap.map_vecCons_add` and `AlternatingMap.map_vecCons_smul`, and Tau Ceti states the
linearity of a multilinear map of two vectors in either vector as
`MultilinearMap.map_vecCons_add_right` and `MultilinearMap.map_vecCons_smul_right`. Those
multilinear lemmas are about the coercion of `f.toMultilinearMap`, which `rw` and `simp` do not
match against the coercion of `f`, so this file restates them for `f`, as Mathlib does for the
first vector, and adds the remaining evaluation rules:

* `AlternatingMap.map_vecCons_self`: `f ![x, x] = 0`;
* `AlternatingMap.map_vecCons_swap`: `f ![x, y] = -f ![y, x]`;
* `AlternatingMap.map_vecCons_add_right`, `AlternatingMap.map_vecCons_smul_right`: linearity in
  the second vector;
* `AlternatingMap.map_vecCons_sub_left`, `AlternatingMap.map_vecCons_sub_right`: differences in
  either vector;
* `AlternatingMap.map_vecCons_sum_left`, `AlternatingMap.map_vecCons_sum_right`: finite sums in
  either vector;
* `AlternatingMap.map_vecCons_smul_add_map_vecCons_smul_of_finrank_eq_two`: on a free module of
  rank two, two vectors `x, y` with `f ![x, y] = 1` form a basis, and every `z` expands as
  `z = f ![z, y] • x + f ![x, z] • y`;
* `Matrix.detRowAlternating_fin_two`: the determinant of two rows `a, b` of length two, as an
  alternating map of the rows, is `a 0 * b 1 - a 1 * b 0`.
-/

public section

namespace AlternatingMap

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] (f : M [⋀^Fin 2]→ₗ[R] N)

/-- An alternating map of two vectors vanishes when the two vectors agree. -/
@[simp]
theorem map_vecCons_self (x : M) : f ![x, x] = 0 :=
  f.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl Fin.zero_ne_one

/-- A version of `MultilinearMap.map_vecCons_add_right` for `AlternatingMap`: an alternating map
of two vectors is additive in the second vector. -/
theorem map_vecCons_add_right (x y y' : M) : f ![x, y + y'] = f ![x, y] + f ![x, y'] :=
  f.toMultilinearMap.map_vecCons_add_right x y y'

/-- A version of `MultilinearMap.map_vecCons_smul_right` for `AlternatingMap`: an alternating
map of two vectors is linear in the second vector. -/
theorem map_vecCons_smul_right (c : R) (x y : M) : f ![x, c • y] = c • f ![x, y] :=
  f.toMultilinearMap.map_vecCons_smul_right c x y

/-- An alternating map of two vectors commutes with finite sums in the first vector. -/
theorem map_vecCons_sum_left {ι : Type*} (s : Finset ι) (g : ι → M) (y : M) :
    f ![∑ i ∈ s, g i, y] = ∑ i ∈ s, f ![g i, y] := by
  induction s using Finset.cons_induction with
  | empty => exact f.map_coord_zero (0 : Fin 2) rfl
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, f.map_vecCons_add, ih]

/-- An alternating map of two vectors commutes with finite sums in the second vector. -/
theorem map_vecCons_sum_right {ι : Type*} (x : M) (s : Finset ι) (g : ι → M) :
    f ![x, ∑ i ∈ s, g i] = ∑ i ∈ s, f ![x, g i] := by
  induction s using Finset.cons_induction with
  | empty => exact f.map_coord_zero (1 : Fin 2) rfl
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, f.map_vecCons_add_right, ih]

end Semiring

section AddCommGroup

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N]
  [Module R N] (f : M [⋀^Fin 2]→ₗ[R] N)

/-- An alternating map of two vectors changes sign when the two vectors are exchanged. -/
theorem map_vecCons_swap (x y : M) : f ![x, y] = -f ![y, x] := by
  simpa using f.map_swap ![y, x] (i := 0) (j := 1) Fin.zero_ne_one

end AddCommGroup

section Sub

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (f : M [⋀^Fin 2]→ₗ[R] N)

/-- An alternating map of two vectors sends a difference in the first vector to the difference
of the values. -/
theorem map_vecCons_sub_left (x x' y : M) : f ![x - x', y] = f ![x, y] - f ![x', y] := by
  rw [eq_sub_iff_add_eq, ← f.map_vecCons_add, sub_add_cancel]

/-- An alternating map of two vectors sends a difference in the second vector to the difference
of the values. -/
theorem map_vecCons_sub_right (x y y' : M) : f ![x, y - y'] = f ![x, y] - f ![x, y'] := by
  rw [eq_sub_iff_add_eq, ← f.map_vecCons_add_right, sub_add_cancel]

end Sub

section RankTwo

variable {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M] [Module.Free R M]
  (f : M [⋀^Fin 2]→ₗ[R] R)

/-- **Expansion in a unimodular pair.** On a free module of rank two, if an alternating form `f`
takes the value `1` on `![x, y]`, then every vector is
`z = f ![z, y] • x + f ![x, z] • y`. -/
theorem map_vecCons_smul_add_map_vecCons_smul_of_finrank_eq_two (hM : Module.finrank R M = 2)
    {x y : M} (hxy : f ![x, y] = 1) (z : M) : f ![z, y] • x + f ![x, z] • y = z := by
  have := Module.finite_of_finrank_eq_succ hM
  let b : Module.Basis (Fin 2) R M := Module.finBasisOfFinrankEq R M hM
  have hexp (v w : M) :
      f ![v, w] = (b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0) * f ![b 0, b 1] := by
    have hv : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
      rw [← Fin.sum_univ_two (fun i ↦ b.repr v i • b i), b.sum_repr]
    have hw : w = b.repr w 0 • b 0 + b.repr w 1 • b 1 := by
      rw [← Fin.sum_univ_two (fun i ↦ b.repr w i • b i), b.sum_repr]
    conv_lhs => rw [hv, hw]
    simp only [f.map_vecCons_add, f.map_vecCons_add_right, f.map_vecCons_smul,
      f.map_vecCons_smul_right, smul_eq_mul, f.map_vecCons_self, f.map_vecCons_swap (b 1) (b 0)]
    ring
  have hd : (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0) * f ![b 0, b 1] = 1 := by
    rw [← hexp, hxy]
  apply b.repr.injective
  ext k
  simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [hexp z y, hexp x z]
  fin_cases k
  · dsimp; linear_combination (b.repr z 0) * hd
  · dsimp; linear_combination (b.repr z 1) * hd

end RankTwo

end AlternatingMap

namespace Matrix

/-- The determinant of two rows of length two, as an alternating map of the rows:
`detRowAlternating ![a, b] = a 0 * b 1 - a 1 * b 0`. This is `Matrix.det_fin_two` for the
alternating map `Matrix.detRowAlternating`, whose value on a matrix is its determinant. -/
theorem detRowAlternating_fin_two {R : Type*} [CommRing R] (a b : Fin 2 → R) :
    detRowAlternating ![a, b] = a 0 * b 1 - a 1 * b 0 :=
  det_fin_two (of ![a, b])

end Matrix
