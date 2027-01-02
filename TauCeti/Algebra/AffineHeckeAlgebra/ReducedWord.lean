/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AffineHeckeAlgebra.Basic
public import Mathlib.GroupTheory.Coxeter.Length

import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Reduced-word elements of the affine Hecke algebra

Let `cs` be a Coxeter system of type `A_(n-1)` on a group `W`, so that its simple reflections are
indexed by the generators `T i`, `i : Fin (n - 1)`, of the affine Hecke algebra
`AffineHeckeAlgebra k q n`. For `w : W` the element `AffineHeckeAlgebra.Tw q cs w`, usually written
`T_w`, is the product `T i₁ * ⋯ * T iₖ` along any reduced expression `w = s i₁ ⋯ s iₖ`. By
Matsumoto's theorem and the braid relations it does not depend on the reduced expression.

Left multiplication by a generator follows the length rule in the normalization
`(T i - q) * (T i + 1) = 0`:
* `T i * T_w = T_(s i * w)` if `i` is not a left descent of `w`, and
* `T i * T_w = (q - 1) • T_w + q • T_(s i * w)` if `i` is a left descent of `w`.

The parameter `q` is an arbitrary unit of the commutative ring `k`.

## Main definitions

* `TauCeti.AffineHeckeAlgebra.Tw`: the element `T_w` attached to `w : W`.

## Main results

* `TauCeti.AffineHeckeAlgebra.Tw_wordProd`: `T_w` is the product of the generators along any
  reduced expression of `w`.
* `TauCeti.AffineHeckeAlgebra.T_mul_Tw_of_not_isLeftDescent` and
  `TauCeti.AffineHeckeAlgebra.T_mul_Tw_of_isLeftDescent`: left multiplication by a generator.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Sections 7.1 and 7.4, for
  the multiplication rules in this normalization.
* The corresponding API for the finite Hecke algebra is in
  `TauCeti.Algebra.TypeAHeckeAlgebra.ReducedWord`.
-/

public section

namespace TauCeti.AffineHeckeAlgebra

open CoxeterSystem

variable {k : Type*} [CommRing k] {n : ℕ} {q : kˣ}
  {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)

private theorem existsUnique_reducedWordLift_T (q : kˣ)
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) :
    ∃! f : W → AffineHeckeAlgebra k q n,
      ∀ ω, cs.IsReduced ω →
        f (cs.wordProd ω) = (ω.map (T (q := q))).prod :=
  existsUnique_reducedWordLift cs (T (q := q))
    (prod_map_braidWord_coxeterMatrixA (T (q := q))
      (fun h ↦ (commute_T h).eq) T_braid)

/-- For a type-A Coxeter system `cs` on a group `W`, `Tw q cs w` is the product of the
affine Hecke generators along any reduced word for `w`, as expressed by `Tw_wordProd`.
The target is the rank-`n` affine Hecke algebra over the commutative ring `k` with unit
parameter `q`. -/
noncomputable def Tw (q : kˣ) (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) :
    W → AffineHeckeAlgebra k q n :=
  (existsUnique_reducedWordLift_T q cs).exists.choose

/-- For a word reduced in the type-A Coxeter system `cs`, the associated affine Hecke element over
the commutative ring `k` at unit parameter `q` is the corresponding product of generators. -/
theorem Tw_wordProd {ω : List (Fin (n - 1))} (hω : cs.IsReduced ω) :
    Tw q cs (cs.wordProd ω) = (ω.map (T (q := q))).prod :=
  (existsUnique_reducedWordLift_T q cs).exists.choose_spec ω hω

/-- For unit parameter `q` over the commutative ring `k`, the identity of the type-A Coxeter
system `cs` gives the unit of the rank-`n` affine Hecke algebra. -/
@[simp] theorem Tw_one : Tw q cs 1 = 1 := by
  simpa using Tw_wordProd cs (q := q) (ω := []) (by simp [CoxeterSystem.IsReduced])

/-- In the rank-`n` affine Hecke algebra over the commutative ring `k` at unit parameter `q`,
the element attached to a simple generator of the type-A Coxeter system `cs` is the
corresponding generator. -/
@[simp↓] theorem Tw_simple (i : Fin (n - 1)) :
    Tw q cs (cs.simple i) = T i := by
  simpa using Tw_wordProd cs (q := q) (ω := [i]) (by
    rw [CoxeterSystem.IsReduced, wordProd_cons, wordProd_nil, mul_one,
      cs.length_simple]
    simp)

/-- In the rank-`n` affine Hecke algebra over the commutative ring `k` at unit parameter `q`,
left multiplication by a generator that is not a left descent in the type-A Coxeter system
`cs` gives the element attached to the left product. -/
theorem T_mul_Tw_of_not_isLeftDescent {w : W} {i : Fin (n - 1)}
    (h : ¬cs.IsLeftDescent w i) :
    T i * Tw q cs w = Tw q cs (cs.simple i * w) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  simpa only [wordProd_cons, List.map_cons, List.prod_cons, Tw_wordProd cs hω] using
    (Tw_wordProd cs (q := q)
      (cs.isReduced_cons_of_not_isLeftDescent h hω rfl)).symm

/-- In the rank-`n` affine Hecke algebra over the commutative ring `k` at unit parameter `q`,
left multiplication at a left descent in the type-A Coxeter system `cs` gives the
sum of `q - 1` times the original element and `q` times the element attached to the
shorter Coxeter group element. -/
theorem T_mul_Tw_of_isLeftDescent {w : W} {i : Fin (n - 1)}
    (h : cs.IsLeftDescent w i) :
    T i * Tw q cs w =
      ((q : k) - 1) • Tw q cs w + (q : k) • Tw q cs (cs.simple i * w) := by
  have hw : T i * Tw q cs (cs.simple i * w) = Tw q cs w := by
    rw [T_mul_Tw_of_not_isLeftDescent cs
      (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp h),
      cs.simple_mul_simple_cancel_left]
  calc
    _ = T i * (T i * Tw q cs (cs.simple i * w)) :=
      congrArg (T i * ·) hw.symm
    _ = _ := by
      rw [← mul_assoc, T_mul_self, add_mul, smul_mul_assoc, hw, ← Algebra.smul_def]

end TauCeti.AffineHeckeAlgebra
