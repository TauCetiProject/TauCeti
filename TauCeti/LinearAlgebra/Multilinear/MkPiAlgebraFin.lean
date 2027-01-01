/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Data.List.FinRange

/-!
# Products of finite families in an algebra

Let `A` be an algebra over a commutative semiring `R`, not necessarily commutative. Mathlib's
`MultilinearMap.mkPiAlgebraFin R r A` is the product `a 0 * ⋯ * a (r - 1)`, as a multilinear map in
the `a i`. This file describes it for the concatenation of two families and for a permuted family,
and compares products of endomorphisms of two modules.

## Main results

* `MultilinearMap.mkPiAlgebraFin_add` and `MultilinearMap.mkPiAlgebraFin_append`: the product of
  `r + s` factors, in particular of the concatenation of two families, is the product of two
  products.
* `MultilinearMap.mkPiAlgebraFin_succ_last`: splitting off the last factor.
* `MultilinearMap.mkPiAlgebraFin_comp_perm`: the product is symmetric when the factors commute.
* `MultilinearMap.map_mkPiAlgebraFin`: a map which intertwines two families of endomorphisms
  intertwines their products.
-/

public section

namespace MultilinearMap

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {r : ℕ}

/-- The product of `r + s` factors is the product of the first `r` times that of the last `s`. -/
theorem mkPiAlgebraFin_add {s : ℕ} (a : Fin (r + s) → A) :
    MultilinearMap.mkPiAlgebraFin R (r + s) A a =
      MultilinearMap.mkPiAlgebraFin R r A (fun i ↦ a (i.castAdd s)) *
        MultilinearMap.mkPiAlgebraFin R s A (fun j ↦ a (j.natAdd r)) := by
  simp only [mkPiAlgebraFin_apply]
  rw [← List.prod_append, ← List.ofFn_fin_append]
  exact congrArg (fun b ↦ (List.ofFn b).prod) (Fin.append_castAdd_natAdd (f := a)).symm

/-- The product of the concatenation of two families is the product of the two products. -/
theorem mkPiAlgebraFin_append {s : ℕ} (a : Fin r → A) (b : Fin s → A) :
    MultilinearMap.mkPiAlgebraFin R (r + s) A (Fin.append a b) =
      MultilinearMap.mkPiAlgebraFin R r A a * MultilinearMap.mkPiAlgebraFin R s A b := by
  simp only [mkPiAlgebraFin_add, Fin.append_left, Fin.append_right]

/-- The product of `r + 1` factors is the product of the first `r` times the last one. -/
theorem mkPiAlgebraFin_succ_last (a : Fin (r + 1) → A) :
    MultilinearMap.mkPiAlgebraFin R (r + 1) A a =
      MultilinearMap.mkPiAlgebraFin R r A (fun i ↦ a i.castSucc) * a (Fin.last r) := by
  simp only [mkPiAlgebraFin_apply]
  rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]

/-- **Symmetry.** If the factors `a i` commute with each other, permuting them does not change the
product. -/
theorem mkPiAlgebraFin_comp_perm (a : Fin r → A) (h : Pairwise fun i j ↦ Commute (a i) (a j))
    (σ : Equiv.Perm (Fin r)) :
    MultilinearMap.mkPiAlgebraFin R r A (fun i ↦ a (σ i)) =
      MultilinearMap.mkPiAlgebraFin R r A a := by
  simp only [mkPiAlgebraFin_apply]
  refine (σ.ofFn_comp_perm a).prod_eq' ?_
  exact List.pairwise_ofFn.mpr fun _ _ hij ↦ h (σ.injective.ne hij.ne)

/-- **Intertwining.** For endomorphisms `a i` of `N` and `b i` of `N'`, a map `g : N → N'` with
`g ∘ a i = b i ∘ g` for all `i` intertwines the product of the `a i` with that of the `b i`. -/
theorem map_mkPiAlgebraFin {N N' : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid N']
    [Module R N'] (g : N → N') (a : Fin r → Module.End R N) (b : Fin r → Module.End R N')
    (h : ∀ i x, g (a i x) = b i (g x)) (x : N) :
    g (MultilinearMap.mkPiAlgebraFin R r (Module.End R N) a x) =
      MultilinearMap.mkPiAlgebraFin R r (Module.End R N') b (g x) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [mkPiAlgebraFin_succ_last, mkPiAlgebraFin_succ_last, mul_apply_eq_comp, mul_apply_eq_comp,
      ← h]
    exact ih _ _ (fun i ↦ h i.castSucc) _

end MultilinearMap
