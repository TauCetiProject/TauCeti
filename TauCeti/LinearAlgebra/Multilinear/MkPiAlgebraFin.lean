/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Data.List.FinRange

/-!
# Products of the values of a linear map

Let `A` be an algebra over a commutative semiring `R`, not necessarily commutative, and
`φ : M →ₗ[R] A` a linear map. The product `φ (a 0) * ⋯ * φ (a (r - 1))` is multilinear in the
`a i`: it is `(MultilinearMap.mkPiAlgebraFin R r A).compLinearMap fun _ ↦ φ`. This file describes
it for the empty family, a single vector, the concatenation of two families and a permuted family.

## Main results

* `MultilinearMap.mkPiAlgebraFin_compLinearMap_append`: the product for a concatenation of two
  families is the product of the two products.
* `MultilinearMap.mkPiAlgebraFin_compLinearMap_succ_last`: splitting off the last factor.
* `MultilinearMap.mkPiAlgebraFin_compLinearMap_comp_perm`: the product is symmetric when the
  factors commute.
* `MultilinearMap.map_mkPiAlgebraFin_compLinearMap`: a map which intertwines two families of
  endomorphisms intertwines their products.
-/

public section

namespace MultilinearMap

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M]
  (φ : M →ₗ[R] A) {r : ℕ}

/-- The value at `a` is the product of the list of the `φ (a i)`. -/
theorem mkPiAlgebraFin_compLinearMap_apply (a : Fin r → M) :
    (MultilinearMap.mkPiAlgebraFin R r A).compLinearMap (fun _ ↦ φ) a =
      (List.ofFn fun i ↦ φ (a i)).prod := by
  simp

/-- The empty product is `1`. -/
theorem mkPiAlgebraFin_compLinearMap_zero (a : Fin 0 → M) :
    (MultilinearMap.mkPiAlgebraFin R 0 A).compLinearMap (fun _ ↦ φ) a = 1 := by
  simp

/-- The product of one factor. -/
theorem mkPiAlgebraFin_compLinearMap_one (a : Fin 1 → M) :
    (MultilinearMap.mkPiAlgebraFin R 1 A).compLinearMap (fun _ ↦ φ) a = φ (a 0) := by
  simp

/-- The product for the concatenation of two families is the product of the two products. -/
theorem mkPiAlgebraFin_compLinearMap_append {s : ℕ} (a : Fin r → M) (b : Fin s → M) :
    (MultilinearMap.mkPiAlgebraFin R (r + s) A).compLinearMap (fun _ ↦ φ) (Fin.append a b) =
      (MultilinearMap.mkPiAlgebraFin R r A).compLinearMap (fun _ ↦ φ) a *
        (MultilinearMap.mkPiAlgebraFin R s A).compLinearMap (fun _ ↦ φ) b := by
  simp only [mkPiAlgebraFin_compLinearMap_apply]
  rw [← List.prod_append, ← List.ofFn_fin_append]
  congr 2
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp

/-- The product of `r + 1` factors is the product of the first `r` times the last one. -/
theorem mkPiAlgebraFin_compLinearMap_succ_last (a : Fin (r + 1) → M) :
    (MultilinearMap.mkPiAlgebraFin R (r + 1) A).compLinearMap (fun _ ↦ φ) a =
      (MultilinearMap.mkPiAlgebraFin R r A).compLinearMap (fun _ ↦ φ) (fun i ↦ a i.castSucc) *
        φ (a (Fin.last r)) := by
  simp only [mkPiAlgebraFin_compLinearMap_apply]
  rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]

/-- **Symmetry.** If the factors `φ (a i)` commute with each other, permuting the `a i` does not
change the product. -/
theorem mkPiAlgebraFin_compLinearMap_comp_perm (a : Fin r → M)
    (h : Pairwise fun i j ↦ Commute (φ (a i)) (φ (a j))) (σ : Equiv.Perm (Fin r)) :
    (MultilinearMap.mkPiAlgebraFin R r A).compLinearMap (fun _ ↦ φ) (fun i ↦ a (σ i)) =
      (MultilinearMap.mkPiAlgebraFin R r A).compLinearMap (fun _ ↦ φ) a := by
  simp only [mkPiAlgebraFin_compLinearMap_apply]
  refine (σ.ofFn_comp_perm fun i ↦ φ (a i)).prod_eq' ?_
  exact List.pairwise_ofFn.mpr fun _ _ hij ↦ h (σ.injective.ne hij.ne)

/-- **Intertwining.** For linear maps `φ` and `ψ` into the endomorphisms of `N` and `N'`, a map
`g : N → N'` with `g ∘ φ (a i) = ψ (b i) ∘ g` for all `i` intertwines the product of the `φ (a i)`
with that of the `ψ (b i)`. -/
theorem map_mkPiAlgebraFin_compLinearMap {M' N N' : Type*} [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N'] (φ : M →ₗ[R] Module.End R N)
    (ψ : M' →ₗ[R] Module.End R N') (g : N → N') (a : Fin r → M) (b : Fin r → M')
    (h : ∀ i x, g (φ (a i) x) = ψ (b i) (g x)) (x : N) :
    g ((MultilinearMap.mkPiAlgebraFin R r (Module.End R N)).compLinearMap (fun _ ↦ φ) a x) =
      (MultilinearMap.mkPiAlgebraFin R r (Module.End R N')).compLinearMap (fun _ ↦ ψ) b (g x) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [mkPiAlgebraFin_compLinearMap_succ_last, mkPiAlgebraFin_compLinearMap_succ_last,
      mul_apply_eq_comp, mul_apply_eq_comp, ← h]
    exact ih _ _ (fun i ↦ h i.castSucc) _

end MultilinearMap
