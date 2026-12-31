/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Sums over paths in a product

A function `ι → α × β` is a function `ι → α` together with a function `ι → β`. So a sum over the
functions into `α × β` that satisfy a condition on each component is an iterated sum
(`Fintype.sum_filter_arrow_prod`, multiplicatively `Fintype.prod_filter_arrow_prod`). In particular
a sum over the paths `r₀, …, rₖ` in `α × β` with fixed endpoints is a sum over the pairs of paths in
`β` and in `α` with fixed endpoints (`Fin.sum_filter_path_prod`, multiplicatively
`Fin.prod_filter_path_prod`).
-/

public section

variable {α β M : Type*} [Fintype α] [Fintype β] [CommMonoid M]

/-- If a condition `P` on functions `ι → α × β` is the conjunction of a condition `Pα` on the first
component and a condition `Pβ` on the second, a product over the functions satisfying `P` is an
iterated product over the components satisfying `Pβ` and `Pα`. -/
@[to_additive Fintype.sum_filter_arrow_prod
/-- If a condition `P` on functions `ι → α × β` is the conjunction of a condition `Pα` on the first
component and a condition `Pβ` on the second, a sum over the functions satisfying `P` is an iterated
sum over the components satisfying `Pβ` and `Pα`. -/]
theorem Fintype.prod_filter_arrow_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : (ι → α × β) → Prop} {Pα : (ι → α) → Prop} {Pβ : (ι → β) → Prop} [DecidablePred P]
    [DecidablePred Pα] [DecidablePred Pβ] (h : ∀ u v, P (fun i => (u i, v i)) ↔ Pα u ∧ Pβ v)
    (f : (ι → α × β) → M) :
    ∏ r with P r, f r = ∏ v with Pβ v, ∏ u with Pα u, f fun i => (u i, v i) := by
  rw [← Finset.prod_product_right']
  exact Finset.prod_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => β))
    (fun r => by simpa using h (fun i => (r i).1) fun i => (r i).2) fun _ _ => rfl

/-- **Paths in a product.** A product over the paths in `α × β` from `p` to `q` is an iterated
product over the paths in `β` from `p.2` to `q.2` and the paths in `α` from `p.1` to `q.1`. -/
@[to_additive Fin.sum_filter_path_prod
/-- **Paths in a product.** A sum over the paths in `α × β` from `p` to `q` is an iterated sum over
the paths in `β` from `p.2` to `q.2` and the paths in `α` from `p.1` to `q.1`. -/]
theorem Fin.prod_filter_path_prod [DecidableEq α] [DecidableEq β] {k : ℕ}
    (f : (Fin (k + 1) → α × β) → M) (p q : α × β) :
    ∏ r with r 0 = p ∧ r (Fin.last k) = q, f r =
      ∏ v : Fin (k + 1) → β with v 0 = p.2 ∧ v (Fin.last k) = q.2,
        ∏ u : Fin (k + 1) → α with u 0 = p.1 ∧ u (Fin.last k) = q.1, f fun t => (u t, v t) :=
  Fintype.prod_filter_arrow_prod (fun u v => by simp only [Prod.ext_iff]; tauto) f
