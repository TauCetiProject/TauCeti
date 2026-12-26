/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Ordered products along the darts of a walk

Let `f` assign an element of a monoid `M`, not necessarily commutative, to every dart of a simple
graph. The product of the values of `f` along a walk is taken here with the **first step on the
right**, so that it is the composite of the steps when `M` acts on the left: for a walk from `u` to
`v`, it carries data at `u` to data at `v`.

The product turns concatenation of walks into multiplication in the opposite order, and if `f`
inverts under reversal of darts then the product inverts under reversal of walks. For products in a
commutative group, where the order plays no role, see `SimpleGraph.Walk.holonomy` in
`TauCeti.Combinatorics.SimpleGraph.Cohomology.Holonomy`.

## Main definitions

* `SimpleGraph.Walk.dartProd f p`: the product of the values of `f` on the darts of `p`, with the
  first dart on the right.

## Main results

* `SimpleGraph.Walk.dartProd_append`: the product along `p` followed by `q` is the product along
  `q` times the product along `p`.
* `SimpleGraph.Walk.dartProd_reverse`: if `f` inverts under reversal of darts, reversing a walk
  inverts the product.
* `SimpleGraph.Walk.dartProd_mem`: the product lies in every submonoid containing the values.
-/

public section

namespace SimpleGraph.Walk

variable {V M : Type*} {G : SimpleGraph V}

section Monoid

variable [Monoid M] (f : G.Dart → M)

/-- The ordered product of the values of `f` on the darts of a walk, with the first dart on the
right. -/
def dartProd {u v : V} (p : G.Walk u v) : M := (p.darts.map f).reverse.prod

theorem dartProd_def {u v : V} (p : G.Walk u v) :
    p.dartProd f = (p.darts.map f).reverse.prod := (rfl)

/-- The product along the empty walk is `1`. -/
@[simp]
theorem dartProd_nil {u : V} : (nil : G.Walk u u).dartProd f = 1 := by
  simp [dartProd_def]

/-- The first step of a walk is the rightmost factor. -/
@[simp]
theorem dartProd_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (cons h p).dartProd f = p.dartProd f * f ⟨(u, v), h⟩ := by
  simp [dartProd_def]

/-- The product along a single edge is the value on its dart. -/
theorem dartProd_toWalk {u v : V} (h : G.Adj u v) : h.toWalk.dartProd f = f ⟨(u, v), h⟩ := by
  simp

/-- **Concatenation.** The product along `p` followed by `q` is the product along `q` times the
product along `p`. -/
@[simp]
theorem dartProd_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).dartProd f = q.dartProd f * p.dartProd f := by
  simp [dartProd_def]

/-- The last step of a walk is the leftmost factor. -/
@[simp]
theorem dartProd_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).dartProd f = f ⟨(v, w), h⟩ * p.dartProd f := by
  simp [concat_eq_append]

variable {f}

/-- The product along a walk lies in every submonoid containing the values on the darts. -/
theorem dartProd_mem {S : Submonoid M} (hf : ∀ d, f d ∈ S) {u v : V} (p : G.Walk u v) :
    p.dartProd f ∈ S :=
  S.list_prod_mem (by simp only [List.mem_reverse, List.mem_map]; grind)

end Monoid

/-- **Reversal.** If `f` inverts under reversal of darts, the product along the reversed walk is the
inverse of the product along the walk. -/
theorem dartProd_reverse [Group M] {f : G.Dart → M} (hf : ∀ d : G.Dart, f d.symm = (f d)⁻¹)
    {u v : V} (p : G.Walk u v) : p.reverse.dartProd f = (p.dartProd f)⁻¹ := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, ← hf ⟨(_, _), h⟩]

end SimpleGraph.Walk
