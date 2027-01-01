/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic

/-!
# Coboundaries of a self-map of the index set

A map `f : σ → σ` acts on the finitely supported functions `σ →₀ M` by the push-forward
`f_* = Finsupp.mapDomain f`. Two functions `δ` and `δ'` differ by the coboundary `f_* v - v` if
`δ' + v = δ + f_* v`. This file contains two consequences of this relation.

## Main results

* `Finsupp.mapDomain_add_add_mapDomain`: the maps `d ↦ f_* (d + δ') + f_* v` and
  `d ↦ f_* (d + f_* v + δ)` agree;
* `Finsupp.add_neg_eq_add_mapDomain_neg`: the relation is symmetric, with `-v` in the place of `v`.
-/

public section

namespace Finsupp

variable {σ M : Type*} {f : σ → σ}

/-- If `δ'` and `δ` differ by the coboundary `f_* v - v`, then translating by `δ'`, pushing forward
and translating by `f_* v` is the same as translating by `f_* v` and by `δ` and pushing forward. -/
theorem mapDomain_add_add_mapDomain [AddCommMonoid M] {δ δ' v : σ →₀ M}
    (h : δ' + v = δ + v.mapDomain f) (d : σ →₀ M) :
    (d + δ').mapDomain f + v.mapDomain f = (d + v.mapDomain f + δ).mapDomain f := by
  rw [← mapDomain_add, add_assoc, h, add_right_comm, add_assoc]

/-- If `δ'` and `δ` differ by the coboundary `f_* v - v`, then `δ` and `δ'` differ by the coboundary
of `-v`. -/
theorem add_neg_eq_add_mapDomain_neg [AddCommGroup M] {δ δ' v : σ →₀ M}
    (h : δ' + v = δ + v.mapDomain f) : δ + -v = δ' + (-v).mapDomain f := by
  rw [← mapDomain.addMonoidHom_apply, map_neg, add_neg_eq_add_neg_iff_add_eq_add,
    mapDomain.addMonoidHom_apply, h]

end Finsupp
