/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Order.Filter.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Algebra.Group.Action.Pow

/-!
# Modules spanned by the ranges of a family of linear maps

Let `g a : P a →ₗ[R] M` be linear maps whose ranges span `M`. A property of vectors of `M` that
holds on every `g a x` and is closed under `0` and `+` holds on all of `M`. In particular, if an
element `u` of `R` acts locally nilpotently on every `P a`, then it acts locally nilpotently on
`M`. Similarly, if a family `u n` of operators kills every `g a x` eventually along a filter, then
it kills every vector of `M` eventually.

## Main results

* `TauCeti.iSup_range_induction`: induction over a module spanned by the ranges of linear maps.
* `TauCeti.exists_pow_smul_eq_zero_of_iSup_range`: local nilpotence of the action of `u : R`
  passes to a module spanned by the ranges of linear maps.
* `TauCeti.eventually_smul_eq_zero_of_iSup_range_eq_top`: the same for a family `u n` of operators
  that kills each vector eventually along a filter.
-/

public section

namespace TauCeti

variable {R M α : Type*} {P : α → Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [∀ a, AddCommMonoid (P a)] [∀ a, Module R (P a)] (g : ∀ a, P a →ₗ[R] M)

/-- Induction over a module spanned by the ranges of linear maps `g a`: a property holding on
every `g a x` and closed under `0` and `+` holds on every vector. -/
@[elab_as_elim]
theorem iSup_range_induction (hg : ⨆ a, LinearMap.range (g a) = ⊤) {p : M → Prop}
    (image : ∀ a x, p (g a x)) (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (m : M) :
    p m := by
  have hm : m ∈ ⨆ a, LinearMap.range (g a) := hg ▸ Submodule.mem_top
  refine Submodule.iSup_induction (motive := p) _ hm (fun a _ hx => ?_) zero add
  obtain ⟨x, rfl⟩ := hx
  exact image a x

variable {g} in
/-- Let `M` be the sum of the ranges of linear maps `g a`, and let `u : β → A` be a family of
elements with a distributive action on `M`. If every element of these ranges is killed by `u n`
eventually along a filter, then so is every element of `M`. -/
theorem eventually_smul_eq_zero_of_iSup_range_eq_top {A β : Type*} [DistribSMul A M]
    {l : Filter β} {u : β → A} (hg : ⨆ a, LinearMap.range (g a) = ⊤)
    (h : ∀ a x, ∀ᶠ n in l, u n • g a x = 0) (m : M) : ∀ᶠ n in l, u n • m = 0 := by
  induction m using iSup_range_induction g hg with
  | image a x => exact h a x
  | zero => simp
  | add x y hx hy =>
    filter_upwards [hx, hy] with n hx hy
    rw [smul_add, hx, hy, add_zero]

/-- If `u` acts locally nilpotently on each `P a`, it acts locally nilpotently on a module spanned
by the ranges of linear maps `g a : P a →ₗ[R] M`. -/
theorem exists_pow_smul_eq_zero_of_iSup_range (hg : ⨆ a, LinearMap.range (g a) = ⊤) {u : R}
    (hP : ∀ a (x : P a), ∃ n : ℕ, u ^ n • x = 0) (m : M) : ∃ n : ℕ, u ^ n • m = 0 := by
  refine (eventually_smul_eq_zero_of_iSup_range_eq_top (l := Filter.atTop) (u := fun n ↦ u ^ n) hg
    (fun a x ↦ ?_) m).exists
  obtain ⟨n, hn⟩ := hP a x
  filter_upwards [Filter.eventually_ge_atTop n] with k hk
  rw [← map_smul, pow_smul_eq_zero_of_le hk hn, map_zero]

end TauCeti
