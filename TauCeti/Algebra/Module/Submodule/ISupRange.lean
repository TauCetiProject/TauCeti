/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.Algebra.Group.Action.Pow

/-!
# Modules spanned by the ranges of a family of linear maps

Let `g a : P a →ₗ[R] M` be linear maps whose ranges span `M`. A property of vectors of `M` that
holds on every `g a x` and is closed under `0` and `+` holds on all of `M`. In particular, if an
element `u` of `R` acts locally nilpotently on every `P a`, then it acts locally nilpotently on
`M`.

## Main results

* `TauCeti.iSup_range_induction`: induction over a module spanned by the ranges of linear maps.
* `TauCeti.exists_pow_smul_eq_zero_of_iSup_range`: local nilpotence of the action of `u : R`
  passes to a module spanned by the ranges of linear maps.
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

/-- If `u` acts locally nilpotently on each `P a`, it acts locally nilpotently on a module spanned
by the ranges of linear maps `g a : P a →ₗ[R] M`. -/
theorem exists_pow_smul_eq_zero_of_iSup_range (hg : ⨆ a, LinearMap.range (g a) = ⊤) {u : R}
    (hP : ∀ a (x : P a), ∃ n : ℕ, u ^ n • x = 0) (m : M) : ∃ n : ℕ, u ^ n • m = 0 := by
  induction m using iSup_range_induction g hg with
  | image a x =>
    obtain ⟨n, hn⟩ := hP a x
    exact ⟨n, by rw [← map_smul, hn, map_zero]⟩
  | zero => exact ⟨0, smul_zero _⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    exact ⟨n + n', by rw [smul_add, pow_smul_eq_zero_of_le (by omega) hn,
      pow_smul_eq_zero_of_le (by omega) hn', add_zero]⟩

end TauCeti
