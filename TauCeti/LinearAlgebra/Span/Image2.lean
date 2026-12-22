/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Spans of the values of a function of two variables

Let `f : M → α → V` be a function that is additive in its first variable, where `M` and `V` are
modules over a semiring `R` and `α` is any type. If `f` is not `R`-linear in the first variable, but
each `f (a • m) n` is a combination of values `f m n'` of `f` at the same `m`, then the values of
`f` on the span of a set `s` are still combinations of its values on `s`. An example is the function
`m ↦ n ↦ m ⊗ n` into a tensor product on which a Hopf algebra acts through its coproduct.

For bilinear `f`, see Mathlib's `Submodule.map₂_span_span`.

## Main statements

* `Submodule.apply_mem_span_image2_of_mem_span`: let `s` be a set in `M` and `t` a set in `α` such
  that every `f m n` with `m ∈ s` is a combination of the `f m n'` with `n' ∈ t`. Then for `x` in
  the span of `s`, every `f x n` is in the span of the `f m n'` with `m ∈ s` and `n' ∈ t`.
-/

public section

namespace Submodule

/-- Let `f : M → α → V` be additive in `M`, and let every `f (a • m) n` be a combination of the
values `f m n'`. If every `f m n` with `m ∈ s` is a combination of the `f m n'` with `n' ∈ t`, then
for `x` in the span of `s`, every `f x n` is a combination of the `f m n'` with `m ∈ s` and
`n' ∈ t`. -/
theorem apply_mem_span_image2_of_mem_span {R M V α : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid V] [Module R V] {f : M → α → V} (hzero : ∀ n, f 0 n = 0)
    (hadd : ∀ x y n, f (x + y) n = f x n + f y n)
    (hsmul : ∀ (a : R) m n, f (a • m) n ∈ span R (Set.range (f m))) {s : Set M} {t : Set α}
    (ht : ∀ m ∈ s, ∀ n, f m n ∈ span R (f m '' t)) {x : M} (hx : x ∈ span R s) (n : α) :
    f x n ∈ span R (Set.image2 f s t) := by
  induction hx using span_induction generalizing n with
  | mem m hm => exact span_mono (Set.image_subset_image2_right hm) (ht m hm n)
  | zero => rw [hzero]; exact zero_mem _
  | add x y _ _ hx hy => rw [hadd]; exact add_mem (hx n) (hy n)
  | smul a x _ hx => exact span_le.mpr (Set.range_subset_iff.mpr hx) (hsmul a x n)

end Submodule
