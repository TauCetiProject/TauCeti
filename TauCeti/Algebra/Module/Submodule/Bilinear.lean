/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Bilinear

/-!
# Associativity of images of submodules under bilinear maps

Mathlib's `Submodule.map₂ f p q` is the submodule spanned by the values `f m n` for `m ∈ p` and
`n ∈ q`. This file proves that iterated images are associative whenever the bilinear maps are,
in the form of `Set.image2_assoc`: if `f (g m n) q = f' m (g' n q)` for all `m`, `n` and `q`, then
`map₂ f (map₂ g p q) r = map₂ f' p (map₂ g' q r)`. For example, the product of submodules of an
algebra is associative, and so is the tensor product of lattices in scalar extensions.

## Main results

* `Submodule.map₂_assoc`: the images of three submodules under two associative pairs of bilinear
  maps agree.
-/

public section

open Set

namespace Submodule

variable {R M N P Q S T : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  [AddCommMonoid Q] [Module R Q] [AddCommMonoid S] [Module R S] [AddCommMonoid T] [Module R T]

/-- Images of submodules under bilinear maps are associative when the bilinear maps are: if
`f (g m n) q = f' m (g' n q)` for all `m`, `n` and `q`, then
`map₂ f (map₂ g p q) r = map₂ f' p (map₂ g' q r)`. This is the submodule version of
`Set.image2_assoc`. -/
theorem map₂_assoc {f : P →ₗ[R] Q →ₗ[R] T} {g : M →ₗ[R] N →ₗ[R] P}
    {f' : M →ₗ[R] S →ₗ[R] T} {g' : N →ₗ[R] Q →ₗ[R] S}
    (h : ∀ m n q, f (g m n) q = f' m (g' n q)) (p : Submodule R M) (q : Submodule R N)
    (r : Submodule R Q) :
    map₂ f (map₂ g p q) r = map₂ f' p (map₂ g' q r) := by
  rw [map₂_eq_span_image2 g, map₂_eq_span_image2 g', ← span_eq r, ← span_eq p, map₂_span_span,
    map₂_span_span, span_eq, span_eq]
  exact congrArg _ (image2_assoc h)

end Submodule
