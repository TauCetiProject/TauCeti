/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic

/-!
# Pulling back finitely supported functions from a finite type

`Finsupp.comapDomain f l hf` precomposes the finitely supported function `l` with `f`, which must be
injective on the preimage of the support of `l`. When the domain of `f` is finite, every function on
it is finitely supported, and the pullback is `l ∘ f` regarded as a finitely supported function by
`Finsupp.equivFunOnFinite` (`Finsupp.comapDomain_eq_equivFunOnFinite_symm`).
-/

public section

namespace Finsupp

/-- On a finite domain, pulling back a finitely supported function `l` along `f` is composing `l`
with `f`. -/
theorem comapDomain_eq_equivFunOnFinite_symm {α β M : Type*} [Finite α] [Zero M] (f : α → β)
    (l : β →₀ M) (hf : Set.InjOn f (f ⁻¹' ↑l.support)) :
    comapDomain f l hf = equivFunOnFinite.symm (l ∘ f) := by
  ext
  simp

end Finsupp
