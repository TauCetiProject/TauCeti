/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Defs

import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.Order.Pi

/-!
# Order isomorphisms of finite products

Let `Q s` be ordered types indexed by `s : S`. Up to order isomorphism, a finite product
`∀ i, Q (b i)` with the pointwise order depends only on the multiset of the indices `b i`
(`TauCeti.nonempty_orderIso_pi_of_map_univ_eq`). So a product whose factors are listed by a
multiset, such as the parts of a partition, can be formed over any enumeration of the multiset.
-/

public section

namespace TauCeti

/-- Let `Q s` be ordered types indexed by `s : S`. If the finite families `b` and `c` have the same
multiset of values in `S`, then the products of the `Q (b i)` and of the `Q (c k)` are isomorphic as
orders. -/
theorem nonempty_orderIso_pi_of_map_univ_eq {S ι κ : Type*} [Fintype ι] [Fintype κ]
    {Q : S → Type*} [∀ s, LE (Q s)] {b : ι → S} {c : κ → S}
    (h : Finset.univ.val.map b = Finset.univ.val.map c) :
    Nonempty ((∀ i, Q (b i)) ≃o ∀ k, Q (c k)) := by
  obtain ⟨σ, rfl⟩ := Function.exists_equiv_of_map_univ_eq h
  exact ⟨(OrderIso.piCongrLeft' (fun k => Q (c k)) σ.symm).symm⟩

end TauCeti
