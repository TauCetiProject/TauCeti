/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Function

/-!
# Points of an image determined through the preimages chosen by `invFunOn`

Let `G : α × β → γ` be a map that records the second coordinate of its argument, through a map
`π : γ → β` with `π (G s) = s.2`, as a graph `s ↦ (g s, s.2)` does. A point `e` of the image
`G '' K` is the image of its preimage `invFunOn G K e` chosen in `K`, and the second coordinate of
that preimage is `π e`. So two points of `G '' K` with the same image under `π` whose chosen
preimages have the same first coordinate are equal (`Function.eq_of_fst_invFunOn_eq`).
-/

public section

open Set

namespace Function

/-- **Points of an image determined by the first coordinate of their chosen preimages.** Let
`G : α × β → γ` record the second coordinate of its argument, `π (G s) = s.2`. Two points of
`G '' K` with the same image under `π`, whose preimages chosen in `K` by `invFunOn G K` have the
same first coordinate, are equal. -/
theorem eq_of_fst_invFunOn_eq {α β γ : Type*} [Nonempty (α × β)] {G : α × β → γ} {π : γ → β}
    (hG : ∀ s, π (G s) = s.2) {K : Set (α × β)} {e e' : γ} (he : e ∈ G '' K)
    (he' : e' ∈ G '' K) (hfst : (invFunOn G K e).1 = (invFunOn G K e').1) (hsnd : π e = π e') :
    e = e' := by
  have h := invFunOn_eq he
  have h' := invFunOn_eq he'
  -- The chosen preimages also have the same second coordinate, `π e = π e'`.
  calc e = G (invFunOn G K e) := h.symm
    _ = G (invFunOn G K e') := congrArg G <| Prod.ext hfst <| by
      rw [← hG (invFunOn G K e), ← hG (invFunOn G K e'), h, h', hsnd]
    _ = e' := h'

end Function
