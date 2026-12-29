/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Basic

/-!
# Sums of products over relabeled finitely supported functions

Relabeling finitely supported functions `l : ι →₀ M` along a bijection `σ : ι ≃ κ`
(`Finsupp.equivMapDomain`) does not change the sum of the products `l.prod w` over a set of such
functions, provided the factors `w` are relabeled along `σ` as well on a set containing every
support.

## Main results

* `TauCeti.finsum_mem_image_equivMapDomain_prod`: the sum of `l.prod w'` over the relabeled set is
  the sum of `l.prod w` over the original set, when `w' (σ c) = w c` on a set containing the
  supports.
-/

public section

namespace TauCeti

variable {ι κ M R : Type*} [Zero M] [CommSemiring R]

/-- **Relabeling finitely supported functions preserves sums of products.** If a bijection
`σ : ι ≃ κ` satisfies `w' (σ c) = w c` for every `c` in a set `s` containing the support of every
`l ∈ T`, then the sum of `l.prod w'` over the relabeled functions `σ_* l`, `l ∈ T`, is the sum of
`l.prod w` over `T`. -/
theorem finsum_mem_image_equivMapDomain_prod (σ : ι ≃ κ) {s : Set ι} {T : Set (ι →₀ M)}
    {w : ι → M → R} {w' : κ → M → R} (hT : ∀ l ∈ T, ↑l.support ⊆ s)
    (hw : ∀ c ∈ s, w' (σ c) = w c) :
    ∑ᶠ l ∈ Finsupp.equivMapDomain σ '' T, l.prod w' = ∑ᶠ l ∈ T, l.prod w := by
  rw [finsum_mem_image (g := Finsupp.equivMapDomain σ) fun l _ l' _ h ↦
    (Finsupp.equivCongrLeft σ).injective h]
  refine finsum_mem_congr rfl fun l hl ↦ ?_
  rw [Finsupp.prod_equivMapDomain]
  exact Finsupp.prod_congr fun c hc ↦ by rw [hw c (hT l hl hc)]

end TauCeti
