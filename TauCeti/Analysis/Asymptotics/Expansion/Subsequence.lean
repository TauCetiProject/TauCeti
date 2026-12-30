/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic

/-!
# Dropping vanishing terms of an asymptotic expansion

An expansion `f ∼ ∑ φ n • a n` in which only the coefficients with an index `n = g k` are nonzero,
for a strictly increasing `g : ℕ → ℕ`, is the expansion `f ∼ ∑ φ (g k) • a (g k)`. For example an
even function with an expansion in powers of `z⁻¹` has one in powers of `z⁻²`. The remainder after
`N` terms of the new expansion is that after `g N` terms of the old one.

## Main results

* `Asymptotics.HasAsymptoticExpansion.comp_strictMono`: the expansion along `g`.
-/

public section

open Finset

namespace Asymptotics

variable {α 𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {l : Filter α} {φ : ℕ → α → 𝕜} {a : ℕ → E} {f : α → E}

/-- If the coefficients `a n` vanish for all `n` outside the range of a strictly increasing
`g : ℕ → ℕ`, then `f ∼ ∑ φ n • a n` implies `f ∼ ∑ φ (g k) • a (g k)`. -/
theorem HasAsymptoticExpansion.comp_strictMono (hf : HasAsymptoticExpansion l φ a f) {g : ℕ → ℕ}
    (hg : StrictMono g) (ha : ∀ n ∉ Set.range g, a n = 0) :
    HasAsymptoticExpansion l (fun k => φ (g k)) (fun k => a (g k)) f := by
  refine .of_isBigO fun N => (hf.isBigO (g N)).congr_left fun x => ?_
  congr 1
  rw [← sum_image (s := range N) (f := fun n => φ n x • a n) hg.injective.injOn]
  refine (sum_subset (fun n hn => ?_) fun n hn hn' => ?_).symm
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hn
    exact mem_range.2 (hg (mem_range.1 hk))
  · rw [ha n, smul_zero]
    rintro ⟨k, rfl⟩
    exact hn' (mem_image_of_mem g (mem_range.2 (hg.lt_iff_lt.1 (mem_range.1 hn))))

end Asymptotics
