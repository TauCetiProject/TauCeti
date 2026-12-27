/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Quotients of functions of different orders

If `f = o(g)` and `f` is eventually nonzero, then `g / f` tends to infinity. This is a converse of
`Asymptotics.IsLittleO.of_tendsto_div_atTop`, with values in a normed division ring.
-/

public section

open Bornology Filter

/-- If `f = o(g)` along `l`, and `f` is eventually nonzero along `l`, then `g / f` tends to
infinity in norm along `l`. Where `f` vanishes, `g / f` is `0` by convention, so the second
condition is needed. -/
theorem Asymptotics.IsLittleO.tendsto_div_cobounded {α 𝕜 : Type*} [NormedDivisionRing 𝕜]
    {l : Filter α} {f g : α → 𝕜} (h : f =o[l] g) (hf : ∀ᶠ x in l, f x ≠ 0) :
    Tendsto (fun x ↦ g x / f x) l (cobounded 𝕜) := by
  have hne : ∀ᶠ x in l, f x / g x ≠ 0 := by
    filter_upwards [hf, h.isBigO.eq_zero_imp] with x hx hgx
    exact div_ne_zero hx (mt hgx hx)
  simpa [Function.comp_def] using
    tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨h.tendsto_div_nhds_zero, hne⟩)
