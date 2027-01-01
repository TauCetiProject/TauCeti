/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Invariant.Defs

import TauCeti.RingTheory.Invariant.Minpoly

/-!
# Artin's theorem for actions with finite orbits

Let a group `G` act by automorphisms on a field `L`. Suppose the image of a field `K` in `L`
contains every fixed element. If every orbit is finite, then `L / K` is Galois. The image of `K`
may strictly contain the fixed field. By `TauCeti.RingTheory.Invariant.Minpoly`, every element is
separable and its minimal polynomial maps to a divisor of the product of `X - y` over its orbit,
so it splits in `L`.

Neither finiteness of `G` nor faithfulness is required.

## Main results

* `TauCeti.Algebra.IsInvariant.isGalois_of_finite_orbit`: if the base field contains the fixed
  elements and all orbits are finite, the extension is Galois.

## References

* [S. Lang, *Algebra*][serge_lang_algebra], Chapter VI, §1, Theorem 1.8 (Artin's theorem), whose
  proof bounds degrees by orbit polynomials.
-/

public section

open Polynomial MulAction

namespace TauCeti.Algebra.IsInvariant

variable (K : Type*) {L : Type*} {G : Type*} [Field K] [Field L] [Algebra K L] [Group G]
  [MulSemiringAction G L] [Algebra.IsInvariant K L G]

/-- **Artin's theorem for finite orbits**. If all orbits are finite, the extension is Galois
over any base field containing the fixed elements. -/
theorem isGalois_of_finite_orbit (h : ∀ x : L, (orbit G x).Finite) : IsGalois K L := by
  have hsep : Algebra.IsSeparable K L := ⟨fun x ↦ isSeparable_of_finite_orbit K (h x)⟩
  refine { to_isSeparable := hsep, to_normal := ?_ }
  refine { isAlgebraic := Algebra.IsAlgebraic.isAlgebraic, splits' := fun x ↦ ?_ }
  exact Splits.of_dvd (Splits.prod fun y _ ↦ Splits.X_sub_C y)
    (monic_prod_X_sub_C id (h x).toFinset).ne_zero
    (map_minpoly_dvd_prod_orbit K (h x))

end TauCeti.Algebra.IsInvariant
