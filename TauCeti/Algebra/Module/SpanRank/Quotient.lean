/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Module.SpanRank
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Generating families of a quotient module

If `M` is spanned modulo a submodule `N` by a family of at most `r` elements, then the quotient
`M ⧸ N` is spanned by a family indexed by `Fin r`: the images of the family span the quotient,
and a shorter family is padded with zeros.

## Main results

* `Submodule.exists_fin_span_range_eq_top_of_span_sup_eq_top`: if `span R (Set.range y) ⊔ N = ⊤`
  for a family `y` of at most `r` elements, then `M ⧸ N` is spanned by `r` elements.

## References

* M. Raynaud and L. Gruson, *Critères de platitude et de projectivité*, Première partie, proof of
  Lemme 5.4.2, which counts the generators of a quotient in this way.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If `M` is spanned modulo a submodule `N` by a family of at most `r` elements, then `M ⧸ N` is
spanned by a family of `r` elements. -/
theorem exists_fin_span_range_eq_top_of_span_sup_eq_top {κ : Type*} [Finite κ]
    {N : Submodule R M} {y : κ → M} (hy : span R (Set.range y) ⊔ N = ⊤) {r : ℕ}
    (hr : Nat.card κ ≤ r) : ∃ x : Fin r → M ⧸ N, span R (Set.range x) = ⊤ := by
  have hfin := Set.finite_range y
  have hcard := Set.ncard_image_le (f := y) (s := Set.univ)
  rw [Set.image_univ, Set.ncard_univ] at hcard
  rw [sup_comm, ← span_image_mkQ_eq_top_iff] at hy
  rw [← hy, ← FG.spanFinrank_le_iff_exists_fin_generating_family (fg_span (hfin.image _))]
  exact (spanFinrank_span_le_ncard_of_finite (hfin.image _)).trans
    (((Set.ncard_image_le hfin).trans hcard).trans hr)

end Submodule
