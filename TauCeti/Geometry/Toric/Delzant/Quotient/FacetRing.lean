/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Delzant.FacetRing.TopDegree
public import TauCeti.Geometry.Toric.Delzant.Quotient.Betti

/-!
# The graded pieces of the facet ring and the Betti numbers of a toric manifold

Let `Δ` be a Delzant polytope, with facet presentation `(u, c)` in an integral lattice
`i : N →+ V`, and let `M_Δ` be its symplectic toric manifold
(`TauCeti.Toric.DelzantQuotient i u c`). Choose a direction `x ∈ V` on which no edge vector of
`Δ` vanishes. The degree-`m` part of the facet ring has rank the number of vertices with `m`
descending edges (`TauCeti.Toric.IsDelzant.finrank_facetRingHomogeneousSubmodule_eq_ncard`). The
perfect Morse function `⟨μ_Δ, x⟩` on `M_Δ` has one critical point over each vertex, of index twice
the number of descending edges there, so the same count of vertices is the Betti number
`b_(2m)(M_Δ)` (`TauCeti.Toric.IsDelzant.bettiNumber_delzantQuotient_eq_ncard`). Hence, over every
field of coefficients, the degree-`m` part of the facet ring has dimension `b_(2m)(M_Δ)`
(`TauCeti.Toric.IsDelzant.finrank_facetRingHomogeneousSubmodule_eq_bettiNumber`): the facet ring
has the additive structure of the cohomology of the toric manifold, degree by degree.

In the top degree `n = dim V`, exactly one vertex has `n` descending edges
(`TauCeti.Toric.IsDelzant.existsUnique_card_descendingFacets_eq_finrank`), so the top Betti
number of the `2n`-dimensional toric manifold is `b_(2n)(M_Δ) = 1` over every division ring
(`TauCeti.Toric.IsDelzant.bettiNumber_delzantQuotient_two_mul_finrank`), matching the degree-`n`
part of the facet ring, which is spanned freely by the point class
(`TauCeti.Toric.IsDelzant.facetRingHomogeneousSubmodule_finrank_eq_span_pointClass`).

## Main results

* `TauCeti.Toric.IsDelzant.finrank_facetRingHomogeneousSubmodule_eq_bettiNumber`: the degree-`m`
  part of the facet ring has dimension the Betti number `b_(2m)` of the toric manifold.
* `TauCeti.Toric.IsDelzant.bettiNumber_delzantQuotient_two_mul_finrank`: the top Betti number of
  the toric manifold is `1`.

## References

* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian `T^n`-spaces*,
  Birkhäuser, 1994, Chapter 1 and Appendix 2.
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.2.
-/

public section

namespace TauCeti.Toric

universe w

namespace IsDelzant

variable {ι : Type w} {N V : Type*} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {i : N →+ V} {u : ι → N} {c : ι → ℝ}

/-- **The facet ring has the Betti numbers of the toric manifold.** Over every field `k`, the
degree-`m` part of the facet ring of a Delzant polytope `Δ` has dimension the Betti number
`b_(2m)(M_Δ)` of the symplectic toric manifold of `Δ`. -/
theorem finrank_facetRingHomogeneousSubmodule_eq_bettiNumber (hΔ : IsDelzant i u c)
    (hi : IsIntegralLattice i) (k : Type w) [Field k] (m : ℕ) :
    Module.finrank k (facetRingHomogeneousSubmodule i u c k m) =
      bettiNumber k (DelzantQuotient i u c) (2 * m) := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  rw [hΔ.finrank_facetRingHomogeneousSubmodule_eq_ncard hi hx m,
    hΔ.bettiNumber_delzantQuotient_eq_ncard hi k hx (2 * m)]
  -- Both sides count the vertices with `m` descending edges.
  refine Set.ncard_congr (fun v _ ↦ v.val) (fun v hv ↦ ⟨v.property, ?_⟩)
    (fun v w _ _ h ↦ Subtype.ext h) fun v ⟨hv, hvm⟩ ↦ ⟨⟨v, hv⟩, ?_, rfl⟩
  · rw [← card_descendingFacets (hΔ := hΔ) (hi := hi)]
    exact congrArg (2 * ·) hv
  · exact (card_descendingFacets _).trans (Nat.eq_of_mul_eq_mul_left two_pos hvm)

/-- **The top Betti number of a toric manifold.** Over every division ring `k`, the toric manifold
`M_Δ` of a Delzant polytope, of dimension `2n` for `n = dim V`, has `b_(2n)(M_Δ) = 1`: for a
generic direction exactly one vertex, the top one, has `n` descending edges. -/
theorem bettiNumber_delzantQuotient_two_mul_finrank (hΔ : IsDelzant i u c)
    (hi : IsIntegralLattice i) (k : Type w) [DivisionRing k] :
    bettiNumber k (DelzantQuotient i u c) (2 * Module.finrank ℝ V) = 1 := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  rw [hΔ.bettiNumber_delzantQuotient_eq_ncard hi k hx, Set.ncard_eq_one]
  obtain ⟨v, hv, huniq⟩ := hΔ.existsUnique_card_descendingFacets_eq_finrank hi hx
  refine ⟨v, Set.ext fun w ↦ ⟨fun ⟨hw, hwn⟩ ↦ ?_, ?_⟩⟩
  · have hcard : (hΔ.descendingFacets hi x ⟨w, hw⟩).card = Module.finrank ℤ N := by
      rw [card_descendingFacets, hi.finrank_eq]
      exact Nat.eq_of_mul_eq_mul_left two_pos hwn
    exact congrArg Subtype.val (huniq ⟨w, hw⟩ hcard)
  · rintro rfl
    exact ⟨v.property, by rw [← card_descendingFacets (hΔ := hΔ) (hi := hi), hv, hi.finrank_eq]⟩

end IsDelzant

end TauCeti.Toric
