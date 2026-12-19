/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Geometry.Toric.Delzant.FacetRing.Graded
public import TauCeti.Geometry.Toric.Delzant.Quotient.Betti
import TauCeti.Geometry.Toric.Delzant.Quotient.Integral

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
has the additive structure of the cohomology of the toric manifold, degree by degree. Over `ℤ`, the
degree-`m` part of the facet ring and the integral cohomology `H^{2m}(M_Δ; ℤ)` have the same rank
(`TauCeti.Toric.IsDelzant.finrank_singularCohomology_eq_finrank_facetRingHomogeneousSubmodule`).
Here the integral cohomology is read in unit coefficients, the coefficients of its cup product, in
which it is free and finitely generated in every degree
(`TauCeti.Toric.IsDelzant.free_singularCohomology_delzantQuotient`,
`TauCeti.Toric.IsDelzant.finite_singularCohomology_delzantQuotient`).

In the top degree `n = dim V`, exactly one vertex has `n` descending edges
(`TauCeti.Toric.IsDelzant.existsUnique_card_descendingFacets_eq_finrank`), so the top Betti
number of the `2n`-dimensional toric manifold is `b_(2n)(M_Δ) = 1` over every division ring
(`TauCeti.Toric.IsDelzant.bettiNumber_delzantQuotient_two_mul_finrank`), matching the degree-`n`
part of the facet ring, which is spanned freely by the point class
(`TauCeti.Toric.IsDelzant.facetRingHomogeneousSubmodule_finrank_eq_span_pointClass`).

## Main results

* `TauCeti.Toric.IsDelzant.finrank_facetRingHomogeneousSubmodule_eq_bettiNumber`: the degree-`m`
  part of the facet ring has dimension the Betti number `b_(2m)` of the toric manifold.
* `TauCeti.Toric.IsDelzant.finrank_singularCohomology_eq_finrank_facetRingHomogeneousSubmodule`:
  `H^{2m}(M_Δ; ℤ)` and the degree-`m` part of the facet ring have the same rank.
* `TauCeti.Toric.IsDelzant.free_singularCohomology_delzantQuotient`,
  `TauCeti.Toric.IsDelzant.finite_singularCohomology_delzantQuotient`: in unit coefficients,
  `H^n(M_Δ; ℤ)` is free and finitely generated.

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

end IsDelzant

open CategoryTheory MonoidalCategory

namespace IsDelzant

variable {ι N V : Type} [Fintype ι] [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} (hΔ : IsDelzant i u c) (hi : IsIntegralLattice i)

-- The integral cohomology in unit coefficients is formed with the `ℤ`-linear structure of a
-- category of modules, as is the codomain of `TopCat.uliftIntegralCohomologyEquiv`.
attribute [local instance 1100] ModuleCat.instLinear

include hΔ hi

/-- **The integral cohomology of a Delzant toric manifold is free** in every degree, read in unit
coefficients. -/
theorem free_singularCohomology_delzantQuotient (n : ℕ) :
    Module.Free ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) n : Type) :=
  have := hΔ.free_singularCohomology_int_delzantQuotient hi (ULift.{0} ℤ) n
  Module.Free.of_equiv ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv n)

/-- **The integral cohomology of a Delzant toric manifold is finitely generated** in every degree,
read in unit coefficients. -/
theorem finite_singularCohomology_delzantQuotient (n : ℕ) :
    Module.Finite ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) n : Type) :=
  have := hΔ.finite_singularCohomology_int_delzantQuotient hi (ULift.{0} ℤ) n
  Module.Finite.equiv ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv n)

/-- **The facet ring has the ranks of the cohomology.** The rank of `H^{2m}(M_Δ; ℤ)`, read in unit
coefficients, is the rank of the degree-`m` part of the facet ring: both count the vertices of `Δ`
with `m` descending edges for a generic direction. -/
theorem finrank_singularCohomology_eq_finrank_facetRingHomogeneousSubmodule (m : ℕ) :
    Module.finrank ℤ ((TopCat.of (DelzantQuotient i u c)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) (2 * m) : Type) =
      Module.finrank ℤ (facetRingHomogeneousSubmodule i u c ℤ m) := by
  obtain ⟨x, hx⟩ := hΔ.exists_forall_edgeBasis_apply_ne_zero hi
  rw [← ((TopCat.of (DelzantQuotient i u c)).uliftIntegralCohomologyEquiv (2 * m)).finrank_eq,
    hΔ.finrank_singularCohomology_int_delzantQuotient_eq_bettiNumber hi ℚ (2 * m),
    ← hΔ.finrank_facetRingHomogeneousSubmodule_eq_bettiNumber hi ℚ m,
    hΔ.finrank_facetRingHomogeneousSubmodule_eq_ncard (k := ℚ) hi hx,
    hΔ.finrank_facetRingHomogeneousSubmodule_eq_ncard (k := ℤ) hi hx]

end IsDelzant

end TauCeti.Toric
