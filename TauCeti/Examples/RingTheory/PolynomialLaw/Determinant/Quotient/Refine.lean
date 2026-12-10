/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RingTheory.PolynomialLaw.Determinant.Quotient.Refine

/-!
# Examples: refining the group quotient of a determinant

* Refining to the same subgroup leaves the determinant unchanged.
* Refining a degree-two determinant from `G ⧸ G` gives the characteristic polynomial `(X − 1)²`
  at every element.
* The refinement from `G ⧸ G` of a degree-two determinant takes the two-term input
  `2[g] + 3[h]`, which maps to `5[1]`, to `25`.
-/

open TauCeti Determinant Polynomial

variable {A : Type} [CommRing A] {G : Type} [Group G] (V : Subgroup G) [V.Normal]

-- Refining to the same subgroup leaves the full law unchanged.
example {d : ℕ} (D : Determinant A (MonoidAlgebra A (G ⧸ V)) d) : D.refineQuotient le_rfl = D :=
  refineQuotient_self D

-- Refining a degree-two determinant from `G ⧸ G` gives `(X − 1)²` at every element.
example (D : Determinant A (MonoidAlgebra A (G ⧸ (⊤ : Subgroup G))) 2) (g : G) :
    (D.refineQuotient le_top).charpoly (MonoidAlgebra.of A (G ⧸ V) g) = (X - 1) ^ 2 := by
  rw [charpoly_refineQuotient_of, (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_top g),
    _root_.map_one, charpoly_one]

-- From `G ⧸ G`, the two-term input `2[g] + 3[h]` maps to `5[1]`, with degree-two value `25`.
example (D : Determinant A (MonoidAlgebra A (G ⧸ (⊤ : Subgroup G))) 2) (g h : G) :
    D.refineQuotient le_top
      ((2 : A) • MonoidAlgebra.of A (G ⧸ V) g + (3 : A) • MonoidAlgebra.of A (G ⧸ V) h) = 25 := by
  rw [refineQuotient_eq_comap, comap_apply, map_add, _root_.map_smul, _root_.map_smul,
    MonoidAlgebra.mapDomainAlgHom_of, MonoidAlgebra.mapDomainAlgHom_of, QuotientGroup.mapOfLE_mk,
    QuotientGroup.mapOfLE_mk,
    (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_top g),
    (QuotientGroup.eq_one_iff h).mpr (Subgroup.mem_top h), _root_.map_one, ← add_smul,
    Determinant.map_smul, Determinant.map_one]
  norm_num
