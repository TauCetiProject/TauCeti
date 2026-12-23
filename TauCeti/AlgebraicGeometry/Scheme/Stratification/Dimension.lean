/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Stratification.Smooth
public import TauCeti.Topology.KrullDimension.Local
import TauCeti.AlgebraicGeometry.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.KrullDimension.Basic

/-!
# Dimension of the smooth closed filtration

Let `f : X ⟶ Y` be a morphism of schemes locally of finite presentation, with `X` locally
Noetherian, and let `S` be a closed subset of `X`. The smooth closed filtration of `S`
(`AlgebraicGeometry.Scheme.Hom.smoothClosedFiltration`) repeatedly removes the smooth locus of
the reduced induced closed subscheme over `Y`. Every term and every smooth stratum has dimension
at most `dim S`.

Now let `X` be locally of finite type over a perfect field `K`, and take the filtration with
respect to the structure morphism. The reduced induced closed subscheme on `S` is then
geometrically reduced, so the singular locus `S_sing` satisfies `dim S_sing + 1 ≤ dim S`
(`Scheme.Hom.topologicalKrullDim_compl_smoothLocus_add_one_le`). Hence the `n`-th term `S_n`
satisfies `dim S_n + n ≤ dim S`, and the filtration is empty from step `n` on whenever
`dim S < n`. This termination bound needs no quasi-compactness, unlike
`Scheme.Hom.exists_smoothClosedFiltration_eq_bot`, but its hypothesis `dim S < n` requires `dim S`
to be less than `⊤`. No irreducibility or pure dimensionality is assumed.

For a point `x` of such an `X`, let `Z` be the closure of `x` with its reduced structure, an
integral closed subscheme. The singular locus `Z_sing` satisfies
`dim Z_sing + coheight x + 1 ≤ dim_x X`, where `coheight x` is the Krull dimension of the local
ring at `x`. If `X` is pure of dimension `d`, the right side is `d`.

## Main results

All declarations are in the namespace `AlgebraicGeometry.Scheme.Hom`. The first item assumes
that `f` is locally of finite presentation and `X` is locally Noetherian; the others assume that
`X` is locally of finite type over a perfect field.

* `topologicalKrullDim_smoothStratum_le` and `topologicalKrullDim_smoothClosedFiltration_le`:
  strata and terms have dimension at most `dim S`.
* `topologicalKrullDim_reducedNonsmoothRemainder_add_one_le`: `dim S_sing + 1 ≤ dim S`.
* `topologicalKrullDim_smoothClosedFiltration_add_le`: the `n`-th term `S_n` satisfies
  `dim S_n + n ≤ dim S`.
* `smoothClosedFiltration_eq_bot_of_topologicalKrullDim_lt`: the filtration is empty from step
  `n` on whenever `dim S < n`.
* `topologicalKrullDim_reducedNonsmoothRemainder_closure_add_coheight_add_one_le`: the singular
  locus `Z_sing` of the closure `Z` of `x` satisfies `dim Z_sing + coheight x + 1 ≤ dim_x X`.

## References

Adapted from the dimension bounds in
[HodgeConjecture, SingularLocusDimension.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Smooth/SingularLocusDimension.lean),
[HodgeConjecture, ClosedFiltration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Stratification/ClosedFiltration.lean)
and
[HodgeConjecture, SingularClosedFiltration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/SingularClosedFiltration.lean),
which prove them over `ℂ` for the singular locus of a subvariety of codimension `p` in a smooth
projective variety of dimension `d`, with the bound `d - p`.
-/

public section

open Topology TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsLocallyNoetherian X] [LocallyOfFinitePresentation f]

/-- For `f` locally of finite presentation on a locally Noetherian scheme, a smooth stratum of a
closed support `S` has dimension at most that of `S`. -/
theorem topologicalKrullDim_smoothStratum_le (S : Closeds X) :
    topologicalKrullDim (f.smoothStratum S) ≤ topologicalKrullDim (S : Set X) :=
  ((f.smoothStratumι S).isEmbedding.codRestrict _ fun x ↦
    ((f.range_smoothStratumι S).le ⟨x, rfl⟩).1).isInducing.topologicalKrullDim_le

/-- For `f` locally of finite presentation on a locally Noetherian scheme, every term of the smooth
closed filtration of `S` has dimension at most that of `S`. -/
theorem topologicalKrullDim_smoothClosedFiltration_le (S : Closeds X) (n : ℕ) :
    topologicalKrullDim (f.smoothClosedFiltration S n : Set X) ≤ topologicalKrullDim (S : Set X) :=
  (IsEmbedding.inclusion (SetLike.coe_subset_coe.mpr
    ((f.smoothClosedFiltration_antitone S n.zero_le).trans_eq
      (f.smoothClosedFiltration_zero S)))).isInducing.topologicalKrullDim_le

end

variable {K : Type u} [Field K] [PerfectField K] {X : Scheme.{u}} (g : X ⟶ Spec (.of K))
  [LocallyOfFiniteType g]

/-- **Dimension drop across the singular locus.** For a scheme locally of finite type over a
perfect field, the singular locus of the reduced induced closed subscheme on `S` satisfies
`dim S_sing + 1 ≤ dim S`. -/
theorem topologicalKrullDim_reducedNonsmoothRemainder_add_one_le (S : Closeds X) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
    topologicalKrullDim (g.reducedNonsmoothRemainder S : Set X) + 1 ≤
      topologicalKrullDim (S : Set X) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have hS : Set.range (Scheme.IdealSheafData.vanishingIdeal S).subschemeι = (S : Set X) :=
    (Scheme.IdealSheafData.range_subschemeι _).trans
      (Scheme.IdealSheafData.coe_support_vanishingIdeal S)
  have hι := (Scheme.IdealSheafData.vanishingIdeal S).subschemeι.isEmbedding
  -- The remainder is the image of the nonsmooth locus under the closed embedding of the support.
  rw [coe_reducedNonsmoothRemainder,
    (hι.homeomorphImage _).symm.isHomeomorph.topologicalKrullDim_eq, ← hS,
    topologicalKrullDim_range_of_isPreimmersion]
  exact topologicalKrullDim_compl_smoothLocus_add_one_le _

/-- **Dimension drop along the smooth closed filtration.** For a scheme locally of finite type over
a perfect field, the `n`-th term `S_n` of the smooth closed filtration of `S` satisfies
`dim S_n + n ≤ dim S`. -/
theorem topologicalKrullDim_smoothClosedFiltration_add_le (S : Closeds X) (n : ℕ) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
    topologicalKrullDim (g.smoothClosedFiltration S n : Set X) + n ≤
      topologicalKrullDim (S : Set X) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  induction n with
  | zero => rw [Nat.cast_zero, add_zero, smoothClosedFiltration_zero]
  | succ n ih =>
    rw [smoothClosedFiltration_succ', Nat.cast_succ, ← add_assoc, add_right_comm]
    exact (add_le_add (g.topologicalKrullDim_reducedNonsmoothRemainder_add_one_le _) le_rfl).trans
      ih

/-- **Termination by dimension.** For a scheme locally of finite type over a perfect field, the
smooth closed filtration of `S` is empty from step `n` on whenever `dim S < n`. -/
theorem smoothClosedFiltration_eq_bot_of_topologicalKrullDim_lt {S : Closeds X} {n : ℕ}
    (h : topologicalKrullDim (S : Set X) < n) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
    g.smoothClosedFiltration S n = ⊥ := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  by_contra hne
  have h0 : 0 ≤ topologicalKrullDim (g.smoothClosedFiltration S n : Set X) :=
    TauCeti.topologicalKrullDim_nonneg_iff.mpr (Closeds.coe_nonempty.mpr hne).to_subtype
  have := ((add_le_add h0 le_rfl).trans
    (g.topologicalKrullDim_smoothClosedFiltration_add_le S n)).trans_lt h
  rw [zero_add] at this
  exact lt_irrefl _ this

/-- **Dimension bound for the singular locus of a subvariety.** Let `X` be locally of finite type
over a perfect field and `x : X`. The singular locus `Z_sing` of the closure `Z` of `x` with its
reduced structure satisfies `dim Z_sing + coheight x + 1 ≤ dim_x X`. If `X` is pure of dimension
`d`, the right side is `d`
(`TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional`). -/
theorem topologicalKrullDim_reducedNonsmoothRemainder_closure_add_coheight_add_one_le (x : X) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
    topologicalKrullDim (g.reducedNonsmoothRemainder (Closeds.closure {x}) : Set X) +
      Order.coheight x + 1 ≤ TauCeti.topologicalKrullDimAt X x := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  -- The dimension formula is stated for a scheme over `K`; with this instance the structure
  -- morphism `X ↘ Spec (.of K)` is the projection of `⟨g⟩`, which reduces to `g`.
  let : X.Over (Spec (.of K)) := ⟨g⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := ‹LocallyOfFiniteType g›
  have h := g.topologicalKrullDim_reducedNonsmoothRemainder_add_one_le (Closeds.closure {x})
  rw [Closeds.coe_closure] at h
  rw [topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure K x,
    ringKrullDim_stalk_eq_coheight, add_right_comm, add_comm (Order.coheight x : WithBot ℕ∞)]
  exact add_le_add h le_rfl

end AlgebraicGeometry.Scheme.Hom
