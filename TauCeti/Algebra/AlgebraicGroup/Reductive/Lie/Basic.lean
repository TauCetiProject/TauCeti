/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import Mathlib.Algebra.Lie.Semisimple.Defs
import TauCeti.Algebra.AlgebraicGroup.Derived.Semisimple
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Lie
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.LieContainment
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Reductive
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Naturality
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Diagonalizable.Basic
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# The Lie algebra of a reductive group in characteristic zero

Over a field of characteristic zero, the tangent Lie algebra of a reductive affine group `G` is
reductive: its solvable radical equals its center. This connects the group-theoretic definition
using the unipotent radical with the Lie-algebra structure theorem. In particular the Lie algebra is
the direct sum of its center and its derived ideal, and that derived ideal has nondegenerate Killing
form. The derived ideal is the Lie algebra of the derived subgroup `[G, G]`.

The proof starts from the derived subgroup, which is semisimple. Its Lie algebra has nondegenerate
Killing form, so it is perfect. It contains `[Lie(G), Lie(G)]` because `G / [G, G]` is commutative,
and so it is equal to `[Lie(G), Lie(G)]`. The same holds for tangent vectors with values in a
commutative algebra, because those of `[G, G]` are spanned by the scalar-valued ones. A Lie
algebra whose derived ideal has trivial radical has central radical.

Import `TauCeti.Algebra.Lie.Reductive.Basic` and install `hG.hasCentralRadical_lieAlgebra` as a
local instance to apply `TauCeti.isCompl_center_derivedSeries` and
`TauCeti.isKilling_derivedSeries` to the tangent Lie algebra.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.derivedSeries_eq_lieIdeal_derivedDefiningIdeal`: the Lie
  algebra of the derived subgroup is the derived Lie algebra, with values in any commutative
  algebra.
* `TauCeti.reductiveCommHopfAlgProperty.hasCentralRadical_lieAlgebra`,
  `TauCeti.reductiveCommHopfAlgProperty.hasCentralRadical_dual_cotangentSpace`: the Lie algebra of
  a reductive group is reductive, for its two models.
* `TauCeti.reductiveCommHopfAlgProperty.disjoint_lieSubalgebra_unipotentRadical_center`: over an
  algebraically closed field, the Lie algebra of the unipotent radical of a closed subgroup meets
  the center of `Lie(G)` trivially.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Proposition 7.8 and Corollary 7.9, for
  `Lie([G, G]) = [Lie(G), Lie(G)]`, which holds there for every connected group. The proof here is
  different: it uses that the derived subgroup of a reductive group is semisimple.
* J. E. Humphreys, *Linear Algebraic Groups*, §13.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 19 and 22.
-/

public section

namespace TauCeti.reductiveCommHopfAlgProperty

universe u w

variable {k : Type u} [Field k] [CharZero k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The scalar-valued tangent vectors of the derived subgroup belong to the derived Lie algebra. -/
private theorem mem_derivedSeries_of_mem_lieSubalgebra (hH : reductiveCommHopfAlgProperty k H)
    {d : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hd : d ∈ (CommHopfAlgCat.derivedDefiningIdeal H.obj).lieSubalgebra (B := k)) :
    d ∈ LieAlgebra.derivedSeries k (Derivation k H (Bialgebra.CounitAlgebra k H k)) 1 := by
  rw [HopfIdeal.lieSubalgebra_eq_range, LieHom.mem_range] at hd
  obtain ⟨e, rfl⟩ := hd
  have := hH.semisimple_derived.isKilling_lieAlgebra
  refine LieHom.map_mem_derivedSeries _ 1 ?_
  rw [derivedSeries_one_eq_top_of_isKilling]
  exact LieSubmodule.mem_top e

/-- **The Lie algebra of the derived subgroup of a reductive group is the derived Lie algebra**, in
characteristic zero: `Lie([G, G]) = [Lie(G), Lie(G)]`, for tangent vectors with values in any
commutative algebra. -/
theorem derivedSeries_eq_lieIdeal_derivedDefiningIdeal (hH : reductiveCommHopfAlgProperty k H)
    {B : Type w} [CommRing B] [Algebra k B] :
    LieAlgebra.derivedSeries B (Derivation k H (Bialgebra.CounitAlgebra k H B)) 1 =
      (CommHopfAlgCat.isNormal_derivedDefiningIdeal H.obj).lieIdeal (B := B) := by
  have := hH.smooth
  refine le_antisymm (CommHopfAlgCat.derivedSeries_le_lieIdeal_derivedDefiningIdeal H.obj)
    fun d hd ↦ ?_
  rw [← LieIdeal.mem_toLieSubalgebra, HopfIdeal.IsNormal.lieIdeal_toLieSubalgebra,
    ← LieSubalgebra.mem_toSubmodule, HopfIdeal.toSubmodule_lieSubalgebra_eq_span_mapValue] at hd
  rw [← LieIdeal.mem_toLieSubalgebra, ← LieSubalgebra.mem_toSubmodule,
    LieAlgebra.coe_derivedSeries_one_eq]
  refine Submodule.span_le.mpr ?_ hd
  rintro _ ⟨e, he, rfl⟩
  -- The tangent vector `e` is a sum of brackets, and extending the coefficients preserves brackets.
  have he' := hH.mem_derivedSeries_of_mem_lieSubalgebra he
  rw [← LieIdeal.mem_toLieSubalgebra, ← LieSubalgebra.mem_toSubmodule,
    LieAlgebra.coe_derivedSeries_one_eq] at he'
  refine (Submodule.span_le (p := ((Submodule.span B _).restrictScalars k).comap
    (Derivation.mapValue (Algebra.ofId k B)))).mpr ?_ he'
  rintro _ ⟨x, y, rfl⟩
  exact Submodule.subset_span ⟨_, _, (Derivation.mapValue_lie _ x y).symm⟩

/-- The Lie algebra of a reductive affine group over a field of characteristic zero has solvable
radical equal to its center. -/
theorem hasCentralRadical_lieAlgebra (hH : reductiveCommHopfAlgProperty k H) :
    LieAlgebra.HasCentralRadical k
      (Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  have := hH.semisimple_derived.isKilling_lieAlgebra
  have h : (CommHopfAlgCat.derivedDefiningIdeal H.obj).lieSubalgebra (B := k) =
      LieIdeal.toLieSubalgebra k _
        (LieAlgebra.derivedSeries k (Derivation k H (Bialgebra.CounitAlgebra k H k)) 1) := by
    rw [hH.derivedSeries_eq_lieIdeal_derivedDefiningIdeal,
      HopfIdeal.IsNormal.lieIdeal_toLieSubalgebra]
  have : LieAlgebra.IsKilling k
      (LieAlgebra.derivedSeries k (Derivation k H (Bialgebra.CounitAlgebra k H k)) 1) :=
    LieAlgebra.isKilling_of_equiv ((HopfIdeal.quotientLieEquiv (R := k) (B := k)
      (CommHopfAlgCat.derivedDefiningIdeal H.obj)).trans (LieEquiv.ofEq _ _ (congrArg _ h)))
  exact hasCentralRadical_of_hasTrivialRadical_derivedSeries k _

/-- The Lie algebra of a reductive affine group over a field of characteristic zero, in its
cotangent-dual model `(ker ε / ker ε²)*`, has solvable radical equal to its center. This is the
model on which the adjoint representation and the nilpotent cone are defined. -/
theorem hasCentralRadical_dual_cotangentSpace (hH : reductiveCommHopfAlgProperty k H) :
    LieAlgebra.HasCentralRadical k (Module.Dual k (Bialgebra.CotangentSpace k H)) :=
  have := hH.hasCentralRadical_lieAlgebra
  LieAlgebra.hasCentralRadical_of_equiv Derivation.cotangentDualLieEquiv.symm

/-- In a reductive group `G` over an algebraically closed field of characteristic zero, the Lie
algebra of the unipotent radical of a closed subgroup meets the center of `Lie(G)` trivially: the
center is the Lie algebra of the solvable radical of `G`, which is a torus. -/
theorem disjoint_lieSubalgebra_unipotentRadical_center [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k H) (B : HopfIdeal k H) :
    Disjoint (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule
      (LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k))).toSubmodule := by
  have := hH.hasCentralRadical_lieAlgebra
  have := hH.geometricallyConnected.connectedSpace
  have hJ : DiagonalizableGroup.groupLikeSpannedProperty k (FiniteTypeCommHopfAlgCat.quotient H
      (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H)) :=
    (torusCommHopfAlgProperty.split k _ hH.torus_solvableRadical).groupLikeSpanned k _
  rw [← LieAlgebra.radical_eq_center,
    ← FiniteTypeCommHopfAlgCat.lieIdeal_solvableRadicalDefiningIdeal_eq_radical H,
    ← LieIdeal.toLieSubalgebra_toSubmodule, HopfIdeal.IsNormal.lieIdeal_toLieSubalgebra]
  exact HopfIdeal.disjoint_lieSubalgebra_unipotentRadical B hJ

end TauCeti.reductiveCommHopfAlgProperty
