/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer

/-!
# The smallest closed subgroup whose Lie algebra contains given tangent vectors

Let `G = Spec H` be an affine group over a field `k` and let `S` be a set of tangent vectors of `G`
at the identity. Among the closed subgroups of `G` whose Lie algebra contains `S` there is a
smallest one, because the Lie algebra of an intersection of closed subgroup schemes is the
intersection of their Lie algebras. We call its Hopf ideal the *hull* of `S`.

The hull is how information about a Lie subalgebra `𝔪` is turned into information about a group:
if `𝔪` satisfies a condition that defines a closed subgroup of `G`, such as stabilizing a subspace
of a representation, then the whole hull satisfies it, and so does the Lie algebra of the hull. The
Lie algebra of the hull contains `𝔪` but can be larger, since not every Lie subalgebra is the Lie
algebra of a closed subgroup. In characteristic zero, `𝔪` is the Lie algebra of some closed subgroup
exactly when it is the Lie algebra of its hull.

Hopf ideals reverse inclusions of closed subgroups, so the smallest closed subgroup is given by the
largest Hopf ideal.

## Main declarations

* `TauCeti.HopfIdeal.lieHull`: the Hopf ideal of the smallest closed subgroup whose Lie algebra
  contains a set of tangent vectors.
* `TauCeti.HopfIdeal.le_lieHull_iff`: its universal property.
* `TauCeti.HopfIdeal.geometricallyConnected_quotient_lieHull`: the hull is geometrically connected
  when `G` is of finite type.
* `TauCeti.HopfIdeal.lieHull_lieSubalgebra`: in characteristic zero, a geometrically connected
  closed subgroup is the hull of its Lie algebra.
* `Submodule.stabilizerHopfIdeal_le_lieHull_iff`: a subspace of a representation is stable under the
  hull of `S` exactly when it is stable under `S`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §7.1, where the hull of `S` is `𝒜(S)`.
-/

public section

namespace TauCeti.HopfIdeal

open CategoryTheory

universe u v w

section Basic

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
variable {B : Type w} [CommRing B] [Algebra R B]

/-- The Hopf ideal of the smallest closed subgroup whose Lie algebra contains the set `S` of tangent
vectors. -/
noncomputable def lieHull (S : Set (Derivation R H (Bialgebra.CounitAlgebra R H B))) :
    HopfIdeal R H :=
  sSup {I | S ⊆ I.lieSubalgebra (B := B)}

variable {S S' : Set (Derivation R H (Bialgebra.CounitAlgebra R H B))} {I : HopfIdeal R H}

/-- The Lie algebra of the hull of `S` contains `S`. -/
theorem subset_lieSubalgebra_lieHull (S : Set (Derivation R H (Bialgebra.CounitAlgebra R H B))) :
    S ⊆ (lieHull S).lieSubalgebra (B := B) :=
  fun _ hd ↦ mem_lieSubalgebra_sSup_iff.mpr fun _ hI ↦ hI hd

/-- **The universal property of the hull**: a closed subgroup contains the hull of `S` exactly when
its Lie algebra contains `S`. -/
theorem le_lieHull_iff : I ≤ lieHull S ↔ S ⊆ I.lieSubalgebra (B := B) :=
  ⟨fun h ↦ (subset_lieSubalgebra_lieHull S).trans (lieSubalgebra_antitone h), fun h ↦ le_sSup h⟩

/-- A larger set of tangent vectors has a larger hull, cut out by a smaller Hopf ideal. -/
theorem lieHull_antitone :
    Antitone (lieHull : Set (Derivation R H (Bialgebra.CounitAlgebra R H B)) → HopfIdeal R H) :=
  fun _ _ h ↦ le_lieHull_iff.mpr (h.trans (subset_lieSubalgebra_lieHull _))

/-- The hull of the empty set is the trivial subgroup. -/
@[simp]
theorem lieHull_empty :
    lieHull (∅ : Set (Derivation R H (Bialgebra.CounitAlgebra R H B))) = augmentation R H :=
  le_antisymm (le_augmentation R H _) (le_lieHull_iff.mpr (Set.empty_subset _))

end Basic

section Field

variable {k : Type u} [Field k]

/-- **The hull of a set of tangent vectors is geometrically connected**, in an affine group of
finite type over a field. -/
theorem geometricallyConnected_quotient_lieHull {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    (S : Set (Derivation k H (Bialgebra.CounitAlgebra k H k))) :
    geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H (lieHull S)) := by
  -- The identity component is defined for groups bundled with a proof of finite type. The quotient
  -- of such a group abbreviates the quotient of the underlying group.
  let I : HopfIdeal k (FiniteTypeCommHopfAlgCat.of k H) := lieHull S
  -- The identity component of the hull has the same Lie algebra, so it contains the hull.
  have hI : I.identityComponent = I := le_antisymm
    (le_lieHull_iff.mpr (I.lieSubalgebra_identityComponent ▸ subset_lieSubalgebra_lieHull S))
    I.le_identityComponent
  have h := I.geometricallyConnected_identityComponent
  rwa [hI] at h

/-- In characteristic zero, a geometrically connected closed subgroup is the hull of its Lie
algebra. -/
theorem lieHull_lieSubalgebra [CharZero k] {H : _root_.CommHopfAlgCat.{v} k} {I : HopfIdeal k H}
    [Algebra.FiniteType k (H ⧸ I.toIdeal)]
    (hI : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H I)) :
    lieHull (I.lieSubalgebra (B := k) : Set (Derivation k H (Bialgebra.CounitAlgebra k H k))) = I :=
  le_antisymm
    (le_of_lieSubalgebra_le_of_geometricallyConnected hI (subset_lieSubalgebra_lieHull _))
    (le_lieHull_iff.mpr subset_rfl)

/-- The hull of `S` stabilizes a subspace of a representation exactly when `S` does. -/
theorem _root_.Submodule.stabilizerHopfIdeal_le_lieHull_iff {H : Type v} [CommRing H]
    [HopfAlgebra k H] {V : Type w} [AddCommGroup V] [Module k V] [Comodule k H V]
    {W : Submodule k V}
    {S : Set (Derivation k H (Bialgebra.CounitAlgebra k H k))} :
    W.stabilizerHopfIdeal H ≤ lieHull S ↔
      ∀ d ∈ S, ∀ w ∈ W, Comodule.differential (R := k) (H := H) (M := V) d w ∈ W := by
  rw [le_lieHull_iff]
  exact forall₂_congr fun d _ ↦ Submodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff W d

end Field

end TauCeti.HopfIdeal
