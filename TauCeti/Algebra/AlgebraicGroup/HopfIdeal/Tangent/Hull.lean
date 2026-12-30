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
intersection of their Lie algebras. We call it the *algebraic hull* of `S`, or just its hull,
and `Set.algebraicHullHopfIdeal` is its Hopf ideal.

The hull is how information about a Lie subalgebra `𝔪` is turned into information about a group:
if `𝔪` satisfies a condition that defines a closed subgroup of `G`, such as stabilizing a subspace
of a representation, then the whole hull satisfies it, and so does the Lie algebra of the hull. The
Lie algebra of the hull contains `𝔪` but can be larger, since not every Lie subalgebra is the Lie
algebra of a closed subgroup. In characteristic zero, `𝔪` is the Lie algebra of some closed subgroup
exactly when it is the Lie algebra of its hull.

Hopf ideals reverse inclusions of closed subgroups, so the smallest closed subgroup is given by the
largest Hopf ideal.

## Main declarations

* `Set.algebraicHullHopfIdeal`: the Hopf ideal of the smallest closed subgroup whose Lie algebra
  contains a set of tangent vectors.
* `TauCeti.HopfIdeal.le_algebraicHullHopfIdeal_iff`, `Set.mem_algebraicHullHopfIdeal_iff`: its
  universal property, and its elements.
* `TauCeti.HopfIdeal.gc_algebraicHullHopfIdeal`: the hull is left adjoint to the Lie algebra.
* `Set.geometricallyConnected_quotient_algebraicHullHopfIdeal`: the hull is geometrically connected
  when `G` is of finite type.
* `TauCeti.HopfIdeal.algebraicHullHopfIdeal_lieSubalgebra`: in characteristic zero, a geometrically
  connected closed subgroup of finite type is the hull of its Lie algebra.
* `Submodule.stabilizerHopfIdeal_le_algebraicHullHopfIdeal_iff`: a subspace of a representation is
  stable under the hull of `S` exactly when it is stable under `S`.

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
noncomputable def _root_.Set.algebraicHullHopfIdeal
    (S : Set (Derivation R H (Bialgebra.CounitAlgebra R H B))) :
    HopfIdeal R H :=
  sSup {I | S ⊆ I.lieSubalgebra (B := B)}

variable {S S' : Set (Derivation R H (Bialgebra.CounitAlgebra R H B))} {I : HopfIdeal R H}

/-- The Hopf ideal of the hull of `S` is the supremum of the Hopf ideals whose Lie algebra contains
`S`. -/
theorem _root_.Set.algebraicHullHopfIdeal_def
    (S : Set (Derivation R H (Bialgebra.CounitAlgebra R H B))) :
    S.algebraicHullHopfIdeal = sSup {I | S ⊆ I.lieSubalgebra (B := B)} :=
  (rfl)

/-- The Lie algebra of the hull of `S` contains `S`. -/
theorem _root_.Set.subset_lieSubalgebra_algebraicHullHopfIdeal
    (S : Set (Derivation R H (Bialgebra.CounitAlgebra R H B))) :
    S ⊆ S.algebraicHullHopfIdeal.lieSubalgebra (B := B) :=
  fun _ hd ↦ mem_lieSubalgebra_sSup_iff.mpr fun _ hI ↦ hI hd

/-- **The universal property of the hull**: a closed subgroup contains the hull of `S` exactly when
its Lie algebra contains `S`. -/
theorem le_algebraicHullHopfIdeal_iff :
    I ≤ S.algebraicHullHopfIdeal ↔ S ⊆ I.lieSubalgebra (B := B) :=
  ⟨fun h ↦ S.subset_lieSubalgebra_algebraicHullHopfIdeal.trans (lieSubalgebra_antitone h),
    fun h ↦ le_sSup h⟩

/-- A function vanishes on the hull of `S` exactly when it vanishes on some closed subgroup whose
Lie algebra contains `S`. -/
theorem _root_.Set.mem_algebraicHullHopfIdeal_iff {x : H} :
    x ∈ S.algebraicHullHopfIdeal ↔ ∃ I : HopfIdeal R H, S ⊆ I.lieSubalgebra (B := B) ∧ x ∈ I :=
  ⟨fun hx ↦ ⟨S.algebraicHullHopfIdeal, S.subset_lieSubalgebra_algebraicHullHopfIdeal, hx⟩,
    fun ⟨_, hI, hx⟩ ↦ le_algebraicHullHopfIdeal_iff.mpr hI hx⟩

/-- The hull, as a function from sets of tangent vectors to closed subgroups, is left adjoint to the
Lie algebra. Closed subgroups are ordered by inclusion, which is the dual order on Hopf ideals. -/
theorem gc_algebraicHullHopfIdeal :
    GaloisConnection
      (fun S : Set (Derivation R H (Bialgebra.CounitAlgebra R H B)) ↦
        OrderDual.toDual S.algebraicHullHopfIdeal)
      (fun I ↦ ((OrderDual.ofDual I).lieSubalgebra (B := B) :
        Set (Derivation R H (Bialgebra.CounitAlgebra R H B)))) :=
  fun _ _ ↦ le_algebraicHullHopfIdeal_iff

/-- A larger set of tangent vectors has a larger hull, cut out by a smaller Hopf ideal. -/
theorem _root_.Set.algebraicHullHopfIdeal_antitone :
    Antitone (Set.algebraicHullHopfIdeal :
      Set (Derivation R H (Bialgebra.CounitAlgebra R H B)) → HopfIdeal R H) :=
  fun _ _ h ↦ gc_algebraicHullHopfIdeal.monotone_l h

/-- A set of tangent vectors and the Lie algebra of its hull have the same hull. -/
@[simp]
theorem _root_.Set.algebraicHullHopfIdeal_lieSubalgebra_algebraicHullHopfIdeal
    (S : Set (Derivation R H (Bialgebra.CounitAlgebra R H B))) :
    (S.algebraicHullHopfIdeal.lieSubalgebra (B := B) :
      Set (Derivation R H (Bialgebra.CounitAlgebra R H B))).algebraicHullHopfIdeal =
        S.algebraicHullHopfIdeal :=
  gc_algebraicHullHopfIdeal.l_u_l_eq_l S

/-- The hull of the empty set is the trivial subgroup. -/
@[simp]
theorem _root_.Set.algebraicHullHopfIdeal_empty :
    (∅ : Set (Derivation R H (Bialgebra.CounitAlgebra R H B))).algebraicHullHopfIdeal =
      augmentation R H :=
  le_antisymm (le_augmentation R H _) (le_algebraicHullHopfIdeal_iff.mpr (Set.empty_subset _))

end Basic

section Field

variable {k : Type u} [Field k]

/-- **The hull of a set of tangent vectors is geometrically connected**, in an affine group of
finite type over a field. -/
theorem _root_.Set.geometricallyConnected_quotient_algebraicHullHopfIdeal
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    (S : Set (Derivation k H (Bialgebra.CounitAlgebra k H k))) :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient H S.algebraicHullHopfIdeal) := by
  -- The identity component is defined for groups bundled with a proof of finite type. The quotient
  -- of such a group abbreviates the quotient of the underlying group.
  let I : HopfIdeal k (FiniteTypeCommHopfAlgCat.of k H) := S.algebraicHullHopfIdeal
  -- The identity component of the hull has the same Lie algebra, so it contains the hull.
  have hI : I.identityComponent = I := le_antisymm
    (le_algebraicHullHopfIdeal_iff.mpr
      (I.lieSubalgebra_identityComponent ▸ S.subset_lieSubalgebra_algebraicHullHopfIdeal))
    I.le_identityComponent
  have h := I.geometricallyConnected_identityComponent
  rwa [hI] at h

/-- In characteristic zero, a geometrically connected closed subgroup of finite type is the hull of
its Lie algebra. -/
theorem algebraicHullHopfIdeal_lieSubalgebra [CharZero k] {H : _root_.CommHopfAlgCat.{v} k}
    {I : HopfIdeal k H} [Algebra.FiniteType k (H ⧸ I.toIdeal)]
    (hI : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H I)) :
    (I.lieSubalgebra (B := k) :
      Set (Derivation k H (Bialgebra.CounitAlgebra k H k))).algebraicHullHopfIdeal = I :=
  le_antisymm
    (le_of_lieSubalgebra_le_of_geometricallyConnected hI
      (Set.subset_lieSubalgebra_algebraicHullHopfIdeal _))
    (le_algebraicHullHopfIdeal_iff.mpr subset_rfl)

/-- The hull of `S` stabilizes a subspace of a representation exactly when `S` does. -/
theorem _root_.Submodule.stabilizerHopfIdeal_le_algebraicHullHopfIdeal_iff {H : Type v} [CommRing H]
    [HopfAlgebra k H] {V : Type w} [AddCommGroup V] [Module k V] [Comodule k H V]
    {W : Submodule k V}
    {S : Set (Derivation k H (Bialgebra.CounitAlgebra k H k))} :
    W.stabilizerHopfIdeal H ≤ S.algebraicHullHopfIdeal ↔
      ∀ d ∈ S, ∀ w ∈ W, Comodule.differential (R := k) (H := H) (M := V) d w ∈ W := by
  rw [le_algebraicHullHopfIdeal_iff]
  exact forall₂_congr fun d _ ↦ Submodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff W d

end Field

end TauCeti.HopfIdeal
