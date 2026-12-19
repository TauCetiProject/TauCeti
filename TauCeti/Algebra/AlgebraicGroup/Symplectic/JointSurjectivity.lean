/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Surjectivity
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Connected
import TauCeti.GroupTheory.NormalSubgroup.Perfect.Product
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Perfect

/-!
# Lifting a finite tuple of symplectic points

Over a field of characteristic zero, for a finite family of homomorphisms from an affine group
of finite type to symplectic groups, it suffices to check single coordinates on geometric points
and pairs on tangent spaces. This applies to the pairwise Lie algebra step of Lawrence and
Venkatesh, Lemma 2.12. The ranks may vary.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, Invent. Math.
  221 (2020), §2.7, Lemma 2.12.
-/

public section

open Function WithConv

namespace TauCeti.Symplectic

universe u

/-- Over a field of characteristic zero, a tuple of geometric points lifts simultaneously if
each component lifts separately and every pair of differentials is jointly surjective. A
separate hypothesis on single coordinates includes the case of one factor. -/
theorem surjective_pi_mapDomain_of_pairwise_differential
    {k H : Type u} [Field k] [CharZero k] [CommRing H] [_root_.HopfAlgebra k H]
    [Algebra.FiniteType k H] {ι : Type*} [Finite ι] {m : ι → ℕ}
    {L : Type*} [Field L] [Algebra k L] [IsAlgClosed L]
    {D : Type*} [CommRing D] [Algebra k D] [Nontrivial D]
    (f : ∀ i, coordinateHopfAlgebra k (m i) →ₐc[k] H)
    (hf : ∀ i, Surjective (BialgHom.mapDomain (A := L) (f i)))
    (hpair : Pairwise fun i j ↦ Surjective ((derivationCompLieHom (B := D) (f i)).prod
      (derivationCompLieHom (B := D) (f j)))) :
    Surjective (MonoidHom.pi fun i ↦ BialgHom.mapDomain (A := L) (f i)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hp (i : ι) : Group.IsPerfect
      (WithConv (coordinateHopfAlgebra k (m i) →ₐ[k] L)) := by
    have : Group.IsPerfect (GLSymplecticFin (m i) L) :=
      ⟨GLSymplecticFin.commutator_eq_top (a := (2 : L)) (by norm_num) (by norm_num)⟩
    exact Group.IsPerfect.ofSurjective
      (f := (pointsMulEquiv k (m i) (A := L)).symm.toMonoidHom)
      (pointsMulEquiv k (m i) (A := L)).symm.surjective
  apply MonoidHom.surjective_pi_of_surjective_prod hf
  intro i j hij
  exact CommHopfAlgCat.surjective_prod_mapDomain_of_surjective_differential
    (H := _root_.CommHopfAlgCat.of k H)
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k (m i))
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k (m j))
    (f i) (f j) (hpair hij) L

end TauCeti.Symplectic
