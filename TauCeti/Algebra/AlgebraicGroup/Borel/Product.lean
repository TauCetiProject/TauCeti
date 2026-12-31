/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.IteratedTensorProduct
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Connected.Product
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product

/-!
# Borel subgroups of finite products

A finite product of Borel subgroups `B i ⊆ G i` is a Borel subgroup of `∏ i, G i`, over an
algebraically closed field (`TauCeti.HopfIdeal.IsBorelOverAlgClosed.pi`) and over every
commutative ring (`TauCeti.HopfIdeal.IsBorelOver.pi`). The closed subgroup `∏ i, B i` is cut out by
the Hopf ideal `TauCeti.HopfIdeal.pi`.

The coordinate algebra of `∏ i, B i` is the tensor product of those of the `B i`, so the product is
smooth, geometrically connected and geometrically solvable. For maximality, let `N` be a closed
subgroup with these three properties which contains `∏ i, B i`. Its image in `G i` has them too and
contains `B i`, so it is `B i`; hence `N` is contained in `∏ i, B i`. Over a ring, the geometric
fibers of the product are the products of the geometric fibers.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 5.2.10.
-/

public section

open CategoryTheory CommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u

variable {ι : Type*} [Finite ι]

section Field

variable {k : Type u} [Field k] {H : ι → _root_.CommHopfAlgCat.{u} k}
  [∀ i, Algebra.FiniteType k (H i)] {I : ∀ i, HopfIdeal k (H i)}

/-- **A finite product of Borel candidates is a Borel candidate**: smoothness, geometric
connectedness and geometric solvability pass to finite products of closed subgroups. -/
theorem IsBorelCandidate.pi (hI : ∀ i, IsBorelCandidate k (.of k (H i)) (I i)) :
    IsBorelCandidate k (.of k (iteratedTensorProduct.{u, u} k H)) (pi.{u, u} I) := by
  let e := (quotientPiIso.{u, u} I).symm
  refine .mk ((smoothCommHopfAlgProperty k).prop_of_iso e ?_)
    ((geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e
      (.iteratedTensorProduct fun i ↦ (hI i).geometricallyConnected))
    ((geometricallySolvablePointsCommHopfAlgProperty k).prop_of_iso e
      (geometricallySolvablePointsCommHopfAlgProperty_iteratedTensorProduct_iff.{u, u}.2
        fun i ↦ (hI i).geometricallySolvable))
  exact (smoothCommHopfAlgProperty_iff _).mpr <| smooth_iteratedTensorProduct.{u, u} k _
    fun i ↦ (smoothCommHopfAlgProperty_iff _).mp (hI i).smooth

/-- **A finite product of Borel subgroups is a Borel subgroup**, over an algebraically closed
field. -/
theorem IsBorelOverAlgClosed.pi [IsAlgClosed k]
    (hI : ∀ i, IsBorelOverAlgClosed k (.of k (H i)) (I i)) :
    IsBorelOverAlgClosed k (.of k (iteratedTensorProduct.{u, u} k H)) (pi.{u, u} I) := by
  simp only [isBorelOverAlgClosed_iff] at hI ⊢
  refine ⟨‹_›, .pi fun i ↦ (hI i).2.prop, fun J hJ hJI ↦ pi_le_iff.2 fun i x hx ↦ ?_⟩
  -- The projection of the larger subgroup to `G i` is a candidate containing `B i`.
  let f : FiniteTypeCommHopfAlgCat.of k (H i) ⟶ .of k (iteratedTensorProduct.{u, u} k H) :=
    ObjectProperty.homMk (includeFactor.{u, u} k H i)
  exact mem_comap.1 <| (hI i).2.le_of_le (hJ.comap f)
    (fun y hy ↦ includeFactor_mem_pi_iff.1 (hJI (mem_comap.1 hy))) hx

end Field

/-- **A finite product of Borel subgroups is a Borel subgroup**, over every commutative ring. -/
theorem IsBorelOver.pi {R : Type u} [CommRing R] {H : ι → _root_.CommHopfAlgCat.{u} R}
    [∀ i, Algebra.FiniteType R (H i)] {I : ∀ i, HopfIdeal R (H i)}
    (hI : ∀ i, IsBorelOver R (H i) (I i)) :
    IsBorelOver R (iteratedTensorProduct.{u, u} R H) (pi.{u, u} I) := by
  refine .mk ?_ fun k _ _ _ ↦ ?_
  · exact (smoothCommHopfAlgProperty_iff _).mp <|
      (smoothCommHopfAlgProperty R).prop_of_iso (quotientPiIso.{u, u} I).symm <|
        (smoothCommHopfAlgProperty_iff _).mpr <|
          smooth_iteratedTensorProduct.{u, u} R _ fun i ↦ (hI i).smooth
  · let e : FiniteTypeCommHopfAlgCat.baseChange (K := k)
        (.of R (iteratedTensorProduct.{u, u} R H)) ≅
          .of k (iteratedTensorProduct.{u, u} k fun i ↦
            CommHopfAlgCat.baseChange (K := k) (H i)) :=
      ObjectProperty.isoMk _ (CommHopfAlgCat.baseChangeIteratedTensorProductIso k H)
    exact .of_map_eq e (baseChangeHopfIdeal_pi k I) (.pi fun i ↦ (hI i).geometricFiber k)

end TauCeti.HopfIdeal
