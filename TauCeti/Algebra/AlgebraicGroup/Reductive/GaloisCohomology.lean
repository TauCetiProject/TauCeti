/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Basic
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Basic
import TauCeti.Algebra.AlgebraicGroup.Derived.Abelianization
import TauCeti.Algebra.AlgebraicGroup.Derived.Reductive
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.CentralExtension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Reductive.Image

/-!
# Reducing the Galois cohomology of a reductive group to a cover of its derived subgroup

Let `G` be a reductive group over a field `k` of characteristic zero over which every torus has
trivial `H¹`. The quotient of `G` by its derived subgroup `G_der` is a torus, so `H¹(k, G)` is
trivial as soon as `H¹(k, G_der)` is. Moreover `G_der` may be replaced by a central cover
`S → G_der`, so that it is enough that `H¹(k, S)` is trivial, if the absolute Galois group of `k`
has `p`-cohomological dimension at most one for every prime `p` which is the order of a point of the
kernel over a separable closure. This holds for every central cover if the absolute Galois group has
cohomological dimension at most one. With `S` the simply connected cover, this reduces the
triviality of `H¹` for reductive groups to the case of simply connected semisimple groups.

In coordinate Hopf algebras arrows reverse: the cover `S → G_der` is a morphism from the coordinate
algebra of `G_der` to that of `S`.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.subsingleton_galoisH1_of_derived`: `H¹(k, G)` is trivial if
  `H¹(k, G_der)` and the `H¹` of every torus are.
* `TauCeti.reductiveCommHopfAlgProperty.subsingleton_galoisH1_of_isCentralIsogeny`: `H¹(k, G)` is
  trivial if the `H¹` of a central cover of `G_der` and of every torus are, over a field with
  `cd_p ≤ 1` for the primes `p` occurring in the kernel of the cover.

## References

* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80, §10.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.2.
-/

public section

open CategoryTheory

namespace TauCeti.reductiveCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] [CharZero k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  (hG : reductiveCommHopfAlgProperty k G)
  (hT : ∀ T : FiniteTypeCommHopfAlgCat.{u, u} k, torusCommHopfAlgProperty k T →
    Subsingleton (GaloisH1 k T))

include hG hT

/-- **Reduction to the derived subgroup.** Let `k` be a field of characteristic zero over which
every torus has trivial `H¹`. A reductive group over `k` has trivial `H¹` if its derived subgroup
does. -/
theorem subsingleton_galoisH1_of_derived [Subsingleton (GaloisH1 k
      (FiniteTypeCommHopfAlgCat.quotient G (CommHopfAlgCat.derivedDefiningIdeal G.obj)))] :
    Subsingleton (GaloisH1 k G) := by
  have hN := CommHopfAlgCat.isNormal_derivedDefiningIdeal G.obj
  let _ := (CommHopfAlgCat.coinvariants hN).hopfAlgebra
  -- `T` is the quotient of `G` by its derived subgroup.
  let T : FiniteTypeCommHopfAlgCat.{u, u} k := ⟨CommHopfAlgCat.coinvariants hN,
    (finiteTypeCommHopfAlgProperty_iff _).mpr hN.finiteType_coinvariants⟩
  have : Coalgebra.IsCocomm k T.obj :=
    _root_.CommHopfAlgCat.isCocomm_coinvariants_derivedDefiningIdeal G.obj
  have := hT T (hG.torus_of_injective_of_isCocomm (CommHopfAlgCat.coinvariantsι hN)
    (CommHopfAlgCat.hopfSubalgebraι_injective hN.isHopfSubalgebra_coinvariants))
  have : Algebra.Smooth k (CommHopfAlgCat.quotient G.obj
    (CommHopfAlgCat.derivedDefiningIdeal G.obj)) := hG.derived.smooth
  exact (CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient hN).subsingleton_galoisH1

/-- **Reduction to a central cover of the derived subgroup.** Let `k` be a field of characteristic
zero over which every torus has trivial `H¹`, and let `S → G_der` be a central isogeny onto the
derived subgroup of a reductive group `G` over `k`, with kernel `N`. Suppose that the absolute
Galois group of `k` has `p`-cohomological dimension at most one for every prime `p` which is the
order of an element of `N(kˢ)`. If `H¹(k, S)` is trivial, then so is `H¹(k, G)`. -/
theorem subsingleton_galoisH1_of_isCentralIsogeny
    {S : CommHopfAlgCat.{u} k}
    {f : CommHopfAlgCat.quotient G.obj (CommHopfAlgCat.derivedDefiningIdeal G.obj) ⟶ S}
    (hf : CommHopfAlgCat.IsCentralIsogeny f)
    (hcd : ∀ p : ℕ, p.Prime → (∃ x : GaloisPoints k (S ⧸ (CommHopfAlgCat.kernelHopfIdeal f).toIdeal)
      (SeparableClosure k), orderOf x = p) →
        cohomologicalDimensionAt.{u} p (AbsoluteGaloisGroup k) ≤ 1)
    [Subsingleton (GaloisH1 k S)] :
    Subsingleton (GaloisH1 k G) := by
  have := hf.isIsogeny.algebraEtale_quotient_kernelHopfIdeal_of_charZero
  have := hf.isIsogeny.finiteType_target
  have : Subsingleton (GaloisH1 k
      (FiniteTypeCommHopfAlgCat.quotient G (CommHopfAlgCat.derivedDefiningIdeal G.obj))) :=
    hf.subsingleton_galoisH1_of_forall_orderOf_eq hcd
  exact hG.subsingleton_galoisH1_of_derived hT

end TauCeti.reductiveCommHopfAlgProperty
