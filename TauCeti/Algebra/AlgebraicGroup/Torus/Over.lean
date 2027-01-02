/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
public import TauCeti.Algebra.AlgebraicGroup.Smooth.Fiberwise
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.Torus.Product
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting

/-!
# Tori over a ring

A torus over a commutative ring `R` is a smooth affine group scheme over `R` whose geometric fibres
are tori. This is the counterpart for tori of `TauCeti.reductiveCommHopfAlgPropertyOver`; both are
instances of `TauCeti.smoothFiberwiseCommHopfAlgPropertyOver`. The torus need not be split, not even
over a field.

## Main declarations

* `TauCeti.torusCommHopfAlgPropertyOver`: smooth affine group schemes over a ring whose geometric
  fibres are tori.
* `TauCeti.torusCommHopfAlgPropertyOver.baseChange`: a torus remains a torus after base change.
* `TauCeti.torusCommHopfAlgPropertyOver.fiber`: all fibres of a torus over `R` are tori, also over
  fields that are not algebraically closed.
* `TauCeti.torusCommHopfAlgPropertyOver.tensorProduct`: the product of two tori is a torus.
* `TauCeti.torusCommHopfAlgPropertyOver.isCocomm`: a torus over an integral domain is commutative.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.1.1.
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti

/-- A finite-type affine group scheme over a commutative ring is a torus when it is smooth and all
of its geometric fibres are tori. -/
def torusCommHopfAlgPropertyOver (R : Type u) [CommRing R] :
    ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} R) :=
  smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty R

/-- The characterization of a torus over a ring by its geometric fibres. -/
@[simp]
theorem torusCommHopfAlgPropertyOver_iff (R : Type u) [CommRing R]
    (H : FiniteTypeCommHopfAlgCat.{u, u} R) :
    torusCommHopfAlgPropertyOver R H ↔
      Algebra.Smooth R H ∧
        ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k],
          torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H) :=
  smoothFiberwiseCommHopfAlgPropertyOver_iff _ R H

/-- Being a torus over a ring is invariant under isomorphisms of the coordinate Hopf algebra. -/
instance (R : Type u) [CommRing R] :
    (torusCommHopfAlgPropertyOver R).IsClosedUnderIsomorphisms :=
  inferInstanceAs <| ObjectProperty.IsClosedUnderIsomorphisms <|
    smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty R

namespace torusCommHopfAlgPropertyOver

variable {R : Type u} [CommRing R] {H : FiniteTypeCommHopfAlgCat.{u, u} R}

/-- A torus is smooth over its base. -/
theorem smooth (hH : torusCommHopfAlgPropertyOver R H) : Algebra.Smooth R H :=
  smoothFiberwiseCommHopfAlgPropertyOver.smooth hH

/-- A torus over a ring remains a torus after arbitrary base change. -/
theorem baseChange (hH : torusCommHopfAlgPropertyOver R H)
    (S : Type u) [CommRing S] [Algebra R S] :
    torusCommHopfAlgPropertyOver S (FiniteTypeCommHopfAlgCat.baseChange (K := S) H) :=
  smoothFiberwiseCommHopfAlgPropertyOver.baseChange hH S

/-- The fibre of a torus over `R` at any field `k` is a torus over `k`, which need not be split. -/
theorem fiber (hH : torusCommHopfAlgPropertyOver R H) (k : Type u) [Field k] [Algebra R k] :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.baseChange (K := k) H) :=
  .of_torus_baseChange k (AlgebraicClosure k) _ <|
    ((torusCommHopfAlgPropertyOver_iff k _).1 (hH.baseChange k)).2 (AlgebraicClosure k)

/-- The product of two tori over a ring is a torus. The tensor product is the coordinate Hopf
algebra of the product of the groups. -/
theorem tensorProduct {K : FiniteTypeCommHopfAlgCat.{u, u} R}
    (hH : torusCommHopfAlgPropertyOver R H) (hK : torusCommHopfAlgPropertyOver R K) :
    torusCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.tensorProduct H K) :=
  smoothFiberwiseCommHopfAlgPropertyOver.tensorProduct
    (fun k _ _ ↦ torusCommHopfAlgProperty.tensorProduct k) hH hK

/-- A torus over an integral domain is commutative: its coordinate algebra is cocommutative. -/
theorem isCocomm [IsDomain R] (hH : torusCommHopfAlgPropertyOver R H) :
    Coalgebra.IsCocomm R H := by
  have := hH.smooth
  have : Coalgebra.IsCocomm (FractionRing R) (FractionRing R ⊗[R] H) :=
    torusCommHopfAlgProperty.isCocomm _ _ (hH.fiber (FractionRing R))
  exact Coalgebra.IsCocomm.of_baseChange_of_flat (K := FractionRing R)

end torusCommHopfAlgPropertyOver

end TauCeti
