/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Product

/-!
# Tori over a ring

A torus over a commutative ring `R` is a smooth affine group scheme over `R` whose geometric fibres
are tori. This is the counterpart for tori of `TauCeti.reductiveCommHopfAlgPropertyOver`; both are
instances of `TauCeti.smoothFiberwiseCommHopfAlgPropertyOver`. The torus need not be split, not even
over a field. In SGA 3 a torus is defined as a group scheme that is a split torus locally for the
fpqc topology. This file uses the condition on the geometric fibres instead, as in Conrad's
definition of a reductive group scheme, and does not compare the two definitions.

## Main declarations

* `TauCeti.torusCommHopfAlgPropertyOver`: smooth affine group schemes over a ring whose geometric
  fibres are tori.
* `TauCeti.torusCommHopfAlgPropertyOver.baseChange`: a torus remains a torus after base change.
* `TauCeti.torusCommHopfAlgPropertyOver.fiber`: all fibres of a torus over `R` are tori, also over
  fields that are not algebraically closed.
* `TauCeti.torusCommHopfAlgPropertyOver.tensorProduct`: the product of two tori is a torus.
* `TauCeti.torusCommHopfAlgPropertyOver.isCocomm`: a torus over an integral domain is commutative.
* `TauCeti.torusCommHopfAlgPropertyOver.reductive`: a torus over `R` is reductive over `R`.
* `TauCeti.torusCommHopfAlgPropertyOver_iff_torusCommHopfAlgProperty`: over a field, this is the
  notion of a torus over the field.
* `TauCeti.splitTorusCommHopfAlgProperty.torusOver`: a split torus over `R` is a torus over `R`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.1.1, for reductive group schemes.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé IX, Définition 1.3, for tori.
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

/-- Over a field `k`, a torus over the base is a torus over `k`. -/
theorem torusCommHopfAlgPropertyOver_iff_torusCommHopfAlgProperty {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} :
    torusCommHopfAlgPropertyOver k H ↔ torusCommHopfAlgProperty k H := by
  refine ⟨fun hH ↦ ?_, fun hH ↦
    (torusCommHopfAlgPropertyOver_iff k H).2 ⟨hH.reductive.smooth, fun K _ _ _ ↦ hH.baseChange K⟩⟩
  rw [torusCommHopfAlgProperty_iff, ← splitTorusCommHopfAlgProperty_iff]
  exact (((torusCommHopfAlgPropertyOver_iff k H).1 hH).2 (AlgebraicClosure k)).split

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
  torusCommHopfAlgPropertyOver_iff_torusCommHopfAlgProperty.1 (hH.baseChange k)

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

/-- A torus over a ring is reductive over that ring. -/
theorem reductive (hH : torusCommHopfAlgPropertyOver R H) : reductiveCommHopfAlgPropertyOver R H :=
  (reductiveCommHopfAlgPropertyOver_iff R H).2 ⟨hH.smooth, fun k _ _ _ ↦ (hH.fiber k).reductive⟩

end torusCommHopfAlgPropertyOver

/-- A split torus over a ring is a torus over that ring. -/
theorem splitTorusCommHopfAlgProperty.torusOver {R : Type u} [CommRing R]
    {H : FiniteTypeCommHopfAlgCat.{u, u} R} (hH : splitTorusCommHopfAlgProperty R H) :
    torusCommHopfAlgPropertyOver R H := by
  obtain ⟨n, ⟨e⟩⟩ := (splitTorusCommHopfAlgProperty_iff R H).1 hH
  have := (reductiveCommHopfAlgPropertyOver R).prop_of_iso e
    (SplitTorus.reductiveCommHopfAlgPropertyOver_coordinateRing R n)
  exact (torusCommHopfAlgPropertyOver_iff R H).2
    ⟨this.smooth, fun k _ _ _ ↦ (hH.baseChange k).torus⟩

end TauCeti
