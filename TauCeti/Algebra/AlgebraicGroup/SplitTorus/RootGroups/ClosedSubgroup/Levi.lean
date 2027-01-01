/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.ClosedSubgroup.Basic
public import TauCeti.LinearAlgebra.RootSystem.StandardCoweight
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Pairing
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.CoweightCocharacter
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Levi
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Reductive

/-!
# Root groups and reductivity of Levi subgroups

Let `G` be an affine group over a commutative ring `R` with a split maximal torus `T` and a system
of root groups `x_i : 𝔾ₐ → G` for a root datum `P`. Let `ψ` be a cocharacter of `T`. Its centralizer
`Z(ψ)` is a closed subgroup of `G` that contains `T`, the dynamic Levi subgroup of `ψ`.

This file shows that the root groups `x_i` with `⟨α_i, ψ⟩ = 0` are a system of root groups of `Z(ψ)`
for the torus `T`, if the cotangent space of `G` at the identity is projective over `R`. This
condition holds if `G` is smooth. The root datum of `Z(ψ)` is the restriction of `P` to the roots
with `⟨α_i, ψ⟩ = 0`. For a base of `P` and a set `J` of simple roots, a coweight that is standard
for `J` gives the standard Levi subgroup of `J`, and its root datum is
`RootPairing.Base.leviPairing`.

A group with root groups for a reduced root datum is reductive exactly when it is smooth with
connected geometric fibres, and these two properties pass from `G` to `Z(ψ)`. Therefore `Z(ψ)` is a
reductive group scheme over `R` if `G` is smooth with connected geometric fibres and `P` is reduced.
There is no restriction on the characteristics of the residue fields of `R`.

Let `G` be smooth over a field `k` and let `P` be reduced. Then the `k`-unipotent radical of the
dynamic parabolic `P(ψ)` is the dynamic unipotent subgroup `U(ψ)`, and `Z(ψ)` is a complement of
`U(ψ)` in `P(ψ)`. Here `G` need not be connected.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.levi`: the system of root groups of `Z(ψ)`.
* `TauCeti.SplitMaximalTorus.RootGroups.standardLevi`: the system of root groups of a standard Levi
  subgroup, for the root datum `RootPairing.Base.leviPairing`.

## Main results

* `TauCeti.SplitMaximalTorus.cocharacter_leviPairing` and
  `TauCeti.SplitMaximalTorus.corootPoints_leviPairing`: the cocharacters and coroots for the root
  datum `RootPairing.Base.leviPairing` are those for `P`.

In the namespace `TauCeti.SplitMaximalTorus.RootGroups`:

* `reductiveCommHopfAlgPropertyOver_quotient_leviDefiningHopfIdeal`:
  `Z(ψ)` is a reductive group scheme if `G` is smooth with connected geometric fibres and `P` is
  reduced.
* `unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal`:
  over a field, the unipotent radical of `P(ψ)` is `U(ψ)`.
* `isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal_map_parabolic`:
  over a field, `Z(ψ)` is a complement of the unipotent radical of `P(ψ)`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §5.4, and Exposé XXVI,
  §1.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
* B. Conrad, *Reductive group schemes*, Theorem 4.1.7 and §5.4.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 21.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup TauCeti.Cocharacter WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]

section LeviPairing

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  (T : SplitMaximalTorus R H r) {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- The cocharacter of a coweight is the same for the root datum of a standard Levi subgroup. -/
@[simp]
theorem cocharacter_leviPairing (b : P.Base) (J : Set b.support) (y : Y) :
    T.cocharacter (b.leviPairing J) y = T.cocharacter P y := by
  rw [b.leviPairing_def, cocharacter_restrictIdx]

/-- The coroots of the root datum of a standard Levi subgroup are, on points, those of the original
root datum. -/
@[simp]
theorem corootPoints_leviPairing {A : Type*} [CommRing A] [Algebra R A] (b : P.Base)
    (J : Set b.support) (i : leviRoots P b J) :
    T.corootPoints (A := A) (b.leviPairing J) i = T.corootPoints P i := by
  rw [corootPoints_def, corootPoints_def, cocharacter_leviPairing,
    RootPairing.Base.leviPairing_coroot]

end LeviPairing

namespace RootGroups

section CommRing

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)

section Levi

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

section General

variable (p : ι → Prop)
  (hp : ∀ i, p i ↔ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ = 0)

/-- **The root groups of the centralizer `Z(ψ)`** of a cocharacter `ψ` of the torus `T`. The torus
of `Z(ψ)` is `T`, its roots are the roots `α_i` with `⟨α_i, ψ⟩ = 0`, and its root groups are the
corresponding `x_i`. The cotangent space of `G` at the identity is assumed to be projective. The set
of these roots is a parameter `p`, so that it can be given in another form. -/
noncomputable def levi :
    (T.codRestrict (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)).RootGroups
      (P.restrictIdx p fun i hi j ↦ by
        rw [hp, hp, P.pairing_ofAdd_root_reflectionPerm_of_pairing_eq_zero ψ ((hp i).mp hi)]) :=
  D.codRestrict _ p _
    (fun i hi ↦ D.leviDefiningHopfIdeal_toIdeal_le_ker_rootHom ψ ((hp i).mp hi))
    (by
      rw [D.range_dualCotangentMap_mkQuotient_leviDefiningHopfIdeal, iSup_subtype]
      simp_rw [hp]
      exact le_rfl)

/-- The root group `x_i` of `Z(ψ)`, followed by the inclusion of `Z(ψ)` in `G`, is the root group
`x_i` of `G`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_levi_rootHom (i : {i // p i}) :
    CommHopfAlgCat.mkQuotient H (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)) ≫
      (D.levi ψ p hp).rootHom i = D.rootHom i :=
  D.mkQuotient_comp_codRestrict_rootHom _ _ _ _ _ i

/-- The point `x_i(a)` of `Z(ψ)` is the point `x_i(a)` of `G`. -/
-- Not `@[simp]`: `simp` rewrites the homomorphism underlying `mkQuotient` first.
theorem mapDomain_mkQuotient_rootPoints_levi {A : Type*} [CommRing A] [Algebra R A]
    (i : {i // p i}) (a : Multiplicative A) :
    (CommHopfAlgCat.mkQuotient H
        (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))).hom.mapDomain
        ((D.levi ψ p hp).rootPoints i a) = D.rootPoints i a :=
  D.mapDomain_mkQuotient_rootPoints_codRestrict _ _ _ _ _ i a

end General

section Standard

variable {b : P.Base} {J : Set b.support} {y : Y} (hy : b.IsStandardCoweight J y)

/-- The homomorphisms `x_i` do not change when the root datum is replaced by an equal one. This is
needed for `standardLevi` because the bodies of `leviPairing` and `restrictIdx` are not exposed, so
that `leviPairing_def` does not hold by `rfl` here. -/
private theorem rootHom_cast {G : CommHopfAlgCat.{u} R} [Algebra.FiniteType R G]
    {T : SplitMaximalTorus R G r} {P Q : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (h : P = Q)
    (E : T.RootGroups Q) (i : ι) : (h ▸ E : T.RootGroups P).rootHom i = E.rootHom i := by
  subst h
  rfl

/-- **The root groups of a standard Levi subgroup.** Let `b` be a base of `P` and let `y` be a
coweight that is standard for a set `J` of simple roots. The centralizer of the cocharacter of `y`
has root groups for the root datum `b.leviPairing J`, whose roots are the roots in the span of
`J`. The cotangent space of `G` at the identity is assumed to be projective. -/
noncomputable def standardLevi :
    (T.codRestrict (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal
      (P.toLinearMap.coweightCocharacter y))).RootGroups (b.leviPairing J) :=
  b.leviPairing_def J ▸
    D.levi (P.toLinearMap.coweightCocharacter y) (· ∈ leviRoots P b J) fun i ↦ by
      rw [LinearMap.pairing_coweightCocharacter]
      exact hy.root'_eq_zero_iff.symm

/-- The root group `x_i` of a standard Levi subgroup, followed by the inclusion in `G`, is the root
group `x_i` of `G`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_standardLevi_rootHom (i : leviRoots P b J) :
    CommHopfAlgCat.mkQuotient H (leviDefiningHopfIdeal
        (T.coordinateMap.hom.cocharacter (P.toLinearMap.coweightCocharacter y))) ≫
      (D.standardLevi hy).rootHom i = D.rootHom i := by
  rw [standardLevi, rootHom_cast (b.leviPairing_def J), mkQuotient_comp_levi_rootHom]

/-- The point `x_i(a)` of a standard Levi subgroup is the point `x_i(a)` of `G`. -/
-- Not `@[simp]`: `simp` rewrites the homomorphism underlying `mkQuotient` first.
theorem mapDomain_mkQuotient_rootPoints_standardLevi {A : Type*} [CommRing A] [Algebra R A]
    (i : leviRoots P b J) (a : Multiplicative A) :
    (CommHopfAlgCat.mkQuotient H (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter
        (P.toLinearMap.coweightCocharacter y)))).hom.mapDomain
        ((D.standardLevi hy).rootPoints i a) = D.rootPoints i a := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  rw [rootPoints_ofAdd, rootPoints_ofAdd, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    ← CommHopfAlgCat.hom_comp, mkQuotient_comp_standardLevi_rootHom]

end Standard

end Levi

include D in
/-- **The centralizer of a cocharacter of the torus is reductive.** Let `G` be a smooth affine group
scheme over a commutative ring `R` with connected geometric fibres, with a split maximal torus `T`
and root groups for a reduced root datum. Then `G` is reductive, by
`reductiveCommHopfAlgPropertyOver_iff`, and the centralizer of every cocharacter of `T` is a
reductive group scheme over `R`. -/
theorem reductiveCommHopfAlgPropertyOver_quotient_leviDefiningHopfIdeal [P.IsReduced]
    [Algebra.Smooth R H] (hconn : ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k],
      geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.baseChange (K := k) H)) :
    reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of R H)
      (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))) := by
  refine (D.levi ψ _ fun _ ↦ Iff.rfl).reductiveCommHopfAlgPropertyOver_iff.mpr
    ⟨BialgHom.smooth_quotient_leviDefiningHopfIdeal _, fun k _ _ _ ↦ ?_⟩
  have : ConnectedSpace (PrimeSpectrum (k ⊗[R] H)) := (hconn k).connectedSpace
  exact BialgHom.geometricallyConnectedCommHopfAlgProperty_baseChange_quotient_leviDefiningHopfIdeal
    _ k

end CommRing

section Field

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} [P.IsReduced]
  (D : T.RootGroups P) (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)

include D

/-- Let `G` be an affine group over any field with a split maximal torus `T` and root groups for a
reduced root datum. Then the centralizer `Z(ψ)` of every cocharacter `ψ` of `T` has trivial
unipotent radical. -/
theorem unipotentRadicalDefiningIdeal_quotient_leviDefiningHopfIdeal_eq_augmentation :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of k H)
        (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))) =
      HopfIdeal.augmentation k _ :=
  (D.levi ψ _ fun _ ↦ Iff.rfl).unipotentRadicalDefiningIdeal_eq_augmentation

/-- **The unipotent radical of the dynamic parabolic `P(ψ)`** is the dynamic unipotent subgroup
`U(ψ)`, for a cocharacter `ψ` of a split maximal torus with root groups for a reduced root datum in
a smooth group over any field. -/
theorem unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal
    [Algebra.Smooth k H] :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of k H)
        (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))) =
      (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal.map
        (CommHopfAlgCat.mkQuotient H
          (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))).hom :=
  (BialgHom.unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff
    (H := FiniteTypeCommHopfAlgCat.of k H) _).mpr
      (D.unipotentRadicalDefiningIdeal_quotient_leviDefiningHopfIdeal_eq_augmentation ψ)

/-- **The Levi decomposition of the dynamic parabolic `P(ψ)`**, for a cocharacter `ψ` of a split
maximal torus with root groups for a reduced root datum in a smooth group over any field: the
centralizer `Z(ψ)` is a complement of the unipotent radical of `P(ψ)`. -/
theorem isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal_map_parabolic
    [Algebra.Smooth k H] :
    (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of k H)
        (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)))).IsComplement
      ((leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)).map
        (CommHopfAlgCat.mkQuotient H
          (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))).hom) :=
  BialgHom.isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal_map_parabolic
    (H := FiniteTypeCommHopfAlgCat.of k H) _
      (D.unipotentRadicalDefiningIdeal_quotient_leviDefiningHopfIdeal_eq_augmentation ψ)

end Field

end RootGroups

end TauCeti.SplitMaximalTorus
