/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Levi
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Reductive

/-!
# Reductivity of dynamic Levi subgroups, and unipotent radicals of dynamic parabolic subgroups

Let `G` be an affine group over a commutative ring `R` with a split maximal torus `T` and a system
of root groups `x_i : 𝔾ₐ → G` for a root datum `P`. Let `ψ` be a homomorphism from the character
lattice of `T` to `ℤ`, and regard it as a cocharacter of `T`. If `Spec R` is connected, then every
cocharacter of `T` has this form. The centralizer `Z(ψ)` has root groups for the restriction of `P`
to the roots with `⟨α_i, ψ⟩ = 0` (`TauCeti.SplitMaximalTorus.RootGroups.levi`). In this file these
roots are assumed to form a reduced root datum. This holds if `P` is reduced.

A group with root groups for a reduced root datum is reductive exactly when it is smooth with
connected geometric fibres, and these two properties pass from `G` to `Z(ψ)`. Therefore `Z(ψ)` is a
reductive group scheme over `R` if `G` is smooth with connected geometric fibres. There is no
restriction on the characteristics of the residue fields of `R`.

Over a field `k`, suppose that the dynamic unipotent subgroup `U(ψ)` is smooth. This holds if `G` is
smooth. Then `U(ψ)` is the `k`-unipotent radical of the dynamic parabolic `P(ψ)`, and `Z(ψ)` is a
complement of `U(ψ)` in `P(ψ)`. Here `G` need not be connected.

## Main results

In the namespace `TauCeti.SplitMaximalTorus.RootGroups`:

* `reductiveCommHopfAlgPropertyOver_quotient_leviDefiningHopfIdeal`:
  `Z(ψ)` is a reductive group scheme if `G` is smooth with connected geometric fibres.
* `unipotentRadicalDefiningIdeal_quotient_leviDefiningHopfIdeal_eq_augmentation`:
  over a field, `Z(ψ)` has trivial unipotent radical.
* `unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal`:
  over a field, the unipotent radical of `P(ψ)` is `U(ψ)` if `U(ψ)` is smooth.
* `isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal_map_parabolic`:
  over a field, `Z(ψ)` is a complement of the unipotent radical of `P(ψ)` if `U(ψ)` is smooth.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §5.4, and Exposé XXVI,
  §1.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
* B. Conrad, *Reductive group schemes*, Theorem 4.1.7 and §5.4.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 21.
-/

public section

open CategoryTheory TauCeti.Cocharacter
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]

section CommRing

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
  [(P.restrictIdx (fun i ↦ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ = 0) fun _ hi j ↦
    (P.pairing_ofAdd_root_reflectionPerm_of_pairing_eq_zero ψ hi j).congr_left).IsReduced]

include D in
/-- **The centralizer of a cocharacter of the torus is reductive.** Let `G` be a smooth affine group
scheme over a commutative ring `R` with connected geometric fibres, with a split maximal torus `T`
and root groups for a root datum `P`. Let `ψ` be a homomorphism from the character lattice of `T` to
`ℤ` such that the roots of `P` with `⟨α_i, ψ⟩ = 0` form a reduced root datum. Then the centralizer
of the cocharacter of `T` given by `ψ` is a reductive group scheme over `R`. -/
theorem reductiveCommHopfAlgPropertyOver_quotient_leviDefiningHopfIdeal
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
  {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)
  [(P.restrictIdx (fun i ↦ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ = 0) fun _ hi j ↦
    (P.pairing_ofAdd_root_reflectionPerm_of_pairing_eq_zero ψ hi j).congr_left).IsReduced]

include D

/-- Let `G` be an affine group over any field with a split maximal torus `T` and root groups, and
let `ψ` be a cocharacter of `T`. If the roots with `⟨α_i, ψ⟩ = 0` form a reduced root datum, then
the centralizer `Z(ψ)` has trivial unipotent radical. -/
theorem unipotentRadicalDefiningIdeal_quotient_leviDefiningHopfIdeal_eq_augmentation :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of k H)
        (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))) =
      HopfIdeal.augmentation k _ :=
  (D.levi ψ _ fun _ ↦ Iff.rfl).unipotentRadicalDefiningIdeal_eq_augmentation

/-- **The unipotent radical of the dynamic parabolic `P(ψ)`** is the dynamic unipotent subgroup
`U(ψ)`, for a cocharacter `ψ` of a split maximal torus with root groups over any field, if `U(ψ)` is
smooth, for example because `G` is, and the roots with `⟨α_i, ψ⟩ = 0` form a reduced root datum. -/
theorem unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal
    [Algebra.Smooth k
      (H ⧸ (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal)] :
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
maximal torus with root groups over any field. If `U(ψ)` is smooth, for example because `G` is, and
the roots with `⟨α_i, ψ⟩ = 0` form a reduced root datum, then the centralizer `Z(ψ)` is a complement
of the unipotent radical of `P(ψ)`. -/
theorem isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal_map_parabolic
    [Algebra.Smooth k
      (H ⧸ (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal)] :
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

end TauCeti.SplitMaximalTorus.RootGroups
