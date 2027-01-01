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
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Levi
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Reductive
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace

/-!
# Root groups and reductivity of Levi subgroups

Let `G` be an affine group over a commutative ring `R` with a split maximal torus `T` and a system
of root groups `x_i : 𝔾ₐ → G` for a root datum `P`. Let `ψ` be a cocharacter of `T`. Its centralizer
`Z(ψ)` is a closed subgroup of `G` that contains `T`, the dynamic Levi subgroup of `ψ`.

This file shows that the root groups `x_i` with `⟨α_i, ψ⟩ = 0` are a system of root groups of `Z(ψ)`
for the torus `T`. The root datum of `Z(ψ)` is the restriction of `P` to the roots with
`⟨α_i, ψ⟩ = 0`. For a base of `P` and a set `J` of simple roots, a coweight that is standard for `J`
gives the standard Levi subgroup of `J`, and its root datum is `RootPairing.Base.leviPairing`.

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

In the namespace `TauCeti.SplitMaximalTorus.RootGroups`:

* `leviDefiningHopfIdeal_le_kerOfSurjective_rootHom_iff`:
  `Z(ψ)` contains `x_i` if and only if `⟨α_i, ψ⟩ = 0`.
* `range_dualCotangentMap_mkQuotient_leviDefiningHopfIdeal`:
  the Lie algebra of `Z(ψ)` is the sum of `Lie T` and the images of `Lie x_i` with `⟨α_i, ψ⟩ = 0`.
* `reductiveCommHopfAlgPropertyOver_quotient_leviDefiningHopfIdeal`:
  `Z(ψ)` is a reductive group scheme if `G` is smooth with connected geometric fibres and `P` is
  reduced.
* `unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal`:
  over a field, the unipotent radical of `P(ψ)` is `U(ψ)`.
* `isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal`:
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

/-- Let `ψ` be a cocharacter that pairs to zero with the root `α_i`. Then the reflection in `α_i`
preserves the roots that pair to zero with `ψ`. -/
theorem RootPairing.pairing_root_reflectionPerm_eq_zero_iff {ι X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] (P : RootPairing ι ℤ X Y) (ψ : Multiplicative X →* Multiplicative ℤ) {i : ι}
    (hi : TauCeti.DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ = 0) (j : ι) :
    TauCeti.DiagonalizableGroup.pairing (.ofAdd (P.root (P.reflectionPerm i j))) ψ = 0 ↔
      TauCeti.DiagonalizableGroup.pairing (.ofAdd (P.root j)) ψ = 0 := by
  rw [P.root_reflectionPerm, P.reflection_apply_root, ofAdd_sub, ofAdd_zsmul,
    TauCeti.DiagonalizableGroup.pairing_div_left, TauCeti.DiagonalizableGroup.pairing_zpow_left,
    hi, mul_zero, sub_zero]

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]

section CommRing

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ)

/-- The centralizer `Z(ψ)` contains the root group `x_i` if `⟨α_i, ψ⟩ = 0`. The converse holds over
a nonzero ring, by `leviDefiningHopfIdeal_le_kerOfSurjective_rootHom_iff`. -/
theorem leviDefiningHopfIdeal_le_kerOfSurjective_rootHom {i : ι}
    (hi : DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ = 0) :
    leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) ≤
      HopfIdeal.kerOfSurjective (D.rootHom i).hom (D.rootHom_surjective i) := by
  -- Test the inclusion on the universal point of `𝔾ₐ`.
  have h := (D.rootPoints_mem_levi_cocharacter_iff ψ i
    (gaPointsMulEquiv (toConv (AlgHom.id R (coordinateHopfAlgebra R)))).toAdd).mpr (.inl hi)
  rw [rootPoints_ofAdd, ofAdd_toAdd, MulEquiv.symm_apply_apply,
    BialgHom.mem_levi_iff_toIdeal_le_ker] at h
  refine fun x hx ↦ (HopfIdeal.mem_kerOfSurjective _ _).mpr ?_
  have hx0 := RingHom.mem_ker.mp (h (HopfIdeal.mem_toIdeal.mpr hx))
  rwa [BialgHom.mapDomain_apply] at hx0

/-- **The centralizer `Z(ψ)` contains the root group `x_i` if and only if `⟨α_i, ψ⟩ = 0`**, over a
nonzero ring. -/
theorem leviDefiningHopfIdeal_le_kerOfSurjective_rootHom_iff [Nontrivial R] {i : ι} :
    leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) ≤
        HopfIdeal.kerOfSurjective (D.rootHom i).hom (D.rootHom_surjective i) ↔
      DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ = 0 := by
  refine ⟨fun h ↦ ?_, D.leviDefiningHopfIdeal_le_kerOfSurjective_rootHom ψ⟩
  refine ((D.rootPoints_mem_levi_cocharacter_iff ψ i (1 : R)).mp ?_).resolve_right one_ne_zero
  rw [rootPoints_ofAdd, BialgHom.mem_levi_iff_toIdeal_le_ker]
  refine fun x hx ↦ RingHom.mem_ker.mpr ?_
  have hx0 := (HopfIdeal.mem_kerOfSurjective _ _).mp (h (HopfIdeal.mem_toIdeal.mp hx))
  rw [BialgHom.mapDomain_apply]
  exact (congrArg (gaPointsMulEquiv.symm (.ofAdd (1 : R))).ofConv hx0).trans (map_zero _)

section Levi

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **The Lie algebra of the centralizer `Z(ψ)`** is the sum of `Lie T` and the images of the
differentials of the root groups `x_i` with `⟨α_i, ψ⟩ = 0`. -/
theorem range_dualCotangentMap_mkQuotient_leviDefiningHopfIdeal :
    LinearMap.range (Derivation.dualCotangentMap (CommHopfAlgCat.mkQuotient H
        (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))).hom) =
      LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) ⊔
        ⨆ (i) (_ : DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ = 0),
          LinearMap.range (Derivation.dualCotangentMap (D.rootHom i).hom) := by
  rw [CommHopfAlgCat.hom_mkQuotient, ← HopfIdeal.comap_cotangentLinearEquiv_lieSubalgebra,
    BialgHom.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule,
    Submodule.comap_map_eq_of_injective (LinearEquiv.injective _),
    Derivation.iSup_adjointWeightSpace_eq_sup_iSup _ D.nontrivialAdjointWeights_subset_range_root]
  exact congrArg₂ (· ⊔ ·)
    ((iSup_pos (DiagonalizableGroup.pairing_one_left ψ)).trans D.adjointWeightSpace_one)
    (iSup_congr fun i ↦ iSup_congr fun _ ↦ D.adjointWeightSpace_root i)

section General

variable (p : ι → Prop)
  (hp : ∀ i, p i ↔ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ = 0)

/-- **The root groups of the centralizer `Z(ψ)`** of a cocharacter `ψ` of the torus `T`. The torus
of `Z(ψ)` is `T`, its roots are the roots `α_i` with `⟨α_i, ψ⟩ = 0`, and its root groups are the
corresponding `x_i`. The set of these roots is a parameter `p`, so that it can be given in another
form. -/
noncomputable def levi :
    (T.codRestrict (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)).RootGroups
      (P.restrictIdx p fun i hi j ↦ by
        rw [hp, hp, P.pairing_root_reflectionPerm_eq_zero_iff ψ ((hp i).mp hi)]) :=
  D.codRestrict _ p _
    (fun i hi ↦ D.leviDefiningHopfIdeal_le_kerOfSurjective_rootHom ψ ((hp i).mp hi))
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

/-- The homomorphisms `x_i` do not change when the root datum is replaced by an equal one. -/
private theorem rootHom_cast {G : CommHopfAlgCat.{u} R} [Algebra.FiniteType R G]
    {T : SplitMaximalTorus R G r} {P Q : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (h : P = Q)
    (E : T.RootGroups Q) (i : ι) : (h ▸ E : T.RootGroups P).rootHom i = E.rootHom i := by
  subst h
  rfl

/-- **The root groups of a standard Levi subgroup.** Let `b` be a base of `P` and let `y` be a
coweight that is standard for a set `J` of simple roots. The centralizer of the cocharacter of `y`
has root groups for the root datum `b.leviPairing J`, whose roots are the roots in the span of
`J`. -/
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

/-- The centralizer `Z(ψ)` has trivial unipotent radical, over any field. -/
theorem unipotentRadicalDefiningIdeal_quotient_leviDefiningHopfIdeal_eq_augmentation :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of k H)
        (leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ))) =
      HopfIdeal.augmentation k _ :=
  (D.levi ψ _ fun _ ↦ Iff.rfl).unipotentRadicalDefiningIdeal_eq_augmentation

/-- **The unipotent radical of the dynamic parabolic `P(ψ)`** is the dynamic unipotent subgroup
`U(ψ)`, for a cocharacter `ψ` of a split maximal torus with root groups in a smooth group over any
field. -/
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
maximal torus with root groups in a smooth group over any field: the centralizer `Z(ψ)` is a
complement of the unipotent radical of `P(ψ)`. -/
theorem isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal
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

end TauCeti.SplitMaximalTorus.RootGroups
