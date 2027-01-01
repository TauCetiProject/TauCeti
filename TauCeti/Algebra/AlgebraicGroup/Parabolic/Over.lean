/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Smooth
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange

/-!
# Parabolic subgroups of affine group schemes over a ring

Let `H` be the coordinate Hopf algebra of a finite-type affine group `G` over a commutative ring
`R`, and let `I` be a Hopf ideal of `H`, cutting out a closed subgroup `P` of `G`. Then `P` is a
**parabolic subgroup** of `G` when it is smooth over `R` and every geometric fiber of `P` is a
parabolic subgroup of the corresponding geometric fiber of `G`: for every algebraically closed
field `k` with an `R`-algebra structure, `P_k` contains a Borel subgroup of `G_k`.

For reductive `G` this is the usual relative notion of a parabolic subgroup. The definition makes
sense without reductivity, and nothing in this file assumes it. As for Borel subgroups over a
ring, smoothness over the base is imposed explicitly, because the fiberwise condition only controls
the geometric fibers.

## Main declarations

* `TauCeti.HopfIdeal.IsParabolicOver`: the Hopf ideal of a parabolic subgroup of an affine group
  over a commutative ring.
* `TauCeti.HopfIdeal.IsBorelOver.isParabolicOver`: a Borel subgroup over a ring is parabolic.
* `TauCeti.HopfIdeal.IsParabolicOver.of_le`: a smooth closed subgroup containing a parabolic
  subgroup is parabolic.
* `TauCeti.HopfIdeal.isParabolicOver_bot_iff`: the whole group is parabolic in itself exactly when
  it is smooth.
* `TauCeti.HopfIdeal.IsParabolicOver.isParabolic`: over a field, a parabolic subgroup over the base
  is a parabolic subgroup.
* `TauCeti.HopfIdeal.IsParabolicOver.comapOfIso` and
  `TauCeti.HopfIdeal.IsParabolicOver.comapOfIso_iff`: invariance under isomorphisms of the ambient
  coordinate Hopf algebra.
* `TauCeti.HopfIdeal.IsParabolicOver.conjugate` and
  `TauCeti.HopfIdeal.isParabolicOver_conjugate_iff`: invariance under conjugation by an `R`-point.
* `TauCeti.HopfIdeal.IsParabolicOver.baseChange`: stability under base change along `R → S`.
* `TauCeti.HopfIdeal.IsParabolicOver.isParabolicOver_baseChangeHopfIdeal_iff`: a closed subgroup
  containing a parabolic subgroup is parabolic exactly when its base change along a faithfully flat
  `R → S` is.
* `TauCeti.HopfIdeal.IsParabolicOver.geometricFiber_of_baseChange`: the geometric fibers of a closed
  subgroup whose base change along `R → S` is parabolic.
* `TauCeti.HopfIdeal.IsParabolicOver.geometricFiber_of_isLocalHom`: the case of the residue field
  of a local ring.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXVI, Définition 1.1, for
  reductive groups, and Exposé XIV, Remarques 4.8.1, for smooth groups.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 5.2.1.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u v

/-- A Hopf ideal `I` of the coordinate Hopf algebra `H` of a finite-type affine group `G` over
`R` cuts out a **parabolic subgroup** of `G` when the closed subgroup it defines is smooth over `R`
and, on every geometric fiber, is a parabolic subgroup of the geometric fiber of `G`. -/
def IsParabolicOver (R : Type u) [CommRing R] (H : _root_.CommHopfAlgCat.{v} R)
    [Algebra.FiniteType R H] (I : HopfIdeal R H) : Prop :=
  Algebra.Smooth R (CommHopfAlgCat.quotient H I) ∧
    ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k],
      IsParabolicOverAlgClosed k
        (FiniteTypeCommHopfAlgCat.baseChange (K := k)
          ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := k) I)

/-- A parabolic subgroup over a ring is a smooth closed subgroup whose geometric fibers are
parabolic subgroups. -/
@[simp]
theorem isParabolicOver_iff (R : Type u) [CommRing R] (H : _root_.CommHopfAlgCat.{v} R)
    [Algebra.FiniteType R H] (I : HopfIdeal R H) :
    IsParabolicOver R H I ↔
      Algebra.Smooth R (CommHopfAlgCat.quotient H I) ∧
        ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k],
          IsParabolicOverAlgClosed k
            (FiniteTypeCommHopfAlgCat.baseChange (K := k)
              ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩)
            (CommHopfAlgCat.baseChangeHopfIdeal (K := k) I) :=
  Iff.rfl

namespace IsParabolicOver

section Basic

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} [Algebra.FiniteType R H]
    {I : HopfIdeal R H}

/-- A parabolic subgroup over a ring is smooth over the base. -/
theorem smooth (hI : IsParabolicOver R H I) : Algebra.Smooth R (CommHopfAlgCat.quotient H I) :=
  hI.1

/-- Every geometric fiber of a parabolic subgroup over a ring is a parabolic subgroup of the
geometric fiber of the ambient group. -/
theorem geometricFiber (hI : IsParabolicOver R H I)
    (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k] :
    IsParabolicOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.baseChange (K := k)
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) I) :=
  hI.2 k

/-- A smooth closed subgroup containing a parabolic subgroup is parabolic. -/
theorem of_le (hI : IsParabolicOver R H I) {J : HopfIdeal R H} (hJI : J ≤ I)
    (hJ : Algebra.Smooth R (CommHopfAlgCat.quotient H J)) : IsParabolicOver R H J :=
  ⟨hJ, fun k _ _ _ ↦ (hI.geometricFiber k).of_le (CommHopfAlgCat.baseChangeHopfIdeal_mono hJI)
    ((smoothCommHopfAlgProperty_iff _).mpr
      (CommHopfAlgCat.smooth_quotient_baseChangeHopfIdeal J))⟩

end Basic

/-- Over a field, a parabolic subgroup over the base is a parabolic subgroup: its base change to
the algebraic closure is a parabolic subgroup there. -/
theorem isParabolic {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k}
    [Algebra.FiniteType k H] {I : HopfIdeal k H} (hI : IsParabolicOver k H I) :
    IsParabolic k H I :=
  (isParabolic_iff_isParabolicOverAlgClosed_baseChange k H I).2
    (hI.geometricFiber (AlgebraicClosure k))

section ComapOfIso

variable {R : Type u} [CommRing R] {H L : _root_.CommHopfAlgCat.{v} R} [Algebra.FiniteType R H]
    [Algebra.FiniteType R L] {J : HopfIdeal R L}

/-- Pulling a parabolic subgroup back across an isomorphism `e : H ≅ L` of coordinate Hopf algebras
gives a parabolic subgroup of the source. -/
theorem comapOfIso (hJ : IsParabolicOver R L J) (e : H ≅ L) :
    IsParabolicOver R H
      (J.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2) := by
  refine ⟨(e.hom.smooth_quotient_comapOfSurjective_iff _ J).mpr hJ.smooth, fun k _ _ _ ↦ ?_⟩
  let e' : FiniteTypeCommHopfAlgCat.of R H ≅ FiniteTypeCommHopfAlgCat.of R L :=
    ObjectProperty.isoMk _ e
  rw [CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective]
  exact (hJ.geometricFiber k).comapOfIso
    ((FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := k)).mapIso e')

variable (J) in
/-- Being parabolic over a ring is invariant under pulling the defining ideal back across an
isomorphism of coordinate Hopf algebras. -/
theorem comapOfIso_iff (e : H ≅ L) :
    IsParabolicOver R H
        (J.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2) ↔
      IsParabolicOver R L J := by
  refine ⟨fun hJ ↦ ?_, fun hJ ↦ hJ.comapOfIso e⟩
  exact CommHopfAlgCat.comapOfSurjective_inv_hom e.symm J ▸ hJ.comapOfIso e.symm

end ComapOfIso

section BaseChange

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
    {I : HopfIdeal R H} (S : Type u) [CommRing S] [Algebra R S]

/-- **Base change of a parabolic subgroup** along `R → S`: the base-changed ideal cuts out a
parabolic subgroup of the base-changed affine group. Its geometric fibers are geometric fibers of
the original parabolic subgroup. -/
theorem baseChange (hI : IsParabolicOver R H I) :
    IsParabolicOver S (CommHopfAlgCat.baseChange (K := S) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := S) I) := by
  have := hI.smooth
  refine ⟨inferInstance, fun k _ _ _ ↦ ?_⟩
  let _ : Algebra R k := ((algebraMap S k).comp (algebraMap R S)).toAlgebra
  let _ : IsScalarTower R S k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let H' : FiniteTypeCommHopfAlgCat.{u, u} R :=
    ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  exact FiniteTypeCommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal (E := S) R k H' I ▸
    (hI.geometricFiber k).comapOfIso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso R k H')

variable {S} in
/-- A closed subgroup that contains a parabolic subgroup over `R` is parabolic exactly when its base
change to a faithfully flat `R`-algebra `S` is, for instance to an extension field of a field. -/
theorem isParabolicOver_baseChangeHopfIdeal_iff [Module.FaithfullyFlat R S]
    (hI : IsParabolicOver R H I) {J : HopfIdeal R H} (hJI : J ≤ I) :
    IsParabolicOver S (CommHopfAlgCat.baseChange (K := S) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := S) J) ↔ IsParabolicOver R H J := by
  refine ⟨fun hJ ↦ hI.of_le hJI ?_, fun hJ ↦ hJ.baseChange S⟩
  exact (smoothCommHopfAlgProperty_iff _).mp ((smoothCommHopfAlgProperty_quotient_baseChange_iff
    (K := S) J).mp ((smoothCommHopfAlgProperty_iff _).mpr hJ.smooth))

variable {S} in
/-- If the base change of a closed subgroup along `R → S` is a parabolic subgroup, then so are its
geometric fibers over the algebraically closed fields `k` such that `R → k` factors through `S`. -/
theorem geometricFiber_of_baseChange
    (hI : IsParabolicOver S (CommHopfAlgCat.baseChange (K := S) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := S) I))
    (k : Type u) [Field k] [Algebra R k] [Algebra S k] [IsScalarTower R S k] [IsAlgClosed k] :
    IsParabolicOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.baseChange (K := k)
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) I) :=
  let H' : FiniteTypeCommHopfAlgCat.{u, u} R :=
    ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  FiniteTypeCommHopfAlgCat.comapOfSurjective_baseChangeTowerIso_inv (E := S) R k H' I ▸
    (hI.geometricFiber k).comapOfIso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso R k H').symm

open IsLocalRing in
/-- If the special fiber of a closed subgroup over a local ring `R` is a parabolic subgroup, then so
are its geometric fibers over the algebraically closed fields `k` with a local homomorphism
`R → k`. -/
theorem geometricFiber_of_isLocalHom [IsLocalRing R]
    (hI : IsParabolicOver (ResidueField R) (CommHopfAlgCat.baseChange (K := ResidueField R) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := ResidueField R) I))
    (k : Type u) [Field k] [Algebra R k] [IsLocalHom (algebraMap R k)] [IsAlgClosed k] :
    IsParabolicOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.baseChange (K := k)
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) I) :=
  let _ : Algebra (ResidueField R) k := (ResidueField.lift (algebraMap R k)).toAlgebra
  have : IsScalarTower R (ResidueField R) k := .of_algebraMap_eq fun r ↦
    (ResidueField.lift_residue_apply (algebraMap R k) r).symm
  hI.geometricFiber_of_baseChange k

end BaseChange

end IsParabolicOver

/-- A Borel subgroup over a ring is a parabolic subgroup. -/
theorem IsBorelOver.isParabolicOver {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}
    [Algebra.FiniteType R H] {I : HopfIdeal R H} (hI : IsBorelOver R H I) :
    IsParabolicOver R H I :=
  ⟨hI.smooth, fun k _ _ _ ↦ (hI.geometricFiber k).isParabolicOverAlgClosed⟩

/-- The whole group is a parabolic subgroup of itself exactly when it is smooth over the base. The
whole group is cut out by the zero Hopf ideal.

This is not a `simp` lemma: `isParabolicOver_iff` unfolds `IsParabolicOver` on the left-hand side,
so the statement is never in `simp`-normal form. -/
theorem isParabolicOver_bot_iff {R : Type u} [CommRing R] (H : _root_.CommHopfAlgCat.{u} R)
    [Algebra.FiniteType R H] : IsParabolicOver R H ⊥ ↔ Algebra.Smooth R H := by
  let e := (_root_.CommHopfAlgCat.ofIso (CommHopfAlgCat.quotientBotIso H)).toAlgEquiv
  refine ⟨fun hH ↦ have := hH.smooth; .of_equiv e, fun _ ↦ ⟨.of_equiv e.symm, fun k _ _ _ ↦ ?_⟩⟩
  rw [CommHopfAlgCat.baseChangeHopfIdeal_bot]
  exact (isParabolicOverAlgClosed_bot_iff _).mpr
    ⟨inferInstance, (smoothCommHopfAlgProperty_iff _).mpr inferInstance⟩

section Conjugation

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
  [Algebra.FiniteType R H]

/-- The conjugate of a parabolic subgroup over a ring by an `R`-point is parabolic. -/
theorem IsParabolicOver.conjugate {I : HopfIdeal R H}
    (hI : IsParabolicOver R (_root_.CommHopfAlgCat.of R H) I) (g : WithConv (H →ₐ[R] R)) :
    IsParabolicOver R (_root_.CommHopfAlgCat.of R H) (I.conjugate g) := by
  have h := hI.comapOfIso (_root_.CommHopfAlgCat.isoMk (HopfAlgebra.pointConjugationBialgEquiv g))
  rw [conjugate_eq_comapOfSurjective]
  simpa only [_root_.CommHopfAlgCat.isoMk_hom, _root_.CommHopfAlgCat.hom_ofHom] using h

/-- Being parabolic over a ring is invariant under conjugation by an `R`-point.

This is not a `simp` lemma: `isParabolicOver_iff` unfolds `IsParabolicOver` on the left-hand side,
so the statement is never in `simp`-normal form. -/
theorem isParabolicOver_conjugate_iff (I : HopfIdeal R H) (g : WithConv (H →ₐ[R] R)) :
    IsParabolicOver R (_root_.CommHopfAlgCat.of R H) (I.conjugate g) ↔
      IsParabolicOver R (_root_.CommHopfAlgCat.of R H) I := by
  refine ⟨fun hI ↦ ?_, fun hI ↦ hI.conjugate g⟩
  simpa only [conjugate_inv_conjugate] using hI.conjugate g⁻¹

end Conjugation

end TauCeti.HopfIdeal
