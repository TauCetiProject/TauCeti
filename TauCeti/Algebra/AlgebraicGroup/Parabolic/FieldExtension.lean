/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Over
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange

/-!
# Parabolic subgroups under an extension of algebraically closed fields

Let `k ⊆ K` be algebraically closed fields, let `G` be an affine group of finite type over `k`
and let `P` be a parabolic subgroup of `G`. Then the base change `P_K` is a parabolic subgroup of
`G_K`, because the base change of a Borel subgroup contained in `P` is a Borel subgroup.
Consequently, over a field the parabolic subgroups in the sense of
`TauCeti.HopfIdeal.IsParabolic`, which tests only the base change to an algebraic closure, are the
parabolic subgroups over the base in the sense of `TauCeti.HopfIdeal.IsParabolicOver`, which tests
every geometric fiber.

For a closed subgroup that contains a parabolic subgroup, being parabolic can also be tested after a
single base change. This holds over every commutative ring and for every faithfully flat base
change, in particular for every extension of fields.

## Main declarations

* `TauCeti.HopfIdeal.IsParabolicOverAlgClosed.baseChange`: a parabolic subgroup over an
  algebraically closed field stays parabolic over every algebraically closed extension.
* `TauCeti.HopfIdeal.IsParabolic.isParabolicOver` and
  `TauCeti.HopfIdeal.isParabolicOver_iff_isParabolic`: over a field, the parabolic subgroups over
  the base are the parabolic subgroups.
* `TauCeti.HopfIdeal.isParabolicOver_iff_isParabolicOverAlgClosed`: the same comparison over an
  algebraically closed field, where no base change is needed.
* `TauCeti.HopfIdeal.IsParabolicOver.isParabolicOver_baseChangeHopfIdeal_iff`: a closed subgroup
  containing a parabolic subgroup is parabolic exactly when its base change along a faithfully flat
  ring extension is.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXVI, Définition 1.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.16.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

/-- A closed subgroup of `G` that contains a parabolic subgroup over `R` is parabolic exactly when
its base change to a faithfully flat `R`-algebra `S`, for instance an extension field of a field, is
parabolic. -/
theorem IsParabolicOver.isParabolicOver_baseChangeHopfIdeal_iff {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] {H : _root_.CommHopfAlgCat.{u} R}
    [Algebra.FiniteType R H] {P Q : HopfIdeal R H} (hP : IsParabolicOver R H P) (hQP : Q ≤ P) :
    IsParabolicOver S (CommHopfAlgCat.baseChange (K := S) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := S) Q) ↔ IsParabolicOver R H Q := by
  refine ⟨fun hQ ↦ hP.of_le hQP ?_, fun hQ ↦ hQ.baseChange S⟩
  exact (smoothCommHopfAlgProperty_iff _).mp ((smoothCommHopfAlgProperty_quotient_baseChange_iff
    (K := S) Q).mp ((smoothCommHopfAlgProperty_iff _).mpr hQ.smooth))

/-- **A parabolic subgroup stays parabolic after an extension of algebraically closed fields.** If
`I` cuts out a parabolic subgroup `P` of a finite-type affine group `G` over an algebraically
closed field `k`, and `K` is an algebraically closed field containing `k`, then the base change of
`I` cuts out a parabolic subgroup `P_K` of `G_K`. -/
theorem IsParabolicOverAlgClosed.baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}
    (hI : IsParabolicOverAlgClosed k H I) :
    IsParabolicOverAlgClosed K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) := by
  obtain ⟨J, hJ, hIJ⟩ := hI.exists_le_isBorelOverAlgClosed
  exact hJ.baseChange.isParabolicOverAlgClosed.of_le (CommHopfAlgCat.baseChangeHopfIdeal_mono hIJ)
    ((smoothCommHopfAlgProperty_quotient_baseChange_iff I).mpr hI.smooth)

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {I : HopfIdeal k H}

/-- **A parabolic subgroup over a field is a parabolic subgroup over the base.** If the base change
of `I` to an algebraic closure of `k` is a parabolic subgroup, then `I` cuts out a smooth closed
subgroup whose base change to every algebraically closed field over `k` is a parabolic subgroup.
This is the converse of `TauCeti.HopfIdeal.IsParabolicOver.isParabolic`. -/
theorem IsParabolic.isParabolicOver (hI : IsParabolic k H I) : IsParabolicOver k H I := by
  refine (isParabolicOver_iff k H I).mpr
    ⟨(smoothCommHopfAlgProperty_iff _).mp hI.smooth, fun K _ _ _ ↦ ?_⟩
  -- Embed the algebraic closure into `K` and change the base in two steps.
  let φ : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure k) K := φ.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  let H' : FiniteTypeCommHopfAlgCat.{u, u} k :=
    ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  have h := ((isParabolic_iff_isParabolicOverAlgClosed_baseChange k H I).mp hI).baseChange (K := K)
  exact FiniteTypeCommHopfAlgCat.comapOfSurjective_baseChangeTowerIso_inv
      (E := AlgebraicClosure k) k K H' I ▸
    h.comapOfIso (FiniteTypeCommHopfAlgCat.baseChangeTowerIso k K H').symm

/-- Over a field, a closed subgroup is a parabolic subgroup over the base exactly when it is a
parabolic subgroup, that is, exactly when its base change to an algebraic closure is a parabolic
subgroup. -/
theorem isParabolicOver_iff_isParabolic : IsParabolicOver k H I ↔ IsParabolic k H I :=
  ⟨IsParabolicOver.isParabolic, IsParabolic.isParabolicOver⟩

/-- Over an algebraically closed field, a closed subgroup is a parabolic subgroup over the base
exactly when it is a parabolic subgroup, that is, smooth and containing a Borel subgroup. -/
theorem isParabolicOver_iff_isParabolicOverAlgClosed [IsAlgClosed k] :
    IsParabolicOver k H I ↔
      IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) I := by
  refine ⟨fun hI ↦ ?_, fun hI ↦ (isParabolicOver_iff k H I).mpr
    ⟨(smoothCommHopfAlgProperty_iff _).mp hI.smooth, fun K _ _ _ ↦ hI.baseChange⟩⟩
  -- The geometric fiber at `k` itself is `k ⊗[k] H`, which is identified with `H`.
  let e : FiniteTypeCommHopfAlgCat.of k H ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := k) (FiniteTypeCommHopfAlgCat.of k H) :=
    ObjectProperty.isoMk _ H.baseChangeSelfIso.symm
  exact CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective_baseChangeSelfIso_inv I ▸
    (hI.geometricFiber k).comapOfIso e

end TauCeti.HopfIdeal
